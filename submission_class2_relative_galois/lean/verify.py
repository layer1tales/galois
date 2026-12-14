#!/usr/bin/env python3
"""Recheck the one-file Paper III companion and audit its printed dependencies.

Python uses only the standard library. Lean is the proof checker. This script
checks versions, reruns Lean on the source, and validates the axiom-audit output.
It does not replace mathematical hypotheses with tests or certificates.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "Paper3_Lean_Companion.lean"
MATHLIB_COMMIT = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        args,
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )


def main() -> int:
    source = SOURCE.read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", source, flags=re.M)
    if not names or len(names) != len(set(names)):
        raise RuntimeError("The source must audit each exported theorem exactly once.")

    version = run(["lake", "env", "lean", "--version"])
    if version.returncode != 0 or not re.search(r"version 4\.19\.0\b", version.stdout):
        raise RuntimeError("Lean 4.19.0 is required.\n" + version.stdout)

    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    if mathlib["rev"] != MATHLIB_COMMIT:
        raise RuntimeError("The manifest does not pin the reviewed mathlib revision.")
    revision = run(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"])
    if revision.returncode != 0 or revision.stdout.strip() != MATHLIB_COMMIT:
        raise RuntimeError("The installed mathlib revision does not match the lock file.")

    started = datetime.now(timezone.utc).isoformat()
    result = run(["lake", "env", "lean", "Paper3_Lean_Companion.lean"])
    header = (
        f"UTC start: {started}\n"
        f"Compiler: {version.stdout.strip()}\n"
        f"Mathlib commit: {MATHLIB_COMMIT}\n"
        f"Source SHA-256: {hashlib.sha256(SOURCE.read_bytes()).hexdigest()}\n"
        "Command: lake env lean Paper3_Lean_Companion.lean\n"
        f"Exit code: {result.returncode}\n\n"
    )
    (ROOT / "verification.log").write_text(header + result.stdout, encoding="utf-8")
    if result.returncode != 0:
        sys.stdout.write(result.stdout)
        raise RuntimeError("Lean rejected the source; see verification.log.")
    if "warning:" in result.stdout or "error:" in result.stdout:
        raise RuntimeError("The compiler reported a diagnostic; see verification.log.")

    found: dict[str, list[str]] = {}
    for m in re.finditer(
        r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", result.stdout, flags=re.M
    ):
        name, raw = m.groups()
        if name in found:
            raise RuntimeError(f"Duplicated axiom-audit result: {name}")
        found[name] = [a.strip() for a in raw.split(",") if a.strip()]
    for m in re.finditer(
        r"^'([^']+)' does not depend on any axioms$", result.stdout, flags=re.M
    ):
        if m.group(1) in found:
            raise RuntimeError(f"Duplicated axiom-audit result: {m.group(1)}")
        found[m.group(1)] = []
    if set(found) != set(names):
        raise RuntimeError("Missing, duplicated, or unexpected axiom-audit results.")
    unexpected = {n: a for n, a in found.items() if not set(a) <= ALLOWED_AXIOMS}
    if unexpected:
        raise RuntimeError(f"Unexpected dependency axioms: {unexpected}")

    summary = {
        "checked_at_utc": started,
        "compiler": version.stdout.strip(),
        "mathlib_commit": MATHLIB_COMMIT,
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "command": ["lake", "env", "lean", "Paper3_Lean_Companion.lean"],
        "exit_code": result.returncode,
        "audited_theorem_count": len(names),
        "axioms_used": sorted({a for axioms in found.values() for a in axioms}),
        "theorem_axioms": found,
        "scope": "Structural and algebraic companion; not the main reconstruction or bit-complexity theorems.",
    }
    (ROOT / "verification.json").write_text(
        json.dumps(summary, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(f"Lean 4.19.0 accepted the companion; {len(names)} theorem dependencies audited.")
    print("Allowed axioms only: " + ", ".join(summary["axioms_used"]))
    print("Scope: structural and algebraic results; main complexity theorems are not formalized.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, RuntimeError, StopIteration) as exc:
        print(f"Verification failed: {exc}", file=sys.stderr)
        raise SystemExit(1) from exc
