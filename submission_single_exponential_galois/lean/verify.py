"""Build and audit the Paper I Lean companion. Requires the pinned Lean environment."""
from pathlib import Path
import argparse
import datetime as dt
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / 'verification'


def strip_comments_and_strings(text):
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1
                i += 2
            elif text.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif text.startswith('/-', i):
            depth = 1
            i += 2
        elif text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        elif text[i] == '"':
            i += 1
            while i < len(text):
                if text[i] == '\\':
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(' ')
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise RuntimeError('Unclosed block comment in Lean source')
    return ''.join(out)


def run(command, logfile, expected_failure=False, require_marker=None):
    started = time.perf_counter()
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=900)
    elapsed = time.perf_counter() - started
    (LOGS / logfile).write_text(result.stdout)
    if expected_failure:
        if result.returncode == 0:
            raise RuntimeError(f'Negative test unexpectedly accepted: {logfile}')
    elif result.returncode != 0:
        raise RuntimeError(f'Command failed; inspect verification/{logfile}')
    if require_marker and require_marker not in result.stdout:
        raise RuntimeError(f'Missing required audit marker in verification/{logfile}')
    return result.stdout, result.returncode, round(elapsed, 3)


def parse_inventory(log):
    """Read complete bracketed lists, including Lean's wrapped messages."""
    records = re.findall(r"(?m)^THEOREM (\S+) AXIOMS=\[([^\]]*)\]", log)
    expected = len(re.findall(r"(?m)^THEOREM ", log))
    if len(records) != expected:
        raise RuntimeError("A theorem dependency list is missing or incomplete")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    result = {}
    for name, raw in records:
        axioms = [part.strip() for part in raw.split(",") if part.strip()]
        if name in result or any(axiom not in allowed for axiom in axioms):
            raise RuntimeError(f"Invalid exported dependency record: {name}")
        result[name] = sorted(axioms)
    return result


def export_inventory(log, stem):
    inventory = parse_inventory(log)
    (LOGS / (stem + ".json")).write_text(json.dumps(inventory, indent=2) + "\n")
    (LOGS / (stem + ".tsv")).write_text("theorem\taxioms\n" +
        "".join(f"{name}\t[{', '.join(axioms)}]\n"
                for name, axioms in sorted(inventory.items())))
    return inventory


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lake', default='lake', help='Lake executable, normally supplied by elan')
    args = parser.parse_args()
    LOGS.mkdir(exist_ok=True)
    total_start = time.perf_counter()
    manifest = json.loads((ROOT / 'SOURCE_MANIFEST.json').read_text())
    for name, expected in manifest['module_sha256'].items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f'Source changed: {name}; regenerate with prepare_bundle.py')
    for name, key in [('Paper1_Lean_Companion.lean', 'combined_source_sha256'),
                      ('AxiomAudit.lean', 'axiom_audit_sha256')]:
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != manifest[key]:
            raise RuntimeError(f'Source changed: {name}; regenerate with prepare_bundle.py')
    project_hashes = manifest['project_sha256']
    required_project_files = {
        'Paper1.lean', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json',
        'prepare_bundle.py', 'verify.py'}
    if set(project_hashes) != required_project_files:
        raise RuntimeError('Project hash manifest is incomplete or has unexpected entries')
    for name, expected in project_hashes.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f'Project file changed: {name}; regenerate with prepare_bundle.py')
    sources = list((ROOT / 'Paper1').glob('*.lean')) + [ROOT / 'Paper1.lean',
               ROOT / 'Paper1_Lean_Companion.lean', ROOT / 'AxiomAudit.lean']
    forbidden = re.compile(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b')
    for source in sources:
        found = forbidden.search(strip_comments_and_strings(source.read_text()))
        if found:
            raise RuntimeError(f'Forbidden proof/source construct {found.group()} in {source.name}')
    print('PASS: source hashes and absence of admitted proofs/custom axioms/native decisions', flush=True)
    wrapped = 'THEOREM Paper1.InventoryProbe AXIOMS=[Quot.sound,\n Classical.choice, propext]\n'
    if parse_inventory(wrapped) != {
            'Paper1.InventoryProbe': ['Classical.choice', 'Quot.sound', 'propext']}:
        raise RuntimeError('Wrapped dependency-list regression failed')
    try:
        parse_inventory('THEOREM Paper1.InventoryProbe AXIOMS=[Quot.sound,\n')
    except RuntimeError:
        pass
    else:
        raise RuntimeError('Truncated dependency-list regression was accepted')
    print('PASS: wrapped dependency lists parsed and truncated lists rejected', flush=True)

    compiler, _, _ = run([args.lake, 'env', 'lean', '--version'], 'compiler_version.txt')
    if 'version 4.19.0,' not in compiler:
        raise RuntimeError('Expected the pinned Lean 4.19.0 compiler')
    lock = json.loads((ROOT / 'lake-manifest.json').read_text())
    mathlib = next(p for p in lock['packages'] if p['name'] == 'mathlib')
    if mathlib['rev'] != manifest['mathlib_commit']:
        raise RuntimeError('Mathlib revision differs from the source manifest')
    checkout, _, _ = run(
        ['git', '-C', str(ROOT / '.lake/packages/mathlib'), 'rev-parse', 'HEAD'],
        'installed_mathlib_revision.txt')
    if checkout.strip() != manifest['mathlib_commit']:
        raise RuntimeError('Installed Mathlib checkout differs from the pin')
    tracked, _, _ = run(
        ['git', '-C', str(ROOT / '.lake/packages/mathlib'), 'status',
         '--porcelain', '--untracked-files=no'], 'installed_mathlib_status.txt')
    if tracked.strip():
        raise RuntimeError('Installed Mathlib has modified tracked sources')
    _, _, build_seconds = run([args.lake, 'build'], 'build_output.txt')
    print('PASS: modular project build', flush=True)
    combined, _, combined_seconds = run(
        [args.lake, 'env', 'lean', 'Paper1_Lean_Companion.lean'],
        'combined_source_output.txt', require_marker='AXIOM_AUDIT_OK')
    print('PASS: combined source and its automatic axiom audit', flush=True)
    audit, _, audit_seconds = run([args.lake, 'env', 'lean', 'AxiomAudit.lean'],
                                  'axiom_audit.txt', require_marker='AXIOM_AUDIT_OK')
    count = int(re.search(r'THEOREM_COUNT=(\d+)', audit).group(1))
    combined_count = int(re.search(r'THEOREM_COUNT=(\d+)', combined).group(1))
    if count != combined_count:
        raise RuntimeError('The modular and combined theorem inventories differ')
    safe_count = int(re.search(r'(?m)^DECLARATION_COUNT=(\d+)', audit).group(1))
    unsafe_match = re.search(r'UNSAFE_(?:COMPILER_)?DECLARATION_COUNT=(\d+)', audit)
    unsafe_count = int(unsafe_match.group(1)) if unsafe_match else None
    inventory = export_inventory(audit, 'theorem_inventory')
    combined_inventory = export_inventory(combined, 'combined_theorem_inventory')
    if len(inventory) != count:
        raise RuntimeError('Theorem inventory line count is inconsistent')
    if len(combined_inventory) != combined_count:
        raise RuntimeError('Combined theorem inventory line count is inconsistent')
    print(f'PASS: {count} theorem declarations and {safe_count} safe declarations audited', flush=True)

    # Intentionally invalid probes exist only in temporary files. Each must
    # reach the axiom audit and be rejected by it, not merely fail to parse.
    audit_source = (ROOT / 'AxiomAudit.lean').read_text()
    match = re.search(r'(?m)^audit_paper1\s*$', audit_source)
    if not match:
        raise RuntimeError('Reusable audit invocation was not found')
    negative_probes = {
        'unused_project_axiom': 'axiom Paper1.AuditProbe.unproved : False\n',
        'external_axiom_dependency': ('axiom ExternalAuditProbe.unproved : False\n'
            'theorem Paper1.AuditProbe.external : False := ExternalAuditProbe.unproved\n'),
        'admitted_proof': 'theorem Paper1.AuditProbe.admitted : False := by sorry\n',
        'native_decision': 'theorem Paper1.AuditProbe.native : (2 : Nat) + 2 = 4 := by native_decide\n',
    }
    negatives = {}
    with tempfile.TemporaryDirectory(prefix='paper1_audit_probes_', dir=ROOT) as temporary:
        directory = Path(temporary)
        for name, probe in negative_probes.items():
            fixture = directory / (name + '.lean')
            fixture.write_text(audit_source[:match.start()] + probe + '\naudit_paper1\n')
            _, exit_code, seconds = run([args.lake, 'env', 'lean', str(fixture)],
                f'negative_{name}.txt', expected_failure=True, require_marker='AXIOM_AUDIT_FAILED')
            negatives[name] = {'status': 'correctly_rejected', 'exit_code': exit_code, 'seconds': seconds}
            print(f'PASS: rejected {name}', flush=True)

    summary = {
        'status': 'PASS',
        'scope': 'Partial formalization; full universal reconstruction and complexity theorems not formalized.',
        'verified_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
        'lean_version': compiler.strip(),
        'mathlib_commit': mathlib['rev'],
        'mathematical_modules': manifest['module_count'],
        'explicit_theorem_declarations': manifest['explicit_theorem_declarations'],
        'audited_theorem_declarations_including_generated': count,
        'audited_safe_declarations': safe_count,
        'unsafe_runtime_artifacts_excluded_from_logical_inventory': unsafe_count,
        'allowed_foundational_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
        'custom_logical_axioms': 0,
        'admitted_proofs': 0,
        'native_decision_proofs': 0,
        'source_hashes_verified': True,
        'project_hashes_verified': True,
        'installed_mathlib_pin_verified': True,
        'installed_mathlib_tracked_sources_clean': True,
        'complete_dependency_lists_exported': True,
        'dependency_inventory_parser_regressions': 'PASS',
        'combined_audited_theorem_declarations_including_generated': combined_count,
        'build_seconds': build_seconds,
        'combined_check_seconds': combined_seconds,
        'axiom_audit_seconds': audit_seconds,
        'negative_audit_tests': negatives,
        'total_seconds': round(time.perf_counter() - total_start, 3),
    }
    (LOGS / 'verification_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print('VERIFICATION_COMPLETE: all build, proof-dependency, and rejection gates passed.', flush=True)


if __name__ == '__main__':
    try:
        main()
    except Exception as exc:
        print(f'VERIFICATION_FAILED: {exc}', file=sys.stderr)
        sys.exit(1)
