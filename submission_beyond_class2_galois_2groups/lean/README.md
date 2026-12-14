# Paper IV — Structured Quadratic Descent

## Lean companion

This package contains **54 explicitly stated theorems in four mathematical modules**, a combined Lean source, the pinned dependency lock, and a reproducible proof audit.

It is a **partial formalization of supporting mathematics** for the manuscript *Polynomial Quadratic Signatures with an Abelian Normal Subgroup*. It does not formalize the complete reconstruction algorithm or its bit-complexity bound. It does not prove uniform polynomial-time reconstruction for every finite 2-group.

### Files

| File | Purpose |
|---|---|
| `Paper4_Lean_Companion.lean` | Combined source; the automatic axiom audit runs at the end. |
| `Paper4/MonomialSeparation.lean` | Distinct exponent encoding and noncancellation under actual scaled variable substitutions. |
| `Paper4/CharacterTransfer.lean` | Genuine quotient transfer, equivariant coefficient extraction, and Vandermonde power transfers. |
| `Paper4/HereditaryRefinement.lean` | Hereditary index bounds, finite 2-group character separation, stopping, and cut-chain bounds. |
| `Paper4/QuadraticSignatures.lean` | Arbitrary-support square-class / character relation equivalence over a finite Galois extension. |
| `FORMALIZATION_MAP.md` | Exact mathematical assumptions, manuscript connections, and exclusions. |
| `Paper4_Lean_Verification.md` | Human-readable verification result. |
| `verification/` | Compiler output, full theorem inventory, audit logs, and machine-readable result. |
| `SOURCE_MANIFEST.json` | Source hashes, theorem inventory, and dependency versions. |
| `verify.py` | Build, source-integrity, transitive axiom, and audit-rejection checks. |
| `prepare_bundle.py` | Regenerates the combined source and manifest after intentional source changes. |

### Reproduce the verification

Requirements: Python 3, Git, and Lean's `elan`/`lake` tools. From the extracted package directory:

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
python3 verify.py
```

`lean-toolchain` pins Lean **4.19.0**. Mathlib is pinned to commit **c44e0c8ee63ca166450922a373c7409c5d26b00b**. All transitive package revisions are recorded in `lake-manifest.json`. A fresh installation needs network access to obtain the pinned toolchain and dependencies; those large caches are not embedded in the ZIP.

The verification here used the pinned, locally cached dependencies. It checks the actual installed Mathlib revision and requires its tracked source files to be clean. It builds both modular and combined forms, inventories every project theorem, checks transitive logical dependencies, and runs five deliberate rejection probes. Its final status is written atomically and an earlier PASS is invalidated before a new run begins.

After intentional source edits, run `python3 prepare_bundle.py` before `python3 verify.py`. Regenerating hashes is not a proof check; only a completed verifier run supplies the new build and audit evidence.

### Logical boundary

No supporting theorem assumes the paper's main reconstruction theorem. The polynomial and representation theorems do take their stated coordinate, section, eigenvector, and selector data as inputs. The field-theoretic relation criterion takes nonzero eigenwitnesses as inputs. Producing those data efficiently remains outside this formalization.

The only logical axioms permitted by the audit are Lean/mathlib's standard `propext`, `Classical.choice`, and `Quot.sound`. The formal sources contain no admitted proofs, custom logical axioms, or native-decision proofs.

### Provenance

The mathematical modules were prepared for this Paper IV companion. The Vandermonde finite-moment proof adapts the corresponding proof in the existing Paper II companion, as documented in its source. The build/audit infrastructure is adapted from that companion. No Paper I–III package is required as a dependency.

See `MANUSCRIPT_REFERENCE.md` for the exact manuscript source identified by this companion.
