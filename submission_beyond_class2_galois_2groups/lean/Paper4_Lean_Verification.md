# Paper IV Lean verification

**Result: PASS.** Both the modular project and combined source compiled successfully with the pinned Lean toolchain. All 54 explicit mathematical theorems were found in both audited builds.

Verified: 2026-12-14 15:42:02 EST (2026-12-14T20:42:02.042189+00:00).

## Verified environment and inventory

| Item | Result |
|---|---|
| Lean | 4.19.0, compiler commit `6caaee842e94` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Installed dependency | Exact Mathlib commit verified; tracked source files clean |
| Mathematical modules | 4 |
| Explicit mathematical theorem declarations | 54 |
| Audited theorem declarations, including generated helpers | 65 in each source form |
| Audited safe declarations, including supporting definitions | 73 in each source form |
| Custom logical axioms | 0 |
| Admitted proofs | 0 |
| Native-decision proofs | 0 |
| Source hashes | Verified against `SOURCE_MANIFEST.json` |
| Verifier lifecycle check | A stale PASS is replaced by a fresh FAIL when source integrity fails |

The dependency audit enumerates the actual Lean environment and traverses the transitive axiom dependencies of every safe project declaration. It permits only `propext`, `Classical.choice`, and `Quot.sound`. It also rejects unused project logical axioms, including declarations outside the project namespace in a project source module.

Lean generated 9 unsafe runtime/compiler artifacts. Those are excluded using Lean's `ConstantInfo.isUnsafe`; they are not accepted as proof assumptions. All theorem declarations and all safe supporting declarations are audited. Any forbidden axiom in a safe declaration's transitive dependency closure would still fail the audit.

## What the formalized mathematics establishes

| Module | Explicit theorems | Main result |
|---|---:|---|
| MonomialSeparation | 15 | Distinct-exponent transfers do not cancel, including actual scaled-variable substitutions. |
| CharacterTransfer | 16 | Genuine quotient transfers have character covariance; separating selectors yield a nonzero covariant power transfer and, for sign characters, a nonzero fixed square. |
| HereditaryRefinement | 15 | Relative-index inheritance, actual finite-2-group character separation, hereditary stopping, and logarithmic strict-cut count. |
| QuadraticSignatures | 8 | Every finite-support square-class relation is equivalent to triviality of the corresponding product of eigencharacters in an actual finite Galois extension. |

The exact supplied data and boundaries of each theorem are documented in `FORMALIZATION_MAP.md`. The complete theorem names and their axioms are listed in `verification/theorem_inventory.tsv` and the combined-source inventory.

## Audit rejection checks

All five intentional negative probes were rejected by the audit itself, with its explicit failure marker:

1. An unused logical axiom outside the project namespace in the current audit module.
2. An unused logical axiom in the project namespace.
3. A theorem depending on a custom axiom imported from a separately compiled external module.
4. An admitted theorem using `sorry`.
5. A proof using `native_decide` and its additional trust axiom.

For probes 3–5, the verifier required the transitive forbidden-dependency rejection, not merely a parser or import failure. The deliberately invalid sources were created only in temporary test directories. Their logs are retained as evidence of correct rejection; they are not project proof sources.

## Formalization boundary

This package is a supporting-theorem companion. The full reconstruction algorithm, efficient construction of all required Fourier/character data, exact numerical recovery, arithmetic relation-kernel computation, and bit-complexity analysis remain outside the formalization. So do the complete automatic normal-base construction, explicit parity-shear family theorem, analytic prime bound, and arithmetic Frobenius counterexample.

The finite-2-group stopping theorem is fully proved as a group-theoretic theorem. It does not supply an efficient arithmetic implementation of its stopping test. The package therefore supplies no complete polynomial-time reconstruction theorem for arbitrary finite 2-groups or arbitrary finite groups.

## Reproduction and integrity

The build used cached dependencies at the recorded pins; it did not test a fresh network download. The ZIP includes the dependency lock and instructions for fetching those dependencies and rerunning the audit.

- Combined source SHA-256: `198a6d609c3b5f0e2fb3f10d8b409131fa36fd01736e2c49e8049bb5ea3c68f9`.
- Source manifest SHA-256: `0aad4b4838aa553b52604978951bb36291d02edbdbe3cab88e1fdf202431539d`.
- Verification run ID: `b848ce75-e655-4af0-8ab4-19e816622a1e`.
- Machine-readable result: `verification/verification_summary.json`.
- Source and verifier integrity manifest: `SOURCE_MANIFEST.json`.
- All delivered package-file hashes: `PACKAGE_SHA256SUMS.txt`.

The verification claim concerns the exact formal statements in these sources. It does not replace scrutiny of their assumptions or certify all prose claims of the manuscript.
