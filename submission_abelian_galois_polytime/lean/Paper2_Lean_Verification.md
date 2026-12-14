# Paper II — Lean verification report

**Result: PASS for the supplied partial formalization.**

**Verified run:** `1d78fdbf-341b-4154-9095-27c15d979e68`. The machine-readable record gives completion at `2026-12-14T19:51:59.276597+00:00`.

The package contains **140 explicit theorem declarations in twelve mathematical modules**. Both the modular library and the combined source were compiled with the pinned Lean environment. The automatic dependency audit passed for both forms. All five deliberately invalid proof/axiom probes were rejected by the audit. A separate failure-status regression confirmed that a source-integrity failure replaces an older PASS receipt with a fresh FAIL record.

**Formalization status:** substantive supporting results are proved. The complete abelian Galois reconstruction theorem, the complete arithmetic toolkit and supplied-prime local theorems, and their deterministic polynomial bit-complexity bounds remain outside this formalization. Local class field theory and the number-field decomposition/inertia/Frobenius identifications are not formalized.

## 1. Environment and reproducibility

| Item | Verified value |
|---|---|
| Lean version | 4.19.0 |
| Lean compiler commit | `6caaee842e94` |
| Compiler platform | `x86_64-unknown-linux-gnu`, Release |
| Mathlib commit | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Installed Mathlib revision matches pin | Yes |
| Installed Mathlib tracked sources clean | Yes |
| Mathematical source modules | 12 |
| Explicit source theorem declarations | 140 |
| Modular theorem declarations, including generated helpers | 250 |
| Modular safe declarations audited | 293 |
| Combined theorem declarations, including generated helpers | 246 |
| Combined safe declarations audited | 289 |
| Explicit theorem inventory present in both forms | All 140 |
| Admitted proofs in mathematical source | 0 |
| Added logical axioms in mathematical source | 0 |
| `native_decide` proofs in mathematical source | 0 |

The modular and combined generated-helper counts differ because Lean's generated declarations and sharing depend on compilation-unit boundaries. They are not different counts of written mathematical results. Every safe declaration was audited independently in each form, and the complete inventory of 140 explicit theorem names was checked in both. The report does not count generated helpers as additional mathematical contributions.

The full verification run took approximately 183.000 seconds with the pinned dependencies already available. This is a verification-environment observation, not a complexity result about the reconstruction algorithm. A fresh download of the dependency cache was not part of this run.

## 2. Verification gates

| Gate | Outcome | Evidence in the package |
|---|---|---|
| Failed verification invalidates an older PASS record | PASS | `verification/verifier_lifecycle_test.txt` |
| Source and project-file SHA-256 hashes match manifest | PASS | `SOURCE_MANIFEST.json`; verification driver |
| Mathematical sources contain no admitted proofs, added axioms, unsafe source declarations, or native-decision proofs | PASS | Comment/string-aware source scan in `verify.py` |
| Pinned Lean compiler and Mathlib checkout verified | PASS | `verification/compiler_version.txt`; `installed_mathlib_revision.txt`; `installed_mathlib_status.txt` |
| Modular project build | PASS | `verification/build_output.txt` |
| Combined-source compilation and dependency audit | PASS | `verification/combined_source_output.txt` |
| Imported modular dependency audit | PASS | `verification/axiom_audit.txt` |
| All explicit theorems found in both inventories | PASS | `verification/theorem_inventory.tsv`; `combined_theorem_inventory.tsv` |
| Unused external-namespace logical axiom rejected | PASS | `verification/negative_unused_external_axiom.txt` |
| Unused project logical axiom rejected | PASS | `verification/negative_unused_project_axiom.txt` |
| Proof depending on a separately compiled and imported external logical axiom rejected | PASS | `verification/negative_external_axiom_dependency.txt` |
| Admitted proof rejected | PASS | `verification/negative_admitted_proof.txt` |
| Native-decision trust dependency rejected | PASS | `verification/negative_native_decision.txt` |

Every negative test returned a nonzero exit status and the explicit `AXIOM_AUDIT_FAILED` marker. A syntax or import error would not have satisfied the test. The external-dependency probe compiled a separate non-project module containing the test axiom and imported it before checking the dependent project theorem; the failure therefore exercised transitive dependency traversal. The admitted-proof and native-decision probes also had to reach transitive dependency rejection. For the native-decision probe, the audit specifically rejected the dependency `Lean.ofReduceBool`. Temporary test modules were removed afterward.

The successful modular build, combined-source check, and modular audit produced no compiler errors or warnings. Warnings/errors in the negative-test logs are intentional and are not part of the mathematical proof sources.

## 3. Logical assumptions

The only permitted transitive logical dependencies are:

- `propext`: propositional extensionality.
- `Classical.choice`: classical choice.
- `Quot.sound`: quotient soundness.

These are Lean foundational principles. The package supplies no additional mathematical axiom asserting an unresolved part of Paper II. In particular, the full reconstruction theorem and its complexity theorem are neither proved nor inserted as trusted assumptions.

The audit enumerates the imported environment, checks the transitive dependencies of every safe declaration in the `Paper2` namespace, and separately rejects project-owned logical axiom declarations, including unused ones. Private names are normalized before namespace selection. The theorem inventory is generated from Lean's environment, rather than maintained as a hand-selected list of successful examples.

The modular environment also contains 89 unsafe compiler-generated runtime artifacts. They are excluded from the logical inventory using Lean's `ConstantInfo.isUnsafe` metadata. An unsafe axiom would still be rejected if it occurred in a safe declaration's logical dependencies. No source-level `unsafe` declaration is used. This audit concerns kernel-checked mathematical proofs; it does not certify generated executable machine code or the implementation of the Lean compiler itself.

## 4. Mathematical coverage

| Module | Explicit theorems | Main contribution |
|---|---:|---|
| `GroupActions` | 10 | Regularity of faithful transitive commutative actions; restriction-map commutativity; kernel-plus-image completion. |
| `Generation` | 19 | Actual `A/pA` quotient, basis-lift generation and minimum-cardinality bounds for primary groups, binary CRT recombination. |
| `Resolvents` | 18 | Vandermonde nonvanishing, character covariance, nonzero invariant powers, coefficient-field scalar descent, and integrality. |
| `ValuationRows` | 7 | Gcd compression of scaled rows in actual additive groups, including an annihilating modulus. |
| `LatticePresentation` | 23 | Constructed quotient presentations, Smith-coordinate transport, exact column orders, coordinate uniqueness, and rational-inverse membership. |
| `InvariantFactors` | 5 | Constructed cyclic product decomposition and exact group-order product from diagonal certificates. |
| `RelativeKernel` | 15 | Actual induced quotient maps, kernel/preimage equivalence, block-kernel projection, and certified basis coordinates. |
| `LocalAlgebra` | 5 | Dimension-bounded nilpotence and nilradical detection by an iterated linear Frobenius map. |
| `Arithmetic` | 13 | Valuation/degree inequalities, exact truncation, weighted-sum conductor arithmetic, and a decreasing-potential bound. |
| `PrimeLifting` | 12 | Dyadic modulus bounds, distinct lifted classes, reduced-residue properties, and finite-exclusion counting. |
| `FaithfulProjection` | 7 | Actual prime-torsion selection, faithful image-order maximization, unique lifting, and coset-relation transport. |
| `ReducedAlgebraAction` | 6 | Reduced Frobenius-image model, actual automorphism action kernel, and Frobenius-fixed-subspace stability. |
| **Total** | **140** | |

These statements quantify over arbitrary objects satisfying their written hypotheses. They are not merely bounded examples. Two numerical checks in `Arithmetic` are explicitly identified as such: the integer divisibilities involving 45 and 5, and the equality `2^48 = 281474976710656`.

### Representative substantive results

**Primary generation.** The quotient is formed from the image of multiplication by `p` on the group itself. A lifted basis of `A/pA` generates `A` under the stated prime-power annihilation hypothesis, and every finite generating family has at least the quotient dimension. This avoids replacing the actual quotient with ambient coordinate reduction.

**Smith presentation.** From genuine integer-linear data satisfying `BC = Q` and `UCV = S`, with injective `B` and invertible `U,V`, the package constructs the quotient equivalence. It proves the exact relation kernel, the exact orders of diagonal columns, unique bounded residue coordinates, and the exact product formula for group order. The desired isomorphism and uniqueness are derived conclusions.

**Resolvent descent.** Distinct orbit values and a character give a nonzero power resolvent by the Vandermonde argument. A polynomial over `K` that represents its character-killing power on the full orbit is proved to be a nonzero constant over `K`, using explicit degree and evaluation hypotheses. No linear-disjointness assumption is introduced into this descent route. Integrality is separately proved from integral orbit values and finite character order.

**Relative kernels.** The quotient map is constructed, its kernel is identified with a preimage lattice modulo relations, and the projected block kernel is proved to give that preimage. Exact coordinate presentations then follow from a complete injective lattice basis and its relation certificate.

**Residue algebra.** In a finite-dimensional algebra over a finite field, the nilradical is proved equal to the kernel of a Frobenius iterate once its power is at least the vector-space dimension. The proof uses actual algebra and linear-map structures.

**Dyadic lifting.** The new module proves the power-of-two size bounds, reduced odd-primary and binary classes, distinct lifted residues, and the finite pigeonhole step. These are elementary supporting statements. Linnik's theorem, the prime-divisor budget, the actual candidate prime selection, and the full scan bit bound remain outside the formalization.

### Faithful primary projections and unique lifting

`FaithfulProjection` defines the actual subgroup A[p] and its `ZMod p` module structure. It proves that a family of vector subspaces with zero intersection has a separating subfamily of cardinality at most the vector-space dimension, using strict dimension descent. It then proves that a subgroup of a primary abelian group with zero p-torsion is zero. These results yield a faithful coordinate subfamily of size at most dim A[p] for a finite abelian primary group. The faithful-subfamily conclusion is derived, not assumed.

The maximum-image-order corollary derives injectivity from image-order comparisons. The unique-lifting result starts from two actual surjective group homomorphisms with injective composite and proves both maps bijective and each intermediate lift unique. A further theorem transports the subgroup-coset relation through an injective restriction map. The local class field theory rank bounds and the number-field interpretations of the restriction maps remain application obligations.

### Reduced-algebra actions

`ReducedAlgebraAction` proves that the sufficiently high Frobenius image is reduced and constructs an algebra equivalence from the actual nilradical quotient onto that image. The equivalence sends the class of x to the high Frobenius image of x; it is not identified with the direct reduction map restricted to the image.

Algebra automorphisms are proved to commute with Frobenius and preserve the image. Restriction defines an actual group homomorphism, and its kernel is proved exactly equivalent to fixing every class modulo the nilradical. The Frobenius-fixed image is an explicit linear subspace and is proved stable. Its interpretation as the algebra detecting the number-field decomposition group is not part of the theorem.

Both new modules passed independent statement-level review. The independent inventory also confirms the 140 explicit theorem declarations in twelve modules. The count measures written statements, not a percentage of the paper formally verified.

## 5. Scope restrictions

The formal statements still require arithmetic data and certificates that this package does not construct from an arbitrary integer polynomial. A complete formal theorem would need the factorization and field-recognition machinery; automorphism tables and resolvent remainder interface; ideal valuations and their common inertia interpretation; the ideal-refinement algorithm; cyclotomic quotient completion and its effective auxiliary-prime bound; Frobenius lookup; certified root labels; HNF/SNF certificate production; full primary decomposition and the factor-degree rank bound; field-restriction and conductor identifications; and the full encoding, height, and bit-cost analysis.

Three distinctions are especially relevant:

1. **Cyclic factors versus canonical invariant-factor ordering.** The diagonal certificate proves a cyclic product decomposition. Canonical invariant factors also require the divisibility chain between successive entries. The decomposition and order product are valid without that additional ordering condition.
2. **Generic resolvent descent versus the arithmetic construction.** The non-disjoint descent argument is proved once its polynomial degree/evaluation interface is supplied. The package still has to be connected to the paper's concrete cyclotomic presentation. The separate coefficient-linear integral-domain action theorem is only a specialization; it does not assert extension of the full Galois group while fixing an intersecting coefficient field.
3. **Arithmetic identities versus field identities.** The weighted-sum difference theorem is arithmetic. It does not prove that those sums are actual field discriminant exponents. Likewise, the half-degree bound takes the rank inequality as an explicit premise.

Some definitions use classical choice and are marked `noncomputable`. The resulting statements are valid mathematical proofs, not an extracted executable implementation. The paper's Python implementation is not proved equivalent to these Lean definitions.

`FORMALIZATION_MAP.md` gives the statement-level boundary, and `Scope_Review.md` records an independent semantic review. Neither compilation nor the axiom audit establishes originality, journal acceptance, or the correctness of manuscript claims outside these formal statements. The publication extension received an independent semantic review in `../evidence/Certificate_Formal_Scope_Independent.md`. The formal evidence does not convert an editorial assessment into a score for complete formal verification.

## 6. Source identity

The combined source SHA-256 is:

```text
081962997e0c8d791d9790284148249f2b9ec784880f653d3aa772d05fe99263
```

The associated `Paper2_Revised.tex` SHA-256 is:

```text
4f4feeee74ba01a18d79b6571f7d97d02f409f989c60b6a3839427b583a472c2
```

The package retains a hash for each mathematical module, the root import file, pinned configuration, verification scripts, and the axiom-audit source. The archive's `SHA256SUMS` also covers the released documentation and verification logs. These hashes identify the verified release; they do not replace the Lean proof check.

## 7. Reproduction command

The final successful run identifier is `1d78fdbf-341b-4154-9095-27c15d979e68`. Each fresh attempt atomically replaces the summary with RUNNING before checking sources. Handled failure or interruption records FAIL; a hard termination leaves RUNNING, never a valid earlier PASS. The regression test checks this on a temporary copy with an intentionally modified mathematical source.

After extracting the archive and obtaining the pinned dependency cache, run from the `paper2_lean` directory:

```sh
python3 verify.py
```

The expected final line is:

```text
VERIFICATION_COMPLETE: all build, proof-dependency, and rejection gates passed.
```

The source-manifest hash checked in this run is `0618c099480d5ceb92aa262cceed889d247a21ff10c6a7fdc05a1407fd58b5eb`. The exact run identifier, timestamps, timings, and all rejection results are recorded in `verification/verification_summary.json`. The existing clean pinned compiler/Mathlib cache was reused; no mathematical source from another paper is imported.

The final provenance refresh changed only the manuscript association in the manifest. All mathematical modules, the combined mathematical source, verification scripts, and dependency pins remained unchanged. The complete verification was nevertheless rerun against this final manifest, and all gates passed.
