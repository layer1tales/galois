# Paper II — Lean 4 companion

This package contains a **partial formalization of substantive supporting mathematics** in the revised Paper II. It does not claim a Lean proof of the complete abelian Galois reconstruction theorem, the complete toolkit theorem, or their deterministic polynomial bit complexity.

The proof modules use actual Mathlib groups, actions, character sums, polynomial evaluations, quotient modules, integer-linear maps, and finite-dimensional algebras. Quotient equivalences and coordinate uniqueness are constructed and proved. They are not supplied as assumptions disguised as proofs.

## Files

| File | Purpose |
|---|---|
| `Paper2_Lean_Companion.lean` | Combined source containing all twelve mathematical modules and the automatic proof-dependency audit. Its only external imports are Lean and Mathlib. |
| `Paper2.lean`, `Paper2/*.lean` | Modular sources, with 140 explicit theorem declarations. |
| `AxiomAudit.lean` | Automatic inventory and transitive axiom audit of all safe declarations in the `Paper2` namespace. |
| `verify.py` | Rebuilds and checks both source forms, verifies the pinned environment, checks dependencies, and runs rejection tests. |
| `test_verifier_lifecycle.py` | Confirms that a failed verification replaces an older PASS receipt with a fresh FAIL record. |
| `prepare_bundle.py` | Regenerates the combined source and source hashes from the modular project. |
| `FORMALIZATION_MAP.md` | Statement-level coverage, inputs, and unformalized obligations. |
| `Scope_Review.md` | Independent review of the mathematical meaning and limitations of the formal statements. |
| `Paper2_Lean_Verification.md` | Results of the completed verification run. |
| `SOURCE_MANIFEST.json` | SHA-256 hashes of mathematical sources, project configuration, verification scripts, and the associated revised manuscript. |
| `verification/` | Build output, complete theorem inventory, axiom audit, rejection-test logs, and machine-readable summary. |

The package excludes cached dependencies and compiled binaries. The two small arithmetic examples in `Arithmetic.lean` are identified as numerical examples; they are not substitutes for the universal theorems.

## Pinned environment

- Lean: `leanprover/lean4:v4.19.0`.
- Mathlib: `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- The supplied `lake-manifest.json` pins the dependency graph.
- Python 3 and Git are needed for the verification driver.

Keep this version pin. The package is not advertised as compatible with arbitrary newer Mathlib releases.

## Reproduce

With Lean managed by `elan`, extract the package, enter its `paper2_lean` directory, and run:

```sh
lake exe cache get
python3 verify.py
```

Lake fetches the dependencies described by the supplied project and lockfile; Mathlib's cache avoids rebuilding the library. Initial dependency acquisition requires network access. If Lake is not on `PATH`, pass its executable explicitly:

```sh
python3 verify.py --lake /absolute/path/to/lake
```

To check just the combined source in this pinned environment:

```sh
lake env lean Paper2_Lean_Companion.lean
```

To check the modular library and its audit separately:

```sh
lake build
lake env lean AxiomAudit.lean
```

After deliberately editing mathematical sources or project configuration, regenerate the companion and manifest, then verify again:

```sh
python3 prepare_bundle.py
python3 verify.py
```

Each verification attempt first replaces the status record with RUNNING and a fresh run identifier. Success records PASS; a handled failure or interruption records FAIL. A process killed without cleanup leaves RUNNING, which is not a passing result. The failure regression deliberately changes a source in a temporary copy and checks that the earlier PASS is invalidated.

The manifest records provenance and detects accidental changes. It is not a cryptographic signature or a proof of mathematical completeness.

## What successful verification means

Lean accepts the statements with their exact hypotheses. The additional audit checks every safe project declaration's transitive logical dependencies and permits only `propext`, `Classical.choice`, and `Quot.sound`. These are standard Lean foundational principles. The package contains no admitted proofs, project-specific logical axioms, or `native_decide` proofs.

The driver deliberately submits five invalid probes: an unused external-namespace axiom, an unused project axiom, a theorem depending on an axiom imported from a separately compiled external module, an admitted proof, and a native-decision proof. Each must reach the audit and be rejected by it. The last three must specifically reach transitive dependency rejection. Merely failing to parse does not count as a passing rejection test. The temporary external module is removed after the tests.

Lean-generated unsafe runtime artifacts are reported separately and excluded from the logical inventory by `ConstantInfo.isUnsafe`. They cannot serve as a permitted dependency of a safe proof. No source-level `unsafe` declaration is used. The audit verifies logical proof dependencies, not the correctness of generated executable machine code.

## Scope that must remain explicit

The companion proves algebraic consequences of stated structural hypotheses and certificates. It does not implement or certify the production of all those certificates from an arbitrary integer polynomial. In particular, it does not formalize the inertia identification, ideal-arithmetic algorithm, cyclotomic quotient argument or the analytic auxiliary-prime bound, certified root labeling, all field-theoretic bridges, or the uniform complexity proof.

The new `PrimeLifting` module proves the elementary dyadic size, distinctness, reduced-residue and finite-exclusion arguments. It does not prove Linnik's theorem, the number of excluded prime divisors, or the complete prime-search complexity. The generic lattice modules already apply to the revised shared lattice theorem. `Generation` retains the intrinsic quotient results used to justify minimum generator counts; it does not mandate a separate RREF extraction step in the implementation.

`FaithfulProjection` proves the small faithful-coordinate theorem for actual finite abelian primary groups, using their prime-torsion subgroup and a proved dimension-decrease selection argument. It also proves that maximizing the computed image order finds a faithful projection, and proves unique lifting and preservation of the subgroup-coset relation through injective restriction maps. `ReducedAlgebraAction` constructs the high Frobenius-image model of the reduced algebra, proves its automorphism stability, and identifies the action kernel with triviality on the actual nilradical quotient. Neither module formalizes local class field theory, the small local rank bounds, number-field decomposition/inertia identifications, or the complete supplied-prime algorithm and its complexity.

Several definitions are `noncomputable` because the mathematical statements use classical choice or quotient equivalences. They are valid Lean proofs; they are not an extracted executable reconstruction algorithm. The accompanying Python implementation of Paper II is not proved equivalent to these Lean constructions.

The revised manuscript's referee assessment and this formal companion are separate evidence. Successful verification does not automatically certify the manuscript's full theorem or increase its rating.
