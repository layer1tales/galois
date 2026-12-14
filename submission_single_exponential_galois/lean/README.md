# Paper I — Lean 4 companion

**Status: a compiled partial formalization of supporting mathematics. The paper's universal Galois reconstruction theorem and its complete bit-complexity theorem are not yet formalized.**

This project accompanies the Paper I manuscript identified by the manuscript hash in SOURCE_MANIFEST.json. Its **14 mathematical modules contain 166 explicitly stated theorem declarations**. They prove selected algebraic, arithmetic, and numerical-certificate results. The newest development connects the actual interpolation expression and bounded unit search to a transported coefficient field and a finite Galois fixed field. The main theorem is not replaced by an axiom or by a theorem assuming its own conclusion.

## Files

- **Paper1_Lean_Companion.lean**: combined source containing the companion's mathematical modules. It needs the pinned Mathlib environment but does not import the separate Paper1 modules.
- **Paper1.lean** and **Paper1/**: the modular version of the same development.
- **AxiomAudit.lean**: automatic inventory and transitive axiom audit of the compiled project declarations.
- **FORMALIZATION_MAP.md**: the relationship to the manuscript and explicit remaining obligations.
- **prepare_bundle.py**: deterministic generator for the combined source and provenance manifest, with a check that internal dependencies precede their use in the combined file.
- **INDEPENDENT_SCOPE_REVIEW.md**: separate review of theorem meanings and scope.
- **verify.py**: the reproducible build, combined-source check, axiom audit, and rejection tests.
- **Paper1_Lean_Verification.md**: observed build, audit, and rejection-test results.
- **verification/**: recorded build and audit output, complete theorem-dependency inventories in JSON and TSV, and verification metadata.
- **lean-toolchain**, **lakefile.toml**, **lake-manifest.json**: the exact compiler and dependency configuration.
- **SOURCE_MANIFEST.json** and **SHA256SUMS.txt**: source provenance and package integrity.

## Reproduce

Install Lean through the official instructions at <https://lean-lang.org/install/manual/>. The supplied toolchain file selects **Lean 4.19.0**. Mathlib is pinned to commit **c44e0c8ee63ca166450922a373c7409c5d26b00b**.

From this directory:

~~~sh
lake exe cache get
lake build
python3 verify.py
~~~

The first command obtains precompiled dependencies. The archive contains project source and the lockfile, not a multi-gigabyte copy of Lean and Mathlib.

To check only the combined mathematical source:

~~~sh
lake env lean Paper1_Lean_Companion.lean
~~~

To run only the automatic axiom audit:

~~~sh
lake env lean AxiomAudit.lean
~~~

## What the proofs establish

The companion proves results for arbitrary parameters satisfying their written hypotheses. The height and degree inequalities are not merely tests over a finite numerical range.

The main formalized components are:

1. Product bounds and the augmented-height recurrence under a finite root budget, including multiple classes in a retirement round.
2. The universal local multiplier, retirement-potential, and two-block degree inequalities. The strengthened multiplier theorem allows every positive merged size B: from m >= 9 and d <= m^B it proves 2md <= 2^(mB), and a second theorem supplies this bound to the height-budget data structure.
3. Generation of an intermediate field by the coefficients of a primitive element's relative minimal polynomial, using an existing proved Mathlib theorem, and the actual complex coefficient bound for a product of linear factors with bounded roots.
4. Abelian product covariance and existence and uniqueness of a correction at any specified coordinate.
5. Faithful translation of a group-algebra unit and the actual interpolation expression's unit specialization at the identity node.
6. The complete abstract bounded unit-search argument: UnitSearch defines the interpolation coefficient polynomials, their multiplication matrix, and its determinant; proves evaluation and the degree bound e(d-1); derives nonvanishing from the identity-node witness; and proves that some integer 1 <= t <= e(d-1)+1 makes the actual expression a unit. Here d and e are the cardinalities of the finite groups D and A. The proof applies the generic finite nonroot theorem from PolynomialSearch.
7. Goursat's common-quotient criterion and full subdirect products of nonisomorphic simple groups.
8. Conservative complex-disk arithmetic and the sufficient square-root disk certificate, with pointwise existence and uniqueness proved directly.
9. Exact integer-recovery uniqueness after integrality has been established, and the lost-summand arithmetic regression.
10. The actual resolvent covariance, proved by reindexing its interpolation sum and products; transport along compatible field embeddings; derivation of a total-shift homomorphism from unit cancellation; the coefficient stabilizer and its finite Galois fixed-field identity. Two ambient automorphisms agree on the whole coefficient field exactly when their total shifts agree.

The relative-minimal-polynomial coefficient-generation theorem and the final Galois correspondence are explicitly attributed to Mathlib. The new coefficient-field bridge proves the required interpolation transport and stabilizer before applying that correspondence. Other proofs also use Mathlib's existing algebra, analysis, and Goursat results. This is a formal companion to the paper, not a claim that its supporting library facts are new.

The final theorem `Paper1.CoefficientField.exists_small_parameter_with_fixedField` assumes finite groups D and A with A commutative, a characteristic-zero field F, an injective equivariant node family, and compatible field embeddings into a finite Galois extension E/K. It derives a positive integer `t <= |A|(|D|-1)+1`, the local and transported units, the homomorphism given by the inverse total shift, and the equality between the coefficient-generated field and the fixed field of its kernel. Covariance, the homomorphism laws, the stabilizer, and the fixed-field equality are conclusions. The explicit compatibility premise describes how the supplied embeddings transform under each ambient automorphism; it does not assume the desired stabilizer.

## Release checks and provenance

The verification driver checks hashes of the mathematical modules, combined source, and axiom-audit source. It also requires hashes for exactly six project files: **Paper1.lean**, **lean-toolchain**, **lakefile.toml**, **lake-manifest.json**, **prepare_bundle.py**, and **verify.py**. Missing, additional, or mismatched entries fail the project-file gate.

The driver checks the actual installed Mathlib Git HEAD against the pinned commit and rejects changes to its tracked files. These checks require Git as well as the pinned Lean environment. They verify the named checkout and tracked sources; they are not a formal verification of Lean's compiler or the dependency cache.

The dependency exporter reads complete bracketed axiom lists, including messages wrapped across lines, and rejects incomplete records. It tests both wrapped-list acceptance and truncated-list rejection. Both modular and combined inventories are exported, and their theorem counts are compared. Generated declarations have different private names in the two source layouts, so this count comparison is not a claim that every exported name is identical.

## Proof trust and assumptions

The automated audit allows only Lean's standard foundational axioms:

- propositional extensionality: **propext**;
- classical choice: **Classical.choice**;
- quotient soundness: **Quot.sound**.

It rejects any additional transitive axiom dependency, including admitted-proof and native-decision assumptions, and rejects project logical axiom declarations. The inventory separates Lean-generated unsafe runtime artifacts from safe logical declarations; every theorem remains audited, including all of its transitive axiom dependencies. There are no admitted proof holes or project-specific axioms in the mathematical source.

Ordinary mathematical hypotheses remain explicit. The translation lemmas apply to a supplied unit; UnitSearch proves unit existence for the actual interpolation expression under injectivity of its node function. CoefficientField uses that theorem and derives the fixed-field conclusion under the supplied embedding compatibility. Neither theorem assumes determinant nonvanishing, its degree bound, or the desired coefficient stabilizer. The simple-group results assume simplicity, and the recurrence results assume their local step bounds. The remaining connections to the full reconstruction algorithm are listed in the formalization map.

## What is not claimed

A successful build does not establish that the complete paper is formalized. The project does not prove the whole local nonabelian reconstruction, the structural application excluding alternating groups as sections, retirement persistence for the actual fields, or the global field-construction pipeline. It does not construct the universal labelled Galois-group algorithm, prove its complete bit-cost model, or verify the Python program's execution semantics. General polynomial root isolation and its Taylor–Rouché certificate are also not formalized here.

The new bridge does not construct the manuscript's one- and two-block fields, primitive elements, quotient action, or compatible embeddings. It does not identify its total-shift kernel with the actual retained nonabelian subgroup, construct labelled lifts, recover the coefficients in a represented number field, or prove their cost bounds. The transport and fixed-field implication for data satisfying its hypotheses are now proved. The unrestricted-B scalar theorem likewise assumes the numerical bound d <= m^B; it does not prove that bound for the groups constructed by the algorithm.

The square-root certificate is stronger than a conditional uniqueness statement: it proves that each input value in the certified input disk has exactly one square root in the specified output disk. It makes no assertion about analytic branch continuity.

## Recorded verification

The source inventory consists of **14 modules and 166 explicitly stated theorem declarations**. Compiler-generated theorem and safe-declaration counts, observed build results, timings, and the four intentional proof-rejection tests are reported in Paper1_Lean_Verification.md and verification/verification_summary.json. Those generated counts are an environment inventory, not a count of new independent mathematical results or a measure of complete-paper coverage.
