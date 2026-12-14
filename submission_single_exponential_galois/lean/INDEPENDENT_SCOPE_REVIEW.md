# Semantic scope review of the Lean companion

This is an internal scope review. Contributors to this record authored UnitSearch and the new ResolventTransport/CoefficientField extension. The integrating editor separately inspected UnitSearch, and the manuscript's local and global proof changes received cross-review by their respective contributors. This record is not an external referee report or a wholly independent review of every authored component. The new extension's author-level semantic checks are stated explicitly below; compiler and dependency-audit results are recorded separately.

## Verdict

The fourteen modules contain substantive, explicitly scoped formal mathematics. The source inventory contains **166 explicitly stated theorem declarations**. The new extension connects the actual interpolation expression and bounded integer unit search to its transported product, total-shift homomorphism, coefficient stabilizer, and finite Galois fixed field. No theorem-specific axiom, admitted argument, circular assumption of the full paper's conclusion, or deliberately contradictory premise was identified in the advertised component results. Reusing proved Mathlib theorems is legitimate; both uses of field generation/Galois correspondence identify that reuse explicitly.

The package is a **partial Lean companion**, not a formal proof of the universal Galois reconstruction theorem or its bit-complexity bound. The remaining work is principally the connection between the formal components and the paper's actual fields, groups, algorithms, and representations. Compiler acceptance establishes the stated Lean implications, including their explicit hypotheses; it does not establish those missing connections.

## Module-by-module coverage

| Module | Checked results | Premises and remaining connection |
|---|---|---|
| `AbelianCorrection` | Finite list products, permutation invariance, coordinatewise and homomorphism covariance, inverse products, kernel closure, and unique correction at a specified coordinate; a concrete Boolean group instance | The group laws are explicit data. This does not construct `D/[D,D]`, the nonabelian augmentation subgroup `K_D`, or prove that pair differences generate `K_D`. The arbitrary-group pair-projection and straightening lemmas remain outside the formalization. |
| `GroupAlgebra` | Actual `MonoidAlgebra` basis injectivity, cancellation against a unit, trivial translation stabilizer, unique inverse translation, and coefficient equality detecting the identity translation | `W` must be a unit, and a trial value must already be known to be a translate of `W`. The new CoefficientField module supplies those premises and the fixed-field identity for explicitly compatible field data. Their instantiation with the manuscript's constructed fields remains open. |
| `UnitWitness` | The actual finite group-algebra expression, disappearance of all off-diagonal summands, a nonzero surviving coefficient for injective nodes, and a genuine unit specialization at `gamma 1` | Injectivity of the node function is assumed explicitly. Its interpretation as distinct primitive-element conjugates is not proved here. UnitSearch now supplies the determinant and bounded-search connection. |
| `PolynomialSearch` | A nonzero characteristic-zero polynomial of degree at most `d` has a nonroot among integers `1,...,d+1` | The generic lemma takes a polynomial, degree bound, and nonvanishing as premises; UnitSearch now proves and supplies those premises for the actual interpolation determinant. The executable number-field search and its running time remain outside the project. |
| `UnitSearch` | Actual interpolation coefficient polynomials and convolution multiplication matrix; equality of evaluated matrix action and group-algebra multiplication; a determinant criterion equivalent to being a unit; determinant degree bound and nonvanishing; bounded positive integer unit specialization | The final theorem assumes finite groups, a characteristic-zero field, a homomorphism, and injective nodes. It does not assume the determinant bounds or the desired unit conclusion. It does not identify the nodes with the algorithm's number-field conjugates or construct the class fixed field and lifts. |
| `ResolventTransport` | Actual coefficient ring-hom transport and its pointwise formula; covariance of each interpolation coefficient and the resolvent itself by finite reindexing; natural-parameter covariance | The group action on the field and equivariance of the nodes are premises. The desired translation equation is derived. Construction of the actual quotient action and primitive-element conjugates remains outside the module. |
| `CoefficientField` | Products of transported units, total-shift covariance under explicit compatibility of field maps, derivation of the shift homomorphism, the coefficient fixing subgroup, its finite Galois fixed-field equality, and equality of actions on the whole coefficient field iff shifts agree. A terminal theorem invokes the actual bounded integer search | The terminal theorem assumes commutative A, equivariant injective nodes, a finite Galois ambient extension, and the compatibility identity for supplied embeddings. It does not assume covariance, the homomorphism law, the coefficient stabilizer, or the fixed-field equality. The actual block fields, maps, retained nonabelian kernel, labelled roots, and execution costs remain unidentified. |
| `Goursat` | Actual Mathlib Goursat applied to a subdirect subgroup; full product when common quotients are trivial; that condition derived for nonisomorphic simple groups and finite simple groups of different orders | These are generic two-factor results. Alternating simplicity, structural exclusion of alternating sections from constituent products, within-degree independence, the retained groups' unique maximal normal subgroups, and the full multi-round product theorem remain unformalized. The generic quotient hypothesis is not disguised as an already established fact about the paper's groups. |
| `FieldGenerators` | Coefficients of a relative minimal polynomial generate the intermediate field when the element generates the ambient finite extension; preservation of primitivity under an intermediate base; the relevant relative-degree comparison | The key coefficient-generation identity invokes a pre-existing Mathlib theorem. A suitable primitive element and finite-dimensional extension are hypotheses. Integral generators, conjugate height bounds, effective computation, coordinate representations, and their cost are not proved. |
| `CoefficientBounds` | Bounds for every coefficient of an actual complex polynomial product: root norms at most `R` give coefficient norms at most `(1+R)^ν`; root norms at most `2^U` give coefficient norms at most `2^(ν(U+1))`; transfer to a polynomial with that explicit factorization | The coefficient estimate is proved, not assumed. Applying it to each conjugated relative minimal polynomial, identifying `ν=m*|D|`, and deriving bounded number-field representations are still unformalized. |
| `ScalarBounds` | Universal natural-number inequalities for `12 m^6 <= 6^m`, the retirement multiplier, R3 potential, and two-block potential; two new theorems allow any positive B with `d <= m^B` and connect the result to HeightBudget class data | Structural inequalities such as `d <= m^B` are supplied. Identifying the numbers with actual group orders, constituent degrees, root charges, and field degrees is not formalized. The module does not cover every scalar or mixed-class potential inequality in the paper. |
| `HeightBudget` | Products of local multipliers, affine recurrences, multiple classes per round, nonincreasing absorption steps, and a finite root-partition charge bound | A run must satisfy its local recurrence bounds. The root partition is an explicit permutation certificate, not an output proved correct for the Galois algorithm. The definitions do not identify the natural-number heights with algebraic conjugate heights or prove fixed polynomial dependence on base-field encodings. |
| `IntegerRecovery` | Exact denominator-cleared enclosures, elementary propagation, uniqueness of an integer under the strict margin, and recovery when integrality is known; exact regressions for the old lost-error example | Integrality and inclusion in the enclosure are necessary premises, correctly exposed. No existence of an integer follows from proximity. The module does not verify Python, Decimal, Fraction, dyadic execution, or the complete reconstruction of a recovery polynomial. |
| `ComplexDisks` | Genuine complex disk bounds for arithmetic and recentering; L1/max-coordinate norm estimates; a proved quadratic residual certificate yielding one root per input value in the same output disk | The quadratic result is proved without assuming Rouche and is substantive. It gives pointwise existence and uniqueness, not analytic branch continuity. General polynomial root isolation, disjoint root coverage, the general Rouche certificate, and correspondence to the Python implementation remain unformalized. |

## Specific semantic checks

### Height arithmetic is conditional but not circular

`AffineRun` and `RoundRun` expose the local bounds that the paper must prove for constructed generators. The theorems then derive the global product and exponential budget. This is a legitimate arithmetic subtheorem, rather than assuming the final exponential bound.

The root-accounting extension uses an actual permutation of concatenated class root lists and an unused list onto the original list. It derives the cardinality budget and, when the original list is duplicate-free, non-reuse of roots. This is stronger evidence than merely assuming the desired sum-of-charges inequality. Producing that partition for actual retirement classes is still a structural obligation.

The `RetirementRound.scale_maximal` field records the chosen maximum but is not needed by the product inequality once the step bound is supplied for that member. This is harmless redundancy, not a proof defect or a hidden proof of maximality.

### Scalar assumptions are not numerical conclusions in disguise

`retirement_multiplier_of_constituent_bound` assumes `m >= 9`, `B >= 1`, and the order proxy `d <= m^B`, then proves `2*(m*d) <= 2^(m*B)`. It does not impose the earlier restriction `B <= m-2`. The second new theorem, `retirementClass_constituent_bound`, supplies the same inequality for the actual numerical class structure used by HeightBudget. The older `retirement_multiplier_le_two_pow` remains a valid restricted special case.

These are universal natural-number implications, not finite-range tests. They do not prove that a constructed class satisfies the order proxy, that its roots have the asserted cardinality, or that the classes partition the input roots. Those structural identifications remain visible in the formalization map.

### The unit-search bridge now uses the actual determinant

UnitSearch defines the interpolation coefficient polynomials, then the matrix whose row a, column b contains the polynomial coefficient at the group element a*b⁻¹. Its matrix-action theorem proves that evaluating this matrix and applying it to a coefficient vector is exactly left multiplication by `UnitWitness.resolventValue`. The determinant is therefore tied to the actual expression rather than introduced as an unrelated polynomial with convenient assumptions.

The proof expands the determinant over permutations to bound its degree by e(d−1), with d = |D| and e = |A|. The identity-node unit witness yields a nonzero determinant evaluation, and hence a nonzero polynomial. The existing finite nonroot theorem supplies an integer 1 <= t <= e(d−1)+1. A proved equivalence between nonsingularity of the convolution matrix and being a group-algebra unit turns that specialization into `IsUnit (resolventValue q gamma t)`.

The final theorem does not assume determinant degree, determinant nonvanishing, or the desired unit conclusion. Its node-injectivity premise is a genuine requirement of the interpolation witness; characteristic zero makes the bounded integer candidates distinct. The theorem works for arbitrary finite groups A, so the paper's abelian quotient is included without an extra commutativity assumption. It is an abstract finite-search existence theorem, not an executable implementation over represented number fields or a bit-cost analysis.

The earlier gap between UnitWitness and PolynomialSearch is therefore closed. ResolventTransport and CoefficientField now prove the transport/fixed-field implication for compatible field data. What remains is constructing and identifying that data in the manuscript's field algorithm, identifying the kernel with the retained group, coefficient recovery, and labelled lift construction.

### The new structural-to-field bridge does not assume its stabilizer conclusion

ResolventTransport defines a genuine ring homomorphism on the group algebra and proves its pointwise coefficient formula. It proves local covariance by applying a supplied field automorphism to each interpolation factor and reindexing by left multiplication in D. The inverse quotient element in the resulting basis translation is forced by this reindexing. Naturals are fixed by every field automorphism, so the lemma applies at the exact integer parameters selected by UnitSearch.

CoefficientField receives embeddings phi_i into a finite Galois ambient field, and an explicit identity `sigma.comp(phi_i) = phi_(perm_sigma i).comp(rho(d_sigma_i))`. This is a geometric compatibility premise. It is stronger than merely providing arbitrary embeddings, but it is not the desired stabilizer equation and does not encode the coefficient-field equality. Product reindexing derives the translation of the actual transported resolvent product. Commutativity of A is required here and is correctly explicit.

The product is a unit because each embedding is a ring homomorphism and the local value is a unit. Cancellation then proves the total shift obeys the group law, even though no group law or cocycle law for the chosen representatives d_sigma_i was assumed. Adjoin induction reduces fixing the coefficient field to fixing its displayed coefficients. Faithful translation of a unit identifies that fixing subgroup with the derived homomorphism's kernel. Only then is Mathlib's finite Galois correspondence invoked.

The terminal bounded-search theorem supplies the local unit from the proved determinant argument. Thus unit existence, covariance, the shift homomorphism, the coefficient stabilizer, and the field equality are conclusions of the combined theorem. Its hypotheses are consistent with the intended algebraic setting, and no contradictory premise or conclusion-shaped stabilizer premise occurs. Degenerate cases such as a trivial quotient remain mathematically valid and are not used to bypass the nontrivial universal statement.

The equality-of-actions theorem is a criterion for compatibility of supplied automorphisms on the coefficient field. It is not a construction of an automorphism, an extension theorem for lifts, or a certified correspondence with labelled roots. Identifying the actual field construction and its retained nonabelian kernel remains a substantive obligation.

### Field generation is a genuine imported theorem

The coefficient-field equality is not a hypothesis. It follows from Mathlib's existing primitive-element/intermediate-field theorem. The primitive-element and finite-dimensionality hypotheses are standard and consistent, but the companion does not construct a bounded primitive element or prove any height estimate for it.

### Coefficient norms are proved for actual polynomial products

`CoefficientBounds` adds six substantive polynomial results. The induction derives the coefficient recurrence for multiplication by `X-C(r)` and bounds it using the complex triangle inequality. Its assumptions bound the roots, not the coefficients being proved. The dyadic conclusion `2^(ν(U+1))` follows from `1+2^U <= 2^(U+1)` for natural `U`.

Thus both abstract height-recursion arithmetic and the relevant complex coefficient-norm inequality are formalized. Their connection to the paper's number fields remains open: the modules do not identify each conjugated relative minimal polynomial with the required root product, prove all conjugate bounds for the chosen primitive elements, or construct and bound the resulting number-field encodings. The final factorization-transfer theorem correctly exposes this missing identification as a premise rather than silently claiming it.

### Numerical conditions do not assume their desired conclusions

The complex quadratic theorem assumes a scalar residual inequality, then proves existence and uniqueness of a square root in the proposed output disk. Its proof uses the two signed roots, the product of their distances, and a strict sign argument. It does not assume root inclusion or uniqueness as a premise.

The general disk theorem allows an input radius of either sign, but any supplied disk-membership witness forces the radius to be nonnegative; an empty negative-radius input is harmless vacuity outside the verifier's intended nonnegative-radius inputs. This does not weaken the valid nonnegative-radius application.

The integer certificate correctly requires an enclosed value to be known integral. Omitting that hypothesis would be invalid; keeping it does not make the uniqueness argument circular. A formal bridge from complex disks and the verifier's rational encodings to the denominator-cleared integer model has not yet been supplied.

### No computational shortcut substitutes for a proof

The inspected `omega`, `nlinarith`, `ring`, `norm_num`, and `decide` uses produce kernel-checked proofs. The `#eval` lines are illustrative computations, not the justification for the regression theorems. Standard logical foundations appearing in dependency audits are distinct from introducing the paper's assertions as new axioms.

### Release checks match their stated scope

The dependency exporter now reads complete bracketed axiom lists across line breaks and rejects truncated records. This repairs the earlier export-only defect in two long private-theorem entries; the underlying transitive axiom audit had already checked their complete dependencies. The driver includes wrapped-list and truncation regressions and exports both modular and combined inventories as JSON and TSV. It compares their theorem counts; private generated names can differ between layouts.

The driver requires the exact six-file project hash set: Paper1.lean, lean-toolchain, lakefile.toml, lake-manifest.json, prepare_bundle.py, and verify.py. It also checks mathematical source hashes, the actual installed Mathlib HEAD, and absence of changes to tracked Mathlib files. The bundler rejects internal module imports that have not yet been emitted, preventing a modularly valid import order from producing an invalid combined source. These are reproducibility and provenance checks, not new mathematical theorems or a verification of Lean's compiler.

Observed full-run results and compiler-generated inventory counts belong to Paper1_Lean_Verification.md and the verification JSON. This semantic review does not substitute source inspection for those recorded execution results.

## Obligations before a full formal-proof claim

1. Formalize the tower construction, relative base-change argument, linking relation, local straightening, pair-projection lemma, and retained-group structure, including the structural application excluding alternating groups as sections of constituent-fiber products.
2. Prove the field intersections, Galois invariance, class independence, retirement persistence, and multi-degree global kernel theorem for the actual constructed objects.
3. Instantiate the proved determinant/unit-search/transport/fixed-field theorem with the constructed number-field conjugates and embeddings, and prove their stated compatibility. Identify the resulting total-shift kernel with the retained nonabelian subgroup. Prove coefficient recovery and labelled lift correction.
4. Construct bounded integral primitive elements; connect the proved complex coefficient estimate to all conjugated relative minimal polynomials; prove the remaining conjugate-height, coordinate-length, separation, and precision bounds. Instantiate the numerical retirement recurrence and root partition with those objects.
5. Formalize the global field-construction pipeline and the complete deterministic algorithm, its accepted input representation, its outputs, and a bit-cost model proving the claimed complexity.
6. If claiming verification of the supplied program, establish its correspondence to the formal arithmetic and certificate theorems, including general polynomial root isolation and coverage.

## Appropriate description

“A compiler-checked Lean companion proving selected algebraic, field-theoretic, numerical-enclosure, recurrence, and actual bounded unit-search components, including a derived coefficient fixed field for explicitly compatible block field embeddings, with a coverage manifest.”

Descriptions such as “the Galois reconstruction theorem is formally verified,” “the uniform complexity bound is proved in Lean,” or “the Python verifier is formally verified” would exceed the present package.
