# Paper IV formalization map

## Overall status

This is a Lean formalization of supporting algebra and finite-group theory, not an end-to-end formalization of the manuscript's algorithm. There are **54 explicit theorem declarations**: 15 in MonomialSeparation, 16 in CharacterTransfer, 15 in HereditaryRefinement, and 8 in QuadraticSignatures. Auxiliary and generated declarations are also included in the automatic dependency audit; they are not counted as additional authored results.

The current manuscript's main result is parameterized by a supplied abelian normal subgroup and its numerical index. This package does not turn that restricted algorithmic theorem into an all-finite-2-group polynomial-time theorem.

## 1. Monomial separation — 15 theorems

Manuscript connection: Section 4, “A transfer which cannot cancel,” including Lemma `lem:transfer`.

The module proves that the exponents `w i + E * i.val` are injective when `E > 0` and `w i < E`. Division recovers the index; reduction modulo E recovers the weight. The original eigenvalue is retained for multipliers whose E-th power is one.

It then proves that distinct coordinate permutations yield distinct exponent vectors, recovers one coefficient of an injectively labelled monomial sum, and obtains nonvanishing. The strongest statement, `scaled_transfer_ne_zero`, uses the actual `MvPolynomial.eval₂Hom` expression for substitutions `X_i ↦ u_i X_(π(i))`, rather than assuming that its expansion is a nonzero sum.

**Inputs:** bounded weights, distinct permutation images, a nonempty finite representative type, and nonzero coefficient/coordinate multipliers. The scaled-substitution theorem works over a field.

**Not formalized here:** construction of the Fourier coordinates, character extension from the diagonal subgroup, faithfulness of the quotient permutation action from the concrete input group, circuit construction, or degree/bit bounds. These are not concealed in a global theorem hypothesis; the module makes no full-construction claim.

## 2. Character transfer — 16 theorems

Manuscript connection: Sections 4 and 7, covering quotient-transfer covariance, rational-component extraction, and the Vandermonde part of the sharper parity-shear construction.

`quotient_transfer_covariance` starts with a section of an actual normal-subgroup quotient. It constructs the permutation of quotient classes and the residual elements, proves that the residuals belong to the subgroup, and proves covariance using the kernel eigenvector equations. Nonsplit residuals are retained.

`linear_map_eigenvector` proves preservation of covariance by an equivariant linear map. The nonzero-component lemmas derive existence of a nonzero component from separating coordinate maps, including the version supplied by a linear equivalence. They do not assume that an arithmetic field automorphism fixes an intersecting cyclotomic field.

`exists_nonzero_moment` proves that distinct selector values detect a nonzero weight vector at some exponent below the number of selectors. The integrated `exists_nonzero_covariant_powerTransfer` proves nonvanishing and covariance for the same quotient transfer. For a sign character, `exists_nonzero_fixed_square_powerTransfer` supplies a nonzero square fixed by the whole group.

**Inputs:** a normal subgroup, a finite quotient, its section, a genuine linear or algebra-automorphism action, a nonzero kernel eigenvector, and (for the power-transfer theorem) a kernel-fixed selector with distinct quotient-orbit values. For coefficient extraction, the coordinate maps or linear equivalence and equivariance are supplied.

**Not formalized here:** constructing the concrete cyclotomic integral basis and coefficient maps; constructing the parity-shear selector and its orbit separation from the family presentation; the family multiplication law and nilpotency class; evaluation, exact recovery, and computational bounds.

## 3. Hereditary refinement — 15 theorems

Manuscript connection: Section 5, “Exact arithmetic and every subsequent refinement,” particularly the group-calculation and stopping argument.

`hereditary_index_bound` proves `[H : H ∩ D] ≤ [G : D]`. The relative version works inside a supplied containing subgroup. Normality and abelianity are inherited by the intersection as a subgroup of H.

The finite-2-group character-separation theorem is proved, not assumed. The module establishes maximal-subgroup normality and index two, constructs a surjective homomorphism to `Multiplicative (ZMod 2)` with the prescribed kernel, and shows that every proper subgroup lies in a nontrivial character kernel. `hereditary_stopping` then proves equality when no such character kills the target subgroup inside the current overgroup.

The module also proves the order bound for a strict subgroup chain, including `k ≤ Nat.log 2 (Nat.card G)` and `k ≤ r` for a group of order `2^r`. These are bounds on the number of strict cuts, not on the computational work of a cut.

**Inputs:** ordinary finite groups/subgroups and, for character separation/stopping, the property `IsPGroup 2 G`. The stopping theorem assumes the character test has found no nontrivial character killing the target. Its correctness as a group-theoretic conclusion is proved.

**Not formalized here:** how arithmetic signatures implement that test, how character bases and subgroup generators are computed, marked-overgroup supply, or a runtime bound. The permutation-specific estimate `r ≤ n − 1` is also outside this module.

## 4. Quadratic signatures — 8 theorems

Manuscript connection: Section 5, Proposition `prop:relation`, “Complete relations among signatures.”

`fixed_iff_scalar` uses the fixed-field theorem for an actual finite Galois extension. `square_iff_root_fixed` proves that a scalar is square in the base field exactly when its specified square root in the extension is fixed by every automorphism.

Using nonzero eigenwitnesses, `squareclass_relation_iff` proves the full finite-support relation criterion:

\[
\operatorname{IsSquare}\!\left(\prod_{i\in S}d_i\right)
\quad\Longleftrightarrow\quad
\forall\sigma,\;\prod_{i\in S}c_i(\sigma)=1,
\]

where `y_i² = algebraMap(d_i)` and `σ(y_i) = algebraMap(c_i(σ)) y_i`. The binary-vector version represents every Boolean support, so the result is not confined to singleton or pairwise relations. Both directions are proved. Triviality of the character product is not assumed.

**Inputs:** a finite Galois field extension, nonzero witnesses, their square identities, and their eigenvalue identities. The eigenvalues are represented as functions; bundling them as homomorphisms is unnecessary for the displayed equivalence.

**Not formalized here:** constructing or evaluating the witnesses, proving their integrality and height bounds, computing the relation kernel, gcd-free atomization, or arithmetic complexity.

## Claims outside the companion as a whole

The complete main algorithm (Theorem `thm:main`), its uniform bit-complexity proof, Fourier construction, automatic normal abelianizing field (Theorem `thm:base`), explicit parity-shear family and full sharp complexity theorem, analytic small-prime theorem, degree-12 arithmetic Frobenius counterexample, rational-input normalization, and implementation correctness are not fully formalized here.

In particular, the package does not establish a complete efficient gluing algorithm after every refinement for every finite 2-group. It also does not establish universal Galois reconstruction.

## Accurate publication description

> A Lean 4 companion verifies 54 supporting algebraic and finite-group theorems, including noncancellation of the separated-exponent transfer, quotient-transfer covariance and Vandermonde nonvanishing, hereditary finite-2-group stopping, and the complete finite-support square-class relation criterion. The companion does not formalize the full reconstruction algorithm or its bit-complexity analysis.
