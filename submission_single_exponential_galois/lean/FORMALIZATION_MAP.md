# Formalization map

## Scope

This document distinguishes proofs checked by Lean from the mathematical connections that remain in the manuscript. The main universal reconstruction theorem is **not** declared as a proved theorem or an axiom in this project.

The current source inventory has **14 modules and 166 explicitly stated theorem declarations**. The automatic verification report records the separate counts that include compiler-generated lemmas. UnitSearch connects the interpolation witness to bounded integer search. ResolventTransport and CoefficientField now connect that search to a transported coefficient field and its finite Galois fixed-field identity under explicit embedding compatibility. Construction and identification of the manuscript's actual fields and retained groups remain unformalized.

## Checked components

| Module | Manuscript connection | What Lean checks | Boundary |
|---|---|---|---|
| HeightBudget | Uniform-height lemma and root-budget argument | Finite products of local height multipliers, the augmented affine recurrence, several classes per round, nonincreasing intervening steps, and a finite root-partition accounting argument | The actual field algorithm must still be shown to produce the recurrence and partition |
| ScalarBounds | Retirement and representation-height estimates | Universal scalar inequalities, including 12m^6 ≤ 6^m, the R3 potential bound, and the two-block bound; from m ≥ 9, B ≥ 1, and d ≤ m^B, the unrestricted-B theorem proves 2md ≤ 2^(mB), and its companion theorem supplies the HeightBudget class bound | The numerical order bound d ≤ m^B is a premise; identifying the groups, constituent degrees, fields, and root charges remains a structural obligation |
| FieldGenerators | Coefficient-field lemma and bounded representations | Relative-minimal-polynomial coefficients generate the intermediate field when the element generates the full extension; primitive-element base change; equality from relative-degree comparison | Does not construct the algorithm's fields or bound the cost of finding their representations |
| CoefficientBounds | Sections 9.2–9.3 | For an actual product of linear factors, every coefficient has norm at most (1+R)^ν when all root norms are at most R; the bound 2^(ν(U+1)) follows for root norms at most 2^U | The number-field polynomial, its conjugated factorization, and the input root bounds must still be connected to this result |
| AbelianCorrection | Sections 4.2, 6.2, and 7.1 | Product permutation invariance, homomorphism and coordinatewise covariance, kernel closure, pair differences in the abelian model, and a unique correction at any chosen coordinate | Does not prove the nonabelian pair-projection lemma or realize the abstract coordinates as labelled algebraic roots |
| GroupAlgebra | Group-algebra invariant and lift correction | Actual MonoidAlgebra basis injectivity, distinct translates of a unit, identity stabilizer, and unique translation correction | Supplies cancellation to CoefficientField; does not construct labelled root lifts |
| UnitWitness | Interpolation expression in Section 6.2 | The actual interpolation sum collapses at a node; the surviving coefficient is nonzero for distinct nodes; the identity-node value is a group-algebra unit | Node injectivity is explicit; the interpretation as number-field conjugates remains outside this module. UnitSearch now connects this witness to its determinant and integer search |
| PolynomialSearch | Finite search in Section 6.2 | A nonzero polynomial of degree at most d over a characteristic-zero field has a nonzero value at some integer 1,...,d+1 | This generic theorem has now been instantiated with the actual determinant in UnitSearch; it does not give the number-field execution or bit-cost model |
| UnitSearch | Bounded unit search in Section 6.2 | Actual coefficient polynomials and convolution multiplication matrix; evaluation equals multiplication by the actual interpolation expression; determinant degree ≤ e(d−1); nonvanishing from the identity-node witness; a bounded integer t for which the determinant is nonzero and the expression is a unit | Finite groups, an injective node function, and characteristic zero are explicit hypotheses. CoefficientField supplies the transport and fixed-field implication; actual number-field construction and cost remain outside these results |
| ResolventTransport | Interpolation covariance in the class invariant | Coefficient field homomorphisms extend to actual group-algebra ring homomorphisms; reindexing derives the interpolation coefficient and resolvent covariance; natural integer parameters are fixed | Assumes an equivariant node family under a supplied group of field automorphisms. The actual quotient action and primitive element must be constructed and identified separately |
| CoefficientField | Product invariant, coefficient stabilizer, and compatible restriction of lifts | Compatible block field embeddings give product covariance; transported units remain units; unit cancellation derives the total-shift homomorphism; the fixing subgroup is its kernel; finite Galois correspondence gives the coefficient fixed field; equal shifts characterize equal actions on the whole coefficient field. The terminal theorem invokes bounded unit search for the actual interpolation expression | Assumes a finite Galois ambient extension and explicit compatibility of the supplied block field maps. Does not construct the paper's fields/maps or identify the kernel with its retained nonabelian subgroup; no labelled-root execution or bit-cost theorem |
| Goursat | Sections 5 and 8.2 | A subdirect subgroup is the full product when common quotients are trivial; this follows for nonisomorphic simple groups and finite simple groups of distinct cardinalities | Alternating simplicity, exclusion of alternating sections from the actual constituent products, and the retained groups' unique-simple-quotient hypotheses are not proved here |
| IntegerRecovery | Section 9.3 and the revised verifier | Exact interval error propagation, spacing of integer grid points, strict half/quarter recovery certificates, recovery after a separate integrality premise, and the lost-summand regression | Does not infer integrality from numerical proximity or verify Python/Decimal execution |
| ComplexDisks | Section 9.3 and the revised verifier | Euclidean disk arithmetic, L1/max-coordinate bounds, center-rounding error, and pointwise existence and uniqueness for the quadratic disk certificate | General polynomial root isolation, Rouché's theorem, and analytic square-root branch continuity are outside this module |

## Central statements represented in Lean

The finite height proof yields

$$
\prod_{\mathcal C}2\nu_{\mathcal C}\le2^n
$$

from proved local multiplier estimates and an explicit total root-charge bound. For a finite history satisfying the stated recurrence, it yields

$$
u_{\mathrm{final}}+A\le2^n(u_{\mathrm{initial}}+A).
$$

The scalar module proves, over all natural parameters in the given ranges,

$$
12m^6\le6^m,\qquad
2md\le2^{mB},
$$

where the second inequality now holds for every positive B under m ≥ 9 and d ≤ m^B. There is no assumption B ≤ m−2 in `retirement_multiplier_of_constituent_bound` or in the corresponding `retirementClass_constituent_bound`. The older restricted result remains as a special case. The new conclusion is still conditional on a numerical group-order bound; the structural argument deriving that bound from the constituent fiber groups remains in the manuscript.

It also proves, for $\Psi(x)=3(x+1)$,

$$
2b^b\Psi(mb)\le\Psi(b)^m,
\qquad
2m^2b^{2b}\Psi(mb)\le6^{mb}.
$$

The group-algebra module proves that a unit has no nonidentity translation stabilizer. The interpolation witness is an actual finite sum in Mathlib's monoid algebra, not an abstract symbol supplied with the desired property. UnitSearch now proves the complete abstract bounded-search conclusion for that expression. For finite groups D and A, a homomorphism q: D → A, an injective node function γ: D → F, and a characteristic-zero field F, write d = |D| and e = |A|. With

$$
\mathcal R(T)=\sum_{h\in D}[q(h)]\prod_{k\ne h}(T-\gamma(k)),
$$

it defines the polynomial multiplication matrix M(T), proves that evaluation gives the actual linear action of multiplication by $\mathcal R(t)$, and proves

$$
\deg\det M(T)\le e(d-1),\qquad \det M(\gamma(1))\ne0.
$$

Consequently it establishes

$$
\exists t\in\mathbb N,\quad 1\le t\le e(d-1)+1,
\qquad \det M(t)\ne0,\qquad \mathcal R(t)\text{ is a unit}.
$$

No determinant degree, nonvanishing, or unit-existence premise is assumed in this final theorem. Commutativity of A and surjectivity of q are not required. The paper's finite abelian quotient is a special case. Identifying γ with the algorithm's chosen distinct algebraic conjugates remains unformalized. Transport through compatible field embeddings is now handled by the next two modules.

### From the actual resolvent to its coefficient fixed field

The new terminal theorem is `Paper1.CoefficientField.exists_small_parameter_with_fixedField`. In addition to the bounded-search data, it takes a commutative A, an action ρ of D on F by field automorphisms with γ(gh)=ρ(g)γ(h), a finite Galois extension E/K, embeddings φᵢ:F→E, and a permutation πσ with elements dσ,ᵢ satisfying the explicit field-map identity

$$
\sigma\circ\phi_i=\phi_{\pi_\sigma(i)}\circ\rho(d_{\sigma,i}).
$$

It derives local covariance directly from the interpolation expression, then forms the actual product

$$
W(t)=\prod_i\phi_i(\mathcal R(t)).
$$

The bounded-search parameter makes every transported factor and W(t) a unit. Reindexing the product yields σ(W)=[s(σ)]W with

$$
s(\sigma)=\prod_i q(d_{\sigma,i})^{-1}.
$$

Cancellation against W proves that s is a group homomorphism; no group law for the representatives dσ,ᵢ is separately assumed. Adjoin induction and faithful basis translation then prove

$$
\operatorname{Fix}_{\operatorname{Gal}(E/K)}(K(W_a:a\in A))=\ker s,
\qquad K(W_a:a\in A)=E^{\ker s}.
$$

The second equality uses Mathlib's finite Galois correspondence after the first equality has been proved. A separate theorem derives that two ambient automorphisms agree on this entire coefficient field exactly when their shifts agree. These conclusions do not assume covariance, the desired stabilizer, or the fixed-field identity in the terminal bounded-search theorem.

The block field embeddings and their compatibility are a genuine interface still to be instantiated with the paper's construction. The result does not identify ker s with the paper's retained nonabelian subgroup, construct a labelled correction, or certify number-field execution.

The coefficient module proves the actual estimate behind the retained-generator height bound:

$$
\forall i,\ |r_i|\le2^U
\quad\Longrightarrow\quad
\left|\operatorname{coeff}_k\prod_{i=1}^{\nu}(X-r_i)\right|
\le2^{\nu(U+1)}
$$

for every coefficient index k and natural U. It does not assume the coefficient estimate as a premise. Its transfer to the algorithm's particular relative minimal polynomials remains a field-identification obligation.

The complex-disk module proves

$$
|z-a|\le r,\quad |w-b|\le s
\ \Longrightarrow\
|zw-ab|\le |a|s+|b|r+rs.
$$

Its quadratic certificate proves that

$$
U(s^2-c)+r+R^2<2L(s)R,\quad R\ge0
$$

implies one square root in the proposed output disk for every value in the input disk. Here $U(z)=|\Re z|+|\Im z|$ and $L(z)=\max(|\Re z|,|\Im z|)$. The proof uses factorization of a quadratic and algebraic closure of the complex numbers.

## Remaining obligations for a complete formalization

1. **Input and execution model.** Define the exact encodings of explicit number fields, embedded roots, coefficient heights, and labelled permutation output. Implement or specify the algorithm's transition system and prove termination.
2. **Local nonabelian structure.** Formalize normalized lift straightening, the full pair-projection lemma, the retained semidirect product, and its characteristic/unique-maximal-normal-subgroup properties. Prove the structural exclusion of alternating groups as sections of the actual constituent-fiber products and use it in these local arguments.
3. **Field construction and invariants.** Construct the actual intersections, one- and two-block fields, normal and quotient fields, and embedded maps. Instantiate the proved bounded-search/transport/fixed-field bridge with the actual primitive-element conjugates and verify the displayed compatibility of field maps. Identify its kernel with the retained nonabelian subgroup. Prove the recovery polynomial and root-label correspondences.
4. **Retirement persistence and independence.** Connect section exclusions through every R1/R2/R3 update to the generic Goursat criteria. Prove the needed alternating-group facts and independence for all rounds and classes.
5. **Height and representation links.** Relate the formal scalar/recurrence estimates to the retained algebraic generators, their absolute conjugates, temporary basis conversions, and every actual retirement transition.
6. **Certified general root isolation.** Formalize the general Taylor–Rouché condition and complete labelled root coverage, or connect to an independently formalized isolation procedure. The quadratic certificate in this package covers only the square-root helper.
7. **Bit-complexity theorem.** Supply a precise cost model for factoring, linear algebra, field arithmetic, primitive-element changes, recovery, precision, and group computations; prove the complete bound with fixed polynomial dependence on the original input parameters.
8. **Program refinement.** Prove that the Python verification implementation realizes the formal numerical operations, if formal verification of that program is desired. Mathematical correctness of the formulas alone is not a program-refinement proof.

These are explicit missing portions of a full formalization. They are not filled by declarations of new axioms or placeholders.

## Existing checked library results used

- Mathlib's intermediate-field coefficient-generation theorem: [pinned source](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean).
- Mathlib's Goursat theorem: [pinned source](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/GroupTheory/Goursat.lean).
- Mathlib's finite Galois correspondence: [pinned source](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/FieldTheory/Galois/Basic.lean).
- Mathlib's monoid-algebra definitions and identities: [pinned source](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Algebra/MonoidAlgebra/Defs.lean).
- Lean's foundational axiom documentation: [official reference](https://lean-lang.org/doc/reference/4.19.0/Axioms/).
