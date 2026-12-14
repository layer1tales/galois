# Lean extension: semantic review

## Completed mathematical chain

The new files are `Paper1/ResolventTransport.lean` and `Paper1/CoefficientField.lean`. They use the actual `UnitWitness.resolventValue`, its already proved bounded search in `UnitSearch`, Mathlib's `MonoidAlgebra`, and Mathlib's intermediate fields and finite Galois correspondence.

For finite D and finite abelian A, let q:D→A, let gamma:D→F be injective, and let rho:D→Aut(F) satisfy rho(g)(gamma(h))=gamma(gh). For embeddings phi_i:F→E into a finite Galois extension E/K, supply permutations pi_sigma and elements d_sigma_i with

`sigma ∘ phi_i = phi_(pi_sigma i) ∘ rho(d_sigma_i)`.

The terminal theorem `exists_small_parameter_with_fixedField` proves existence of an integer

`1 <= t <= |A| (|D|-1) + 1`

for which the actual interpolation expression is a unit, its product after the phi_i is a unit, and the inverse total shift

`s(sigma) = product_i q(d_sigma_i)^(-1)`

is a group homomorphism. The field generated over K by all coefficients of the transported product is exactly the fixed field of ker(s).

Local covariance is proved by finite reindexing. Global covariance is proved from the displayed compatibility of field maps. The group law for s is proved by cancellation against a unit. The coefficient stabilizer is proved using the actual adjoin induction. The fixed-field equality then follows from the checked finite Galois correspondence. None of these target conclusions is a premise of the terminal theorem.

The additional `coefficientField_actions_eq_iff` proves that two ambient automorphisms agree on the entire coefficient field precisely when their shifts agree. This is a restriction-compatibility criterion, not a labelled lift construction.

## Semantic checks

- The coefficient-map homomorphism is proved to act pointwise. It is not an unrelated homomorphism with a convenient covariance axiom.
- The inverse in the shift comes from reindexing the actual interpolation formula; it does not alter the kernel relevant to the paper.
- Commutativity of A is explicit where products and the homomorphism law require it. The existing bounded-search theorem itself remains valid without commutativity.
- The integer search is instantiated with the actual determinant construction. Its degree, nonvanishing and unit conclusions are not added assumptions.
- Field-map compatibility is an explicit substantive premise. It does not assert that the coefficients have the desired stabilizer, or that any named field equals their field of definition.
- The group homomorphism laws for the total shift are derived even when no cocycle law for the chosen representatives is supplied.
- Finite dimensionality and the Galois condition are required only for the final fixed-field equality. The fixing-subgroup and equality-of-restrictions results hold under the weaker displayed hypotheses.
- The theorem has ordinary nontrivial realizations, for example a finite abelian Galois extension with one embedding, its automorphism group, and a primitive-element orbit. It is not supported only by inconsistent or empty data.

## Remaining links

The development does not construct the paper's one- or two-block fields, primitive elements, quotient action, or class embeddings. It does not prove that those embeddings satisfy the compatibility identity. It does not identify the total-shift kernel with the retained nonabelian group, construct or label root lifts, recover coefficients in represented number fields, or prove the full algorithm and its bit-cost bound. The local nonabelian structure, alternating section arguments, retirement persistence and number-field height identification remain outside the formalization.

This note is an author-level semantic review of the new extension. Independent inspection by the integrating editor and the recorded kernel/build/dependency checks are separate evidence. No claim of full-paper formal verification follows from this extension.
