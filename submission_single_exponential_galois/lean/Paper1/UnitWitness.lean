import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# An actual unit specialization of the group-algebra expression

For a finite group `D`, a homomorphism `q : D →* A`, and distinct field elements
`gamma h`, this module defines the actual expression

  R(t) = sum h, single (q h) (product k != h, (t - gamma k))

in Mathlib's `MonoidAlgebra F A`. At `t = gamma 1`, every summand except `h = 1`
vanishes. The remaining coefficient is a product of nonzero differences, so
`R(gamma 1)` is a nonzero scalar times the identity basis element and is a unit.
The proof maps the coefficient's field unit through `singleOneRingHom`.

The homomorphism `q` need not be injective. Neither characteristic zero nor
commutativity or finiteness of `A` is needed for this specialization witness.

This proves the witness used to show that the determinant polynomial in Paper I
is not identically zero. It does not define that determinant polynomial, prove
its degree bound, connect `gamma` to number-field conjugates, or combine the
witness with the separate finite integer-search theorem.
-/

namespace Paper1.UnitWitness

open scoped BigOperators

universe u v w

variable {D : Type u} {A : Type v} {F : Type w}
variable [Group D] [Fintype D] [Group A] [Field F]

/-- The scalar coefficient associated with one node of the interpolation sum. -/
noncomputable def coefficient (gamma : D → F) (t : F) (h : D) : F := by
  classical
  exact ∏ k ∈ Finset.univ.erase h, (t - gamma k)

/-- The expression from the manuscript, in the actual monoid algebra. -/
noncomputable def resolventValue (q : D →* A) (gamma : D → F) (t : F) :
    MonoidAlgebra F A :=
  ∑ h : D, Finsupp.single (q h) (coefficient gamma t h)

omit [Group D] in
/-- At node `i`, every coefficient indexed by a different node vanishes. -/
theorem off_diagonal_coefficient (gamma : D → F) (i h : D) (hne : h ≠ i) :
    coefficient gamma (gamma i) h = 0 := by
  classical
  unfold coefficient
  have hi : i ∈ Finset.univ.erase h := by simp [hne.symm]
  exact Finset.prod_eq_zero hi (sub_self (gamma i))

/-- At any node the finite sum reduces to precisely its indexed summand. -/
theorem resolvent_at_node (q : D →* A) (gamma : D → F) (i : D) :
    resolventValue q gamma (gamma i) =
      Finsupp.single (q i) (coefficient gamma (gamma i) i) := by
  classical
  unfold resolventValue
  apply Finset.sum_eq_single i
  · intro h _ hne
    rw [off_diagonal_coefficient gamma i h hne, Finsupp.single_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ i))

omit [Group D] in
/-- Distinct nodes make the surviving product nonzero. -/
theorem coefficient_at_node_ne_zero (gamma : D → F)
    (hgamma : Function.Injective gamma) (i : D) :
    coefficient gamma (gamma i) i ≠ 0 := by
  classical
  unfold coefficient
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  apply sub_ne_zero.mpr
  intro heq
  exact (Finset.ne_of_mem_erase hk) (hgamma heq).symm

/-- The identity-node specialization is a scalar multiple of the identity
basis vector, with no injectivity assumption on `q`. -/
theorem resolvent_at_one (q : D →* A) (gamma : D → F) :
    resolventValue q gamma (gamma 1) =
      Finsupp.single (1 : A) (coefficient gamma (gamma 1) 1) := by
  simpa only [map_one] using resolvent_at_node q gamma (1 : D)

/-- The concrete unit witness for the manuscript's determinant argument. -/
theorem resolvent_at_one_isUnit (q : D →* A) (gamma : D → F)
    (hgamma : Function.Injective gamma) :
    IsUnit (resolventValue q gamma (gamma 1)) := by
  rw [resolvent_at_one]
  have hc : IsUnit (coefficient gamma (gamma 1) 1) :=
    isUnit_iff_ne_zero.mpr (coefficient_at_node_ne_zero gamma hgamma 1)
  simpa only [MonoidAlgebra.singleOneRingHom_apply] using
    IsUnit.map (MonoidAlgebra.singleOneRingHom (k := F) (G := A)) hc

/-- In particular, the expression has a specialization that is not zero. -/
theorem exists_nonzero_specialization (q : D →* A) (gamma : D → F)
    (hgamma : Function.Injective gamma) :
    ∃ t : F, resolventValue q gamma t ≠ 0 := by
  exact ⟨gamma 1, (resolvent_at_one_isUnit q gamma hgamma).ne_zero⟩

end Paper1.UnitWitness
