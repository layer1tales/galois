import Paper2.LocalAlgebra

/-!
# Frobenius-image model of a reduced finite algebra

The high Frobenius image is an actual reduced subalgebra isomorphic to the
quotient by the nilradical.  Algebra automorphisms preserve this image, and
their action kernel on it is exactly triviality of the action modulo the
nilradical.  The Frobenius-fixed subspace is also preserved.

These are algebraic interfaces for the local algorithm.  The identifications
with decomposition groups, inertia groups, residue fields, and arithmetic
Frobenius require number-field hypotheses and are not asserted here.
-/

namespace Paper2.ReducedAlgebraAction

open Paper2.LocalAlgebra

variable {K A : Type*} [Field K] [Fintype K] [CommRing A] [Algebra K A]

/-- The high finite-field Frobenius homomorphism used by the algorithm. -/
abbrev highFrobenius (a : ℕ) : A →ₐ[K] A :=
  FiniteField.frobeniusAlgHom K A ^ a

/-- The high Frobenius image has no nonzero nilpotent elements. -/
theorem frobenius_image_nilpotent_eq_zero [FiniteDimensional K A] (a : ℕ)
    (ha : Module.finrank K A ≤ Fintype.card K ^ a)
    (y : (highFrobenius (K := K) (A := A) a).range)
    (hy : IsNilpotent y) : y = 0 := by
  apply Subtype.ext
  obtain ⟨x, hx⟩ := y.property
  change highFrobenius (K := K) a x = (y : A) at hx
  have hnil : IsNilpotent (y : A) :=
    hy.map (highFrobenius (K := K) (A := A) a).range.val
  rw [← hx, frobenius_iterate_apply] at hnil
  have hxnil : IsNilpotent x := hnil.of_pow
  rw [← hx, frobenius_iterate_apply]
  exact (nilpotent_iff_pow_eq_zero (K := K) x ha).mp hxnil

/-- An algebra equivalence from the actual reduced quotient onto the high
Frobenius image.  It sends a quotient class represented by `x` to `Frob^a(x)`. -/
noncomputable def reductionEquivImage [FiniteDimensional K A] (a : ℕ)
    (ha : Module.finrank K A ≤ Fintype.card K ^ a) :
    (A ⧸ nilradical A) ≃ₐ[K] (highFrobenius (K := K) (A := A) a).range :=
  (Ideal.quotientEquivAlgOfEq K (nilradical_eq_frobenius_ker (K := K) a ha)).trans
    (Ideal.quotientKerEquivRange (highFrobenius (K := K) (A := A) a))

/-- Every algebra automorphism commutes with the chosen Frobenius iterate. -/
theorem automorphism_commutes_high_frobenius (a : ℕ) (σ : A ≃ₐ[K] A) (x : A) :
    σ (highFrobenius (K := K) a x) = highFrobenius (K := K) a (σ x) := by
  simp only [highFrobenius, frobenius_iterate_apply, map_pow]

/-- The high Frobenius image is stable under every algebra automorphism. -/
theorem image_stable (a : ℕ) (σ : A ≃ₐ[K] A) (x : A)
    (hx : x ∈ (highFrobenius (K := K) (A := A) a).range) :
    σ x ∈ (highFrobenius (K := K) (A := A) a).range := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨σ y, (automorphism_commutes_high_frobenius a σ y).symm⟩

/-- Restrict an automorphism to the actual stable Frobenius-image subalgebra. -/
def imageRestriction (a : ℕ) (σ : A ≃ₐ[K] A) :
    (highFrobenius (K := K) (A := A) a).range ≃ₐ[K]
      (highFrobenius (K := K) (A := A) a).range where
  toFun x := ⟨σ x, image_stable a σ x x.property⟩
  invFun x := ⟨σ.symm x, image_stable a σ.symm x x.property⟩
  left_inv x := Subtype.ext (σ.left_inv x)
  right_inv x := Subtype.ext (σ.right_inv x)
  map_mul' x y := Subtype.ext (map_mul σ (x : A) (y : A))
  map_add' x y := Subtype.ext (map_add σ (x : A) (y : A))
  commutes' k := Subtype.ext (σ.commutes k)

/-- Restriction is a genuine action homomorphism, so its kernel is a subgroup
with the usual group operations, not a separately supplied candidate set. -/
def imageAction (a : ℕ) :
    (A ≃ₐ[K] A) →* ((highFrobenius (K := K) (A := A) a).range ≃ₐ[K]
      (highFrobenius (K := K) (A := A) a).range) where
  toFun := imageRestriction a
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

/-- Triviality on the Frobenius image is equivalent to triviality modulo the
nilradical.  This proves the reduced-action kernel computation itself. -/
theorem fixes_image_iff_reduced_congruence [FiniteDimensional K A] (a : ℕ)
    (ha : Module.finrank K A ≤ Fintype.card K ^ a) (σ : A ≃ₐ[K] A) :
    (∀ y : (highFrobenius (K := K) (A := A) a).range, σ (y : A) = y) ↔
      ∀ x : A, σ x - x ∈ nilradical A := by
  have hkernel (x : A) : x ∈ nilradical A ↔ highFrobenius (K := K) a x = 0 := by
    rw [nilradical_eq_frobenius_ker (K := K) a ha]
    rfl
  constructor
  · intro h x
    rw [hkernel, map_sub, ← automorphism_commutes_high_frobenius, sub_eq_zero]
    exact h ⟨highFrobenius (K := K) a x, ⟨x, rfl⟩⟩
  · intro h y
    obtain ⟨x, hx⟩ := y.property
    change highFrobenius (K := K) a x = (y : A) at hx
    have hzero := (hkernel (σ x - x)).mp (h x)
    rw [map_sub, ← automorphism_commutes_high_frobenius, sub_eq_zero] at hzero
    simpa only [hx] using hzero

/-- The action kernel has an equivalent test in the actual quotient algebra. -/
theorem image_action_kernel_iff_quotient_fixed [FiniteDimensional K A] (a : ℕ)
    (ha : Module.finrank K A ≤ Fintype.card K ^ a) (σ : A ≃ₐ[K] A) :
    σ ∈ (imageAction (K := K) (A := A) a).ker ↔
      ∀ x : A, Ideal.Quotient.mk (nilradical A) (σ x) =
        Ideal.Quotient.mk (nilradical A) x := by
  have hfix : σ ∈ (imageAction (K := K) (A := A) a).ker ↔
      ∀ y : (highFrobenius (K := K) (A := A) a).range, σ (y : A) = y := by
    change imageRestriction a σ = 1 ↔ _
    constructor
    · intro h y
      exact congrArg Subtype.val (AlgEquiv.congr_fun h y)
    · intro h
      ext y
      exact h y
  rw [hfix, fixes_image_iff_reduced_congruence a ha]
  apply forall_congr'
  intro x
  exact Ideal.Quotient.eq.symm

/-- The Frobenius-fixed part of the image, represented as a linear subspace
of the original algebra.  Computing it requires only a linear kernel. -/
def frobeniusFixedImage (a : ℕ) : Submodule K A :=
  (highFrobenius (K := K) (A := A) a).range.toSubmodule ⊓
    LinearMap.ker ((FiniteField.frobeniusAlgHom K A).toLinearMap - LinearMap.id)

/-- Algebra automorphisms preserve the Frobenius-fixed image as well. -/
theorem frobenius_fixed_image_stable (a : ℕ) (σ : A ≃ₐ[K] A) (x : A)
    (hx : x ∈ frobeniusFixedImage (K := K) (A := A) a) :
    σ x ∈ frobeniusFixedImage (K := K) (A := A) a := by
  refine ⟨image_stable a σ x hx.1, ?_⟩
  have hfixed : (FiniteField.frobeniusAlgHom K A) x = x := by
    have hh := hx.2
    change (FiniteField.frobeniusAlgHom K A) x - x = 0 at hh
    exact sub_eq_zero.mp hh
  change (FiniteField.frobeniusAlgHom K A) (σ x) - σ x = 0
  rw [sub_eq_zero]
  have hcomm := automorphism_commutes_high_frobenius 1 σ x
  simpa only [highFrobenius, pow_one, hfixed] using hcomm.symm

end Paper2.ReducedAlgebraAction
