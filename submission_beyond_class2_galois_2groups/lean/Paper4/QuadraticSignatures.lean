import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# Exact algebraic meaning of a quadratic signature

This module proves the square-class / character relation equivalence in an
actual finite Galois field extension. The eigenwitnesses are explicit input
data. Their construction, integer recovery, circuit size, and the runtime of
finding the relation kernel are not asserted here.
-/

namespace Paper4.QuadraticSignatures

section GaloisFixedField

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable [FiniteDimensional F K] [IsGalois F K]

/-- A fixed element of a finite Galois extension is a scalar from the base. -/
theorem fixed_iff_scalar (y : K) :
    (∀ σ : K ≃ₐ[F] K, σ y = y) ↔ ∃ a : F, algebraMap F K a = y := by
  have hbot : IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[F] K)) = ⊥ :=
    (IsGalois.tfae.out 0 1).mp (by infer_instance)
  constructor
  · intro h
    apply IntermediateField.mem_bot.mp
    rw [← hbot, IntermediateField.mem_fixedField_iff]
    intro σ _
    exact h σ
  · rintro ⟨a, rfl⟩ σ
    exact σ.commutes a

/-- A scalar square has a base-field square root precisely when its chosen
root in the Galois extension is fixed by every automorphism. -/
theorem square_iff_root_fixed (d : F) (y : K)
    (hy : y ^ 2 = algebraMap F K d) :
    IsSquare d ↔ ∀ σ : K ≃ₐ[F] K, σ y = y := by
  constructor
  · intro hd
    obtain ⟨a, ha⟩ := (isSquare_iff_exists_sq d).mp hd
    have heq : y ^ 2 = (algebraMap F K a) ^ 2 := by
      rw [hy, ha, map_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
    · intro σ
      simp [h]
    · intro σ
      simp [h]
  · intro hfixed
    obtain ⟨a, ha⟩ := (fixed_iff_scalar y).mp hfixed
    apply (isSquare_iff_exists_sq d).mpr
    refine ⟨a, ?_⟩
    apply (algebraMap F K).injective
    rw [map_pow, ha, hy]

omit [FiniteDimensional F K] [IsGalois F K] in
/-- For a nonzero eigenvector, being fixed is equivalent to having trivial
eigenvalue. No character triviality is included among the hypotheses. -/
theorem fixed_iff_eigenvalue_one (y : K) (hy : y ≠ 0)
    (c : (K ≃ₐ[F] K) → F)
    (heigen : ∀ σ, σ y = algebraMap F K (c σ) * y) :
    (∀ σ : K ≃ₐ[F] K, σ y = y) ↔ ∀ σ, c σ = 1 := by
  constructor
  · intro h σ
    have heq : algebraMap F K (c σ) * y = 1 * y := by
      rw [← heigen σ, h σ, one_mul]
    have hc : algebraMap F K (c σ) = 1 := mul_right_cancel₀ hy heq
    apply (algebraMap F K).injective
    simpa using hc
  · intro h σ
    simp [heigen σ, h σ]

/-- The exact one-coordinate quadratic-signature criterion. -/
theorem square_iff_eigenvalue_one (d : F) (y : K) (hy : y ≠ 0)
    (hsquare : y ^ 2 = algebraMap F K d)
    (c : (K ≃ₐ[F] K) → F)
    (heigen : ∀ σ, σ y = algebraMap F K (c σ) * y) :
    IsSquare d ↔ ∀ σ, c σ = 1 := by
  exact (square_iff_root_fixed d y hsquare).trans
    (fixed_iff_eigenvalue_one y hy c heigen)

end GaloisFixedField

section Products

variable {F K ι : Type*} [Field F] [Field K] [Algebra F K]

/-- Multiplication of radical witnesses multiplies their scalar squares. -/
theorem product_square (s : Finset ι) (d : ι → F) (y : ι → K)
    (hsquare : ∀ i ∈ s, y i ^ 2 = algebraMap F K (d i)) :
    (∏ i ∈ s, y i) ^ 2 = algebraMap F K (∏ i ∈ s, d i) := by
  rw [← Finset.prod_pow, map_prod]
  exact Finset.prod_congr rfl hsquare

/-- Product eigenwitnesses transform by the product of their eigenvalues. -/
theorem product_eigenvalue (s : Finset ι) (y : ι → K)
    (c : ι → (K ≃ₐ[F] K) → F)
    (heigen : ∀ i ∈ s, ∀ σ, σ (y i) = algebraMap F K (c i σ) * y i)
    (σ : K ≃ₐ[F] K) :
    σ (∏ i ∈ s, y i) = algebraMap F K (∏ i ∈ s, c i σ) * ∏ i ∈ s, y i := by
  rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i hi => heigen i hi σ)

variable [FiniteDimensional F K] [IsGalois F K]

/-- Complete relation criterion: every finite product of the recorded scalar
squares is square in the base field exactly when the corresponding product
of characters is trivial on the actual Galois group. In particular, this
handles relations of arbitrary support rather than only pairwise tests. -/
theorem squareclass_relation_iff (s : Finset ι) (d : ι → F) (y : ι → K)
    (c : ι → (K ≃ₐ[F] K) → F)
    (hnonzero : ∀ i ∈ s, y i ≠ 0)
    (hsquare : ∀ i ∈ s, y i ^ 2 = algebraMap F K (d i))
    (heigen : ∀ i ∈ s, ∀ σ, σ (y i) = algebraMap F K (c i σ) * y i) :
    IsSquare (∏ i ∈ s, d i) ↔ ∀ σ, ∏ i ∈ s, c i σ = 1 := by
  exact square_iff_eigenvalue_one (∏ i ∈ s, d i) (∏ i ∈ s, y i)
    (Finset.prod_ne_zero_iff.mpr hnonzero)
    (product_square s d y hsquare)
    (fun σ => ∏ i ∈ s, c i σ)
    (product_eigenvalue s y c heigen)

/-- Binary exponent vectors select a finite support. This is the full
square-class relation test used by the signature kernel, expressed without
claiming an algorithm for obtaining the witnesses or evaluating the test. -/
theorem binary_signature_relation_iff [Fintype ι] (v : ι → Bool)
    (d : ι → F) (y : ι → K) (c : ι → (K ≃ₐ[F] K) → F)
    (hnonzero : ∀ i, y i ≠ 0)
    (hsquare : ∀ i, y i ^ 2 = algebraMap F K (d i))
    (heigen : ∀ i σ, σ (y i) = algebraMap F K (c i σ) * y i) :
    IsSquare (∏ i ∈ Finset.univ.filter (fun i => v i = true), d i) ↔
      ∀ σ, ∏ i ∈ Finset.univ.filter (fun i => v i = true), c i σ = 1 := by
  classical
  exact squareclass_relation_iff _ d y c
    (fun i _ => hnonzero i) (fun i _ => hsquare i) (fun i _ => heigen i)

end Products

end Paper4.QuadraticSignatures
