import Paper1.GroupAlgebra
import Paper1.UnitWitness
import Mathlib.Tactic

/-!
# Coefficient transport and the actual interpolation covariance

This module extends coefficient ring homomorphisms to the actual group algebra.
It proves the covariance of UnitWitness.resolventValue under a finite group of
field automorphisms. The equivariant node family is an explicit hypothesis;
the translation formula is a conclusion obtained by reindexing the finite sum.

No coefficient stabilizer, Galois fixed-field identity, or desired group action
is supplied as a premise.
-/

namespace Paper1.ResolventTransport

open scoped BigOperators

noncomputable section

universe u v w z

variable {A : Type u} [CommGroup A]
variable {F : Type v} {E : Type w} {L : Type z}
variable [Field F] [Field E] [Field L]

/-- Apply a field homomorphism to coefficients and leave group-basis labels fixed. -/
def mapCoefficients (f : F →+* E) : MonoidAlgebra F A →+* MonoidAlgebra E A :=
  MonoidAlgebra.liftNCRingHom
    ((MonoidAlgebra.singleOneRingHom (k := E) (G := A)).comp f)
    (MonoidAlgebra.of E A) (fun _ _ => Commute.all _ _)

@[simp] theorem mapCoefficients_single (f : F →+* E) (a : A) (c : F) :
    mapCoefficients f (Finsupp.single a c) = Finsupp.single a (f c) := by
  change MonoidAlgebra.liftNC _ _ (Finsupp.single a c) = _
  rw [MonoidAlgebra.liftNC_single]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

/-- This ring homomorphism really acts pointwise on the coefficients. -/
@[simp] theorem mapCoefficients_apply (f : F →+* E)
    (v : MonoidAlgebra F A) (a : A) :
    mapCoefficients f v a = f (v a) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
      rw [map_add]
      change mapCoefficients f v a + mapCoefficients f w a = f (v a + w a)
      rw [hv, hw, map_add]
  | single b c =>
      by_cases h : b = a
      · simp [mapCoefficients_single, Finsupp.single_apply, h]
      · simp [mapCoefficients_single, Finsupp.single_apply, h]

@[simp] theorem mapCoefficients_basis (f : F →+* E) (a : A) :
    mapCoefficients f (GroupAlgebra.basis a) = GroupAlgebra.basis a := by
  simp [GroupAlgebra.basis]

theorem mapCoefficients_comp (f : F →+* E) (g : E →+* L)
    (v : MonoidAlgebra F A) :
    mapCoefficients g (mapCoefficients f v) = mapCoefficients (g.comp f) v := by
  ext a
  simp

theorem mapCoefficients_id (v : MonoidAlgebra F A) :
    mapCoefficients (RingHom.id F) v = v := by
  ext a
  simp

section Covariance

variable {D : Type*} [Group D] [Fintype D]

/-- Reindexing the factors of one interpolation coefficient. -/
theorem coefficient_transport (rho : D →* (F ≃+* F)) (gamma : D → F)
    (hgamma : ∀ g h, rho g (gamma h) = gamma (g * h))
    (g h : D) (t : F) :
    rho g (UnitWitness.coefficient gamma t h) =
      UnitWitness.coefficient gamma (rho g t) (g * h) := by
  classical
  unfold UnitWitness.coefficient
  rw [map_prod]
  apply Finset.prod_bij (fun k _ => g * k)
  · intro k hk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    exact fun heq => hk (mul_left_cancel heq)
  · intro k _ l _ hkl
    exact mul_left_cancel hkl
  · intro k hk
    refine ⟨g⁻¹ * k, ?_, by simp⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    intro heq
    apply hk
    calc
      k = g * (g⁻¹ * k) := by simp
      _ = g * h := by rw [heq]
  · intro k _
    simp only [map_sub, hgamma]

/-- The actual interpolation expression transforms by the inverse group basis
translation when its evaluation parameter is fixed by the field automorphism. -/
theorem resolvent_covariance (q : D →* A) (rho : D →* (F ≃+* F))
    (gamma : D → F) (hgamma : ∀ g h, rho g (gamma h) = gamma (g * h))
    (g : D) (t : F) (ht : rho g t = t) :
    mapCoefficients (rho g).toRingHom (UnitWitness.resolventValue q gamma t) =
      GroupAlgebra.basis (q g)⁻¹ * UnitWitness.resolventValue q gamma t := by
  classical
  unfold UnitWitness.resolventValue
  rw [map_sum, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  rw [mapCoefficients_single]
  change Finsupp.single (q h) (rho g (UnitWitness.coefficient gamma t h)) = _
  rw [coefficient_transport rho gamma hgamma g h t, ht]
  simp [GroupAlgebra.basis, MonoidAlgebra.single_mul_single, map_mul, mul_assoc]

/-- Every natural integer is fixed, so the covariance holds at every parameter
visited by the already formalized bounded unit search. -/
theorem resolvent_nat_covariance (q : D →* A) (rho : D →* (F ≃+* F))
    (gamma : D → F) (hgamma : ∀ g h, rho g (gamma h) = gamma (g * h))
    (g : D) (t : ℕ) :
    mapCoefficients (rho g).toRingHom (UnitWitness.resolventValue q gamma (t : F)) =
      GroupAlgebra.basis (q g)⁻¹ * UnitWitness.resolventValue q gamma (t : F) :=
  resolvent_covariance q rho gamma hgamma g (t : F) (by simp)

end Covariance

end

end Paper1.ResolventTransport

