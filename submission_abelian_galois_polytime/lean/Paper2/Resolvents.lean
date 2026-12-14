import Mathlib

/-!
# Finite Lagrange resolvents

This file formalizes the finite-sum and Vandermonde arguments used in the
resolvent lemma of Paper II.  In particular, the translation theorems keep the
character coefficients fixed: they do not assume that a field automorphism
extends while fixing a possibly intersecting coefficient field.

The file also proves polynomial constant descent and integrality from a finite
character exponent.  Constructing the paper's number-field automorphism tables
and quotient presentations, and proving their uniform bit complexity, remain
outside this file's scope.

The `AlgebraAction` section is a separate specialization to an action that is
actually K-linear.  It must not be used to assume that the full Galois group of
one field extends while fixing an intersecting coefficient field.  The finite
translation and scalar-descent sections require no such action or disjointness.
-/

namespace Paper2
namespace Resolvents

open scoped BigOperators

section FiniteMoments

variable {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]

/-- Distinct evaluation points separate every nonzero vector of weights using
one of the powers strictly below the number of points.  This is the transpose
Vandermonde argument, not a hypothesis that a resolvent already exists. -/
theorem exists_nonzero_moment (x w : ι → R) (hx : Function.Injective x)
    (hw : w ≠ 0) :
    ∃ b : Fin (Fintype.card ι), (∑ i : ι, w i * x i ^ (b : ℕ)) ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hzero : (fun i : Fin (Fintype.card ι) => w (e i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i : Fin (Fintype.card ι) => x (e i))
      (hx.comp e.injective)
    intro b
    calc
      (∑ i : Fin (Fintype.card ι), w (e i) * x (e i) ^ (b : ℕ)) =
          ∑ i : ι, w i * x i ^ (b : ℕ) :=
        e.sum_comp (fun i : ι => w i * x i ^ (b : ℕ))
      _ = 0 := hn b
  apply hw
  funext i
  have hi := congrFun hzero (e.symm i)
  simpa using hi

end FiniteMoments

section Translation

variable {G R : Type*} [Group G] [Fintype G] [CommRing R]

/-- The inverse-character weighted finite sum. -/
noncomputable def resolvent (χ : G →* Rˣ) (x : G → R) : R :=
  ∑ g : G, (↑((χ g)⁻¹) : R) * x g

/-- Right translation of the orbit scales its resolvent by the character.
The coefficients are fixed throughout the translation. -/
theorem right_translation (χ : G →* Rˣ) (x : G → R) (h : G) :
    resolvent χ (fun g => x (g * h)) = (χ h : R) * resolvent χ x := by
  classical
  unfold resolvent
  calc
    (∑ g : G, (↑((χ g)⁻¹) : R) * x (g * h)) =
        ∑ g : G, (χ h : R) * ((↑((χ (g * h))⁻¹) : R) * x (g * h)) := by
      apply Finset.sum_congr rfl
      intro g _
      simp [map_mul, mul_inv_rev, mul_assoc]
    _ = (χ h : R) * ∑ g : G, (↑((χ (g * h))⁻¹) : R) * x (g * h) :=
      (Finset.mul_sum _ _ _).symm
    _ = (χ h : R) * ∑ g : G, (↑((χ g)⁻¹) : R) * x g := by
      apply congrArg (fun z : R => (χ h : R) * z)
      simpa only [Equiv.coe_mulRight] using
        Equiv.sum_comp (Equiv.mulRight h)
          (fun g : G => (↑((χ g)⁻¹) : R) * x g)

/-- Left translation obeys the same character covariance, without requiring
the finite group to be abelian. -/
theorem left_translation (χ : G →* Rˣ) (x : G → R) (h : G) :
    resolvent χ (fun g => x (h * g)) = (χ h : R) * resolvent χ x := by
  classical
  unfold resolvent
  calc
    (∑ g : G, (↑((χ g)⁻¹) : R) * x (h * g)) =
        ∑ g : G, (χ h : R) * ((↑((χ (h * g))⁻¹) : R) * x (h * g)) := by
      apply Finset.sum_congr rfl
      intro g _
      simp [map_mul, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]
    _ = (χ h : R) * ∑ g : G, (↑((χ (h * g))⁻¹) : R) * x (h * g) :=
      (Finset.mul_sum _ _ _).symm
    _ = (χ h : R) * ∑ g : G, (↑((χ g)⁻¹) : R) * x g := by
      apply congrArg (fun z : R => (χ h : R) * z)
      simpa only [Equiv.coe_mulLeft] using
        Equiv.sum_comp (Equiv.mulLeft h)
          (fun g : G => (↑((χ g)⁻¹) : R) * x g)

/-- A character exponent kills the covariance factor after taking that power. -/
theorem right_translation_pow (χ : G →* Rˣ) (x : G → R) (q : ℕ)
    (hq : ∀ g : G, χ g ^ q = 1) (h : G) :
    resolvent χ (fun g => x (g * h)) ^ q = resolvent χ x ^ q := by
  rw [right_translation, mul_pow]
  have hh : (χ h : R) ^ q = 1 := by
    simpa using congrArg (fun u : Rˣ => (u : R)) (hq h)
  rw [hh, one_mul]

end Translation

section Nonvanishing

variable {G R : Type*} [Group G] [Fintype G] [CommRing R] [IsDomain R]

/-- A power resolvent is nonzero for some exponent smaller than the orbit size. -/
theorem exists_nonzero_power_resolvent (χ : G →* Rˣ) (x : G → R)
    (hx : Function.Injective x) :
    ∃ b : ℕ, b < Fintype.card G ∧ resolvent χ (fun g => x g ^ b) ≠ 0 := by
  have hw : (fun g : G => (↑((χ g)⁻¹) : R)) ≠ 0 := by
    intro hz
    have he := congrFun hz (1 : G)
    simp at he
  obtain ⟨b, hb⟩ := exists_nonzero_moment x
    (fun g : G => (↑((χ g)⁻¹) : R)) hx hw
  exact ⟨b, b.isLt, by simpa [resolvent] using hb⟩

/-- The zero-th resolvent vanishes for a nontrivial character. -/
theorem zeroth_resolvent_eq_zero (χ : G →* Rˣ)
    (hχ : ∃ h : G, χ h ≠ 1) :
    resolvent χ (fun _ : G => (1 : R)) = 0 := by
  obtain ⟨h, hh⟩ := hχ
  have hc : (χ h : R) ≠ 1 := by
    intro hc
    apply hh
    exact Units.ext hc
  have he := (right_translation χ (fun _ : G => (1 : R)) h).symm
  by_contra hz
  exact hc ((mul_eq_right₀ hz).mp he)

/-- For a nontrivial character the nonzero power can be chosen positive. -/
theorem exists_positive_nonzero_power_resolvent (χ : G →* Rˣ) (x : G → R)
    (hx : Function.Injective x) (hχ : ∃ h : G, χ h ≠ 1) :
    ∃ b : ℕ, 0 < b ∧ b < Fintype.card G ∧ resolvent χ (fun g => x g ^ b) ≠ 0 := by
  obtain ⟨b, hb, hnonzero⟩ := exists_nonzero_power_resolvent χ x hx
  refine ⟨b, ?_, hb, hnonzero⟩
  by_contra hn
  have hb0 : b = 0 := Nat.eq_zero_of_not_pos hn
  apply hnonzero
  simpa [hb0] using zeroth_resolvent_eq_zero χ hχ

/-- Both nonvanishing and constancy of the q-th power on all translated orbits
follow from the finite character and distinct-root hypotheses. -/
theorem exists_nonzero_orbit_constant_power (χ : G →* Rˣ) (x : G → R)
    (hx : Function.Injective x) (q : ℕ) (hq : ∀ g : G, χ g ^ q = 1) :
    ∃ b : ℕ, b < Fintype.card G ∧
      resolvent χ (fun g => x g ^ b) ^ q ≠ 0 ∧
      ∀ h : G, resolvent χ (fun g => x (g * h) ^ b) ^ q =
        resolvent χ (fun g => x g ^ b) ^ q := by
  obtain ⟨b, hb, hnonzero⟩ := exists_nonzero_power_resolvent χ x hx
  refine ⟨b, hb, pow_ne_zero q hnonzero, ?_⟩
  intro h
  exact right_translation_pow χ (fun g => x g ^ b) q hq h

end Nonvanishing

section AlgebraAction

variable {G K A : Type*} [Group G] [Fintype G]
variable [CommRing K] [CommRing A] [Algebra K A]

/-- Transport a coefficient-field character to the ambient algebra's units. -/
def scalarCharacter (χ : G →* Kˣ) : G →* Aˣ :=
  (Units.map (algebraMap K A).toMonoidHom).comp χ

/-- The Lagrange resolvent of an element under a finite algebra-automorphism action. -/
noncomputable def actionResolvent (χ : G →* Kˣ) (ρ : G →* (A ≃ₐ[K] A))
    (a : A) : A :=
  resolvent (scalarCharacter (A := A) χ) (fun g => ρ g a)

theorem actionResolvent_eq_sum (χ : G →* Kˣ) (ρ : G →* (A ≃ₐ[K] A)) (a : A) :
    actionResolvent χ ρ a =
      ∑ g : G, algebraMap K A (↑((χ g)⁻¹) : K) * ρ g a := by
  rfl

/-- Genuine covariance under the algebra automorphisms.  Fixing the coefficient
ring is supplied by `AlgEquiv`, rather than postulated as the conclusion. -/
theorem action_covariance (χ : G →* Kˣ) (ρ : G →* (A ≃ₐ[K] A))
    (a : A) (h : G) :
    ρ h (actionResolvent χ ρ a) =
      algebraMap K A (χ h : K) * actionResolvent χ ρ a := by
  calc
    ρ h (actionResolvent χ ρ a) =
        resolvent (scalarCharacter (A := A) χ) (fun g => ρ (h * g) a) := by
      simp [actionResolvent, resolvent, scalarCharacter, map_sum, map_mul,
        AlgEquiv.mul_apply, AlgEquiv.commutes]
    _ = ((scalarCharacter (A := A) χ) h : A) * actionResolvent χ ρ a :=
      left_translation (scalarCharacter (A := A) χ) (fun g => ρ g a) h
    _ = algebraMap K A (χ h : K) * actionResolvent χ ρ a := by rfl

/-- If the character is killed by q, the q-th power is fixed by the action. -/
theorem action_power_invariant (χ : G →* Kˣ) (ρ : G →* (A ≃ₐ[K] A))
    (a : A) (q : ℕ) (hq : ∀ g : G, χ g ^ q = 1) (h : G) :
    ρ h (actionResolvent χ ρ a ^ q) = actionResolvent χ ρ a ^ q := by
  rw [map_pow, action_covariance, mul_pow]
  have hk : (χ h : K) ^ q = 1 := by
    simpa using congrArg (fun u : Kˣ => (u : K)) (hq h)
  have ha : (algebraMap K A (χ h : K)) ^ q = 1 := by
    simpa only [map_pow, map_one] using congrArg (algebraMap K A) hk
  rw [ha, one_mul]

/-- On a distinct orbit in an integral domain, one of the first |G| power
resolvents has a nonzero q-th power fixed by every action automorphism. -/
theorem exists_nonzero_invariant_action_power [IsDomain A]
    (χ : G →* Kˣ) (ρ : G →* (A ≃ₐ[K] A)) (a : A)
    (ha : Function.Injective (fun g : G => ρ g a))
    (q : ℕ) (hq : ∀ g : G, χ g ^ q = 1) :
    ∃ b : ℕ, b < Fintype.card G ∧ actionResolvent χ ρ (a ^ b) ^ q ≠ 0 ∧
      ∀ h : G, ρ h (actionResolvent χ ρ (a ^ b) ^ q) =
        actionResolvent χ ρ (a ^ b) ^ q := by
  obtain ⟨b, hb, hnonzero⟩ := exists_nonzero_power_resolvent
    (scalarCharacter (A := A) χ) (fun g => ρ g a) ha
  have hu : actionResolvent χ ρ (a ^ b) ≠ 0 := by
    simpa [actionResolvent, map_pow] using hnonzero
  exact ⟨b, hb, pow_ne_zero q hu, fun h => action_power_invariant χ ρ (a ^ b) q hq h⟩

end AlgebraAction

section PolynomialValues

variable {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]

/-- A polynomial of degree below the number of distinct evaluation points is
constant when its values there are constant.  No irreducibility is required. -/
theorem polynomial_eq_constant_of_values (p : Polynomial R) (x : ι → R)
    (hx : Function.Injective x) (β : R) (hp : p.natDegree < Fintype.card ι)
    (hvalues : ∀ i : ι, p.eval (x i) = β) : p = Polynomial.C β := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (p - Polynomial.C β) hx
  · intro i
    simp [hvalues i]
  · have hbound : (p - Polynomial.C β).natDegree ≤ p.natDegree := by
      simp
    exact lt_of_le_of_lt hbound hp

end PolynomialValues

section ScalarDescent

variable {ι K L : Type*} [Fintype ι] [Field K] [Field L] [Algebra K L]

/-- Constancy detected in an extension field descends to the polynomial's
coefficient field.  In particular, the common value belongs to that field.
There is no linear-disjointness hypothesis. -/
theorem polynomial_constant_scalar_descent (p : Polynomial K) (x : ι → L)
    (hx : Function.Injective x) (β : L) (hp : p.natDegree < Fintype.card ι)
    (hvalues : ∀ i : ι, p.eval₂ (algebraMap K L) (x i) = β) :
    p = Polynomial.C (p.coeff 0) ∧ algebraMap K L (p.coeff 0) = β := by
  have hmapped : p.map (algebraMap K L) = Polynomial.C β := by
    apply polynomial_eq_constant_of_values (p.map (algebraMap K L)) x hx β
    · exact lt_of_le_of_lt Polynomial.natDegree_map_le hp
    · intro i
      simpa only [Polynomial.eval_map] using hvalues i
  have hconstant : algebraMap K L (p.coeff 0) = β := by
    have hc := congrArg (fun r : Polynomial L => r.coeff 0) hmapped
    simpa using hc
  constructor
  · apply Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective
    simpa only [Polynomial.map_C, hconstant] using hmapped
  · exact hconstant

end ScalarDescent

section ResolventDescent

variable {G K L : Type*} [Group G] [Fintype G]
variable [Field K] [Field L] [Algebra K L]

/-- A short polynomial representing a nonzero character-power resolvent on
the full orbit is a nonzero constant in its own coefficient field.  The
evaluation hypothesis is the interface to a polynomial-remainder computation. -/
theorem resolvent_power_polynomial_descent (χ : G →* Lˣ) (x : G → L)
    (hx : Function.Injective x) (b q : ℕ) (hq : ∀ g : G, χ g ^ q = 1)
    (p : Polynomial K) (hp : p.natDegree < Fintype.card G)
    (hvalues : ∀ h : G, p.eval₂ (algebraMap K L) (x h) =
      resolvent χ (fun g => x (g * h) ^ b) ^ q)
    (hnonzero : resolvent χ (fun g => x g ^ b) ≠ 0) :
    p = Polynomial.C (p.coeff 0) ∧ p.coeff 0 ≠ 0 ∧
      algebraMap K L (p.coeff 0) = resolvent χ (fun g => x g ^ b) ^ q := by
  have hconstant := polynomial_constant_scalar_descent p x hx
    (resolvent χ (fun g => x g ^ b) ^ q) hp (fun h => by
      rw [hvalues h]
      exact right_translation_pow χ (fun g => x g ^ b) q hq h)
  refine ⟨hconstant.1, ?_, hconstant.2⟩
  intro hz
  have hbad : resolvent χ (fun g => x g ^ b) ^ q = 0 := by
    simpa [hz] using hconstant.2.symm
  exact pow_ne_zero q hnonzero hbad

end ResolventDescent

section Integrality

variable {G B A : Type*} [Group G] [Fintype G]
variable [CommRing B] [CommRing A] [Algebra B A]

omit [Fintype G] in
/-- A finite-order unit is integral over the base ring, as is its inverse. -/
theorem character_inverse_isIntegral (χ : G →* Aˣ) (q : ℕ) (hqpos : 0 < q)
    (hq : ∀ g : G, χ g ^ q = 1) (g : G) :
    IsIntegral B (↑((χ g)⁻¹) : A) := by
  apply IsIntegral.of_pow hqpos
  have hu : ((χ g)⁻¹) ^ q = 1 := by
    rw [inv_pow, hq g, inv_one]
  have ha : (↑((χ g)⁻¹) : A) ^ q = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : Aˣ => (u : A)) hu
  rw [ha]
  exact isIntegral_one

/-- Integral orbit values and a finite character exponent imply an integral
resolvent; integrality of the character coefficients is proved above. -/
theorem resolvent_isIntegral (χ : G →* Aˣ) (x : G → A) (q : ℕ) (hqpos : 0 < q)
    (hq : ∀ g : G, χ g ^ q = 1) (hx : ∀ g : G, IsIntegral B (x g)) :
    IsIntegral B (resolvent χ x) := by
  classical
  unfold resolvent
  apply IsIntegral.sum
  intro g _
  exact (character_inverse_isIntegral (B := B) χ q hqpos hq g).mul (hx g)

/-- Every natural power of an integral finite-character resolvent is integral. -/
theorem resolvent_power_isIntegral (χ : G →* Aˣ) (x : G → A)
    (q m : ℕ) (hqpos : 0 < q) (hq : ∀ g : G, χ g ^ q = 1)
    (hx : ∀ g : G, IsIntegral B (x g)) :
    IsIntegral B (resolvent χ x ^ m) :=
  (resolvent_isIntegral χ x q hqpos hq hx).pow m

end Integrality

end Resolvents
end Paper2
