import Mathlib

/-!
# Elementary dyadic lifting for the auxiliary-prime bound

This module verifies the size and reduced-residue properties of the lifted
classes used in Paper II. It does not formalize Linnik's theorem, primality
search, the bound on the number of prime divisors, or the complete scan cost.
-/

namespace Paper2.PrimeLifting

/-- Number of odd lifted classes: for positive `B`, the first power of two above it. -/
def liftCount (B : ℕ) : ℕ := 2 ^ (1 + Nat.log 2 B)

/-- The chosen number of odd classes is strictly larger than the bad-prime budget. -/
theorem budget_lt_liftCount (B : ℕ) : B < liftCount B := by
  simpa [liftCount, Nat.add_comm] using
    Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) B

/-- The number of classes grows by at most a factor of two for positive budgets. -/
theorem liftCount_le_twice {B : ℕ} (hB : 0 < B) : liftCount B ≤ 2 * B := by
  have h := Nat.pow_log_le_self 2 (Nat.ne_of_gt hB)
  simp only [liftCount, pow_add, pow_one]
  exact Nat.mul_le_mul_left 2 h

/-- Doubling the class count gives a dyadic modulus between `2B` and `4B`. -/
theorem dyadic_modulus_bounds {B : ℕ} (hB : 0 < B) :
    2 * B < 2 * liftCount B ∧ 2 * liftCount B ≤ 4 * B := by
  have hlo := budget_lt_liftCount B
  have hhi := liftCount_le_twice hB
  constructor <;> omega

/-- Every odd index in the selected half of a dyadic interval is a valid lift. -/
theorem odd_index_lt_modulus {N t : ℕ} (ht : t < N) : 2 * t + 1 < 2 * N := by
  omega

/-- A lifted representative lies below the product modulus. -/
theorem lift_lt_modulus {u m j s : ℕ} (hu : u < m) (hj : j < s) :
    u + j * m < m * s := by
  calc
    u + j * m < m + j * m := Nat.add_lt_add_right hu _
    _ = (j + 1) * m := by ring
    _ ≤ s * m := Nat.mul_le_mul_right m (by omega)
    _ = m * s := Nat.mul_comm _ _

/-- Distinct valid lifts represent distinct residue classes modulo the product. -/
theorem lift_residue_injective {u m s : ℕ} (hm : 0 < m) (hu : u < m) :
    Function.Injective (fun j : Fin s => (u + j.val * m) % (m * s)) := by
  intro j k h
  dsimp only at h
  rw [Nat.mod_eq_of_lt (lift_lt_modulus hu j.isLt),
      Nat.mod_eq_of_lt (lift_lt_modulus hu k.isLt)] at h
  apply Fin.ext
  exact Nat.mul_right_cancel hm (Nat.add_left_cancel h)

/-- Odd-primary lifted representatives, with only the odd lift indices retained. -/
def oddPrimaryResidue (ell t : ℕ) : ℕ := ell + 1 + (2 * t + 1) * ell ^ 2

/-- A lifted representative is coprime to the original odd-primary base. -/
theorem oddPrimary_coprime_base (ell t : ℕ) :
    Nat.Coprime (oddPrimaryResidue ell t) ell := by
  have h : Nat.Coprime ((ell + 1) + ((2 * t + 1) * ell) * ell) ell := by
    exact (Nat.coprime_add_mul_right_left (ell + 1) ell
      ((2 * t + 1) * ell)).2 (by simp)
  simpa [oddPrimaryResidue, pow_two, Nat.mul_assoc] using h

/-- Odd lift indices give odd representatives when the original prime is odd. -/
theorem oddPrimary_odd {ell : ℕ} (hell : Odd ell) (t : ℕ) :
    Odd (oddPrimaryResidue ell t) := by
  apply Nat.odd_iff.mpr
  have h := Nat.odd_iff.mp hell
  simp [oddPrimaryResidue, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h]

/-- These classes are reduced modulo `ell^2` times any dyadic factor. -/
theorem oddPrimary_reduced {ell : ℕ} (hell : Odd ell) (t k : ℕ) :
    Nat.Coprime (oddPrimaryResidue ell t) (ell ^ 2 * 2 ^ k) := by
  exact ((oddPrimary_coprime_base ell t).pow_right 2).mul_right
    ((oddPrimary_odd hell t).coprime_two_right.pow_right k)

/-- At the binary prime every class `5 + 8j` is odd. -/
theorem binary_lift_odd (j : ℕ) : Odd (5 + 8 * j) := by
  apply Nat.odd_iff.mpr
  simp [Nat.add_mod, Nat.mul_mod]

/-- Every binary lift is reduced modulo `8` times any dyadic factor. -/
theorem binary_lift_reduced (j k : ℕ) : Nat.Coprime (5 + 8 * j) (8 * 2 ^ k) := by
  have h := (binary_lift_odd j).coprime_two_right
  have h8 : Nat.Coprime (5 + 8 * j) 8 := by simpa using h.pow_right 3
  exact h8.mul_right (h.pow_right k)

/-- An injective candidate family larger than the excluded finite set escapes it.
The analytic theorem supplying candidate primes is not a premise hidden here. -/
theorem exists_candidate_outside {N : ℕ} (bad : Finset ℕ)
    (candidate : Fin N → ℕ) (hinj : Function.Injective candidate)
    (hcard : bad.card < N) : ∃ i, candidate i ∉ bad := by
  by_contra h
  have hsubset : Finset.univ.image candidate ⊆ bad := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    by_contra hi
    exact h ⟨i, hi⟩
  have hle := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin] at hle
  omega

end Paper2.PrimeLifting
