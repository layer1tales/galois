import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Coefficient bounds from a finite list of complex roots

This module proves the elementary-symmetric estimate used in the revised
height lemma directly from polynomial coefficient identities and the complex
triangle inequality. It does not assume a coefficient or height recurrence.

For a list of roots bounded in norm by `R ≥ 0`, every coefficient of
`∏ (X - r)` has norm at most `(1 + R) ^ length`. In particular, root norms
bounded by `2 ^ U` give coefficient norms bounded by
`2 ^ (length * (U + 1))` for every natural-number `U`.

Applying this result to the conjugated relative minimal polynomial requires
the number-field factorization and the conjugate-root bound from the paper;
those identifications are not asserted in this module.
-/

namespace Paper1.CoefficientBounds

open Polynomial

/-- The monic product with the listed complex roots, including repetitions. -/
noncomputable def rootPolynomial : List ℂ → Polynomial ℂ
  | [] => 1
  | r :: rs => (X - C r) * rootPolynomial rs

theorem rootPolynomial_eq_list_prod (rs : List ℂ) :
    rootPolynomial rs = (rs.map fun r => (X - C r : Polynomial ℂ)).prod := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [rootPolynomial, ih]

/-- An elementary-symmetric coefficient estimate valid for every coefficient
index, including indices above the degree. -/
theorem rootPolynomial_coeff_norm_le (rs : List ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hroots : ∀ r ∈ rs, ‖r‖ ≤ R) (k : Nat) :
    ‖(rootPolynomial rs).coeff k‖ ≤ (1 + R) ^ rs.length := by
  induction rs generalizing k with
  | nil =>
    cases k <;> simp [rootPolynomial, Polynomial.coeff_one]
  | cons r rs ih =>
    have hr : ‖r‖ ≤ R := hroots r (by simp)
    have ht : ∀ z ∈ rs, ‖z‖ ≤ R := by
      intro z hz
      exact hroots z (by simp [hz])
    have hM : 0 ≤ (1 + R) ^ rs.length :=
      pow_nonneg (by linarith) _
    cases k with
    | zero =>
      simp only [rootPolynomial, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
        zero_sub, norm_neg, norm_mul, List.length_cons]
      calc
        ‖r‖ * ‖(rootPolynomial rs).coeff 0‖ ≤
            R * (1 + R) ^ rs.length :=
          mul_le_mul hr (ih ht 0) (norm_nonneg _) hR
        _ ≤ (1 + R) * (1 + R) ^ rs.length :=
          mul_le_mul_of_nonneg_right (by linarith) hM
        _ = (1 + R) ^ (rs.length + 1) := by rw [pow_succ]; ring
    | succ k =>
      simp only [rootPolynomial, sub_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, List.length_cons]
      calc
        ‖(rootPolynomial rs).coeff k - r * (rootPolynomial rs).coeff (k + 1)‖ ≤
            ‖(rootPolynomial rs).coeff k‖ +
              ‖r * (rootPolynomial rs).coeff (k + 1)‖ := norm_sub_le _ _
        _ = ‖(rootPolynomial rs).coeff k‖ +
              ‖r‖ * ‖(rootPolynomial rs).coeff (k + 1)‖ := by rw [norm_mul]
        _ ≤ (1 + R) ^ rs.length + R * (1 + R) ^ rs.length :=
          add_le_add (ih ht k)
            (mul_le_mul hr (ih ht (k + 1)) (norm_nonneg _) hR)
        _ = (1 + R) ^ (rs.length + 1) := by rw [pow_succ]; ring

/-- The same estimate written for the literal product of linear factors. -/
theorem list_prod_coeff_norm_le (rs : List ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hroots : ∀ r ∈ rs, ‖r‖ ≤ R) (k : Nat) :
    ‖((rs.map fun r => (X - C r : Polynomial ℂ)).prod).coeff k‖ ≤
      (1 + R) ^ rs.length := by
  rw [← rootPolynomial_eq_list_prod]
  exact rootPolynomial_coeff_norm_le rs R hR hroots k

/-- The dyadic root bound implies the coefficient bound used for an integer
upper bound on logarithmic conjugate heights. -/
theorem rootPolynomial_coeff_norm_le_two_pow (rs : List ℂ) (U : Nat)
    (hroots : ∀ r ∈ rs, ‖r‖ ≤ (2 : ℝ) ^ U) (k : Nat) :
    ‖(rootPolynomial rs).coeff k‖ ≤ (2 : ℝ) ^ (rs.length * (U + 1)) := by
  have htwo : 0 ≤ (2 : ℝ) ^ U := pow_nonneg (by norm_num) _
  have hone : (1 : ℝ) ≤ 2 ^ U := one_le_pow₀ (by norm_num)
  have hbase : 1 + (2 : ℝ) ^ U ≤ (2 : ℝ) ^ (U + 1) := by
    rw [pow_succ]
    linarith
  calc
    ‖(rootPolynomial rs).coeff k‖ ≤ (1 + (2 : ℝ) ^ U) ^ rs.length :=
      rootPolynomial_coeff_norm_le rs ((2 : ℝ) ^ U) htwo hroots k
    _ ≤ ((2 : ℝ) ^ (U + 1)) ^ rs.length :=
      pow_le_pow_left₀ (by positivity) hbase rs.length
    _ = (2 : ℝ) ^ (rs.length * (U + 1)) := by
      rw [← pow_mul, Nat.mul_comm]

theorem list_prod_coeff_norm_le_two_pow (rs : List ℂ) (U : Nat)
    (hroots : ∀ r ∈ rs, ‖r‖ ≤ (2 : ℝ) ^ U) (k : Nat) :
    ‖((rs.map fun r => (X - C r : Polynomial ℂ)).prod).coeff k‖ ≤
      (2 : ℝ) ^ (rs.length * (U + 1)) := by
  rw [← rootPolynomial_eq_list_prod]
  exact rootPolynomial_coeff_norm_le_two_pow rs U hroots k

/-- Transfer the bound to any polynomial together with its explicit
factorization into the indicated linear factors. -/
theorem coeff_norm_le_two_pow_of_factorization (p : Polynomial ℂ)
    (rs : List ℂ) (U : Nat)
    (hfactor : p = (rs.map fun r => (X - C r : Polynomial ℂ)).prod)
    (hroots : ∀ r ∈ rs, ‖r‖ ≤ (2 : ℝ) ^ U) (k : Nat) :
    ‖p.coeff k‖ ≤ (2 : ℝ) ^ (rs.length * (U + 1)) := by
  rw [hfactor]
  exact list_prod_coeff_norm_le_two_pow rs U hroots k

end Paper1.CoefficientBounds
