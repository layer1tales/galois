import Mathlib

/-!
# Integer bounds and conductor arithmetic for Paper II

These universal statements check the numerical implications used in the minimum
generator bound, the exact local truncation exponent, and the conductor difference
formula. The number-theoretic inputs (inertia, conductor--discriminant, and the
existence of a local maximal order) are not assumed silently or asserted here.
-/

namespace Paper2.Arithmetic

open scoped BigOperators

/-- The elementary exponential inequality underlying the sharp half-degree bound. -/
theorem two_mul_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      by_cases hk : k = 0
      · subst k; norm_num
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        rw [pow_succ]
        nlinarith

/-- A prime-power valuation costs at least twice its size in the factor degree. -/
theorem twice_exponent_le {p k m : ℕ} (hp : 2 ≤ p) (hm : 0 < m)
    (hdiv : p ^ k ∣ m) : 2 * k ≤ m := by
  calc
    2 * k ≤ 2 ^ k := two_mul_le_two_pow k
    _ ≤ p ^ k := Nat.pow_le_pow_left hp k
    _ ≤ m := Nat.le_of_dvd hm hdiv

/-- The exact local valuation is bounded by the integer half-degree. -/
theorem padicVal_le_half {p m : ℕ} (hp : 2 ≤ p) (hm : 0 < m) :
    padicValNat p m ≤ m / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  simpa [Nat.mul_comm] using
    twice_exponent_le hp hm (pow_padicValNat_dvd (p := p) (n := m))

/-- Summing local valuation bounds yields the half-total-degree estimate. -/
theorem sum_padicVal_le_half_sum {ι : Type*} (s : Finset ι) (degree : ι → ℕ)
    {p : ℕ} (hp : 2 ≤ p) (positive : ∀ i ∈ s, 0 < degree i) :
    (∑ i ∈ s, padicValNat p (degree i)) ≤ (∑ i ∈ s, degree i) / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simpa [Nat.mul_comm] using
    twice_exponent_le hp (positive i hi) (pow_padicValNat_dvd (p := p) (n := degree i))

/-- Once the paper's group-theoretic rank inequality is established, this is its
arithmetic consequence. The rank inequality is an explicit hypothesis. -/
theorem generator_count_bound {ι : Type*} (s : Finset ι) (degree : ι → ℕ)
    {p d : ℕ} (hp : 2 ≤ p) (positive : ∀ i ∈ s, 0 < degree i)
    (rankBound : d ≤ ∑ i ∈ s, padicValNat p (degree i)) :
    d ≤ (∑ i ∈ s, degree i) / 2 :=
  rankBound.trans (sum_padicVal_le_half_sum s degree hp positive)

/-- Strict truncation beyond the exact floor logarithm; no floating log is used. -/
theorem exact_truncation_bound {p N : ℕ} (hp : 2 ≤ p) :
    N < p ^ (1 + Nat.log p N) := by
  simpa [Nat.add_comm] using Nat.lt_pow_succ_log_self (by omega : 1 < p) N

/-- Truncation preserves every valuation at most the known norm bound. -/
theorem valuation_unchanged_by_truncation {p N v : ℕ} (hp : 2 ≤ p)
    (hv : p ^ v ≤ N) :
    min v (1 + Nat.log p N) = v := by
  have hvlog : v ≤ Nat.log p N := Nat.le_log_of_pow_le (by omega) hv
  exact Nat.min_eq_left (by omega)

/-- Weighted discriminant sum, with the zeroth character level omitted. -/
def discriminantSum (ell : ℕ) (c : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ u ∈ Finset.range r, (ell ^ (u + 1) - ell ^ u) * c (u + 1)

/-- Adjacent cyclic levels differ by the faithful-character contribution. -/
theorem discriminantSum_succ (ell : ℕ) (c : ℕ → ℕ) (r : ℕ) :
    discriminantSum ell c (r + 1) = discriminantSum ell c r +
      (ell ^ (r + 1) - ell ^ r) * c (r + 1) := by
  simp only [discriminantSum, Finset.sum_range_succ]

/-- The faithful-character count is positive for every prime-power step. -/
theorem faithful_count_pos {ell : ℕ} (h : 2 ≤ ell) (r : ℕ) :
    0 < ell ^ (r + 1) - ell ^ r := by
  apply Nat.sub_pos_of_lt
  exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self r)

/-- Exact recovery of the final conductor exponent from adjacent sums. This
proves the arithmetic implication, not the number-field discriminant formula. -/
theorem conductor_difference {ell : ℕ} (h : 2 ≤ ell) (c : ℕ → ℕ) (r : ℕ) :
    (discriminantSum ell c (r + 1) - discriminantSum ell c r) /
      (ell ^ (r + 1) - ell ^ r) = c (r + 1) := by
  rw [discriminantSum_succ, Nat.add_sub_cancel_left]
  exact Nat.mul_div_right _ (faithful_count_pos h r)

/-- A strictly decreasing natural potential bounds the number of strict local
order enlargements, once the discriminant/index potential is supplied. -/
theorem decreasing_potential_bound (potential : ℕ → ℕ) (steps : ℕ)
    (decrease : ∀ i < steps, potential (i + 1) < potential i) :
    steps ≤ potential 0 := by
  have h : ∀ i ≤ steps, potential i + i ≤ potential 0 := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        have hi' : i ≤ steps := by omega
        have hind := ih hi'
        have hstep := decrease i (by omega)
        omega
  have := h steps le_rfl
  omega

/-- The nonmaximal quadratic example has a strictly larger support envelope. -/
theorem envelope45_has_false_positive : (3 ∣ (45 : ℕ)) ∧ ¬(3 ∣ (5 : ℕ)) := by
  norm_num

/-- The corrected benchmark's exact exponential group order, checked in the kernel. -/
theorem benchmark_order : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num

end Paper2.Arithmetic
