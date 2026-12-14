import Mathlib.Tactic
import Paper1.HeightBudget

/-!
# Universal scalar inequalities for Paper I

The statements in this module are inequalities for arbitrary natural
parameters, not finite tests. They formalize the estimate
`12 * m ^ 6 ≤ 6 ^ m` for `m ≥ 9`, the local retirement bound
`2 * (m * d) ≤ 2 ^ (m * B)`, and the R3 and two-block potential estimates.

Identifying `d` with the order of the constructed group and `m * B` with a
disjoint set of input roots belongs to the structural part of the paper.
-/

namespace Paper1.ScalarBounds

/-- The polynomial term grows by a factor at most six at each successor
once the parameter is at least three. -/
theorem sixth_power_successor_bound (m : Nat) (hm : 3 ≤ m) :
    (m + 1) ^ 6 ≤ 6 * m ^ 6 := by
  have hscaled : 3 * (m + 1) ≤ 4 * m := by omega
  have hpow := Nat.pow_le_pow_left hscaled 6
  norm_num [mul_pow] at hpow
  omega

/-- The uniform single-exponential degree estimate, for every `m ≥ 9`. -/
theorem twelve_mul_pow_six_le_six_pow (m : Nat) (hm : 9 ≤ m) :
    12 * m ^ 6 ≤ 6 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hnext := sixth_power_successor_bound m (by omega)
    calc
      12 * (m + 1) ^ 6 ≤ 12 * (6 * m ^ 6) :=
        Nat.mul_le_mul_left 12 hnext
      _ = 6 * (12 * m ^ 6) := by ring
      _ ≤ 6 * (6 ^ m) := Nat.mul_le_mul_left 6 ih
      _ = 6 ^ (m + 1) := by rw [pow_succ]; ring

/-- A square estimate sufficient to avoid real logarithms in the local
retirement multiplier proof. -/
theorem twice_square_le_two_pow (m : Nat) (hm : 9 ≤ m) :
    2 * m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmul : 3 * m ≤ m * m :=
      Nat.mul_le_mul_right m (by omega)
    have hnext : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc
      2 * (m + 1) ^ 2 ≤ 2 * (2 * m ^ 2) :=
        Nat.mul_le_mul_left 2 hnext
      _ ≤ 2 * (2 ^ m) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ]; ring

/-- Extending the square estimate to every positive integer exponent. -/
theorem two_mul_self_mul_pow_le (m B : Nat) (hm : 9 ≤ m) (hB : 1 ≤ B) :
    2 * m * m ^ B ≤ 2 ^ (m * B) := by
  have hbase := twice_square_le_two_pow m hm
  have hmul : 3 * m ≤ m * m :=
    Nat.mul_le_mul_right m (by omega)
  have hmexp : m ≤ 2 ^ m := by nlinarith
  induction B, hB using Nat.le_induction with
  | base => simpa [pow_two, Nat.mul_assoc] using hbase
  | succ B hB ih =>
    calc
      2 * m * m ^ (B + 1) = (2 * m * m ^ B) * m := by
        rw [pow_succ]
        ring
      _ ≤ (2 ^ (m * B)) * (2 ^ m) := Nat.mul_le_mul ih hmexp
      _ = 2 ^ (m * (B + 1)) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]

/-- The actual local root-charge estimate from the manuscript, expressed
with natural powers rather than logarithms. No positivity of `d` is needed
for this inequality itself. -/
theorem retirement_multiplier_of_constituent_bound (m B d : Nat)
    (hm : 9 ≤ m) (hB : 1 ≤ B) (hd : d ≤ m ^ B) :
    2 * (m * d) ≤ 2 ^ (m * B) := by
  calc
    2 * (m * d) = (2 * m) * d := by ring
    _ ≤ (2 * m) * m ^ B := Nat.mul_le_mul_left (2 * m) hd
    _ ≤ 2 ^ (m * B) := two_mul_self_mul_pow_le m B hm hB

/-- The older merged-size condition remains a special case. The strengthened
manuscript uses the preceding bound for arbitrary positive merged size B. -/
theorem retirement_multiplier_le_two_pow (m B d : Nat)
    (hm : 9 ≤ m) (hB : 1 ≤ B) (hBupper : B ≤ m - 2)
    (hd : d ≤ B ^ B) :
    2 * (m * d) ≤ 2 ^ (m * B) := by
  have hBm : B ≤ m := by omega
  have hd' : d ≤ m ^ B :=
    Nat.le_trans hd (Nat.pow_le_pow_left hBm B)
  calc
    2 * (m * d) = (2 * m) * d := by ring
    _ ≤ (2 * m) * m ^ B := Nat.mul_le_mul_left (2 * m) hd'
    _ ≤ 2 ^ (m * B) := two_mul_self_mul_pow_le m B hm hB

/-- The numerical class parameters used by the height-budget module. -/
def retirementClass (m B d : Nat) : HeightBudget.ClassData :=
  ⟨m * d, m * B⟩

theorem retirementClass_local_bound (m B d : Nat)
    (hm : 9 ≤ m) (hB : 1 ≤ B) (hBupper : B ≤ m - 2)
    (hd : d ≤ B ^ B) :
    2 * (retirementClass m B d).scale ≤
      2 ^ (retirementClass m B d).charge := by
  exact retirement_multiplier_le_two_pow m B d hm hB hBupper hd

theorem retirementClass_positive (m B d : Nat)
    (hm : 9 ≤ m) (hd : 1 ≤ d) :
    1 ≤ (retirementClass m B d).scale := by
  change 1 ≤ m * d
  exact Nat.le_trans (by decide : 1 ≤ 9)
    (Nat.le_trans hm (by simpa using Nat.mul_le_mul_left m hd))

/-- Root-count data for a strengthened retirement class. Its merged size is
unrestricted; the group-order bound comes from the constituent fiber degrees. -/
theorem retirementClass_constituent_bound (m B d : Nat)
    (hm : 9 ≤ m) (hB : 1 ≤ B) (hd : d ≤ m ^ B) :
    2 * (retirementClass m B d).scale ≤
      2 ^ (retirementClass m B d).charge := by
  exact retirement_multiplier_of_constituent_bound m B d hm hB hd

/-- The potential function used in the field-degree proof. -/
def potential (x : Nat) : Nat := 3 * (x + 1)

theorem six_mul_le_three_pow (m : Nat) (hm : 3 ≤ m) :
    6 * m ≤ 3 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc
      6 * (m + 1) ≤ 3 * (6 * m) := by omega
      _ ≤ 3 * (3 ^ m) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 1) := by rw [pow_succ]; ring

/-- The R3 potential inequality for every permitted pair of parameters.
The proof also works at `b = 0`; no positivity hypothesis is needed here. -/
theorem retirement_potential_bound (m b : Nat)
    (hm : 9 ≤ m) (hb : b ≤ m - 2) :
    2 * b ^ b * potential (m * b) ≤ potential b ^ m := by
  have hpsi : potential (m * b) ≤ 3 * m * (b + 1) := by
    unfold potential
    nlinarith
  have hpow : b ^ b * (b + 1) ≤ (b + 1) ^ m := by
    calc
      b ^ b * (b + 1) ≤ (b + 1) ^ b * (b + 1) :=
        Nat.mul_le_mul_right (b + 1)
          (Nat.pow_le_pow_left (by omega : b ≤ b + 1) b)
      _ = (b + 1) ^ (b + 1) := by rw [pow_succ]
      _ ≤ (b + 1) ^ m :=
        Nat.pow_le_pow_right (by omega : 0 < b + 1) (by omega)
  calc
    2 * b ^ b * potential (m * b) ≤
        2 * b ^ b * (3 * m * (b + 1)) :=
      Nat.mul_le_mul_left (2 * b ^ b) hpsi
    _ = (6 * m) * (b ^ b * (b + 1)) := by ring
    _ ≤ (3 ^ m) * ((b + 1) ^ m) :=
      Nat.mul_le_mul (six_mul_le_three_pow m (by omega)) hpow
    _ = potential b ^ m := by simp [potential, mul_pow]

/-- The two-block degree budget, for every `m ≥ 9` and `1 ≤ b ≤ m - 2`.
This is the universal scalar inequality used to control the two-block
composita; constructing and identifying those fields is outside this module. -/
theorem two_block_potential_bound (m b : Nat)
    (hm : 9 ≤ m) (hb : 1 ≤ b) (hbupper : b ≤ m - 2) :
    2 * m ^ 2 * b ^ (2 * b) * potential (m * b) ≤ 6 ^ (m * b) := by
  have hbm : b ≤ m := by omega
  have hmone : 1 ≤ m := by omega
  have hmb : m * b ≤ m * m := Nat.mul_le_mul_left m hbm
  have hmmsq : 1 ≤ m * m := by simpa using Nat.mul_le_mul hmone hmone
  have hpsi : potential (m * b) ≤ 6 * m ^ 2 := by
    unfold potential
    nlinarith
  have hpow : b ^ (2 * b) ≤ m ^ (2 * b) :=
    Nat.pow_le_pow_left hbm (2 * b)
  have htwelve : 12 ≤ 12 ^ b := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 12) hb
  have hexp : 2 * b + 4 ≤ 6 * b := by omega
  have hmexp : m ^ (2 * b + 4) ≤ m ^ (6 * b) :=
    Nat.pow_le_pow_right (by omega : 0 < m) hexp
  calc
    2 * m ^ 2 * b ^ (2 * b) * potential (m * b) ≤
        2 * m ^ 2 * m ^ (2 * b) * (6 * m ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (2 * m ^ 2) hpow) hpsi
    _ = 12 * m ^ (2 * b + 4) := by rw [pow_add]; ring
    _ ≤ (12 ^ b) * (m ^ (6 * b)) := Nat.mul_le_mul htwelve hmexp
    _ = (12 * m ^ 6) ^ b := by simp [mul_pow, pow_mul]
    _ ≤ (6 ^ m) ^ b :=
      Nat.pow_le_pow_left (twelve_mul_pow_six_le_six_pow m hm) b
    _ = 6 ^ (m * b) := by rw [Nat.pow_mul]

end Paper1.ScalarBounds
