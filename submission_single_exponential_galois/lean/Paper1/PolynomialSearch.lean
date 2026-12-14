import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# The finite nonvanishing search used for the group-algebra unit

Over any characteristic-zero field, a nonzero polynomial of degree at most d
cannot vanish at all integers 1,...,d+1. This proves the finite-search step once
the determinant polynomial and its degree/nonvanishing bounds are supplied.
The determinant construction itself is not asserted by these theorems.
-/

namespace Paper1.PolynomialSearch

open Polynomial

variable {F : Type*} [Field F] [CharZero F]

theorem exists_small_positive_nonroot (p : F[X]) (hp : p ≠ 0) (d : ℕ)
    (hdegree : p.natDegree ≤ d) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ d + 1 ∧ p.eval (t : F) ≠ 0 := by
  by_contra h
  push_neg at h
  apply hp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (f := fun i : Fin (d + 1) => ((i.val + 1 : ℕ) : F))
  · intro i j hij
    apply Fin.ext
    have hnat : i.val + 1 = j.val + 1 := Nat.cast_injective hij
    omega
  · intro i
    exact h (i.val + 1) (by omega) (by omega)
  · simpa using Nat.lt_succ_of_le hdegree

/-- The exact search length appearing in Section 6.2. -/
theorem exists_unit_search_parameter (p : F[X]) (hp : p ≠ 0) (e d : ℕ)
    (hdegree : p.natDegree ≤ e * (d - 1)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ e * (d - 1) + 1 ∧ p.eval (t : F) ≠ 0 :=
  exists_small_positive_nonroot p hp (e * (d - 1)) hdegree

omit [CharZero F] in
/-- Nonzero evaluation gives nonvanishing before the finite search. -/
theorem nonzero_of_nonzero_evaluation (p : F[X]) (x : F) (hx : p.eval x ≠ 0) :
    p ≠ 0 := by
  intro hp
  simp [hp] at hx

end Paper1.PolynomialSearch
