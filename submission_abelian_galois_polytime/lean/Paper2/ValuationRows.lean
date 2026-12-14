import Mathlib

/-!
# Exact gcd extraction from multiples of one valuation row

The paper's ideal decomposition reduces each active ideal to integer multiples
of a common row. This module proves the additive-group algebra that replaces
those multiples by their gcd, including reduction by a known annihilating
modulus. It does not identify ideal valuations with the Smith entries: that
number-theoretic identification remains outside the formalization.
-/

namespace Paper2.ValuationRows

variable {G : Type*} [AddCommGroup G]

/-- Any integer multiple of a row already in a subgroup remains in the subgroup. -/
theorem scaled_mem_of_dvd (H : AddSubgroup G) (v : G) {d a : ℕ}
    (h : d ∣ a) (hd : (d : ℤ) • v ∈ H) : (a : ℤ) • v ∈ H := by
  obtain ⟨k, rfl⟩ := h
  simpa only [Nat.cast_mul, mul_comm (d : ℤ) (k : ℤ), mul_smul] using
    H.zsmul_mem hd (k : ℤ)

/-- Bézout's identity as an identity of scalar multiples of an actual group element. -/
theorem gcd_row_identity (a b : ℕ) (v : G) :
    (Nat.gcd a b : ℤ) • v =
      Nat.gcdA a b • ((a : ℤ) • v) + Nat.gcdB a b • ((b : ℤ) • v) := by
  rw [Nat.gcd_eq_gcd_ab, add_smul]
  simp only [mul_comm (a : ℤ) (Nat.gcdA a b),
    mul_comm (b : ℤ) (Nat.gcdB a b), mul_smul]

/-- Two multiples of the same row generate exactly their gcd multiple. -/
theorem pair_mem_iff_gcd_mem (H : AddSubgroup G) (a b : ℕ) (v : G) :
    ((a : ℤ) • v ∈ H ∧ (b : ℤ) • v ∈ H) ↔ (Nat.gcd a b : ℤ) • v ∈ H := by
  constructor
  · rintro ⟨ha, hb⟩
    rw [gcd_row_identity]
    exact H.add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)
  · intro hg
    exact ⟨scaled_mem_of_dvd H v (Nat.gcd_dvd_left a b) hg,
      scaled_mem_of_dvd H v (Nat.gcd_dvd_right a b) hg⟩

/-- A known annihilator can be included in the gcd without changing row membership. -/
theorem row_mem_iff_gcd_modulus_mem (H : AddSubgroup G) (a q : ℕ) (v : G)
    (hq : (q : ℤ) • v = 0) :
    (a : ℤ) • v ∈ H ↔ (Nat.gcd a q : ℤ) • v ∈ H := by
  constructor
  · intro ha
    exact (pair_mem_iff_gcd_mem H a q v).1 ⟨ha, by simpa [hq] using H.zero_mem⟩
  · intro h
    exact ((pair_mem_iff_gcd_mem H a q v).2 h).1

/-- Gcd of a finite list of row coefficients, including its zero empty-list value. -/
def coefficientGcd : List ℕ → ℕ
  | [] => 0
  | a :: tail => Nat.gcd a (coefficientGcd tail)

/-- Every finite family of coefficient multiples has the same subgroup tests as
its gcd multiple. This is a universal statement, not a finite regression. -/
theorem list_mem_iff_gcd_mem (H : AddSubgroup G) (coefficients : List ℕ) (v : G) :
    (∀ a ∈ coefficients, (a : ℤ) • v ∈ H) ↔
      (coefficientGcd coefficients : ℤ) • v ∈ H := by
  induction coefficients with
  | nil => simp [coefficientGcd, H.zero_mem]
  | cons a tail ih =>
      simp only [List.mem_cons, forall_eq_or_imp, coefficientGcd]
      rw [ih]
      exact pair_mem_iff_gcd_mem H a (coefficientGcd tail) v

/-- Equality of the generated subgroups follows from the membership equivalence. -/
theorem row_span_eq_gcd_span (coefficients : List ℕ) (v : G) :
    AddSubgroup.closure {x : G | ∃ a ∈ coefficients, (a : ℤ) • v = x} =
      AddSubgroup.zmultiples ((coefficientGcd coefficients : ℤ) • v) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).2
    rintro x ⟨a, ha, rfl⟩
    have h := (list_mem_iff_gcd_mem
      (AddSubgroup.zmultiples ((coefficientGcd coefficients : ℤ) • v)) coefficients v).2
      (AddSubgroup.mem_zmultiples _)
    exact h a ha
  · apply AddSubgroup.zmultiples_le.2
    apply (list_mem_iff_gcd_mem _ coefficients v).1
    intro a ha
    exact AddSubgroup.subset_closure ⟨a, ha, rfl⟩

/-- A list of multiples together with the modulus can be reduced to one gcd row. -/
theorem row_span_eq_modular_gcd_span (coefficients : List ℕ) (q : ℕ) (v : G)
    (hq : (q : ℤ) • v = 0) :
    AddSubgroup.closure {x : G | ∃ a ∈ coefficients, (a : ℤ) • v = x} =
      AddSubgroup.zmultiples ((Nat.gcd (coefficientGcd coefficients) q : ℤ) • v) := by
  rw [row_span_eq_gcd_span]
  apply le_antisymm
  · apply AddSubgroup.zmultiples_le.2
    exact (row_mem_iff_gcd_modulus_mem _ _ q v hq).2 (AddSubgroup.mem_zmultiples _)
  · apply AddSubgroup.zmultiples_le.2
    exact (row_mem_iff_gcd_modulus_mem _ _ q v hq).1 (AddSubgroup.mem_zmultiples _)

end Paper2.ValuationRows
