import Mathlib

/-!
# The nilradical kernel used in the supplied-prime order routine

For an actual finite-dimensional algebra, nilpotence is detected by one power
at least the dimension. Over a finite field this power can be chosen as an
iterate of the linear Frobenius map. This formalizes the residue-algebra kernel
step of the paper. Construction of orders, multiplier rings, and the criterion
that the stationary order is p-maximal are outside this module.
-/

namespace Paper2.LocalAlgebra

open Module

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A]

/-- Every nilpotent element of a finite-dimensional algebra is killed by the
power equal to its vector-space dimension. -/
theorem nilpotent_pow_finrank_eq_zero {x : A} (hx : IsNilpotent x) :
    x ^ Module.finrank K A = 0 := by
  obtain ⟨n, hn⟩ := hx
  have hmem : (1 : A) ∈ LinearMap.ker ((LinearMap.mulLeft K x) ^ n) := by
    simp only [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply,
      mul_one, hn]
  have hfinal := Module.End.ker_pow_le_ker_pow_finrank (LinearMap.mulLeft K x) n hmem
  simpa only [LinearMap.mem_ker, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply,
    mul_one] using hfinal

/-- The dimension bound gives an exact finite nilpotence test. -/
theorem nilpotent_iff_pow_eq_zero (x : A) {e : ℕ} (he : Module.finrank K A ≤ e) :
    IsNilpotent x ↔ x ^ e = 0 := by
  constructor
  · intro hx
    exact pow_eq_zero_of_le he (nilpotent_pow_finrank_eq_zero (K := K) hx)
  · intro hx
    exact ⟨e, hx⟩

variable [Fintype K]

omit [FiniteDimensional K A] in
/-- Iterated finite-field Frobenius is the expected power map. -/
theorem frobenius_iterate_apply (a : ℕ) (x : A) :
    (FiniteField.frobeniusAlgHom K A ^ a) x = x ^ (Fintype.card K ^ a) := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
      rw [pow_succ, AlgHom.mul_apply, ih]
      simp only [FiniteField.coe_frobeniusAlgHom, pow_succ]
      rw [← pow_mul, Nat.mul_comm]

/-- The nilradical is exactly the kernel of a sufficiently high Frobenius iterate. -/
theorem nilradical_eq_frobenius_ker (a : ℕ)
    (ha : Module.finrank K A ≤ Fintype.card K ^ a) :
    nilradical A = RingHom.ker (FiniteField.frobeniusAlgHom K A ^ a).toRingHom := by
  ext x
  rw [mem_nilradical]
  change IsNilpotent x ↔ (FiniteField.frobeniusAlgHom K A ^ a) x = 0
  rw [frobenius_iterate_apply]
  exact nilpotent_iff_pow_eq_zero (K := K) x ha

/-- The same computation is linear algebra over the actual finite base field. -/
theorem nilradical_restrictScalars_eq_linear_ker (a : ℕ)
    (ha : Module.finrank K A ≤ Fintype.card K ^ a) :
    (nilradical A).restrictScalars K =
      LinearMap.ker (FiniteField.frobeniusAlgHom K A ^ a).toLinearMap := by
  ext x
  change x ∈ nilradical A ↔ (FiniteField.frobeniusAlgHom K A ^ a) x = 0
  rw [mem_nilradical, frobenius_iterate_apply]
  exact nilpotent_iff_pow_eq_zero (K := K) x ha

end Paper2.LocalAlgebra
