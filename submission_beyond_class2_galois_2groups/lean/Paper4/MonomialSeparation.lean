import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Fintype

/-!
# Distinct-exponent monomial separation for Paper IV

This module checks the algebraic noncancellation core of the transfer construction.
It does not formalize the construction of a marked overgroup, Fourier coordinates,
character extension, arithmetic circuits, bit complexity, or arithmetic specialization.

For bounded weights w_i < E, the exponents w_i + E*i are distinct.  Hence distinct
coordinate permutations give distinct monomial exponent vectors.  A finite nonempty
sum with those exponents and nonzero coefficients cannot vanish: one of its
coefficients is recovered exactly.

No additional axioms, admitted proofs, or native-decision certificates are used.
-/

namespace Paper4.MonomialSeparation

noncomputable section

open scoped BigOperators

/-- Add separated multiples of E without changing the residue of a weight. -/
def encodedExponent {n : ℕ} (E : ℕ) (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  w i + E * i.val

/-- Division by E recovers the coordinate index. -/
theorem encodedExponent_div {n E : ℕ} (w : Fin n → ℕ)
    (hE : 0 < E) (hw : ∀ i, w i < E) (i : Fin n) :
    encodedExponent E w i / E = i.val := by
  rw [encodedExponent, Nat.add_mul_div_left _ _ hE,
    Nat.div_eq_of_lt (hw i), zero_add]

/-- The separated exponent assignment is injective, including n = 0. -/
theorem encodedExponent_injective {n E : ℕ} (w : Fin n → ℕ)
    (hE : 0 < E) (hw : ∀ i, w i < E) :
    Function.Injective (encodedExponent E w) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg (fun a : ℕ => a / E) hij
  simpa only [encodedExponent_div w hE hw] using h

/-- The operation retains the original bounded weight modulo E. -/
theorem encodedExponent_mod {n E : ℕ} (w : Fin n → ℕ)
    (hw : ∀ i, w i < E) (i : Fin n) :
    encodedExponent E w i % E = w i := by
  simp [encodedExponent, Nat.add_mod, Nat.mod_eq_of_lt (hw i)]

/-- Multipliers of exponent dividing E are unchanged by exponent separation. -/
theorem pow_encodedExponent_eq {A : Type*} [Monoid A]
    {n E : ℕ} (w : Fin n → ℕ) (a : A) (ha : a ^ E = 1) (i : Fin n) :
    a ^ encodedExponent E w i = a ^ w i := by
  simp [encodedExponent, pow_add, pow_mul, ha]

/-- The separated exponent tuple as a finitely supported function. -/
def exponentVector {n : ℕ} (E : ℕ) (w : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (encodedExponent E w)

@[simp]
theorem exponentVector_apply {n : ℕ} (E : ℕ) (w : Fin n → ℕ) (i : Fin n) :
    exponentVector E w i = encodedExponent E w i := rfl

/-- Renaming a variable by σ transports its exponent to the σ-image. -/
def permutedExponent {n : ℕ} (E : ℕ) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivMapDomain σ (exponentVector E w)

@[simp]
theorem permutedExponent_apply {n : ℕ} (E : ℕ) (w : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permutedExponent E w σ i = encodedExponent E w (σ.symm i) := by
  simp [permutedExponent, Finsupp.equivMapDomain_apply]

/-- Distinct coordinate permutations give distinct separated exponent vectors. -/
theorem permutedExponent_injective {n E : ℕ} (w : Fin n → ℕ)
    (hE : 0 < E) (hw : ∀ i, w i < E) :
    Function.Injective (permutedExponent E w) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hvalue := congrArg (fun a : Fin n →₀ ℕ => a (σ i)) h
  have hi : i = τ.symm (σ i) := by
    apply encodedExponent_injective w hE hw
    simpa only [permutedExponent_apply, Equiv.symm_apply_apply] using hvalue
  simpa only [Equiv.apply_symm_apply] using (congrArg τ hi).symm

theorem permutedExponent_ne {n E : ℕ} (w : Fin n → ℕ)
    (hE : 0 < E) (hw : ∀ i, w i < E)
    {σ τ : Equiv.Perm (Fin n)} (hστ : σ ≠ τ) :
    permutedExponent E w σ ≠ permutedExponent E w τ :=
  (permutedExponent_injective w hE hw).ne hστ

section Coefficients

variable {ι σ R : Type*} [CommSemiring R]

/-- The coefficient at one injectively labelled exponent is exactly its input. -/
theorem coeff_sum_monomials_of_injective
    (s : Finset ι) (e : ι → σ →₀ ℕ) (c : ι → R)
    (he : Function.Injective e) {i : ι} (hi : i ∈ s) :
    MvPolynomial.coeff (e i)
      (∑ j ∈ s, MvPolynomial.monomial (e j) (c j)) = c i := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial, he.eq_iff, hi]

/-- One nonzero coefficient suffices for noncancellation of the finite sum. -/
theorem sum_monomials_ne_zero_of_one
    (s : Finset ι) (e : ι → σ →₀ ℕ) (c : ι → R)
    (he : Function.Injective e) {i : ι} (hi : i ∈ s) (hc : c i ≠ 0) :
    (∑ j ∈ s, MvPolynomial.monomial (e j) (c j)) ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (MvPolynomial.coeff (e i)) hzero
  rw [coeff_sum_monomials_of_injective s e c he hi,
    MvPolynomial.coeff_zero] at hcoeff
  exact hc hcoeff

/-- A nonempty injective monomial sum with nonzero coefficients cannot vanish. -/
theorem sum_monomials_ne_zero [Fintype ι] [Nonempty ι]
    (e : ι → σ →₀ ℕ) (c : ι → R)
    (he : Function.Injective e) (hc : ∀ i, c i ≠ 0) :
    (∑ i, MvPolynomial.monomial (e i) (c i)) ≠ 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact sum_monomials_ne_zero_of_one Finset.univ e c he
    (Finset.mem_univ i) (hc i)

end Coefficients

/-- A direct formula for a monomial substitution with coordinate multipliers. -/
theorem scaled_permutation_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (u : Fin n → R)
    (e : Fin n →₀ ℕ) (r : R) :
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.C (u i) * MvPolynomial.X (σ i))
      (MvPolynomial.monomial e r) =
    MvPolynomial.monomial (Finsupp.equivMapDomain σ e)
      (r * ∏ i, u i ^ e i) := by
  classical
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq,
    Finsupp.prod_equivMapDomain]
  rw [Finsupp.prod_pow, Finsupp.prod_pow]
  simp only [mul_pow, Finset.prod_mul_distrib,
    MvPolynomial.C_mul, map_prod, MvPolynomial.C_pow, mul_assoc]

section Transfer

variable {ι R : Type*} [Fintype ι] [Nonempty ι] [CommSemiring R]

/-- The manuscript's noncancellation step, after the monomial action is recorded.

The index type can be a set of quotient representatives.  Its permutation images
must be distinct, and the scalar multiplying each transformed monomial must be
nonzero.  No group order or transfer-size restriction is needed for this algebraic
statement; such bounds belong to the unformalized algorithmic part.
-/
theorem separated_transfer_ne_zero {n E : ℕ}
    (w : Fin n → ℕ) (hE : 0 < E) (hw : ∀ i, w i < E)
    (π : ι → Equiv.Perm (Fin n)) (hπ : Function.Injective π)
    (c : ι → R) (hc : ∀ t, c t ≠ 0) :
    (∑ t, MvPolynomial.monomial (permutedExponent E w (π t)) (c t)) ≠ 0 := by
  apply sum_monomials_ne_zero _ c
  · exact (permutedExponent_injective w hE hw).comp hπ
  · exact hc

/-- The same theorem expressed using actual variable-renaming algebra maps. -/
theorem renamed_transfer_ne_zero {n E : ℕ}
    (w : Fin n → ℕ) (hE : 0 < E) (hw : ∀ i, w i < E)
    (π : ι → Equiv.Perm (Fin n)) (hπ : Function.Injective π)
    (c : ι → R) (hc : ∀ t, c t ≠ 0) :
    (∑ t, MvPolynomial.C (c t) *
      MvPolynomial.rename (π t)
        (MvPolynomial.monomial (exponentVector E w) (1 : R))) ≠ 0 := by
  have hterm (t : ι) :
      MvPolynomial.C (c t) *
        MvPolynomial.rename (π t)
          (MvPolynomial.monomial (exponentVector E w) (1 : R)) =
        MvPolynomial.monomial (permutedExponent E w (π t)) (c t) := by
    rw [MvPolynomial.rename_monomial, MvPolynomial.C_mul_monomial, mul_one]
    rw [permutedExponent, Finsupp.equivMapDomain_eq_mapDomain]
  simp_rw [hterm]
  exact separated_transfer_ne_zero w hE hw π hπ c hc

end Transfer

section ScaledTransfer

variable {ι K : Type*} [Fintype ι] [Nonempty ι] [Field K]

/-- Noncancellation for the actual monomial-coordinate substitution shape.

The scalar c can include the transfer sign, and u contains the coordinate
multipliers (in the manuscript, roots of unity).  Only their nonvanishing is
needed here.  The theorem checks the complete scaled-substitution expression,
not just a separately asserted list of distinct monomials.
-/
theorem scaled_transfer_ne_zero {n E : ℕ}
    (w : Fin n → ℕ) (hE : 0 < E) (hw : ∀ i, w i < E)
    (π : ι → Equiv.Perm (Fin n)) (hπ : Function.Injective π)
    (c : ι → K) (hc : ∀ t, c t ≠ 0)
    (u : ι → Fin n → K) (hu : ∀ t i, u t i ≠ 0) :
    (∑ t, MvPolynomial.C (c t) *
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (u t i) * MvPolynomial.X (π t i))
        (MvPolynomial.monomial (exponentVector E w) (1 : K))) ≠ 0 := by
  classical
  have hterm (t : ι) :
      MvPolynomial.C (c t) *
        MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i => MvPolynomial.C (u t i) * MvPolynomial.X (π t i))
          (MvPolynomial.monomial (exponentVector E w) (1 : K)) =
        MvPolynomial.monomial (permutedExponent E w (π t))
          (c t * ∏ i, u t i ^ encodedExponent E w i) := by
    rw [scaled_permutation_monomial, one_mul, MvPolynomial.C_mul_monomial]
    rfl
  simp_rw [hterm]
  apply separated_transfer_ne_zero w hE hw π hπ
  intro t
  apply mul_ne_zero (hc t)
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hu t i))

end ScaledTransfer

end

end Paper4.MonomialSeparation

