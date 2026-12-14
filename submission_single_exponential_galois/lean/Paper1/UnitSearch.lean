import Paper1.UnitWitness
import Paper1.PolynomialSearch
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Tactic

/-!
# The actual bounded search for a group-algebra unit

This module connects the interpolation expression in `UnitWitness` to its
polynomial multiplication matrix and determinant. The determinant is proved
to have degree at most `card A * (card D - 1)` and to be nonzero by evaluation
at the identity node. The finite polynomial-search theorem then supplies a
positive integer within the manuscript's stated range for which the actual
interpolation expression is a unit.

All matrices and polynomials are defined below. Their evaluation, degree,
nonvanishing, and unit implications are proved rather than supplied as
assumptions. The node function must be injective and the coefficient field
must have characteristic zero for the integer-search conclusion. Identifying
these nodes with the constructed number-field conjugates and proving the
algorithm's bit costs remain outside this module.
-/

namespace Paper1.UnitSearch

open scoped BigOperators Matrix Classical
open Polynomial

noncomputable section

universe u v w

variable {D : Type u} {A : Type v} {F : Type w}
variable [Group D] [Fintype D] [Group A] [Fintype A] [Field F]

/-- The usual convolution matrix of left multiplication by a group-algebra
element, in the basis of group elements. -/
def multiplicationMatrix (v : MonoidAlgebra F A) : Matrix A A F :=
  fun a b => v (a * b⁻¹)

/-- The matrix acts on coefficient vectors exactly as group-algebra
multiplication; it is not an unrelated matrix carrying a unit assumption. -/
theorem multiplicationMatrix_mulVec (v w : MonoidAlgebra F A) :
    multiplicationMatrix v *ᵥ (fun a => w a) = fun a => (v * w) a := by
  funext a
  rw [MonoidAlgebra.mul_apply_right]
  simpa [multiplicationMatrix, Matrix.mulVec, dotProduct] using
    (Finsupp.sum_fintype w (fun b c => v (a * b⁻¹) * c)
      (fun _ => mul_zero _)).symm

/-- The regular multiplication matrix is nonsingular exactly when the
group-algebra element is a unit. The argument works for nonabelian `A` too. -/
theorem isUnit_iff_multiplicationMatrix_det_ne_zero (v : MonoidAlgebra F A) :
    IsUnit v ↔ (multiplicationMatrix v).det ≠ 0 := by
  constructor
  · intro hv
    have hsurj : Function.Surjective (multiplicationMatrix v).mulVec := by
      intro target
      obtain ⟨w, hw⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hv).2
        (Finsupp.equivFunOnFinite.symm target)
      change v * w = Finsupp.equivFunOnFinite.symm target at hw
      refine ⟨fun a => w a, ?_⟩
      rw [multiplicationMatrix_mulVec, hw]
      rfl
    exact isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj))
  · intro hdet
    have hm : IsUnit (multiplicationMatrix v) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hm
    have hsurj := Matrix.mulVec_surjective_iff_isUnit.mpr hm
    apply IsUnit.isUnit_iff_mulLeft_bijective.mpr
    constructor
    · intro x y hxy
      have hfun : (fun a => x a) = fun a => y a := by
        apply hinj
        simpa only [multiplicationMatrix_mulVec] using
          congrArg (fun z : MonoidAlgebra F A => (fun a => z a)) hxy
      exact Finsupp.ext (fun a => congrFun hfun a)
    · intro target
      obtain ⟨w, hw⟩ := hsurj (fun a => target a)
      let x : MonoidAlgebra F A := Finsupp.equivFunOnFinite.symm w
      refine ⟨x, ?_⟩
      have hfun : (fun a => (v * x) a) = fun a => target a := calc
        (fun a => (v * x) a) = multiplicationMatrix v *ᵥ (fun a => x a) :=
          (multiplicationMatrix_mulVec v x).symm
        _ = (fun a => target a) := hw
      exact Finsupp.ext (fun a => congrFun hfun a)

/-- The polynomial occurring in one summand of the interpolation formula. -/
def coefficientPolynomial (gamma : D → F) (h : D) : F[X] :=
  ∏ k ∈ Finset.univ.erase h, (X - C (gamma k))

omit [Group D] in
theorem coefficientPolynomial_eval (gamma : D → F) (h : D) (t : F) :
    (coefficientPolynomial gamma h).eval t = UnitWitness.coefficient gamma t h := by
  simp [coefficientPolynomial, UnitWitness.coefficient, Polynomial.eval_prod]

omit [Group D] in
theorem coefficientPolynomial_natDegree_le (gamma : D → F) (h : D) :
    (coefficientPolynomial gamma h).natDegree ≤ Fintype.card D - 1 := by
  unfold coefficientPolynomial
  calc
    (∏ k ∈ Finset.univ.erase h, (X - C (gamma k))).natDegree ≤
        ∑ k ∈ Finset.univ.erase h, (X - C (gamma k)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ = Fintype.card D - 1 := by simp

/-- The polynomial in each group-basis coordinate of the actual resolvent. -/
def resolventCoefficientPolynomial (q : D →* A) (gamma : D → F) (a : A) : F[X] :=
  ∑ h : D, if q h = a then coefficientPolynomial gamma h else 0

omit [Fintype A] in
theorem resolventCoefficientPolynomial_eval (q : D →* A) (gamma : D → F)
    (a : A) (t : F) :
    (resolventCoefficientPolynomial q gamma a).eval t =
      UnitWitness.resolventValue q gamma t a := by
  change (resolventCoefficientPolynomial q gamma a).eval t =
    (∑ h : D, Finsupp.single (q h) (UnitWitness.coefficient gamma t h) : A →₀ F) a
  simp [resolventCoefficientPolynomial,
    Finsupp.finset_sum_apply, Finsupp.single_apply, coefficientPolynomial_eval,
    Polynomial.eval_finset_sum, apply_ite]

omit [Fintype A] in
theorem resolventCoefficientPolynomial_natDegree_le (q : D →* A)
    (gamma : D → F) (a : A) :
    (resolventCoefficientPolynomial q gamma a).natDegree ≤ Fintype.card D - 1 := by
  unfold resolventCoefficientPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro h _
  split_ifs
  · exact coefficientPolynomial_natDegree_le gamma h
  · simp

/-- The polynomial matrix of multiplication by the interpolation expression.
Its row `a`, column `b` is the coefficient of the group element `a * b⁻¹`. -/
def resolventMultiplicationMatrix (q : D →* A) (gamma : D → F) :
    Matrix A A F[X] :=
  fun a b => resolventCoefficientPolynomial q gamma (a * b⁻¹)

/-- Evaluation of the polynomial matrix is exactly the multiplication matrix
of the evaluated expression from `UnitWitness`. -/
theorem resolventMultiplicationMatrix_eval (q : D →* A) (gamma : D → F) (t : F) :
    (Polynomial.evalRingHom t).mapMatrix (resolventMultiplicationMatrix q gamma) =
      multiplicationMatrix (UnitWitness.resolventValue q gamma t) := by
  ext a b
  exact resolventCoefficientPolynomial_eval q gamma (a * b⁻¹) t

omit [Group A] in
/-- A general determinant degree bound, proved from the permutation formula
and the sum/product degree inequalities. -/
theorem matrix_det_natDegree_le (P : Matrix A A F[X]) (bound : ℕ)
    (hP : ∀ a b, (P a b).natDegree ≤ bound) :
    P.det.natDegree ≤ Fintype.card A * bound := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro sigma _
  calc
    (Equiv.Perm.sign sigma • ∏ a : A, P (sigma a) a).natDegree =
        (∏ a : A, P (sigma a) a).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with hsign | hsign
      · simp [hsign]
      · simp [hsign, Units.neg_smul]
    _ ≤ ∑ a : A, (P (sigma a) a).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _a : A, bound := Finset.sum_le_sum (fun a _ => hP (sigma a) a)
    _ = Fintype.card A * bound := by simp

/-- The actual determinant polynomial used by the bounded unit search. -/
def multiplicationDeterminant (q : D →* A) (gamma : D → F) : F[X] :=
  (resolventMultiplicationMatrix q gamma).det

theorem multiplicationDeterminant_eval (q : D →* A) (gamma : D → F) (t : F) :
    (multiplicationDeterminant q gamma).eval t =
      (multiplicationMatrix (UnitWitness.resolventValue q gamma t)).det := by
  change (Polynomial.evalRingHom t) (resolventMultiplicationMatrix q gamma).det = _
  rw [RingHom.map_det, resolventMultiplicationMatrix_eval]

/-- The determinant bound `e * (d - 1)` with `e = card A`, `d = card D`. -/
theorem multiplicationDeterminant_natDegree_le (q : D →* A) (gamma : D → F) :
    (multiplicationDeterminant q gamma).natDegree ≤
      Fintype.card A * (Fintype.card D - 1) := by
  apply matrix_det_natDegree_le
  intro a b
  exact resolventCoefficientPolynomial_natDegree_le q gamma (a * b⁻¹)

/-- Distinct nodes make the determinant nonzero at the identity node. -/
theorem multiplicationDeterminant_identity_eval_ne_zero (q : D →* A)
    (gamma : D → F) (hgamma : Function.Injective gamma) :
    (multiplicationDeterminant q gamma).eval (gamma 1) ≠ 0 := by
  rw [multiplicationDeterminant_eval]
  exact (isUnit_iff_multiplicationMatrix_det_ne_zero _).mp
    (UnitWitness.resolvent_at_one_isUnit q gamma hgamma)

/-- Nonvanishing of the actual determinant is derived from the proved unit
witness, not assumed in the search theorem. -/
theorem multiplicationDeterminant_ne_zero (q : D →* A) (gamma : D → F)
    (hgamma : Function.Injective gamma) : multiplicationDeterminant q gamma ≠ 0 := by
  exact PolynomialSearch.nonzero_of_nonzero_evaluation
    (multiplicationDeterminant q gamma) (gamma 1)
    (multiplicationDeterminant_identity_eval_ne_zero q gamma hgamma)

/-- The exact determinant test accepts precisely the unit specializations. -/
theorem determinant_test_iff_isUnit (q : D →* A) (gamma : D → F) (t : F) :
    (multiplicationDeterminant q gamma).eval t ≠ 0 ↔
      IsUnit (UnitWitness.resolventValue q gamma t) := by
  rw [multiplicationDeterminant_eval]
  exact (isUnit_iff_multiplicationMatrix_det_ne_zero _).symm

variable [CharZero F]

/-- The actual interpolation expression has an accepted determinant test and
is a unit at some positive integer no larger than `e * (d - 1) + 1`. -/
theorem exists_small_positive_unit_with_certificate (q : D →* A) (gamma : D → F)
    (hgamma : Function.Injective gamma) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card A * (Fintype.card D - 1) + 1 ∧
      (multiplicationDeterminant q gamma).eval (t : F) ≠ 0 ∧
      IsUnit (UnitWitness.resolventValue q gamma (t : F)) := by
  obtain ⟨t, htpos, htbound, hdet⟩ := PolynomialSearch.exists_unit_search_parameter
    (multiplicationDeterminant q gamma) (multiplicationDeterminant_ne_zero q gamma hgamma)
    (Fintype.card A) (Fintype.card D) (multiplicationDeterminant_natDegree_le q gamma)
  exact ⟨t, htpos, htbound, hdet, (determinant_test_iff_isUnit q gamma (t : F)).mp hdet⟩

/-- Bounded integer unit search, now connected from the concrete expression
through its determinant, rather than conditional on a supplied polynomial. -/
theorem exists_small_positive_unit (q : D →* A) (gamma : D → F)
    (hgamma : Function.Injective gamma) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card A * (Fintype.card D - 1) + 1 ∧
      IsUnit (UnitWitness.resolventValue q gamma (t : F)) := by
  obtain ⟨t, htpos, htbound, _, hunit⟩ :=
    exists_small_positive_unit_with_certificate q gamma hgamma
  exact ⟨t, htpos, htbound, hunit⟩

#print axioms multiplicationMatrix_mulVec
#print axioms isUnit_iff_multiplicationMatrix_det_ne_zero
#print axioms multiplicationDeterminant_natDegree_le
#print axioms multiplicationDeterminant_ne_zero
#print axioms exists_small_positive_unit_with_certificate
#print axioms exists_small_positive_unit

end

end Paper1.UnitSearch
