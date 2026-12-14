import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Units.Basic

/-!
# Translation detection by a group-algebra unit

These are the cancellation and single-translation facts used in Theorem 6.2
and Lemma 7.1 of the revised manuscript. The definitions use Mathlib's actual
monoid algebra; no freeness assumption is introduced.

The theorem identifying the coefficient field with a Galois fixed field is
not contained in this module.
-/

namespace Paper1.GroupAlgebra

variable {R A : Type*} [Semiring R]

/-- The basis element [a] in the group algebra. -/
noncomputable def basis (a : A) : MonoidAlgebra R A := Finsupp.single a 1

theorem basis_injective [Nontrivial R] :
    Function.Injective (basis (R := R) (A := A)) :=
  Finsupp.single_left_injective one_ne_zero

variable [Group A]

@[simp] theorem basis_one : basis (R := R) (1 : A) = 1 := by
  exact MonoidAlgebra.one_def.symm

@[simp] theorem basis_mul (a b : A) :
    basis (R := R) a * basis b = basis (a * b) := by
  simp [basis, MonoidAlgebra.single_mul_single]

variable [Nontrivial R]

/-- Distinct group elements give distinct translates of a unit. -/
theorem translation_injective {W : MonoidAlgebra R A} (hW : IsUnit W) :
    Function.Injective (fun a : A => basis a * W) := by
  intro a b hab
  exact basis_injective (hW.mul_right_cancel hab)

/-- The identity is the only translation fixing a group-algebra unit. -/
theorem translation_fixes_iff {W : MonoidAlgebra R A} (hW : IsUnit W) (a : A) :
    basis a * W = W ↔ a = 1 := by
  constructor
  · intro h
    apply translation_injective hW
    simpa using h
  · rintro rfl
    simp

/-- A known translated value has exactly one correction back to the unit. -/
theorem unique_translation_correction {W V : MonoidAlgebra R A}
    (hW : IsUnit W) (a : A) (hV : V = basis a * W) :
    ∃! t : A, basis t * V = W := by
  refine ⟨a⁻¹, ?_, ?_⟩
  · change basis (a⁻¹) * V = W
    rw [hV, ← mul_assoc, basis_mul, inv_mul_cancel, basis_one, one_mul]
  · intro t ht
    have hta : basis (t * a) * W = basis (1 : A) * W := by
      simpa [hV, ← mul_assoc] using ht
    have ha : t * a = 1 := translation_injective hW hta
    calc
      t = t * (a * a⁻¹) := by simp
      _ = (t * a) * a⁻¹ := by rw [mul_assoc]
      _ = a⁻¹ := by rw [ha, one_mul]

/-- Coordinate equality detects precisely the trivial total translation. -/
theorem coefficients_fixed_iff {W : MonoidAlgebra R A} (hW : IsUnit W) (a : A) :
    (∀ b : A, (basis (R := R) a * W : MonoidAlgebra R A) b = W b) ↔ a = 1 := by
  rw [← translation_fixes_iff hW a]
  constructor
  · exact Finsupp.ext
  · intro h b
    exact congrArg (fun f : MonoidAlgebra R A => f b) h

end Paper1.GroupAlgebra
