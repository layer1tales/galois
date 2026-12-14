import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# The bounded-generator repair: its field-generation component

Mathlib already contains the exact algebraic fact needed here. We specialize it
under the names used in the revised paper and expose the degree comparison.
The logarithmic height estimates are separate from these field equalities.
-/

namespace Paper1.FieldGenerators

open Polynomial IntermediateField Module

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- The mapped coefficients of the relative minimum polynomial generate F₀.

The primitive-element hypothesis is over L; an absolute primitive element of E
also has this property. This is the retained-generator identity in Section 9.2.
The proof uses Mathlib's pre-existing theorem explicitly, rather than declaring
the coefficient-generation assertion as an assumption.
-/
theorem relative_minpoly_coefficients_generate [FiniteDimensional L E]
    (η : E) (hη : IntermediateField.adjoin L {η} = ⊤)
    (F₀ : IntermediateField L E) :
    IntermediateField.adjoin L
      (((minpoly F₀ η).map (algebraMap F₀ E)).coeffs : Set E) = F₀ :=
  IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element L hη F₀

/-- Passing to an intermediate base preserves the primitive-element property. -/
theorem primitive_over_intermediate (η : E)
    (hη : IntermediateField.adjoin L {η} = ⊤) (F₀ : IntermediateField L E) :
    IntermediateField.adjoin F₀ {η} = ⊤ :=
  IntermediateField.adjoin_eq_top_of_adjoin_eq_top L hη

/-- The degree comparison used to rule out a proper smaller coefficient field. -/
theorem equal_of_relative_degree_bound (U F₀ : IntermediateField L E)
    [FiniteDimensional U E] (hUF : U ≤ F₀)
    (hdegree : finrank U E ≤ finrank F₀ E) : U = F₀ :=
  IntermediateField.eq_of_le_of_finrank_le' hUF hdegree

end Paper1.FieldGenerators
