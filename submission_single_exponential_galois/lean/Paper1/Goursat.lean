import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Subdirect products and the common-quotient obstruction

This module uses Mathlib's proved Goursat lemma for an actual subgroup of a
product. It proves that surjective coordinate projections imply the full
product when every common quotient is trivial. It then derives that condition
for nonisomorphic simple groups, including finite simple groups of different
cardinalities.

The results do not assume the desired subdirect-product conclusion. Normality
of the two Goursat kernels, their common quotient equivalence, and containment
of their product in the original subgroup come from Mathlib's Goursat theorem.
The simple-group corollary uses the normal-subgroup dichotomy in
`IsSimpleGroup` and the canonical equivalence `G / bottom ≃* G`.

Scope: this checks the generic independence step needed for different simple
degrees. It does NOT prove simplicity of all alternating groups, the paper's
local retained-group construction, its unique-maximal-normal-subgroup theorem,
or the field-theoretic hypotheses needed to apply this result to the paper.
-/

namespace Paper1.Goursat

open Function

universe u v

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- Both coordinate projections of the actual subgroup are onto. -/
def IsSubdirect (I : Subgroup (G × H)) : Prop :=
  Surjective (Prod.fst ∘ I.subtype) ∧ Surjective (Prod.snd ∘ I.subtype)

/-- An explicit absence of a common nontrivial group quotient.

The quantified subgroups are normal, and an actual quotient group equivalence
is required. Saying both kernels are top says both quotients are trivial.
-/
def NoNontrivialCommonQuotient (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  ∀ (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal],
    (G ⧸ N ≃* H ⧸ M) → N = ⊤ ∧ M = ⊤

/-- The direct-product conclusion is derived from Mathlib's Goursat lemma. -/
theorem subdirect_eq_top_of_no_common_quotient (I : Subgroup (G × H))
    (hI : IsSubdirect I) (hQ : NoNontrivialCommonQuotient G H) : I = ⊤ := by
  letI : I.goursatFst.Normal := Subgroup.normal_goursatFst hI.1
  letI : I.goursatSnd.Normal := Subgroup.normal_goursatSnd hI.2
  obtain ⟨e, _⟩ := Subgroup.goursat_surjective hI.1 hI.2
  obtain ⟨hN, hM⟩ := hQ I.goursatFst I.goursatSnd e
  apply top_unique
  simpa only [hN, hM, Subgroup.top_prod_top] using
    I.goursatFst_prod_goursatSnd_le

/-- A common quotient of nonisomorphic simple groups is necessarily trivial. -/
theorem no_common_quotient_of_simple_not_isomorphic
    [IsSimpleGroup G] [IsSimpleGroup H] (hGH : ¬ Nonempty (G ≃* H)) :
    NoNontrivialCommonQuotient G H := by
  intro N M hN hM e
  rcases hN.eq_bot_or_eq_top with hNbot | hNtop
  · rcases hM.eq_bot_or_eq_top with hMbot | hMtop
    · subst N
      subst M
      exact False.elim (hGH ⟨(QuotientGroup.quotientBot (G := G)).symm.trans
        (e.trans (QuotientGroup.quotientBot (G := H)))⟩)
    · haveI : Subsingleton (H ⧸ M) := by
        rw [hMtop]
        exact QuotientGroup.subsingleton_quotient_top
      haveI : Subsingleton (G ⧸ N) := e.injective.subsingleton
      exact ⟨QuotientGroup.subgroup_eq_top_of_subsingleton N inferInstance, hMtop⟩
  · haveI : Subsingleton (G ⧸ N) := by
      rw [hNtop]
      exact QuotientGroup.subsingleton_quotient_top
    haveI : Subsingleton (H ⧸ M) := e.symm.injective.subsingleton
    exact ⟨hNtop, QuotientGroup.subgroup_eq_top_of_subsingleton M inferInstance⟩

/-- Distinct simple factors cannot have a proper subdirect coupling. -/
theorem subdirect_eq_top_of_simple_not_isomorphic
    [IsSimpleGroup G] [IsSimpleGroup H] (I : Subgroup (G × H))
    (hI : IsSubdirect I) (hGH : ¬ Nonempty (G ≃* H)) : I = ⊤ :=
  subdirect_eq_top_of_no_common_quotient I hI
    (no_common_quotient_of_simple_not_isomorphic hGH)

/-- A subdirect product of two simple groups is full unless the factors are
isomorphic. The exceptional alternative is precisely where diagonal coupling
can occur; no exclusion of that alternative is assumed. -/
theorem simple_subdirect_dichotomy
    [IsSimpleGroup G] [IsSimpleGroup H] (I : Subgroup (G × H))
    (hI : IsSubdirect I) : I = ⊤ ∨ Nonempty (G ≃* H) := by
  classical
  by_cases hGH : Nonempty (G ≃* H)
  · exact Or.inr hGH
  · exact Or.inl (subdirect_eq_top_of_simple_not_isomorphic I hI hGH)

/-- Different cardinalities give a concrete sufficient test for finite simple
groups. No simplicity statement about a particular alternating group is hidden
in this theorem: both `IsSimpleGroup` instances are explicit parameters. -/
theorem subdirect_eq_top_of_simple_distinct_card
    [IsSimpleGroup G] [IsSimpleGroup H] [Finite G] [Finite H]
    (I : Subgroup (G × H)) (hI : IsSubdirect I)
    (hcard : Nat.card G ≠ Nat.card H) : I = ⊤ := by
  apply subdirect_eq_top_of_simple_not_isomorphic I hI
  rintro ⟨e⟩
  exact hcard (Nat.card_congr e.toEquiv)

end Paper1.Goursat
