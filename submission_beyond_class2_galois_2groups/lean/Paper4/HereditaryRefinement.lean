import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace Paper4.HereditaryRefinement

/-!
# Hereditary subgroup refinement

This module proves the finite-group part of Paper IV's subgroup-refinement
argument. It does not formalize the arithmetic signature constructor, an
algorithm for supplying a marked overgroup, or a computational complexity
bound for arithmetic operations.

The target `C2` is the multiplicative version of the additive group `ZMod 2`.
The finite 2-group character-separation theorem below is proved from mathlib,
not assumed as an axiom or additional separation hypothesis.
-/

universe u

variable {G : Type u} [Group G]

/-- The fixed two-element target group for sign characters. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The binary character target has exactly two elements. -/
theorem card_C2 : Nat.card C2 = 2 := by
  simp [C2, Nat.card_eq_fintype_card]

/-- Intersecting with a refined subgroup cannot increase the relative index.
Normality is not needed for this inequality. -/
theorem hereditary_index_bound [Finite G] (H D : Subgroup G) :
    (H ⊓ D).relindex H ≤ D.index := by
  rw [Subgroup.inf_relindex_left]
  have hD : D.relindex (⊤ : Subgroup G) ≠ 0 := by
    simpa using (Subgroup.index_ne_zero_of_finite (H := D))
  simpa using (Subgroup.relindex_le_of_le_right
    (H := D) (K := H) (L := ⊤) le_top hD)

/-- The same index bound in a specified containing subgroup. -/
theorem hereditary_relative_index_bound [Finite G]
    (H D P : Subgroup G) (hHP : H ≤ P) :
    (H ⊓ D).relindex H ≤ D.relindex P := by
  rw [Subgroup.inf_relindex_left]
  exact Subgroup.relindex_le_of_le_right hHP
    (Subgroup.index_ne_zero_of_finite (H := D.subgroupOf P))

/-- Normality descends to the intersection, considered as a subgroup of H. -/
theorem intersection_normal (H D : Subgroup G) [D.Normal] :
    (D.subgroupOf H).Normal := inferInstance

/-- Abelianity descends to the same intersection. -/
theorem intersection_abelian (H D : Subgroup G) [IsMulCommutative D] :
    IsMulCommutative (D.subgroupOf H) := inferInstance

/-- A maximal subgroup of a finite 2-group is normal. -/
theorem maximal_normal [Finite G] (hG : IsPGroup 2 G)
    (M : Subgroup G) (hM : IsCoatom M) : M.Normal := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Group.IsNilpotent G := hG.isNilpotent
  exact Subgroup.NormalizerCondition.normal_of_coatom M
    normalizerCondition_of_isNilpotent hM

/-- A maximal subgroup of a finite 2-group has index exactly two. -/
theorem maximal_index_two [Finite G] (hG : IsPGroup 2 G)
    (M : Subgroup G) (hM : IsCoatom M) : M.index = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : M.Normal := maximal_normal hG M hM
  have hcard : 2 ^ 1 ≤ Nat.card (G ⧸ M) := by
    simpa [pow_one, ← M.index_eq_card] using
      (Nat.succ_le_of_lt (Subgroup.one_lt_index_of_ne_top hM.1))
  obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card
    (G := G ⧸ M) (n := 1) Nat.prime_two (hG.to_quotient M) hcard
  have hS' : Nat.card S = 2 := by simpa using hS
  have hSne : S ≠ ⊥ := by
    intro heq
    have : Nat.card S = 1 := Subgroup.card_eq_one.mpr heq
    omega
  have hlt : M < S.comap (QuotientGroup.mk' M) := by
    have hh := (Subgroup.comap_lt_comap_of_surjective
      (QuotientGroup.mk'_surjective M)).mpr (bot_lt_iff_ne_bot.mpr hSne)
    simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk'] using hh
  have htop : S.comap (QuotientGroup.mk' M) = ⊤ := hM.2 _ hlt
  have hStop : S = ⊤ := Subgroup.comap_injective
    (QuotientGroup.mk'_surjective M) (by simpa using htop)
  change Nat.card (G ⧸ M) = 2
  simpa [hStop] using hS'

/-- An index-two subgroup is exactly the kernel of a surjective C2 character. -/
theorem exists_character_of_index_two (M : Subgroup G) (hM : M.index = 2) :
    ∃ χ : G →* C2, Function.Surjective χ ∧ χ.ker = M := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : M.Normal := Subgroup.normal_of_index_eq_two hM
  let e : (G ⧸ M) ≃* C2 := mulEquivOfPrimeCardEq
    (p := 2) (by exact hM) card_C2
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M),
    e.surjective.comp (QuotientGroup.mk'_surjective M), ?_⟩
  ext g
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← e.map_one, e.injective.eq_iff]
  exact QuotientGroup.eq_one_iff g

/-- Every proper subgroup of a finite 2-group lies in the kernel of a
nontrivial sign character. This is the separation theorem used at stopping. -/
theorem exists_nontrivial_character_killing [Finite G] (hG : IsPGroup 2 G)
    (H : Subgroup G) (hH : H ≠ ⊤) :
    ∃ χ : G →* C2, χ ≠ 1 ∧ H ≤ χ.ker := by
  classical
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  obtain ⟨χ, _, hker⟩ := exists_character_of_index_two M (maximal_index_two hG M hM)
  refine ⟨χ, ?_, ?_⟩
  · intro hχ
    apply hM.1
    rw [← hker, hχ, MonoidHom.ker_one]
  · simpa [hker] using hHM

/-- A finite 2-group subgroup is the whole group if no nontrivial sign
character kills it. -/
theorem stopping_eq_top [Finite G] (hG : IsPGroup 2 G) (H : Subgroup G)
    (hstop : ∀ χ : G →* C2, H ≤ χ.ker → χ = 1) : H = ⊤ := by
  by_contra hH
  obtain ⟨χ, hχ, hkill⟩ := exists_nontrivial_character_killing hG H hH
  exact hχ (hstop χ hkill)

/-- The stopping criterion inside an arbitrary current overgroup H. -/
theorem hereditary_stopping [Finite G] (hG : IsPGroup 2 G)
    (A H : Subgroup G) (hAH : A ≤ H)
    (hstop : ∀ χ : H →* C2, A.subgroupOf H ≤ χ.ker → χ = 1) : A = H := by
  have htop := stopping_eq_top (hG.to_subgroup H) (A.subgroupOf H) hstop
  exact le_antisymm hAH (Subgroup.subgroupOf_eq_top.mp htop)

/-- Every strict finite subgroup cut reduces the cardinality by at least two. -/
theorem strict_cut_halves [Finite G] {K H : Subgroup G} (hKH : K < H) :
    2 * Nat.card K ≤ Nat.card H := by
  have hnz : K.relindex H ≠ 0 :=
    Subgroup.index_ne_zero_of_finite (H := K.subgroupOf H)
  have hne : K.relindex H ≠ 1 := fun h =>
    (not_le_of_gt hKH) (Subgroup.relindex_eq_one.mp h)
  have htwo : 2 ≤ K.relindex H := by omega
  have hmul : Nat.card K * K.relindex H = Nat.card H := by
    simpa only [Subgroup.relindex_bot_left] using
      (Subgroup.relindex_mul_relindex (⊥ : Subgroup G) K H bot_le hKH.le)
  calc
    2 * Nat.card K ≤ K.relindex H * Nat.card K := Nat.mul_le_mul_right _ htwo
    _ = Nat.card H := by simpa [Nat.mul_comm] using hmul

/-- A chain of k strict cuts consumes a factor of at least 2^k in group order. -/
theorem strict_cut_chain_card [Finite G] (C : ℕ → Subgroup G) (k : ℕ) :
    (∀ i < k, C (i + 1) < C i) →
      2 ^ k * Nat.card (C k) ≤ Nat.card (C 0) := by
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hcuts
    have hprev := ih (fun i hi => hcuts i (Nat.lt_succ_of_lt hi))
    have hlast := strict_cut_halves (hcuts k (Nat.lt_succ_self k))
    calc
      2 ^ (k + 1) * Nat.card (C (k + 1)) =
          2 ^ k * (2 * Nat.card (C (k + 1))) := by rw [pow_succ]; ring
      _ ≤ 2 ^ k * Nat.card (C k) := Nat.mul_le_mul_left _ hlast
      _ ≤ Nat.card (C 0) := hprev

/-- Strict cuts are bounded by the base-two logarithm of the ambient order. -/
theorem strict_cut_chain_log_bound [Finite G] (C : ℕ → Subgroup G) (k : ℕ)
    (hcuts : ∀ i < k, C (i + 1) < C i) : k ≤ Nat.log 2 (Nat.card G) := by
  have hpos : 1 ≤ Nat.card (C k) := Nat.card_pos
  have hpow : 2 ^ k ≤ Nat.card G := by
    calc
      2 ^ k = 2 ^ k * 1 := by simp
      _ ≤ 2 ^ k * Nat.card (C k) := Nat.mul_le_mul_left _ hpos
      _ ≤ Nat.card (C 0) := strict_cut_chain_card C k hcuts
      _ ≤ Nat.card G := Subgroup.card_le_card_group (C 0)
  exact Nat.le_log_of_pow_le (by decide) hpow

/-- In a group of order 2^r, no chain has more than r strict subgroup cuts. -/
theorem strict_cut_chain_exponent_bound [Finite G] (C : ℕ → Subgroup G)
    (k r : ℕ) (hcard : Nat.card G = 2 ^ r)
    (hcuts : ∀ i < k, C (i + 1) < C i) : k ≤ r := by
  have hbound := strict_cut_chain_log_bound C k hcuts
  rw [hcard, Nat.log_pow (by decide)] at hbound
  exact hbound

end Paper4.HereditaryRefinement
