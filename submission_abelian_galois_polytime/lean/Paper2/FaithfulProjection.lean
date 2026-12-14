import Mathlib

/-!
# Small faithful coordinate families and unique lifting

This module proves the finite-group step used by the supplied-prime local
algorithm.  A jointly faithful family of maps from a finite abelian primary
group has a jointly faithful subfamily of size at most the dimension of its
actual prime-torsion subgroup.  The dimension bound is proved by decreasing
intersections of vector subspaces, not postulated as a certificate.

The primary-group hypothesis is stated as elementwise annihilation by a power
of the prime.  No local class field theory, number-field restriction theorem,
or degree/bit-complexity assertion is formalized here.
-/

namespace Paper2.FaithfulProjection

section LinearSelection

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

/-- At most `dim V` subspaces suffice to witness that an arbitrary family of
subspaces has zero intersection.  The index type need not itself be finite. -/
theorem exists_small_separating_subfamily (W : ι → Submodule K V)
    (hW : ∀ x : V, (∀ i, x ∈ W i) → x = 0) :
    ∃ s : Finset ι, s.card ≤ Module.finrank K V ∧
      ∀ x : V, (∀ i ∈ s, x ∈ W i) → x = 0 := by
  classical
  have key : ∀ n : ℕ, ∀ S : Submodule K V, Module.finrank K S = n →
      ∃ s : Finset ι, s.card ≤ n ∧
        ∀ x : V, x ∈ S → (∀ i ∈ s, x ∈ W i) → x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hdim
      by_cases hS : S = ⊥
      · refine ⟨∅, Nat.zero_le n, ?_⟩
        intro x hx _
        simpa only [hS, Submodule.mem_bot] using hx
      · obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S).mp hS
        have hi : ∃ i, x ∉ W i := by
          by_contra! hall
          exact hx0 (hW x hall)
        obtain ⟨i, hix⟩ := hi
        have hlt : S ⊓ W i < S := by
          refine lt_of_le_of_ne inf_le_left ?_
          intro heq
          have hx : x ∈ S ⊓ W i := by rw [heq]; exact hxS
          exact hix hx.2
        have hdimlt : Module.finrank K ↥(S ⊓ W i) < n := by
          rw [← hdim]
          exact Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨s, hs, hsep⟩ := ih _ hdimlt (S ⊓ W i) rfl
        refine ⟨insert i s, ?_, ?_⟩
        · exact (Finset.card_insert_le i s).trans (by omega)
        · intro y hyS hy
          apply hsep y ⟨hyS, hy i (Finset.mem_insert_self i s)⟩
          intro j hj
          exact hy j (Finset.mem_insert_of_mem hj)
  obtain ⟨s, hs, hsep⟩ := key (Module.finrank K V) ⊤ (by simp)
  exact ⟨s, hs, fun x hx => hsep x (Submodule.mem_top) hx⟩

end LinearSelection

section PrimaryGroups

variable (p : ℕ) (A : Type*) [AddCommGroup A]

/-- The actual subgroup of elements killed by `p`, not the quotient by `pA`. -/
def primeTorsion : AddSubgroup A where
  carrier := {x | p • x = 0}
  zero_mem' := nsmul_zero p
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [nsmul_add, hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    rw [smul_neg, hx, neg_zero]

instance primeTorsionModule : Module (ZMod p) (primeTorsion p A) :=
  AddCommGroup.zmodModule fun x => Subtype.ext x.property

variable {p A}

/-- In a primary abelian group, a subgroup with zero prime-torsion is zero.
The proof uses annihilating powers directly, so it does not require a finite
enumeration or an assumed classification of finite abelian groups. -/
theorem subgroup_eq_bot_of_prime_torsion_zero
    (hprimary : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    (S : AddSubgroup A)
    (hS : ∀ x : A, x ∈ S → p • x = 0 → x = 0) : S = ⊥ := by
  have key : ∀ n : ℕ, ∀ x : A, x ∈ S → p ^ n • x = 0 → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      simpa using hx
    | succ n ih =>
      intro x hx hxpow
      apply ih x hx
      apply hS (p ^ n • x) (S.nsmul_mem hx (p ^ n))
      simpa only [pow_succ, mul_nsmul] using hxpow
  apply le_antisymm
  · intro x hx
    rw [AddSubgroup.mem_bot]
    obtain ⟨n, hn⟩ := hprimary x
    exact key n x hx hn
  · exact bot_le

variable {ι : Type*} {B : ι → Type*} [∀ i, AddCommGroup (B i)]

/-- Coordinate projection to the factors selected by a finite set. -/
def selectedProjection (f : ∀ i, A →+ B i) (s : Finset ι) :
    A →+ (∀ i : s, B i.val) :=
  { toFun := fun x i => f i.val x
    map_zero' := by ext i; exact map_zero (f i.val)
    map_add' := by intros; ext i; exact map_add (f i.val) _ _ }

/-- A finite primary abelian group admits a faithful coordinate subfamily of
size at most the dimension of its actual prime-torsion subgroup. -/
theorem exists_small_faithful_projection [Fact p.Prime] [Finite A]
    (hprimary : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    (f : ∀ i, A →+ B i)
    (hfaithful : ∀ x : A, (∀ i, f i x = 0) → x = 0) :
    ∃ s : Finset ι,
      s.card ≤ Module.finrank (ZMod p) (primeTorsion p A) ∧
      Function.Injective (selectedProjection f s) := by
  classical
  let W : ι → Submodule (ZMod p) (primeTorsion p A) := fun i =>
    AddSubgroup.toZModSubmodule p ((f i).comp (primeTorsion p A).subtype).ker
  have hW : ∀ x : primeTorsion p A, (∀ i, x ∈ W i) → x = 0 := by
    intro x hx
    apply Subtype.ext
    apply hfaithful x.val
    intro i
    exact hx i
  obtain ⟨s, hs, hsep⟩ := exists_small_separating_subfamily W hW
  refine ⟨s, hs, ?_⟩
  apply (AddMonoidHom.ker_eq_bot_iff (selectedProjection f s)).mp
  apply subgroup_eq_bot_of_prime_torsion_zero hprimary
  intro x hx hpx
  have hzero : (⟨x, hpx⟩ : primeTorsion p A) = 0 := by
    apply hsep
    intro i hi
    have hcoordinate := congrFun hx (⟨i, hi⟩ : s)
    exact hcoordinate
  exact congrArg Subtype.val hzero

/-- Maximizing the image order among the bounded-size coordinate families
finds a faithful family.  The hypothesis is only a comparison of the computed
image orders; injectivity of the maximizing projection is the conclusion. -/
theorem maximal_image_projection_faithful [Fact p.Prime] [Finite A]
    (hprimary : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    (f : ∀ i, A →+ B i)
    (hfaithful : ∀ x : A, (∀ i, f i x = 0) → x = 0)
    (s : Finset ι)
    (hmax : ∀ t : Finset ι,
      t.card ≤ Module.finrank (ZMod p) (primeTorsion p A) →
      Nat.card (selectedProjection f t).range ≤ Nat.card (selectedProjection f s).range) :
    Function.Injective (selectedProjection f s) := by
  obtain ⟨t, ht, hinj⟩ := exists_small_faithful_projection hprimary f hfaithful
  have htr : Function.Bijective (selectedProjection f t).rangeRestrict :=
    ⟨AddMonoidHom.rangeRestrict_injective_iff.mpr hinj,
      AddMonoidHom.rangeRestrict_surjective _⟩
  have hcard : Nat.card A ≤ Nat.card (selectedProjection f s).range := by
    rw [Nat.card_eq_of_bijective _ htr]
    exact hmax t ht
  have hsr := (AddMonoidHom.rangeRestrict_surjective
    (selectedProjection f s)).bijective_of_nat_card_le hcard
  exact AddMonoidHom.rangeRestrict_injective_iff.mp hsr.1

end PrimaryGroups

section UniqueLifting

variable {P Q R : Type*} [Group P] [Group Q] [Group R]

/-- Surjective restriction maps whose composite is injective are both
bijective.  This is the exact algebraic reason an anchor yields unique lifts. -/
theorem bijective_restrictions_of_injective_composite
    (f : P →* Q) (g : Q →* R)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hgf : Function.Injective (g.comp f)) :
    Function.Bijective f ∧ Function.Bijective g := by
  have hfi : Function.Injective f := by
    intro x y hxy
    apply hgf
    exact congrArg g hxy
  have hgi : Function.Injective g := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    exact congrArg f (hgf hxy)
  exact ⟨⟨hfi, hf⟩, ⟨hgi, hg⟩⟩

/-- Each anchor element has exactly one lift through either intermediate
restriction once the composite is faithful. -/
theorem exists_unique_intermediate_lift
    (f : P →* Q) (g : Q →* R)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hgf : Function.Injective (g.comp f)) (r : R) :
    ∃! q : Q, g q = r := by
  obtain ⟨_, hgb⟩ := bijective_restrictions_of_injective_composite f g hf hg hgf
  obtain ⟨q, hq⟩ := hgb.2 r
  exact ⟨q, hq, fun q' hq' => hgb.1 (hq'.trans hq.symm)⟩

/-- Under an injective restriction map, subgroup membership and quotient-coset
equality can be checked in the image subgroup.  Inertia is the intended
application, but no inertia interpretation is assumed here. -/
theorem coset_relation_iff_image_relation (f : P →* Q)
    (hf : Function.Injective f) (I : Subgroup P) (x y : P) :
    x⁻¹ * y ∈ I ↔ (f x)⁻¹ * f y ∈ I.map f := by
  rw [← map_inv, ← map_mul]
  constructor
  · intro h
    exact ⟨x⁻¹ * y, h, rfl⟩
  · rintro ⟨z, hz, heq⟩
    exact hf heq ▸ hz

end UniqueLifting

end Paper2.FaithfulProjection
