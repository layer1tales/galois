import Mathlib

/-!
# Group actions and restriction maps used in Paper II

This file formalizes the group-theoretic parts of Section 2's recognition
argument and the subgroup completion step of Section 5. The objects are
Mathlib groups, actions, stabilizers, subgroups, and homomorphisms.

No statement here asserts the number-field recognition algorithm, extension
of field automorphisms, or the cyclotomic ramification theorem. Those are
separate mathematical inputs to the manuscript's use of these lemmas.
-/

namespace Paper2

namespace GroupActions

section CommutativeAction

variable {G X : Type*} [CommGroup G] [MulAction G X]
  [MulAction.IsPretransitive G X]

/-- In a transitive commutative action, fixing one point implies fixing every
point. Faithfulness is not needed for this intermediate assertion. -/
theorem fixes_all_of_fixes_one (g : G) (x : X) (hx : g • x = x) :
    ∀ y : X, g • y = y := by
  intro y
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G x y
  calc
    g • (k • x) = (g * k) • x := (mul_smul g k x).symm
    _ = (k * g) • x := by rw [mul_comm g k]
    _ = k • (g • x) := mul_smul k g x
    _ = k • x := congrArg (fun z : X => k • z) hx

variable [FaithfulSMul G X]

/-- The point stabilizers in a faithful transitive commutative action are
trivial. This is the freeness assertion in the paper's regularity argument. -/
theorem eq_one_of_fixes_point (g : G) (x : X) (hx : g • x = x) : g = 1 := by
  apply eq_of_smul_eq_smul (α := X)
  intro y
  simpa using fixes_all_of_fixes_one g x hx y

theorem stabilizer_eq_bot (x : X) : MulAction.stabilizer G x = ⊥ := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  constructor
  · exact eq_one_of_fixes_point g x
  · intro h
    simp [h]

/-- Evaluation at any point is injective; transitivity then makes the action
regular. The statement does not require finiteness. -/
theorem evaluation_injective (x : X) : Function.Injective (fun g : G => g • x) := by
  intro g h hgh
  apply eq_of_smul_eq_smul (α := X)
  intro y
  obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G x y
  calc
    g • (k • x) = (g * k) • x := (mul_smul g k x).symm
    _ = (k * g) • x := by rw [mul_comm g k]
    _ = k • (g • x) := mul_smul k g x
    _ = k • (h • x) := congrArg (fun z : X => k • z) hgh
    _ = (k * h) • x := (mul_smul k h x).symm
    _ = (h * k) • x := by rw [mul_comm k h]
    _ = h • (k • x) := mul_smul h k x

theorem evaluation_bijective (x : X) : Function.Bijective (fun g : G => g • x) :=
  ⟨evaluation_injective x, MulAction.surjective_smul G x⟩

/-- An explicit regular-action equivalence, depending on the chosen base point. -/
noncomputable def regularEquiv (x : X) : G ≃ X :=
  Equiv.ofBijective (fun g : G => g • x) (evaluation_bijective x)

/-- The group order equals the orbit size in the finite case used in Section 2. -/
theorem card_eq_card_of_regular [Fintype G] [Fintype X] (x : X) :
    Fintype.card G = Fintype.card X :=
  Fintype.card_congr (regularEquiv x)

end CommutativeAction

section RestrictionMaps

variable {G : Type*} [Group G]
variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]

/-- Commutativity is detected by a jointly injective family of homomorphisms.
Surjectivity is unnecessary when only their images are tested. -/
theorem commutative_iff_restriction_images_commute
    (ρ : ∀ i, G →* A i)
    (jointly_injective : ∀ g h : G, (∀ i, ρ i g = ρ i h) → g = h) :
    (∀ g h : G, g * h = h * g) ↔
      (∀ i, ∀ g h : G, ρ i g * ρ i h = ρ i h * ρ i g) := by
  constructor
  · intro hcomm i g h
    simpa only [map_mul] using congrArg (ρ i) (hcomm g h)
  · intro hcomm g h
    apply jointly_injective
    intro i
    simpa only [map_mul] using hcomm i g h

/-- The abstract restriction-map criterion in the recognition lemma. In the application,
normality provides surjectivity of each restriction and the compositum
provides joint injectivity. No field-theoretic assertions are assumed here. -/
theorem commutative_iff_surjective_restrictions_commute
    (ρ : ∀ i, G →* A i)
    (jointly_injective : ∀ g h : G, (∀ i, ρ i g = ρ i h) → g = h)
    (surjective : ∀ i, Function.Surjective (ρ i)) :
    (∀ g h : G, g * h = h * g) ↔
      (∀ i, ∀ a b : A i, a * b = b * a) := by
  constructor
  · intro hcomm i a b
    obtain ⟨g, rfl⟩ := surjective i a
    obtain ⟨h, rfl⟩ := surjective i b
    simpa only [map_mul] using congrArg (ρ i) (hcomm g h)
  · intro hcomm
    exact (commutative_iff_restriction_images_commute ρ jointly_injective).mpr
      (fun i g h => hcomm i (ρ i g) (ρ i h))

end RestrictionMaps

section Completion

variable {G Q : Type*} [Group G] [Group Q]

/-- A subgroup that contains the kernel and has full image is the whole group.
This is the final abstract step after adjoining lifts that generate the
cyclotomic quotient. Neither group is required to be commutative or finite. -/
theorem eq_top_of_kernel_le_and_map_eq_top
    (f : G →* Q) (S : Subgroup G)
    (hker : f.ker ≤ S) (himage : S.map f = ⊤) : S = ⊤ := by
  apply top_unique
  intro g _
  have hfg : f g ∈ S.map f := by rw [himage]; trivial
  obtain ⟨s, hs, hfs⟩ := hfg
  have hdiff : s⁻¹ * g ∈ f.ker := by
    change f (s⁻¹ * g) = 1
    simp [hfs]
  have hproduct := S.mul_mem hs (hker hdiff)
  simpa using hproduct

/-- Quotient-group specialization used when the subgroup already contains
all inertia generators and the added elements generate the remaining quotient. -/
theorem eq_top_of_quotient_image_eq_top
    (N S : Subgroup G) [N.Normal]
    (hNS : N ≤ S) (himage : S.map (QuotientGroup.mk' N) = ⊤) : S = ⊤ := by
  apply eq_top_of_kernel_le_and_map_eq_top (QuotientGroup.mk' N) S
  · simpa only [QuotientGroup.ker_mk'] using hNS
  · exact himage

end Completion

end GroupActions

end Paper2
