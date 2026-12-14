import Mathlib

/-!
# Paper III: checked structural and algebraic companion

Lean toolchain: leanprover/lean4:v4.19.0
Mathlib commit: c44e0c8ee63ca166450922a373c7409c5d26b00b

This standalone source proves the finite normal-core lemma and its index
consequence, the algebra underlying quadratic square-class descent, and the
exact Boolean common-sheet invariant. It also reconciles the manuscript and
mathlib commutator conventions. It does not formalize the main Galois
reconstruction algorithms, arithmetic selector estimates, general height
reset, or polynomial bit-complexity theorems.

All mathematical hypotheses occur in the theorem types. No hypothesis
asserts the normal-core conclusion, a character-count bound, or the main
algorithmic result. The final section prints the type and dependency axioms
of every theorem in this file. The companion is a proof document, not an
implementation of the reconstruction algorithms.
-/

/-!
# The manuscript and mathlib commutator conventions

The manuscript uses `x⁻¹ * y⁻¹ * x * y`; mathlib uses
`⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. Their generated subgroup commutators
coincide in every group. Their element commutators coincide when the
relevant commutator is central, as in the normal-core pairing.
-/

namespace Paper3.CommutatorConvention

variable {G : Type*} [Group G]

theorem manuscript_commutator_as_inverse_arguments (x y : G) :
    x⁻¹ * y⁻¹ * x * y = ⁅x⁻¹, y⁻¹⁆ := by
  simp only [commutatorElement_def, inv_inv]

/-- The subgroup `[A,B]` is independent of these two element conventions. -/
theorem subgroup_convention_eq (A B : Subgroup G) :
    Subgroup.closure {z : G | ∃ x ∈ A, ∃ y ∈ B, x⁻¹ * y⁻¹ * x * y = z} =
      ⁅A, B⁆ := by
  rw [Subgroup.commutator_def]
  congr 1
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x⁻¹, A.inv_mem hx, y⁻¹, B.inv_mem hy, ?_⟩
    simpa only [commutatorElement_def, inv_inv] using hxy
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨x⁻¹, A.inv_mem hx, y⁻¹, B.inv_mem hy, ?_⟩
    simpa only [commutatorElement_def, inv_inv] using hxy

/-- The actual pairing values agree under the manuscript's centrality hypothesis. -/
theorem central_element_convention_eq (x y : G)
    (hcentral : ⁅x, y⁆ ∈ Subgroup.center G) :
    x⁻¹ * y⁻¹ * x * y = ⁅x, y⁆ := by
  calc
    x⁻¹ * y⁻¹ * x * y =
        (x⁻¹ * y⁻¹) * ⁅x, y⁆ * (x⁻¹ * y⁻¹)⁻¹ := by
      simp only [commutatorElement_def]
      group
    _ = ⁅x, y⁆ := by
      rw [Subgroup.mem_center_iff.mp hcentral (x⁻¹ * y⁻¹), mul_inv_cancel_right]

end Paper3.CommutatorConvention

/-!
# Normal-core pairing for central mixed commutators

This file formalizes the finite-group lemma `ca:core` of Paper III.
The hypotheses below are ordinary group hypotheses: `R` is normal,
`N ≤ R`, `R ≤ N.normalizer`, and the mixed commutator subgroup lies
in a central subgroup `C`.  No arithmetic algorithm or complexity
claim is an assumption or conclusion of this file.
-/

namespace Paper3.NormalCore

variable {G : Type*} [Group G]

/-- Conjugation fixes a central element. -/
theorem central_conjugate {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    g * z * g⁻¹ = z := by
  rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

/-- The commutator is multiplicative in its second argument when the
relevant mixed commutator is central. -/
theorem commutator_mul_right (x g h : G)
    (hxh : ⁅x, h⁆ ∈ Subgroup.center G) :
    ⁅x, g * h⁆ = ⁅x, g⁆ * ⁅x, h⁆ := by
  calc
    ⁅x, g * h⁆ = ⁅x, g⁆ * (g * ⁅x, h⁆ * g⁻¹) := by
      simp only [commutatorElement_def]
      group
    _ = ⁅x, g⁆ * ⁅x, h⁆ := by rw [central_conjugate hxh]

/-- The commutator is multiplicative in its first argument when the
relevant mixed commutators are central. -/
theorem commutator_mul_left (x y g : G)
    (hxg : ⁅x, g⁆ ∈ Subgroup.center G)
    (hyg : ⁅y, g⁆ ∈ Subgroup.center G) :
    ⁅x * y, g⁆ = ⁅x, g⁆ * ⁅y, g⁆ := by
  calc
    ⁅x * y, g⁆ = (x * ⁅y, g⁆ * x⁻¹) * ⁅x, g⁆ := by
      simp only [commutatorElement_def]
      group
    _ = ⁅y, g⁆ * ⁅x, g⁆ := by rw [central_conjugate hyg]
    _ = ⁅x, g⁆ * ⁅y, g⁆ := Subgroup.mem_center_iff.mp hxg _

/-- A subgroup of the center carries the inherited commutative multiplication. -/
def centralIsMulCommutative (C : Subgroup G) (hC : C ≤ Subgroup.center G) :
    IsMulCommutative C :=
  ⟨⟨fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hC y.property) x)⟩⟩

section Pairing

variable (R N C : Subgroup G) [R.Normal] [IsMulCommutative C]
variable (hNR : N ≤ R) (hNorm : R ≤ N.normalizer)
variable (hMixed : ⁅R, (⊤ : Subgroup G)⁆ ≤ C)
variable (hC : C ≤ Subgroup.center G)

/-- `C/(N ∩ C)`, represented by the preimage of `N` in the subgroup `C`. -/
abbrev CentralTarget := C ⧸ N.subgroupOf C

omit [R.Normal] [IsMulCommutative C] in
include hNR hMixed in
theorem commutator_mem_target (x : N) (g : G) : ⁅(x : G), g⁆ ∈ C :=
  hMixed (Subgroup.commutator_mem_commutator (hNR x.property) (Subgroup.mem_top g))

/-- The character on `G` attached to an element of `N`, before factoring
through `G/R`. -/
def rawCharacter (x : N) : G →* CentralTarget N C where
  toFun g := QuotientGroup.mk (⟨⁅(x : G), g⁆,
    commutator_mem_target R N C hNR hMixed x g⟩ : C)
  map_one' := by
    apply (QuotientGroup.eq_one_iff _).mpr
    change ⁅(x : G), (1 : G)⁆ ∈ N
    simpa using N.one_mem
  map_mul' g h := by
    apply congrArg (QuotientGroup.mk : C → CentralTarget N C)
    apply Subtype.ext
    exact commutator_mul_right (x : G) g h
      (hC (commutator_mem_target R N C hNR hMixed x h))

omit [R.Normal] in
theorem rawCharacter_eq_one_iff (x : N) (g : G) :
    rawCharacter R N C hNR hMixed hC x g = 1 ↔ ⁅(x : G), g⁆ ∈ N := by
  change (QuotientGroup.mk _ : CentralTarget N C) = 1 ↔ _
  exact QuotientGroup.eq_one_iff _

omit [R.Normal] in
include hNorm in
/-- Normality of `N` inside `R` is precisely what makes the character
trivial on `R`. -/
theorem relative_subgroup_in_kernel (x : N) :
    R ≤ (rawCharacter R N C hNR hMixed hC x).ker := by
  intro r hr
  rw [MonoidHom.mem_ker, rawCharacter_eq_one_iff]
  have hc : r * (x : G)⁻¹ * r⁻¹ ∈ N :=
    (Subgroup.mem_normalizer_iff.mp (hNorm hr) _).mp (N.inv_mem x.property)
  simpa only [commutatorElement_def, mul_assoc] using N.mul_mem x.property hc

/-- The character `gR ↦ [x,g] mod (N ∩ C)`. -/
def quotientCharacter (x : N) : (G ⧸ R) →* CentralTarget N C :=
  QuotientGroup.lift R (rawCharacter R N C hNR hMixed hC x)
    (relative_subgroup_in_kernel R N C hNR hNorm hMixed hC x)

@[simp]
theorem quotientCharacter_mk (x : N) (g : G) :
    quotientCharacter R N C hNR hNorm hMixed hC x (QuotientGroup.mk g) =
      rawCharacter R N C hNR hMixed hC x g := rfl

/-- The manuscript's pairing, as an actual homomorphism into a group
of actual quotient homomorphisms. -/
def pairing : N →* ((G ⧸ R) →* CentralTarget N C) where
  toFun := quotientCharacter R N C hNR hNorm hMixed hC
  map_one' := by
    apply MonoidHom.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g => simp [rawCharacter, Subgroup.mem_subgroupOf, N.one_mem]
  map_mul' x y := by
    apply MonoidHom.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change rawCharacter R N C hNR hMixed hC (x * y) g =
        rawCharacter R N C hNR hMixed hC x g * rawCharacter R N C hNR hMixed hC y g
      apply congrArg (QuotientGroup.mk : C → CentralTarget N C)
      apply Subtype.ext
      exact commutator_mul_left (x : G) (y : G) g
        (hC (commutator_mem_target R N C hNR hMixed x g))
        (hC (commutator_mem_target R N C hNR hMixed y g))

/-- A commutator test for membership in the normal core. -/
theorem mem_core_iff_commutators (N : Subgroup G) (x : N) :
    (x : G) ∈ N.normalCore ↔ ∀ g : G, ⁅(x : G), g⁆ ∈ N := by
  constructor
  · intro hx g
    have hconj : g * (x : G) * g⁻¹ ∈ N := hx g
    have hm := N.mul_mem x.property (N.inv_mem hconj)
    simpa only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc] using hm
  · intro hx g
    have hm := N.mul_mem (N.inv_mem (hx g)) x.property
    simpa only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc,
      inv_mul_cancel, mul_one] using hm

/-- The kernel consists of exactly the elements whose every conjugate
stays in `N`, with no cyclicity or finiteness assumption. -/
theorem pairing_eq_one_iff (x : N) :
    pairing R N C hNR hNorm hMixed hC x = 1 ↔ (x : G) ∈ N.normalCore := by
  rw [mem_core_iff_commutators]
  constructor
  · intro hx g
    apply (rawCharacter_eq_one_iff R N C hNR hMixed hC x g).mp
    exact congrArg (fun f : (G ⧸ R) →* CentralTarget N C =>
      f (QuotientGroup.mk g)) hx
  · intro hx
    apply MonoidHom.ext
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      exact (rawCharacter_eq_one_iff R N C hNR hMixed hC x g).mpr (hx g)

/-- Equality of subgroups, rather than a hypothesis identifying the kernel. -/
theorem pairing_kernel_eq :
    (pairing R N C hNR hNorm hMixed hC).ker = N.normalCore.subgroupOf N := by
  ext x
  exact pairing_eq_one_iff R N C hNR hNorm hMixed hC x

end Pairing

/-- Passing to the normal core does not change intersection with a
central subgroup. This is the identity used after the degree bound. -/
theorem normalCore_inter_central (N C : Subgroup G) (hC : C ≤ Subgroup.center G) :
    N.normalCore ⊓ C = N ⊓ C := by
  apply le_antisymm
  · exact inf_le_inf N.normalCore_le le_rfl
  · intro x hx
    refine ⟨?_, hx.2⟩
    intro g
    rw [central_conjugate (hC hx.2) g]
    exact hx.1

end Paper3.NormalCore


namespace Paper3.NormalCore

/-- Homomorphisms from a finite group to a finite cyclic group are
bounded in number by the order of the source abelianization.

The proof embeds the cyclic target in complex roots of unity, then
uses mathlib's proved duality theorem for finite abelian groups.
No character-count inequality is assumed. -/
theorem card_cyclic_characters_le (Q K : Type*)
    [Group Q] [Finite Q] [CommGroup K] [Finite K] [IsCyclic K] :
    Nat.card (Q →* K) ≤ Nat.card (Abelianization Q) := by
  classical
  letI : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  let e : K ≃* rootsOfUnity (Nat.card K) ℂ :=
    mulEquivOfCyclicCardEq
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity ℂ (Nat.card K)).symm
  let j : K →* ℂˣ := (rootsOfUnity (Nat.card K) ℂ).subtype.comp e.toMonoidHom
  have hj : Function.Injective j := by
    intro x y h
    apply e.injective
    exact Subtype.ext h
  let F : (Q →* K) → (Abelianization Q →* ℂˣ) :=
    fun f => Abelianization.lift (j.comp f)
  have hF : Function.Injective F := by
    intro f g h
    apply MonoidHom.ext
    intro q
    apply hj
    exact congrArg (fun ψ : Abelianization Q →* ℂˣ => ψ (Abelianization.of q)) h
  let dual : (Abelianization Q →* ℂˣ) ≃* Abelianization Q :=
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Abelianization Q) ℂ).some
  letI : Finite (Abelianization Q →* ℂˣ) :=
    Finite.of_equiv (Abelianization Q) dual.symm.toEquiv
  calc
    Nat.card (Q →* K) ≤ Nat.card (Abelianization Q →* ℂˣ) :=
      Nat.card_le_card_of_injective F hF
    _ = Nat.card (Abelianization Q) := Nat.card_congr dual.toEquiv


end Paper3.NormalCore

namespace Paper3.NormalCore

variable {G : Type*} [Group G] [Finite G]

/-- The full finite normal-core bound for a central subgroup containing
the mixed commutators. `hNorm` says that `N` is normal inside `R`.
The target's cyclicity is a mathematical hypothesis from the manuscript. -/
theorem normalCore_index_le (R N C : Subgroup G) [R.Normal] [IsMulCommutative C]
    (hNR : N ≤ R) (hNorm : R ≤ N.normalizer)
    (hMixed : ⁅R, (⊤ : Subgroup G)⁆ ≤ C)
    (hC : C ≤ Subgroup.center G) [IsCyclic (CentralTarget N C)] :
    N.normalCore.relindex N ≤ Nat.card (Abelianization (G ⧸ R)) := by
  classical
  let f := pairing R N C hNR hNorm hMixed hC
  have hk : f.ker = N.normalCore.subgroupOf N :=
    pairing_kernel_eq R N C hNR hNorm hMixed hC
  letI : Finite ((G ⧸ R) →* CentralTarget N C) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  calc
    N.normalCore.relindex N = f.ker.index := by rw [hk]; rfl
    _ = Nat.card f.range := Subgroup.index_ker f
    _ ≤ Nat.card ((G ⧸ R) →* CentralTarget N C) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ ≤ Nat.card (Abelianization (G ⧸ R)) :=
      card_cyclic_characters_le (G ⧸ R) (CentralTarget N C)

/-- Exact specialization to Paper III, Lemma `ca:core`.

`N.subgroupOf R` is normal and `N ≤ R`, so the hypothesis is exactly
`N ◁ R`.  The local instance records the elementary fact that a central
subgroup is commutative.  The quotient is `C₀/(N ∩ C₀)` with
`C₀ = [G,R]`.  The inequality is `[N : core_G(N)] ≤ |(G/R)^ab|`.
-/
theorem manuscript_normalCore_bound (R N : Subgroup G)
    [R.Normal] [(N.subgroupOf R).Normal] (hNR : N ≤ R)
    (hcentral : ⁅(⊤ : Subgroup G), R⁆ ≤ Subgroup.center G) :
    letI := centralIsMulCommutative ⁅(⊤ : Subgroup G), R⁆ hcentral
    IsCyclic (CentralTarget N ⁅(⊤ : Subgroup G), R⁆) →
      N.normalCore.relindex N ≤ Nat.card (Abelianization (G ⧸ R)) := by
  letI := centralIsMulCommutative ⁅(⊤ : Subgroup G), R⁆ hcentral
  intro hcyclic
  letI := hcyclic
  apply normalCore_index_le R N ⁅(⊤ : Subgroup G), R⁆ hNR
    (Subgroup.le_normalizer_of_normal_subgroupOf hNR) _ hcentral
  rw [Subgroup.commutator_comm]

/-- The group-index consequence used in the small absolute-cover argument.
The Galois correspondence and the construction of local fields are outside
the formalization; this theorem proves the exact index calculation. -/
theorem manuscript_degree_index_bound (R N : Subgroup G)
    [R.Normal] [(N.subgroupOf R).Normal] (hNR : N ≤ R)
    (hcentral : ⁅(⊤ : Subgroup G), R⁆ ≤ Subgroup.center G)
    (n : ℕ) (hlocal : N.relindex R ≤ n ^ 2) :
    letI := centralIsMulCommutative ⁅(⊤ : Subgroup G), R⁆ hcentral
    IsCyclic (CentralTarget N ⁅(⊤ : Subgroup G), R⁆) →
      N.normalCore.index ≤
        R.index * Nat.card (Abelianization (G ⧸ R)) * n ^ 2 := by
  letI := centralIsMulCommutative ⁅(⊤ : Subgroup G), R⁆ hcentral
  intro hcyclic
  have hcore := manuscript_normalCore_bound R N hNR hcentral hcyclic
  calc
    N.normalCore.index = N.normalCore.relindex N * (N.relindex R * R.index) := by
      rw [Subgroup.relindex_mul_index hNR,
        Subgroup.relindex_mul_index N.normalCore_le]
    _ ≤ Nat.card (Abelianization (G ⧸ R)) * (n ^ 2 * R.index) :=
      Nat.mul_le_mul hcore (Nat.mul_le_mul_right R.index hlocal)
    _ = R.index * Nat.card (Abelianization (G ⧸ R)) * n ^ 2 := by ring


end Paper3.NormalCore

/-!
# Algebraic foundations for quadratic square-class descent

This file formalizes the algebraic part of Proposition `prop:sqtower` in
Paper III. It does not assert the complexity, height, ramification, or
algorithmic claims of that proposition.

The quadratic restriction theorem uses an explicit two-coordinate
presentation of a quadratic field extension. Its spanning and independence
assumptions are precisely the assertion that `1, r` is a basis; no square-class
conclusion is assumed.
-/

namespace Paper3.SquareClassDescent

section Hilbert90

variable {K : Type*} [Field K]

/-- An explicit, nonzero square multiplier witnesses equality of square classes. -/
def SameSquareClass (x y : K) : Prop :=
  ∃ u : K, u ≠ 0 ∧ x = y * u ^ 2

theorem sameSquareClass_refl (x : K) : SameSquareClass x x := by
  exact ⟨1, one_ne_zero, by simp⟩

theorem sameSquareClass_symm {x y : K} (h : SameSquareClass x y) :
    SameSquareClass y x := by
  obtain ⟨u, hu, hxy⟩ := h
  refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
  rw [hxy]
  field_simp

theorem sameSquareClass_trans {x y z : K}
    (hxy : SameSquareClass x y) (hyz : SameSquareClass y z) :
    SameSquareClass x z := by
  obtain ⟨u, hu, hx⟩ := hxy
  obtain ⟨v, hv, hy⟩ := hyz
  refine ⟨v * u, mul_ne_zero hv hu, ?_⟩
  rw [hx, hy]
  ring

/-- The displayed Hilbert--90 identity in the quadratic-tower proof. -/
theorem norm_square_identity (σ : K →+* K) (x z : K)
    (hz : z ^ 2 = x * σ x) :
    (x + z) ^ 2 = x * (x + σ x + 2 * z) := by
  calc
    (x + z) ^ 2 = x ^ 2 + 2 * x * z + z ^ 2 := by ring
    _ = x * (x + σ x + 2 * z) := by rw [hz]; ring

/-- One of the two norm roots is usable; characteristic two is excluded explicitly. -/
theorem usable_norm_square_root (σ : K →+* K) (x z : K)
    (htwo : (2 : K) ≠ 0) (hx : x ≠ 0)
    (hz : z ^ 2 = x * σ x) :
    ∃ w : K, (w = z ∨ w = -z) ∧ w ^ 2 = x * σ x ∧ x + w ≠ 0 := by
  by_cases hplus : x + z = 0
  · refine ⟨-z, Or.inr rfl, ?_, ?_⟩
    · simpa using hz
    · intro hminus
      have hbad : (2 : K) * x = 0 := by linear_combination hplus + hminus
      exact mul_ne_zero htwo hx hbad
  · exact ⟨z, Or.inl rfl, hz, hplus⟩

/-- The descended representative is nonzero and lies in the original square class. -/
theorem descent_same_square_class (σ : K →+* K) (x z : K)
    (hx : x ≠ 0) (hz : z ^ 2 = x * σ x) (hplus : x + z ≠ 0) :
    let c := x + σ x + 2 * z
    c ≠ 0 ∧ SameSquareClass x c := by
  dsimp
  have hid := norm_square_identity σ x z hz
  have hc : x + σ x + 2 * z ≠ 0 := by
    intro hc
    rw [hc, mul_zero] at hid
    exact (pow_ne_zero 2 hplus) hid
  refine ⟨hc, x / (x + z), div_ne_zero hx hplus, ?_⟩
  field_simp
  linear_combination x * hid

/-- The trace expression really is fixed by an involution. -/
theorem descent_representative_fixed (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (x z : K) (hzfixed : σ z = z) :
    σ (x + σ x + 2 * z) = x + σ x + 2 * z := by
  simp only [map_add, map_mul, map_ofNat, hσ x, hzfixed]
  ring

/-- Replacing a radical by a nonzero scalar multiple preserves its squared class. -/
theorem square_of_scaled_radical {a r t : K} (hr : r ^ 2 = a) (ht : t ≠ 0) :
    SameSquareClass ((t * r) ^ 2) a := by
  refine ⟨t, ht, ?_⟩
  rw [mul_pow, hr]
  ring

end Hilbert90

section QuadraticRestriction

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Explicit coordinates for a quadratic extension, independently of algorithms. -/
structure QuadraticPresentation where
  radicand : F
  root : K
  root_sq : root ^ 2 = algebraMap F K radicand
  spanning : ∀ y : K, ∃ u v : F,
    y = algebraMap F K u + algebraMap F K v * root
  independent : ∀ u v : F,
    algebraMap F K u + algebraMap F K v * root = 0 → u = 0 ∧ v = 0

/-- Coefficients of a square in the basis `1, root`. -/
theorem square_coordinates (Q : QuadraticPresentation (F := F) (K := K)) (u v : F) :
    (algebraMap F K u + algebraMap F K v * Q.root) ^ 2 =
      algebraMap F K (u ^ 2 + Q.radicand * v ^ 2) +
        algebraMap F K (2 * u * v) * Q.root := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  calc
    (algebraMap F K u + algebraMap F K v * Q.root) ^ 2 =
        algebraMap F K u ^ 2 + Q.root ^ 2 * algebraMap F K v ^ 2 +
          2 * algebraMap F K u * algebraMap F K v * Q.root := by ring
    _ = _ := by rw [Q.root_sq]

/--
The restriction kernel on square classes consists exactly of the radicand class.
The statement includes zero for a clean ring-level interface; on nonzero inputs
it is exactly the square-class kernel used in the manuscript.
-/
theorem square_in_extension_iff (Q : QuadraticPresentation (F := F) (K := K))
    (htwo : (2 : F) ≠ 0) (c : F) :
    IsSquare (algebraMap F K c) ↔
      IsSquare c ∨ ∃ v : F, c = Q.radicand * v ^ 2 := by
  constructor
  · intro hc
    obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp hc
    obtain ⟨u, v, hycoord⟩ := Q.spanning y
    have hsq : algebraMap F K (u ^ 2 + Q.radicand * v ^ 2) +
        algebraMap F K (2 * u * v) * Q.root = algebraMap F K c := by
      rw [← square_coordinates Q u v, ← hycoord, ← hy]
    have heq : algebraMap F K (u ^ 2 + Q.radicand * v ^ 2 - c) +
        algebraMap F K (2 * u * v) * Q.root = 0 := by
      calc
        _ = (algebraMap F K (u ^ 2 + Q.radicand * v ^ 2) +
          algebraMap F K (2 * u * v) * Q.root) - algebraMap F K c := by
            rw [map_sub]
            ring
        _ = 0 := sub_eq_zero.mpr hsq
    obtain ⟨hbase, hcross⟩ := Q.independent _ _ heq
    have huv : u = 0 ∨ v = 0 := by
      rcases mul_eq_zero.mp hcross with h | h
      · exact Or.inl ((mul_eq_zero.mp h).resolve_left htwo)
      · exact Or.inr h
    rcases huv with hu | hv
    · right
      refine ⟨v, ?_⟩
      simpa [hu] using (sub_eq_zero.mp hbase).symm
    · left
      refine (isSquare_iff_exists_sq c).mpr ⟨u, ?_⟩
      simpa [hv] using (sub_eq_zero.mp hbase).symm
  · rintro (hc | ⟨v, hv⟩)
    · exact hc.map (algebraMap F K)
    · apply (isSquare_iff_exists_sq _).mpr
      refine ⟨algebraMap F K v * Q.root, ?_⟩
      rw [hv, map_mul, map_pow, mul_pow, Q.root_sq]
      ring

/-- The root cannot vanish in a genuine quadratic presentation. -/
theorem root_ne_zero (Q : QuadraticPresentation (F := F) (K := K)) : Q.root ≠ 0 := by
  intro hr
  have h := (Q.independent 0 1 (by simp [hr])).2
  exact one_ne_zero h

/-- The radicand is necessarily nonzero. -/
theorem radicand_ne_zero (Q : QuadraticPresentation (F := F) (K := K)) :
    Q.radicand ≠ 0 := by
  intro ha
  have hr := Q.root_sq
  rw [ha, map_zero] at hr
  exact pow_ne_zero 2 (root_ne_zero Q) hr

/-- Independence excludes a square radicand, so its class is nontrivial. -/
theorem radicand_not_square (Q : QuadraticPresentation (F := F) (K := K)) :
    ¬ IsSquare Q.radicand := by
  intro ha
  obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq Q.radicand).mp ha
  have hr : Q.root ^ 2 = (algebraMap F K u) ^ 2 := by
    rw [Q.root_sq, hu, map_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with hr | hr
  · have h := (Q.independent (-u) 1 (by simp [hr])).2
    exact one_ne_zero h
  · have h := (Q.independent u 1 (by simp [hr])).2
    exact one_ne_zero h

/-- Multiplicative form of the restriction-kernel theorem on nonzero classes. -/
theorem square_in_extension_iff_classes
    (Q : QuadraticPresentation (F := F) (K := K))
    (htwo : (2 : F) ≠ 0) {c : F} (hc : c ≠ 0) :
    IsSquare (algebraMap F K c) ↔
      SameSquareClass c 1 ∨ SameSquareClass c Q.radicand := by
  rw [square_in_extension_iff Q htwo c]
  constructor
  · rintro (hsq | ⟨v, hv⟩)
    · obtain ⟨u, hu⟩ := (isSquare_iff_exists_sq c).mp hsq
      left
      refine ⟨u, ?_, ?_⟩
      · intro hz
        exact hc (by simpa [hz] using hu)
      · simpa using hu
    · right
      refine ⟨v, ?_, hv⟩
      intro hz
      exact hc (by simpa [hz] using hv)
  · rintro (⟨u, _, hu⟩ | ⟨v, _, hv⟩)
    · left
      exact (isSquare_iff_exists_sq c).mpr ⟨u, by simpa using hu⟩
    · exact Or.inr ⟨v, hv⟩

/--
A norm-square relation produces an actual lower-field square-class
representative, using the nontrivial quadratic automorphism.
-/
theorem quadratic_norm_square_descent
    (Q : QuadraticPresentation (F := F) (K := K))
    (σ : K ≃ₐ[F] K) (hσroot : σ Q.root = -Q.root)
    (x : K) (z : F) (hx : x ≠ 0)
    (hz : (algebraMap F K z) ^ 2 = x * σ x)
    (hplus : x + algebraMap F K z ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ SameSquareClass x (algebraMap F K c) := by
  obtain ⟨u, v, hcoord⟩ := Q.spanning x
  have htrace : x + σ x + 2 * algebraMap F K z =
      algebraMap F K (2 * u + 2 * z) := by
    rw [hcoord]
    simp only [map_add, map_mul, AlgEquiv.commutes, hσroot, map_ofNat]
    ring
  obtain ⟨hc, hclass⟩ :=
    descent_same_square_class σ.toRingEquiv.toRingHom x (algebraMap F K z) hx hz hplus
  change x + σ x + 2 * algebraMap F K z ≠ 0 at hc
  change SameSquareClass x (x + σ x + 2 * algebraMap F K z) at hclass
  rw [htrace] at hc hclass
  refine ⟨2 * u + 2 * z, ?_, hclass⟩
  intro hzero
  exact hc (by rw [hzero, map_zero])

/--
The shortening expression `(w - ρ w)^2` is a nonzero lower-field element
in exactly the original radicand square class. This is an algebraic statement;
the procedure for finding `w` and its height bounds are not assumed or proved.
-/
theorem shortening_preserves_square_class
    (Q : QuadraticPresentation (F := F) (K := K))
    (ρ : K ≃ₐ[F] K) (hρroot : ρ Q.root = -Q.root)
    (w : K) (hnotfixed : ρ w ≠ w) :
    ∃ c : F, c ≠ 0 ∧
      algebraMap F K c = (w - ρ w) ^ 2 ∧ SameSquareClass c Q.radicand := by
  obtain ⟨u, v, hcoord⟩ := Q.spanning w
  have hdiff : w - ρ w = algebraMap F K (2 * v) * Q.root := by
    rw [hcoord]
    simp only [map_add, map_mul, AlgEquiv.commutes, hρroot, map_ofNat]
    ring
  have ht : 2 * v ≠ 0 := by
    intro hz
    have heq : w - ρ w = 0 := by rw [hdiff, hz, map_zero, zero_mul]
    exact hnotfixed (sub_eq_zero.mp heq).symm
  refine ⟨Q.radicand * (2 * v) ^ 2,
    mul_ne_zero (radicand_ne_zero Q) (pow_ne_zero 2 ht), ?_, ⟨2 * v, ht, rfl⟩⟩
  simp only [hdiff, map_mul, map_pow, mul_pow, Q.root_sq]
  ring

end QuadraticRestriction

end Paper3.SquareClassDescent

/-!
# Persistent projectors and one common sheet

This file formalizes the exact Boolean-sheet invariant used by Lemma
`ar:protocol` in Paper III. Sheets and coordinate sets are arbitrary types;
the results are not finite tests of particular groups. The arithmetic proof
that a selector has these Boolean readings at a witness prime is outside
this module. All nonemptiness hypotheses are displayed explicitly.
-/

namespace Paper3.CoherentProjectors

section PredicateProjectors

variable {Sheet K : Type*} [Field K]

/-- The exact Boolean reading of one selector on a sheet. -/
noncomputable def selector (p : Sheet → Prop) (s : Sheet) : K := by
  classical
  exact if p s then 1 else 0

/-- Every accepted coordinate is retained in the product. -/
noncomputable def persistentProjector (constraints : List (Sheet → Prop)) (s : Sheet) : K :=
  (constraints.map fun p => selector (K := K) p s).prod

theorem selector_ne_zero_iff (p : Sheet → Prop) (s : Sheet) :
    selector (K := K) p s ≠ 0 ↔ p s := by
  classical
  simp [selector]

theorem selector_eq_one_iff (p : Sheet → Prop) (s : Sheet) :
    selector (K := K) p s = 1 ↔ p s := by
  classical
  simp [selector]

/-- The support of a retained product is the intersection of all supports. -/
theorem persistentProjector_ne_zero_iff (constraints : List (Sheet → Prop)) (s : Sheet) :
    persistentProjector (K := K) constraints s ≠ 0 ↔
      ∀ p ∈ constraints, p s := by
  induction constraints with
  | nil => simp [persistentProjector]
  | cons p ps ih =>
    simp only [persistentProjector, List.map_cons, List.prod_cons] at *
    simp [mul_ne_zero_iff, selector_ne_zero_iff, ih]

/-- Every surviving sheet gives projector value exactly one. -/
theorem persistentProjector_eq_one_iff (constraints : List (Sheet → Prop)) (s : Sheet) :
    persistentProjector (K := K) constraints s = 1 ↔
      ∀ p ∈ constraints, p s := by
  constructor
  · intro h
    apply (persistentProjector_ne_zero_iff (K := K) constraints s).mp
    rw [h]
    exact one_ne_zero
  · intro h
    unfold persistentProjector
    apply List.prod_eq_one
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact (selector_eq_one_iff p s).mpr (h p hp)

/-- A new stage multiplies the existing projector; it does not reset it. -/
theorem persistentProjector_append (first second : List (Sheet → Prop)) (s : Sheet) :
    persistentProjector (K := K) (first ++ second) s =
      persistentProjector (K := K) first s * persistentProjector (K := K) second s := by
  simp [persistentProjector, List.prod_append]

/-- A nonzero completed product witnesses every recorded coordinate on one sheet. -/
theorem completed_run_has_common_sheet (constraints : List (Sheet → Prop)) :
    (∃ s : Sheet, persistentProjector (K := K) constraints s ≠ 0) ↔
      ∃ s : Sheet, ∀ p ∈ constraints, p s := by
  simp only [persistentProjector_ne_zero_iff]

/-- Quotient coordinates and character coordinates share the same witness. -/
theorem quotient_and_character_common_sheet
    (quotientConstraints characterConstraints : List (Sheet → Prop)) :
    (∃ s : Sheet,
      persistentProjector (K := K) quotientConstraints s *
        persistentProjector (K := K) characterConstraints s ≠ 0) ↔
      ∃ s : Sheet,
        (∀ p ∈ quotientConstraints, p s) ∧ (∀ p ∈ characterConstraints, p s) := by
  simp only [mul_ne_zero_iff, persistentProjector_ne_zero_iff]

/-- Coverage of candidates guarantees an admissible next candidate on surviving support. -/
theorem next_candidate_exists {Candidate : Type*}
    (constraints : List (Sheet → Prop)) (candidate : Candidate → Sheet → Prop)
    (hcover : ∀ s : Sheet, ∃ c : Candidate, candidate c s)
    (hsurvives : ∃ s : Sheet, persistentProjector (K := K) constraints s ≠ 0) :
    ∃ c : Candidate, ∃ s : Sheet,
      persistentProjector (K := K) constraints s * selector (candidate c) s ≠ 0 := by
  obtain ⟨s, hs⟩ := hsurvives
  obtain ⟨c, hc⟩ := hcover s
  exact ⟨c, s, mul_ne_zero hs ((selector_ne_zero_iff (candidate c) s).mpr hc)⟩

/-- A surviving extension preserves all earlier constraints. -/
theorem accepted_extension_preserves_witness
    (constraints : List (Sheet → Prop)) (candidate : Sheet → Prop) (s : Sheet)
    (h : persistentProjector (K := K) constraints s * selector candidate s ≠ 0) :
    (∀ p ∈ constraints, p s) ∧ candidate s := by
  obtain ⟨hbefore, hnew⟩ := mul_ne_zero_iff.mp h
  exact ⟨(persistentProjector_ne_zero_iff constraints s).mp hbefore,
    (selector_ne_zero_iff candidate s).mp hnew⟩

end PredicateProjectors

section EventImages

variable {Sheet Event Index K : Type*} {Value : Index → Type*}
variable [Fintype Index] [Field K]

/-- The projector for a complete (possibly dependently typed) coordinate vector. -/
noncomputable def readingProjector (event : Sheet → Event)
    (read : ∀ i : Index, Event → Value i) (chosen : ∀ i : Index, Value i)
    (s : Sheet) : K :=
  ∏ i : Index, selector (fun s => read i (event s) = chosen i) s

theorem readingProjector_ne_zero_iff (event : Sheet → Event)
    (read : ∀ i : Index, Event → Value i) (chosen : ∀ i : Index, Value i)
    (s : Sheet) :
    readingProjector (K := K) event read chosen s ≠ 0 ↔
      ∀ i : Index, read i (event s) = chosen i := by
  classical
  simp [readingProjector, Finset.prod_ne_zero_iff, selector_ne_zero_iff]

/--
Completed readings belong to the actual event image. This conclusion uses one
surviving sheet, so incompatible coordinates cannot be assembled independently.
-/
theorem recorded_vector_mem_range (event : Sheet → Event)
    (read : ∀ i : Index, Event → Value i) (chosen : ∀ i : Index, Value i)
    (hsurvives : ∃ s : Sheet, readingProjector (K := K) event read chosen s ≠ 0) :
    chosen ∈ Set.range (fun g : Event => fun i : Index => read i g) := by
  obtain ⟨s, hs⟩ := hsurvives
  refine ⟨event s, ?_⟩
  funext i
  exact (readingProjector_ne_zero_iff event read chosen s).mp hs i

end EventImages

end Paper3.CoherentProjectors

/-!
# Printed statement and axiom audit

The allowed foundational dependencies are `propext`, `Classical.choice`, and
`Quot.sound`. No theorem here depends on an admitted proof or a custom
mathematical postulate. The verification script checks the complete output.
-/

-- Paper3.CommutatorConvention

#check Paper3.CommutatorConvention.manuscript_commutator_as_inverse_arguments
#print axioms Paper3.CommutatorConvention.manuscript_commutator_as_inverse_arguments

#check Paper3.CommutatorConvention.subgroup_convention_eq
#print axioms Paper3.CommutatorConvention.subgroup_convention_eq

#check Paper3.CommutatorConvention.central_element_convention_eq
#print axioms Paper3.CommutatorConvention.central_element_convention_eq

-- Paper3.NormalCore

#check Paper3.NormalCore.central_conjugate
#print axioms Paper3.NormalCore.central_conjugate

#check Paper3.NormalCore.commutator_mul_right
#print axioms Paper3.NormalCore.commutator_mul_right

#check Paper3.NormalCore.commutator_mul_left
#print axioms Paper3.NormalCore.commutator_mul_left

#check Paper3.NormalCore.commutator_mem_target
#print axioms Paper3.NormalCore.commutator_mem_target

#check Paper3.NormalCore.rawCharacter_eq_one_iff
#print axioms Paper3.NormalCore.rawCharacter_eq_one_iff

#check Paper3.NormalCore.relative_subgroup_in_kernel
#print axioms Paper3.NormalCore.relative_subgroup_in_kernel

#check Paper3.NormalCore.quotientCharacter_mk
#print axioms Paper3.NormalCore.quotientCharacter_mk

#check Paper3.NormalCore.mem_core_iff_commutators
#print axioms Paper3.NormalCore.mem_core_iff_commutators

#check Paper3.NormalCore.pairing_eq_one_iff
#print axioms Paper3.NormalCore.pairing_eq_one_iff

#check Paper3.NormalCore.pairing_kernel_eq
#print axioms Paper3.NormalCore.pairing_kernel_eq

#check Paper3.NormalCore.normalCore_inter_central
#print axioms Paper3.NormalCore.normalCore_inter_central

#check Paper3.NormalCore.card_cyclic_characters_le
#print axioms Paper3.NormalCore.card_cyclic_characters_le

#check Paper3.NormalCore.normalCore_index_le
#print axioms Paper3.NormalCore.normalCore_index_le

#check Paper3.NormalCore.manuscript_normalCore_bound
#print axioms Paper3.NormalCore.manuscript_normalCore_bound

#check Paper3.NormalCore.manuscript_degree_index_bound
#print axioms Paper3.NormalCore.manuscript_degree_index_bound

-- Paper3.SquareClassDescent

#check Paper3.SquareClassDescent.sameSquareClass_refl
#print axioms Paper3.SquareClassDescent.sameSquareClass_refl

#check Paper3.SquareClassDescent.sameSquareClass_symm
#print axioms Paper3.SquareClassDescent.sameSquareClass_symm

#check Paper3.SquareClassDescent.sameSquareClass_trans
#print axioms Paper3.SquareClassDescent.sameSquareClass_trans

#check Paper3.SquareClassDescent.norm_square_identity
#print axioms Paper3.SquareClassDescent.norm_square_identity

#check Paper3.SquareClassDescent.usable_norm_square_root
#print axioms Paper3.SquareClassDescent.usable_norm_square_root

#check Paper3.SquareClassDescent.descent_same_square_class
#print axioms Paper3.SquareClassDescent.descent_same_square_class

#check Paper3.SquareClassDescent.descent_representative_fixed
#print axioms Paper3.SquareClassDescent.descent_representative_fixed

#check Paper3.SquareClassDescent.square_of_scaled_radical
#print axioms Paper3.SquareClassDescent.square_of_scaled_radical

#check Paper3.SquareClassDescent.square_coordinates
#print axioms Paper3.SquareClassDescent.square_coordinates

#check Paper3.SquareClassDescent.square_in_extension_iff
#print axioms Paper3.SquareClassDescent.square_in_extension_iff

#check Paper3.SquareClassDescent.root_ne_zero
#print axioms Paper3.SquareClassDescent.root_ne_zero

#check Paper3.SquareClassDescent.radicand_ne_zero
#print axioms Paper3.SquareClassDescent.radicand_ne_zero

#check Paper3.SquareClassDescent.radicand_not_square
#print axioms Paper3.SquareClassDescent.radicand_not_square

#check Paper3.SquareClassDescent.square_in_extension_iff_classes
#print axioms Paper3.SquareClassDescent.square_in_extension_iff_classes

#check Paper3.SquareClassDescent.quadratic_norm_square_descent
#print axioms Paper3.SquareClassDescent.quadratic_norm_square_descent

#check Paper3.SquareClassDescent.shortening_preserves_square_class
#print axioms Paper3.SquareClassDescent.shortening_preserves_square_class

-- Paper3.CoherentProjectors

#check Paper3.CoherentProjectors.selector_ne_zero_iff
#print axioms Paper3.CoherentProjectors.selector_ne_zero_iff

#check Paper3.CoherentProjectors.selector_eq_one_iff
#print axioms Paper3.CoherentProjectors.selector_eq_one_iff

#check Paper3.CoherentProjectors.persistentProjector_ne_zero_iff
#print axioms Paper3.CoherentProjectors.persistentProjector_ne_zero_iff

#check Paper3.CoherentProjectors.persistentProjector_eq_one_iff
#print axioms Paper3.CoherentProjectors.persistentProjector_eq_one_iff

#check Paper3.CoherentProjectors.persistentProjector_append
#print axioms Paper3.CoherentProjectors.persistentProjector_append

#check Paper3.CoherentProjectors.completed_run_has_common_sheet
#print axioms Paper3.CoherentProjectors.completed_run_has_common_sheet

#check Paper3.CoherentProjectors.quotient_and_character_common_sheet
#print axioms Paper3.CoherentProjectors.quotient_and_character_common_sheet

#check Paper3.CoherentProjectors.next_candidate_exists
#print axioms Paper3.CoherentProjectors.next_candidate_exists

#check Paper3.CoherentProjectors.accepted_extension_preserves_witness
#print axioms Paper3.CoherentProjectors.accepted_extension_preserves_witness

#check Paper3.CoherentProjectors.readingProjector_ne_zero_iff
#print axioms Paper3.CoherentProjectors.readingProjector_ne_zero_iff

#check Paper3.CoherentProjectors.recorded_vector_mem_range
#print axioms Paper3.CoherentProjectors.recorded_vector_mem_range
