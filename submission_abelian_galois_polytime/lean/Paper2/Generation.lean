import Mathlib

/-!
# Primary generation and coprime recombination in Paper II

The additive subgroups below are Mathlib `AddSubgroup`s. We prove the
iteration `H = U + p H`, `p^a H = 0` implies `U = H`, rather than assuming
that a generating set modulo `p` already generates. This is the group
theoretic lifting step in the revised manuscript's minimum-generator proposition.

The quotient section uses the actual group `A / p A` with its canonical
`ZMod p` module structure, proves that quotient-basis lifts generate, and
bounds the size of every generating family below by the quotient dimension.
These results do not formalize the Hermite/Smith algorithms, extraction of
the basis by row reduction, or a polynomial running-time claim.
-/

namespace Paper2

namespace Generation

variable {A : Type*} [AddCommGroup A]

/-- Multiplication by a natural number as an actual additive homomorphism. -/
def nsmulEnd (p : ℕ) : A →+ A where
  toFun x := p • x
  map_zero' := by simp
  map_add' x y := by simp [nsmul_add]

@[simp] theorem nsmulEnd_apply (p : ℕ) (x : A) : nsmulEnd p x = p • x := rfl

/-- Iterating the decomposition with error in `p A` keeps the error in the successively
smaller power image. No finiteness or primality assumption is needed. -/
theorem decomposition_mod_power
    (U : AddSubgroup A) (p : ℕ)
    (hcover : ∀ x : A, ∃ u ∈ U, ∃ y : A, x = u + p • y)
    (n : ℕ) : ∀ x : A, ∃ u ∈ U, ∃ y : A, x = u + (p ^ n) • y := by
  induction n with
  | zero =>
      intro x
      exact ⟨0, U.zero_mem, x, by simp⟩
  | succ n ih =>
      intro x
      obtain ⟨u, hu, y, hxy⟩ := ih x
      obtain ⟨v, hv, z, hyz⟩ := hcover y
      refine ⟨u + (p ^ n) • v, U.add_mem hu (U.nsmul_mem hv _), z, ?_⟩
      calc
        x = u + (p ^ n) • (v + p • z) := by rw [hxy, hyz]
        _ = u + ((p ^ n) • v + (p ^ n) • (p • z)) := by rw [nsmul_add]
        _ = (u + (p ^ n) • v) + (p ^ (n + 1)) • z := by
          rw [← mul_nsmul, pow_succ', add_assoc]

/-- The primary/Nakayama iteration used in the minimum-generator proof.
The hypothesis `p^a` annihilates the actual group, not ambient coordinates. -/
theorem eq_top_of_cover_and_annihilation
    (U : AddSubgroup A) (p a : ℕ)
    (hcover : ∀ x : A, ∃ u ∈ U, ∃ y : A, x = u + p • y)
    (hann : ∀ x : A, (p ^ a) • x = 0) : U = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨u, hu, y, hxy⟩ := decomposition_mod_power U p hcover a x
  have hx : x = u := by simpa [hann y] using hxy
  simpa [hx] using hu

/-- A subgroup formulation of the cover hypothesis: the join with the range
of multiplication by `p` is the entire group. -/
theorem eq_top_of_sup_nsmul_range_eq_top
    (U : AddSubgroup A) (p a : ℕ)
    (hcover : U ⊔ (nsmulEnd p : A →+ A).range = ⊤)
    (hann : ∀ x : A, (p ^ a) • x = 0) : U = ⊤ := by
  apply eq_top_of_cover_and_annihilation U p a ?_ hann
  intro x
  have hx : x ∈ U ⊔ (nsmulEnd p : A →+ A).range := by rw [hcover]; trivial
  obtain ⟨u, hu, z, hz, huz⟩ := AddSubgroup.mem_sup.mp hx
  obtain ⟨y, hy⟩ := hz
  refine ⟨u, hu, y, ?_⟩
  simpa only [nsmulEnd_apply, ← hy] using huz.symm

/-- If a supplied family generates together with `p A`, then it generates
`A`, provided the stated prime-power annihilation holds. -/
theorem closure_eq_top_of_mod_p_generation
    (s : Set A) (p a : ℕ)
    (hcover : AddSubgroup.closure s ⊔ (nsmulEnd p : A →+ A).range = ⊤)
    (hann : ∀ x : A, (p ^ a) • x = 0) : AddSubgroup.closure s = ⊤ :=
  eq_top_of_sup_nsmul_range_eq_top (AddSubgroup.closure s) p a hcover hann

/-- Scalar multiplication reduces modulo any known annihilator. -/
theorem nsmul_eq_mod_of_annihilation (x : A) (m k : ℕ) (hm : m • x = 0) :
    k • x = (k % m) • x := by
  calc
    k • x = (k % m + m * (k / m)) • x := by rw [Nat.mod_add_div]
    _ = (k % m) • x := by simp [add_nsmul, mul_nsmul, hm]

/-- A modular congruence acts equally on elements killed by its modulus. -/
theorem nsmul_eq_of_modEq (x : A) {m k l : ℕ}
    (hm : m • x = 0) (hkl : Nat.ModEq m k l) : k • x = l • x := by
  rw [nsmul_eq_mod_of_annihilation x m k hm,
    nsmul_eq_mod_of_annihilation x m l hm]
  exact congrArg (fun r : ℕ => r • x) hkl

/-- CRT recovers either primary component from a sum of elements with coprime
annihilators. The recovering scalar is supplied by Mathlib's CRT construction. -/
theorem exists_nsmul_sum_eq_left (x y : A) (m n : ℕ)
    (hcoprime : Nat.Coprime m n) (hx : m • x = 0) (hy : n • y = 0) :
    ∃ k : ℕ, k • (x + y) = x := by
  let k := Nat.chineseRemainder hcoprime 1 0
  have hkx : (k : ℕ) • x = x := by
    simpa using nsmul_eq_of_modEq x hx k.property.1
  have hky : (k : ℕ) • y = 0 := by
    simpa using nsmul_eq_of_modEq y hy k.property.2
  exact ⟨k, by rw [nsmul_add, hkx, hky, add_zero]⟩

/-- Combining matching entries of two generator lists preserves the generated
subgroup when the two lists have coprime annihilators. Lists may already be
padded with zero; no independence assumption is needed. This is the binary
CRT recombination step in the manuscript's primary-generator construction. -/
theorem closure_paired_sums_eq_sup
    {ι : Type*} (s t : ι → A) (m n : ℕ)
    (hcoprime : Nat.Coprime m n)
    (hs : ∀ i, m • s i = 0) (ht : ∀ i, n • t i = 0) :
    AddSubgroup.closure (Set.range (fun i => s i + t i)) =
      AddSubgroup.closure (Set.range s) ⊔ AddSubgroup.closure (Set.range t) := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact AddSubgroup.add_mem _
      (AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ⟨i, rfl⟩))
      (AddSubgroup.mem_sup_right (AddSubgroup.subset_closure ⟨i, rfl⟩))
  · apply sup_le
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := exists_nsmul_sum_eq_left (s i) (t i) m n hcoprime (hs i) (ht i)
      have hmem : s i + t i ∈ AddSubgroup.closure (Set.range (fun i => s i + t i)) :=
        AddSubgroup.subset_closure ⟨i, rfl⟩
      simpa only [hk] using (AddSubgroup.closure _).nsmul_mem hmem k
    · apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := exists_nsmul_sum_eq_left (t i) (s i) n m hcoprime.symm (ht i) (hs i)
      have hmem : t i + s i ∈ AddSubgroup.closure (Set.range (fun i => s i + t i)) := by
        rw [add_comm]
        exact AddSubgroup.subset_closure ⟨i, rfl⟩
      simpa only [hk] using (AddSubgroup.closure _).nsmul_mem hmem k

/-- In particular, two primary generating lists may be recombined into a
single list of the same padded length. -/
theorem paired_sums_generate
    {ι : Type*} (s t : ι → A) (m n : ℕ)
    (hcoprime : Nat.Coprime m n)
    (hs : ∀ i, m • s i = 0) (ht : ∀ i, n • t i = 0)
    (hgenerate : AddSubgroup.closure (Set.range s) ⊔
      AddSubgroup.closure (Set.range t) = ⊤) :
    AddSubgroup.closure (Set.range (fun i => s i + t i)) = ⊤ := by
  rw [closure_paired_sums_eq_sup s t m n hcoprime hs ht, hgenerate]

section QuotientDimension

/-- The actual elementary quotient `A / p A`, not ambient reduction modulo `p`. -/
abbrev ModP (p : ℕ) := A ⧸ (nsmulEnd p : A →+ A).range

/-- The canonical `ZMod p` module structure is constructed from the fact that
every multiple of `p` lies in the subgroup being quotiented out. -/
instance modPModule (p : ℕ) : Module (ZMod p) (ModP (A := A) p) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, rfl⟩)

def modPMap (p : ℕ) : A →+ ModP (A := A) p :=
  QuotientAddGroup.mk' (nsmulEnd p : A →+ A).range

theorem modPMap_surjective (p : ℕ) : Function.Surjective (modPMap (A := A) p) :=
  QuotientAddGroup.mk'_surjective _

theorem modPMap_ker (p : ℕ) : (modPMap (A := A) p).ker = (nsmulEnd p : A →+ A).range :=
  QuotientAddGroup.ker_mk' _

/-- A spanning family in `A / p A` gives precisely the cover needed for the
iteration theorem; the proof uses closure under `ZMod p` scalars of an
actual additive subgroup of the quotient. -/
theorem cover_of_modP_span_eq_top
    {ι : Type*} (s : ι → A) (p : ℕ)
    (hspan : Submodule.span (ZMod p) (Set.range (fun i => modPMap p (s i))) = ⊤) :
    ∀ x : A, ∃ u ∈ AddSubgroup.closure (Set.range s), ∃ y : A, x = u + p • y := by
  let U := AddSubgroup.closure (Set.range s)
  let V := U.map (modPMap p)
  have hspan_le : Submodule.span (ZMod p) (Set.range (fun i => modPMap p (s i))) ≤
      AddSubgroup.toZModSubmodule p V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨s i, AddSubgroup.subset_closure ⟨i, rfl⟩, rfl⟩
  intro x
  have hx : modPMap p x ∈ V := by
    apply hspan_le
    rw [hspan]
    trivial
  obtain ⟨u, hu, hux⟩ := hx
  have hdiff : x - u ∈ (modPMap (A := A) p).ker := by
    change modPMap p (x - u) = 0
    rw [map_sub, hux, sub_self]
  rw [modPMap_ker] at hdiff
  obtain ⟨y, hy⟩ := hdiff
  change p • y = x - u at hy
  refine ⟨u, hu, y, ?_⟩
  rw [hy]
  abel

/-- Lifting any spanning family of the actual elementary quotient generates
the original prime-power-torsion group. -/
theorem generates_of_modP_span_eq_top
    {ι : Type*} (s : ι → A) (p a : ℕ)
    (hspan : Submodule.span (ZMod p) (Set.range (fun i => modPMap p (s i))) = ⊤)
    (hann : ∀ x : A, (p ^ a) • x = 0) :
    AddSubgroup.closure (Set.range s) = ⊤ :=
  eq_top_of_cover_and_annihilation (AddSubgroup.closure (Set.range s)) p a
    (cover_of_modP_span_eq_top s p hspan) hann

/-- Every generating family maps to a spanning family of `A / p A`. -/
theorem modP_span_eq_top_of_generates
    {ι : Type*} (s : ι → A) (p : ℕ)
    (hgenerate : AddSubgroup.closure (Set.range s) = ⊤) :
    Submodule.span (ZMod p) (Set.range (fun i => modPMap p (s i))) = ⊤ := by
  let W := Submodule.span (ZMod p) (Set.range (fun i => modPMap p (s i)))
  have hcl : AddSubgroup.closure (Set.range s) ≤ W.toAddSubgroup.comap (modPMap p) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  apply top_unique
  intro v _
  obtain ⟨x, rfl⟩ := modPMap_surjective p v
  apply hcl
  rw [hgenerate]
  trivial

/-- A lower bound for every finite generating list, measured in the dimension
of the actual elementary quotient. -/
theorem modP_finrank_le_card_of_generates
    {ι : Type*} [Fintype ι] (s : ι → A) (p : ℕ) [Fact p.Prime]
    (hgenerate : AddSubgroup.closure (Set.range s) = ⊤) :
    Module.finrank (ZMod p) (ModP (A := A) p) ≤ Fintype.card ι :=
  finrank_le_of_span_eq_top (modP_span_eq_top_of_generates s p hgenerate)

/-- Any chosen lifts of a quotient basis form a generating family. -/
theorem basis_lifts_generate
    {ι : Type*} (p a : ℕ) [Fact p.Prime]
    (b : Basis ι (ZMod p) (ModP (A := A) p))
    (s : ι → A) (hlift : ∀ i, modPMap p (s i) = b i)
    (hann : ∀ x : A, (p ^ a) • x = 0) :
    AddSubgroup.closure (Set.range s) = ⊤ := by
  apply generates_of_modP_span_eq_top s p a ?_ hann
  have hfun : (fun i => modPMap p (s i)) = b := funext hlift
  rw [hfun]
  exact b.span_eq

/-- The quotient-basis size is a lower bound for any finite generating list.
Combined with `basis_lifts_generate`, this proves minimum cardinality for
the lifted basis, independently of its computational construction. -/
theorem basis_lifts_minimum_cardinality
    {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ℕ) [Fact p.Prime]
    (b : Basis ι (ZMod p) (ModP (A := A) p))
    (t : κ → A) (ht : AddSubgroup.closure (Set.range t) = ⊤) :
    Fintype.card ι ≤ Fintype.card κ := by
  rw [← Module.finrank_eq_card_basis b]
  exact modP_finrank_le_card_of_generates t p ht

/-- Existence of a generating list with exactly `dim (A / p A)` entries.
This is a mathematical existence statement using a finite basis, not a
verified algorithm for finding that basis or its lifts. -/
theorem exists_generating_family_of_modP_finrank
    (p a : ℕ) [Fact p.Prime] [FiniteDimensional (ZMod p) (ModP (A := A) p)]
    (hann : ∀ x : A, (p ^ a) • x = 0) :
    ∃ s : Fin (Module.finrank (ZMod p) (ModP (A := A) p)) → A,
      AddSubgroup.closure (Set.range s) = ⊤ := by
  let b := Module.finBasis (ZMod p) (ModP (A := A) p)
  choose s hs using fun i => modPMap_surjective p (b i)
  exact ⟨s, basis_lifts_generate p a b s hs hann⟩

end QuotientDimension

end Generation

end Paper2
