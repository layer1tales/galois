import Std

/-!
# Retirement-height arithmetic for Paper I

This module formalizes the finite-product and affine-recurrence part of the
revised uniform-height lemma. It uses only Lean's standard library.

`ClassData.scale` corresponds to `ν_C = m_C * |D_C|`, and
`ClassData.charge` corresponds to the number `m_C * B_C` of roots in a retired
class. The numerical hypotheses `1 ≤ scale` and `2 * scale ≤ 2 ^ charge` are
explicit. This module does not identify these numbers with field degrees,
prove the local group-theoretic order estimates, or construct the algebraic
generators whose heights satisfy the recurrence.
-/

namespace Paper1.HeightBudget

/-- The two natural-number parameters needed from a retired class. -/
structure ClassData where
  scale : Nat
  charge : Nat
  deriving Repr, DecidableEq

/-- The multiplicative overhead charged to a list of retired classes. -/
def scaleProduct : List ClassData → Nat
  | [] => 1
  | c :: cs => (2 * c.scale) * scaleProduct cs

/-- The total number of charged root occurrences. -/
def totalCharge : List ClassData → Nat
  | [] => 0
  | c :: cs => c.charge + totalCharge cs

/-- Every class has a positive coefficient. -/
def PositiveScales (cs : List ClassData) : Prop :=
  ∀ c ∈ cs, 1 ≤ c.scale

/-- The local numerical inequality used by the height-budget argument. -/
def LocalBounds (cs : List ClassData) : Prop :=
  ∀ c ∈ cs, 2 * c.scale ≤ 2 ^ c.charge

theorem scaleProduct_append (xs ys : List ClassData) :
    scaleProduct (xs ++ ys) = scaleProduct xs * scaleProduct ys := by
  induction xs with
  | nil => simp [scaleProduct]
  | cons c cs ih => simp [scaleProduct, ih, Nat.mul_assoc]

theorem totalCharge_append (xs ys : List ClassData) :
    totalCharge (xs ++ ys) = totalCharge xs + totalCharge ys := by
  induction xs with
  | nil => simp [totalCharge]
  | cons c cs ih => simp [totalCharge, ih, Nat.add_assoc]

/-- Multiplying the local bounds adds their exponents, without a factor
depending on the number of classes. -/
theorem product_le_two_pow_charge (cs : List ClassData)
    (hlocal : LocalBounds cs) :
    scaleProduct cs ≤ 2 ^ totalCharge cs := by
  induction cs with
  | nil => simp [scaleProduct, totalCharge]
  | cons c cs ih =>
    have hc : 2 * c.scale ≤ 2 ^ c.charge := hlocal c (by simp)
    have ht : LocalBounds cs := by
      intro d hd
      exact hlocal d (by simp [hd])
    calc
      scaleProduct (c :: cs)
          = (2 * c.scale) * scaleProduct cs := rfl
      _ ≤ (2 ^ c.charge) * (2 ^ totalCharge cs) :=
        Nat.mul_le_mul hc (ih ht)
      _ = 2 ^ totalCharge (c :: cs) := by
        simp [totalCharge, Nat.pow_add]

/-- A finite global root budget bounds the full multiplicative overhead. -/
theorem product_le_two_pow_budget (cs : List ClassData) (n : Nat)
    (hlocal : LocalBounds cs) (hbudget : totalCharge cs ≤ n) :
    scaleProduct cs ≤ 2 ^ n := by
  exact Nat.le_trans (product_le_two_pow_charge cs hlocal)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hbudget)

theorem one_le_scaleProduct (cs : List ClassData)
    (hpositive : PositiveScales cs) : 1 ≤ scaleProduct cs := by
  induction cs with
  | nil => simp [scaleProduct]
  | cons c cs ih =>
    have hc : 1 ≤ c.scale := hpositive c (by simp)
    have ht : PositiveScales cs := by
      intro d hd
      exact hpositive d (by simp [hd])
    have hfactor : 1 ≤ 2 * c.scale := by omega
    simpa [scaleProduct] using Nat.mul_le_mul hfactor (ih ht)

/-- A factor from a positive product is bounded by the product. -/
theorem member_factor_le_scaleProduct (cs : List ClassData)
    (hpositive : PositiveScales cs) (c : ClassData) (hc : c ∈ cs) :
    2 * c.scale ≤ scaleProduct cs := by
  induction cs with
  | nil => simp at hc
  | cons d ds ih =>
    have hd : 1 ≤ d.scale := hpositive d (by simp)
    have ht : PositiveScales ds := by
      intro e he
      exact hpositive e (by simp [he])
    rcases List.mem_cons.mp hc with heq | htail
    · subst c
      have h := Nat.mul_le_mul_left (2 * d.scale)
        (one_le_scaleProduct ds ht)
      simpa [scaleProduct] using h
    · have hfactor : 1 ≤ 2 * d.scale := by omega
      calc
        2 * c.scale ≤ scaleProduct ds := ih ht htail
        _ ≤ (2 * d.scale) * scaleProduct ds := by
          simpa using Nat.mul_le_mul_right (scaleProduct ds) hfactor
        _ = scaleProduct (d :: ds) := rfl

/-- Adding the offset turns one affine step into a multiplicative step. -/
theorem augmented_height_step (offset u v r : Nat)
    (hr : 1 ≤ r) (hstep : v ≤ r * (u + offset)) :
    v + offset ≤ (2 * r) * (u + offset) := by
  have hoffset : offset ≤ u + offset := by omega
  have hsum : v + offset ≤ r * (u + offset) + (u + offset) :=
    Nat.add_le_add hstep hoffset
  have hcoef : r + 1 ≤ 2 * r := by omega
  calc
    v + offset ≤ r * (u + offset) + (u + offset) := hsum
    _ = (r + 1) * (u + offset) := by simp [Nat.add_mul]
    _ ≤ (2 * r) * (u + offset) :=
      Nat.mul_le_mul_right (u + offset) hcoef

/-- An explicit finite sequence of the affine inequalities used in the
height proof. The terminal height need not equal the upper-bound recurrence. -/
inductive AffineRun (offset : Nat) : Nat → List ClassData → Nat → Prop where
  | nil (u : Nat) : AffineRun offset u [] u
  | step {u v w : Nat} {c : ClassData} {cs : List ClassData}
      (bound : v ≤ c.scale * (u + offset))
      (tail : AffineRun offset v cs w) :
      AffineRun offset u (c :: cs) w

/-- The augmented terminal height is controlled by the product of the
per-class multipliers. -/
theorem affine_run_product_bound {offset u w : Nat} {cs : List ClassData}
    (hrun : AffineRun offset u cs w)
    (hpositive : PositiveScales cs) :
    w + offset ≤ scaleProduct cs * (u + offset) := by
  induction hrun with
  | nil u => simp [scaleProduct]
  | @step u v w c cs hstep htail ih =>
    have hc : 1 ≤ c.scale := hpositive c (by simp)
    have ht : PositiveScales cs := by
      intro d hd
      exact hpositive d (by simp [hd])
    calc
      w + offset ≤ scaleProduct cs * (v + offset) := ih ht
      _ ≤ scaleProduct cs * ((2 * c.scale) * (u + offset)) :=
        Nat.mul_le_mul_left (scaleProduct cs)
          (augmented_height_step offset u v c.scale hc hstep)
      _ = scaleProduct (c :: cs) * (u + offset) := by
        simp [scaleProduct, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- The finite affine recurrence has a single-exponential overhead in the
total root budget. All numerical premises are exposed in the statement. -/
theorem affine_run_height_bound {offset u w n : Nat} {cs : List ClassData}
    (hrun : AffineRun offset u cs w)
    (hpositive : PositiveScales cs)
    (hlocal : LocalBounds cs)
    (hbudget : totalCharge cs ≤ n) :
    w + offset ≤ (2 ^ n) * (u + offset) := by
  exact Nat.le_trans (affine_run_product_bound hrun hpositive)
    (Nat.mul_le_mul_right (u + offset)
      (product_le_two_pow_budget cs n hlocal hbudget))

/-! ## Several classes retired in one round -/

/-- A nonempty retirement round with an explicitly selected maximal scale.
The product estimate uses its membership; the maximality field records the
choice made in the paper's recurrence. -/
structure RetirementRound where
  classes : List ClassData
  maximum : ClassData
  maximum_mem : maximum ∈ classes
  scale_maximal : ∀ c ∈ classes, c.scale ≤ maximum.scale

/-- Every retired class, in round order. -/
def allClasses : List RetirementRound → List ClassData
  | [] => []
  | r :: rs => r.classes ++ allClasses rs

theorem round_augmented_height_step (offset u v : Nat) (r : RetirementRound)
    (hpositive : PositiveScales r.classes)
    (hstep : v ≤ r.maximum.scale * (u + offset)) :
    v + offset ≤ scaleProduct r.classes * (u + offset) := by
  have hmax : 1 ≤ r.maximum.scale :=
    hpositive r.maximum r.maximum_mem
  exact Nat.le_trans
    (augmented_height_step offset u v r.maximum.scale hmax hstep)
    (Nat.mul_le_mul_right (u + offset)
      (member_factor_le_scaleProduct r.classes hpositive
        r.maximum r.maximum_mem))

/-- A history of retirement inequalities, optionally interspersed with
steps that do not increase the retained height bound. Such `absorb` steps
model the arithmetic bound used for R1 and R2, not their field operations. -/
inductive RoundRun (offset : Nat) : Nat → List RetirementRound → Nat → Prop where
  | nil (u : Nat) : RoundRun offset u [] u
  | retire {u v w : Nat} {r : RetirementRound} {rs : List RetirementRound}
      (bound : v ≤ r.maximum.scale * (u + offset))
      (tail : RoundRun offset v rs w) :
      RoundRun offset u (r :: rs) w
  | absorb {u v w : Nat} {rs : List RetirementRound}
      (bound : v ≤ u) (tail : RoundRun offset v rs w) :
      RoundRun offset u rs w

/-- Products of all local multipliers control the complete finite history,
including multi-class retirements and nonincreasing absorption steps. -/
theorem round_run_product_bound {offset u w : Nat} {rs : List RetirementRound}
    (hrun : RoundRun offset u rs w)
    (hpositive : PositiveScales (allClasses rs)) :
    w + offset ≤ scaleProduct (allClasses rs) * (u + offset) := by
  induction hrun with
  | nil u => simp [allClasses, scaleProduct]
  | @retire u v w r rs hstep htail ih =>
    have hh : PositiveScales r.classes := by
      intro c hc
      exact hpositive c (by simp [allClasses, hc])
    have ht : PositiveScales (allClasses rs) := by
      intro c hc
      exact hpositive c (by simp [allClasses, hc])
    calc
      w + offset ≤ scaleProduct (allClasses rs) * (v + offset) := ih ht
      _ ≤ scaleProduct (allClasses rs) *
          (scaleProduct r.classes * (u + offset)) :=
        Nat.mul_le_mul_left (scaleProduct (allClasses rs))
          (round_augmented_height_step offset u v r hh hstep)
      _ = scaleProduct (allClasses (r :: rs)) * (u + offset) := by
        simp [allClasses, scaleProduct_append,
          Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  | @absorb u v w rs hstep htail ih =>
    exact Nat.le_trans (ih hpositive)
      (Nat.mul_le_mul_left (scaleProduct (allClasses rs))
        (Nat.add_le_add_right hstep offset))

/-- The numerical conclusion of the repaired height-budget argument. -/
theorem round_run_height_bound {offset u w n : Nat}
    {rs : List RetirementRound}
    (hrun : RoundRun offset u rs w)
    (hpositive : PositiveScales (allClasses rs))
    (hlocal : LocalBounds (allClasses rs))
    (hbudget : totalCharge (allClasses rs) ≤ n) :
    w + offset ≤ (2 ^ n) * (u + offset) := by
  exact Nat.le_trans (round_run_product_bound hrun hpositive)
    (Nat.mul_le_mul_right (u + offset)
      (product_le_two_pow_budget (allClasses rs) n hlocal hbudget))

/-! ## Finite root-occurrence accounting

The partition certificate below is a permutation of the concatenated
retired root lists and an unused list onto the original root list. It is
stronger and more concrete than assuming the desired cardinality bound.
With an original list containing no repetitions it also certifies that no
root occurrence is charged twice.
-/

universe u

/-- A class with its explicit root-occurrence list. -/
structure RootClass (α : Type u) where
  scale : Nat
  roots : List α

def RootClass.toClassData {α : Type u} (c : RootClass α) : ClassData :=
  ⟨c.scale, c.roots.length⟩

def encodedClasses {α : Type u} : List (RootClass α) → List ClassData
  | [] => []
  | c :: cs => c.toClassData :: encodedClasses cs

def rootOccurrences {α : Type u} : List (RootClass α) → List α
  | [] => []
  | c :: cs => c.roots ++ rootOccurrences cs

/-- Charging each class by its root-list length counts every occurrence
in the concatenated retired-root list exactly once. -/
theorem totalCharge_eq_rootOccurrences_length {α : Type u}
    (cs : List (RootClass α)) :
    totalCharge (encodedClasses cs) = (rootOccurrences cs).length := by
  induction cs with
  | nil => simp [encodedClasses, totalCharge, rootOccurrences]
  | cons c cs ih =>
    simp [encodedClasses, totalCharge, RootClass.toClassData,
      rootOccurrences, ih]

/-- A permutation partition gives the total charge budget. -/
theorem charge_budget_of_root_partition {α : Type u}
    (cs : List (RootClass α)) (unused original : List α)
    (hpartition : (rootOccurrences cs ++ unused).Perm original) :
    totalCharge (encodedClasses cs) ≤ original.length := by
  have hlength := hpartition.length_eq
  rw [List.length_append] at hlength
  rw [totalCharge_eq_rootOccurrences_length]
  omega

/-- An original list without duplicates and a permutation partition
certify that the retired classes do not reuse any root occurrence. -/
theorem charged_roots_nodup_of_partition {α : Type u}
    (cs : List (RootClass α)) (unused original : List α)
    (horiginal : original.Nodup)
    (hpartition : (rootOccurrences cs ++ unused).Perm original) :
    (rootOccurrences cs).Nodup := by
  have hfull : (rootOccurrences cs ++ unused).Nodup :=
    hpartition.symm.nodup horiginal
  exact (List.sublist_append_left (rootOccurrences cs) unused).nodup hfull

/-- The per-class product estimate with a concrete finite root partition. -/
theorem product_bound_of_root_partition {α : Type u}
    (cs : List (RootClass α)) (unused original : List α)
    (hlocal : LocalBounds (encodedClasses cs))
    (hpartition : (rootOccurrences cs ++ unused).Perm original) :
    scaleProduct (encodedClasses cs) ≤ 2 ^ original.length := by
  exact product_le_two_pow_budget (encodedClasses cs) original.length hlocal
    (charge_budget_of_root_partition cs unused original hpartition)

/-- A finite root partition supplies the budget in the full round-based
affine recurrence. This is an arithmetic companion to the paper's height
lemma, not a formalization of the Galois reconstruction theorem. -/
theorem round_height_bound_of_root_partition {α : Type u}
    {offset u w : Nat} {rs : List RetirementRound}
    (cs : List (RootClass α)) (unused original : List α)
    (hrun : RoundRun offset u rs w)
    (hpositive : PositiveScales (allClasses rs))
    (hlocal : LocalBounds (allClasses rs))
    (hclasses : allClasses rs = encodedClasses cs)
    (horiginal : original.Nodup)
    (hpartition : (rootOccurrences cs ++ unused).Perm original) :
    (rootOccurrences cs).Nodup ∧
      w + offset ≤ (2 ^ original.length) * (u + offset) := by
  constructor
  · exact charged_roots_nodup_of_partition cs unused original
      horiginal hpartition
  · apply round_run_height_bound hrun hpositive hlocal
    rw [hclasses]
    exact charge_budget_of_root_partition cs unused original hpartition

end Paper1.HeightBudget
