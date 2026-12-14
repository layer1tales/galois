import Std

/-!
# Finite total shifts and unique single-coordinate correction

This module formalizes the abelian algebra used in Paper I's lift correction.
It uses `Std` only. The algebraic laws are explicit structure fields, not
unproved declarations. The results apply to every commutative monoid or abelian
group satisfying those laws; finiteness of the group is not needed.

Proved here:
* products of finite lists, append and permutation invariance;
* covariance under coordinatewise multiplication and monoid homomorphisms;
* closure properties of the kernel of the total-product map;
* existence and uniqueness of a multiplier on one specified coordinate that
  changes the total product to any prescribed target;
* covariance of that correction and a concrete Boolean parity instance.

The distinguished coordinate is represented by `pre ++ x :: post`.
This avoids an implicit nonempty-list assumption and also permits correction
at any coordinate, not just the first one.

This module does not construct number fields, prove the paper's local or global
Galois-group structure, or prove the universal running-time bound. Its product
and correction lemmas are the algebraic consequences used after those results.
-/

namespace Paper1.AbelianCorrection

universe u v

/-- Explicit laws of a commutative monoid. -/
structure CommMonoidData (α : Type u) where
  one : α
  mul : α → α → α
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a

/-- An abelian group, specified by its operations and the usual laws. -/
structure AbelianGroupData (α : Type u) extends CommMonoidData α where
  inv : α → α
  inv_mul : ∀ a, mul (inv a) a = one

namespace CommMonoidData

variable {α : Type u} (M : CommMonoidData α)

/-- The total multiplicative shift of a finite list of coordinates. -/
def total : List α → α
  | [] => M.one
  | x :: xs => M.mul x (total xs)

@[simp] theorem total_nil : M.total [] = M.one := rfl

@[simp] theorem total_cons (x : α) (xs : List α) :
    M.total (x :: xs) = M.mul x (M.total xs) := rfl

/-- Regrouping four factors, the elementary commutative interchange law. -/
theorem mul_four (a b c d : α) :
    M.mul (M.mul a b) (M.mul c d) =
      M.mul (M.mul a c) (M.mul b d) := by
  calc
    M.mul (M.mul a b) (M.mul c d)
        = M.mul a (M.mul b (M.mul c d)) := M.mul_assoc a b (M.mul c d)
    _ = M.mul a (M.mul (M.mul b c) d) := by rw [M.mul_assoc b c d]
    _ = M.mul a (M.mul (M.mul c b) d) := by rw [M.mul_comm b c]
    _ = M.mul a (M.mul c (M.mul b d)) := by rw [M.mul_assoc c b d]
    _ = M.mul (M.mul a c) (M.mul b d) := (M.mul_assoc a c (M.mul b d)).symm

theorem total_append (xs ys : List α) :
    M.total (xs ++ ys) = M.mul (M.total xs) (M.total ys) := by
  induction xs with
  | nil => simp only [List.nil_append, total_nil, M.one_mul]
  | cons x xs ih =>
      simp only [List.cons_append, total_cons]
      rw [ih, M.mul_assoc]

/-- Permuting coordinates leaves the total shift unchanged. -/
theorem total_perm {xs ys : List α} (h : xs.Perm ys) :
    M.total xs = M.total ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [total_cons, ih]
  | swap x y xs =>
      simp only [total_cons]
      calc
        M.mul y (M.mul x (M.total xs))
            = M.mul (M.mul y x) (M.total xs) :=
              (M.mul_assoc y x (M.total xs)).symm
        _ = M.mul (M.mul x y) (M.total xs) := by rw [M.mul_comm y x]
        _ = M.mul x (M.mul y (M.total xs)) := M.mul_assoc x y (M.total xs)
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A list of pairs encodes two equally indexed coordinate lists. -/
theorem total_coordinatewise (pairs : List (α × α)) :
    M.total (pairs.map (fun p => M.mul p.1 p.2)) =
      M.mul (M.total (pairs.map Prod.fst)) (M.total (pairs.map Prod.snd)) := by
  induction pairs with
  | nil => simp only [List.map_nil, total_nil, M.one_mul]
  | cons p pairs ih =>
      simp only [List.map_cons, total_cons]
      rw [ih]
      exact M.mul_four p.1 p.2
        (M.total (pairs.map Prod.fst)) (M.total (pairs.map Prod.snd))

/-- Multiplying a specified coordinate multiplies the total by that factor. -/
theorem total_change_coordinate (pre post : List α) (x c : α) :
    M.total (pre ++ M.mul x c :: post) =
      M.mul (M.total (pre ++ x :: post)) c := by
  induction pre with
  | nil =>
      simp only [List.nil_append, total_cons]
      calc
        M.mul (M.mul x c) (M.total post)
            = M.mul x (M.mul c (M.total post)) := M.mul_assoc x c (M.total post)
        _ = M.mul x (M.mul (M.total post) c) := by
              rw [M.mul_comm c (M.total post)]
        _ = M.mul (M.mul x (M.total post)) c :=
              (M.mul_assoc x (M.total post) c).symm
  | cons y pre ih =>
      simp only [List.cons_append, total_cons]
      rw [ih, M.mul_assoc]

/-- Membership in the kernel of the finite total-product map. -/
def InKernel (xs : List α) : Prop := M.total xs = M.one

theorem kernel_nil : M.InKernel [] := rfl

theorem kernel_perm {xs ys : List α} (h : xs.Perm ys) (hx : M.InKernel xs) :
    M.InKernel ys := by
  unfold InKernel at *
  exact (M.total_perm h).symm.trans hx

theorem kernel_coordinatewise (pairs : List (α × α))
    (h₁ : M.InKernel (pairs.map Prod.fst))
    (h₂ : M.InKernel (pairs.map Prod.snd)) :
    M.InKernel (pairs.map (fun p => M.mul p.1 p.2)) := by
  unfold InKernel at *
  rw [M.total_coordinatewise, h₁, h₂, M.one_mul]

end CommMonoidData

/-- An explicitly specified homomorphism of the commutative monoids above. -/
structure HomData {α : Type u} {β : Type v}
    (M : CommMonoidData α) (N : CommMonoidData β) where
  toFun : α → β
  map_one : toFun M.one = N.one
  map_mul : ∀ a b, toFun (M.mul a b) = N.mul (toFun a) (toFun b)

namespace HomData

variable {α : Type u} {β : Type v}
variable {M : CommMonoidData α} {N : CommMonoidData β} (f : HomData M N)

theorem map_total (xs : List α) :
    N.total (xs.map f.toFun) = f.toFun (M.total xs) := by
  induction xs with
  | nil => simpa only [List.map_nil, CommMonoidData.total_nil] using f.map_one.symm
  | cons x xs ih =>
      simp only [List.map_cons, CommMonoidData.total_cons]
      rw [ih, f.map_mul]

/-- Covariance of a product when each factor is translated separately.

For a group-algebra application, `f` is the multiplicative basis embedding.
The theorem itself only needs a monoid homomorphism into a commutative monoid.
-/
theorem translated_product (pairs : List (α × β)) :
    N.total (pairs.map (fun p => N.mul (f.toFun p.1) p.2)) =
      N.mul (f.toFun (M.total (pairs.map Prod.fst)))
        (N.total (pairs.map Prod.snd)) := by
  induction pairs with
  | nil =>
      simp only [List.map_nil, CommMonoidData.total_nil, f.map_one, N.one_mul]
  | cons p pairs ih =>
      simp only [List.map_cons, CommMonoidData.total_cons]
      rw [ih, f.map_mul]
      exact N.mul_four (f.toFun p.1) p.2
        (f.toFun (M.total (pairs.map Prod.fst))) (N.total (pairs.map Prod.snd))

end HomData

namespace AbelianGroupData

variable {α : Type u} (A : AbelianGroupData α)

theorem mul_inv (a : α) : A.mul a (A.inv a) = A.one := by
  rw [A.mul_comm a (A.inv a), A.inv_mul a]

theorem mul_left_cancel (a b c : α) (h : A.mul a b = A.mul a c) : b = c := by
  have h' := congrArg (fun z => A.mul (A.inv a) z) h
  simpa only [← A.mul_assoc, A.inv_mul, A.one_mul] using h'

theorem mul_right_cancel (a b c : α) (h : A.mul a c = A.mul b c) : a = b := by
  apply A.mul_left_cancel c
  calc
    A.mul c a = A.mul a c := A.mul_comm c a
    _ = A.mul b c := h
    _ = A.mul c b := A.mul_comm b c

theorem inv_one : A.inv A.one = A.one := by
  exact (A.mul_one (A.inv A.one)).symm.trans (A.inv_mul A.one)

/-- The multiplier that changes `current` to `target`. -/
def correction (current target : α) : α := A.mul (A.inv current) target

theorem mul_correction (current target : α) :
    A.mul current (A.correction current target) = target := by
  unfold correction
  rw [← A.mul_assoc, A.mul_inv, A.one_mul]

theorem correction_unique (current target c : α) (h : A.mul current c = target) :
    c = A.correction current target := by
  exact A.mul_left_cancel current c (A.correction current target)
    (h.trans (A.mul_correction current target).symm)

theorem correction_self (current : α) : A.correction current current = A.one :=
  A.inv_mul current

theorem correction_to_one (current : α) : A.correction current A.one = A.inv current :=
  A.mul_one (A.inv current)

/-- One coordinate always suffices to obtain a prescribed total shift. -/
theorem correct_coordinate (pre post : List α) (x target : α) :
    A.toCommMonoidData.total
        (pre ++ A.mul x
          (A.correction (A.toCommMonoidData.total (pre ++ x :: post)) target)
            :: post) = target := by
  rw [A.toCommMonoidData.total_change_coordinate, A.mul_correction]

/-- The multiplier at that coordinate is unique. -/
theorem correct_coordinate_unique (pre post : List α) (x target c : α)
    (h : A.toCommMonoidData.total (pre ++ A.mul x c :: post) = target) :
    c = A.correction (A.toCommMonoidData.total (pre ++ x :: post)) target := by
  apply A.correction_unique
  exact (A.toCommMonoidData.total_change_coordinate pre post x c).symm.trans h

/-- Existence and uniqueness are stated together without a choice operator. -/
theorem exists_unique_coordinate_correction (pre post : List α) (x target : α) :
    ∃ c, A.toCommMonoidData.total (pre ++ A.mul x c :: post) = target ∧
      ∀ d, A.toCommMonoidData.total (pre ++ A.mul x d :: post) = target → d = c := by
  refine ⟨A.correction (A.toCommMonoidData.total (pre ++ x :: post)) target, ?_, ?_⟩
  · exact A.correct_coordinate pre post x target
  · intro d hd
    exact A.correct_coordinate_unique pre post x target d hd

/-- Changing the total by `shift` changes its correction by `shift⁻¹`. -/
theorem correction_covariance (current target shift : α) :
    A.correction (A.mul current shift) target =
      A.mul (A.inv shift) (A.correction current target) := by
  symm
  apply A.correction_unique
  calc
    A.mul (A.mul current shift) (A.mul (A.inv shift) (A.correction current target))
        = A.mul current
            (A.mul shift (A.mul (A.inv shift) (A.correction current target))) :=
              A.mul_assoc current shift _
    _ = A.mul current
          (A.mul (A.mul shift (A.inv shift)) (A.correction current target)) := by
            rw [A.mul_assoc shift (A.inv shift) (A.correction current target)]
    _ = target := by rw [A.mul_inv, A.one_mul, A.mul_correction]

theorem inverse_total_mul_total (xs : List α) :
    A.mul (A.toCommMonoidData.total (xs.map A.inv))
      (A.toCommMonoidData.total xs) = A.one := by
  induction xs with
  | nil => simp only [List.map_nil, CommMonoidData.total_nil, A.one_mul]
  | cons x xs ih =>
      simp only [List.map_cons, CommMonoidData.total_cons]
      rw [A.toCommMonoidData.mul_four, A.inv_mul, ih, A.one_mul]

theorem total_inverse (xs : List α) :
    A.toCommMonoidData.total (xs.map A.inv) = A.inv (A.toCommMonoidData.total xs) := by
  apply A.mul_right_cancel _ _ (A.toCommMonoidData.total xs)
  exact (A.inverse_total_mul_total xs).trans (A.inv_mul _).symm

theorem kernel_inverse {xs : List α} (h : A.toCommMonoidData.InKernel xs) :
    A.toCommMonoidData.InKernel (xs.map A.inv) := by
  unfold CommMonoidData.InKernel at *
  rw [A.total_inverse, h, A.inv_one]

/-- A pair difference lies in the total-shift kernel. -/
theorem pair_difference_in_kernel (x : α) :
    A.toCommMonoidData.InKernel [x, A.inv x] := by
  unfold CommMonoidData.InKernel
  simp only [CommMonoidData.total_cons, CommMonoidData.total_nil, A.mul_one, A.mul_inv]

/-- Correcting to the identity puts the entire tuple into the kernel. -/
theorem normalized_coordinate_in_kernel (pre post : List α) (x : α) :
    A.toCommMonoidData.InKernel
      (pre ++ A.mul x
        (A.correction (A.toCommMonoidData.total (pre ++ x :: post)) A.one)
          :: post) :=
  A.correct_coordinate pre post x A.one

end AbelianGroupData

/-- The two-element parity group, with XOR as multiplication. -/
def parityGroup : AbelianGroupData Bool where
  one := false
  mul := Bool.xor
  inv := fun x => x
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  inv_mul := by intro a; cases a <;> rfl

example : parityGroup.toCommMonoidData.total [true, false, true] = false := rfl

example : parityGroup.correction true false = true := rfl

example : parityGroup.toCommMonoidData.InKernel [true, true] :=
  parityGroup.pair_difference_in_kernel true

end Paper1.AbelianCorrection
