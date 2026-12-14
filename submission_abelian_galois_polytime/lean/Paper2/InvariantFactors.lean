import Paper2.LatticePresentation

/-!
# Diagonal cyclic decomposition and exact cardinality

This file constructs the quotient of an integer diagonal relation lattice
as the actual product of cyclic groups `ZMod (s i)`. It then transports
that equivalence through explicit Smith certificates and proves the exact
order of the represented subgroup. The factors are in canonical invariant-factor
order only when a divisibility chain is also supplied; the decomposition and
order formula do not require that extra condition. The certificates are inputs;
algorithms that produce them and their bit complexity are outside this formalization.
-/

namespace Paper2.InvariantFactors

open Paper2.LatticePresentation
open scoped BigOperators

variable {ι : Type*}

/-- Componentwise reduction into the cyclic factors, as an integer-linear map. -/
def reduction (s : ι → ℕ) : (ι → ℤ) →ₗ[ℤ] ((i : ι) → ZMod (s i)) :=
  ({ toFun := fun x i => (x i : ZMod (s i))
     map_zero' := by ext i; simp
     map_add' := by intro x y; ext i; simp } :
       (ι → ℤ) →+ ((i : ι) → ZMod (s i))).toIntLinearMap

@[simp] theorem reduction_apply (s : ι → ℕ) (x : ι → ℤ) (i : ι) :
    reduction s x i = (x i : ZMod (s i)) := rfl

theorem reduction_surjective (s : ι → ℕ) : Function.Surjective (reduction s) := by
  intro y
  have h : ∀ i, ∃ z : ℤ, (z : ZMod (s i)) = y i :=
    fun i => ZMod.intCast_surjective (y i)
  choose x hx using h
  exact ⟨x, funext hx⟩

theorem reduction_ker (s : ι → ℕ) :
    LinearMap.ker (reduction s) =
      LinearMap.range (diagonal (fun i => (s i : ℤ))) := by
  ext x
  rw [LinearMap.mem_ker, mem_range_diagonal]
  rw [funext_iff]
  exact forall_congr' fun i => ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (s i)

/-- The diagonal quotient really is the product of the indicated cyclic groups. -/
noncomputable def diagonalQuotientEquiv (s : ι → ℕ) :
    ((ι → ℤ) ⧸ LinearMap.range (diagonal (fun i => (s i : ℤ)))) ≃ₗ[ℤ]
      ((i : ι) → ZMod (s i)) :=
  (Submodule.quotEquivOfEq _ _ (reduction_ker s).symm).trans
    ((reduction s).quotKerEquivOfSurjective (reduction_surjective s))

/-- Positivity makes every cyclic factor finite, giving the exact order. -/
theorem diagonal_quotient_card [Fintype ι] (s : ι → ℕ) (hs : ∀ i, 0 < s i) :
    Nat.card ((ι → ℤ) ⧸ LinearMap.range (diagonal (fun i => (s i : ℤ)))) =
      ∏ i, s i := by
  letI : ∀ i, NeZero (s i) := fun i => ⟨ne_of_gt (hs i)⟩
  rw [Nat.card_congr (diagonalQuotientEquiv s).toEquiv, Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- A diagonal Smith certificate constructs the cyclic decomposition of the
represented subgroup; no group decomposition is supplied as a hypothesis. -/
noncomputable def smithGroupEquiv
    (B C Q : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (U V : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ))
    (s : ι → ℕ) (hB : Function.Injective B) (hBC : B.comp C = Q)
    (hSmith : U.toLinearMap.comp (C.comp V.toLinearMap) =
      diagonal (fun i => (s i : ℤ))) :
    LinearMap.range (residueMap Q (changedBasis B U)) ≃ₗ[ℤ]
      ((i : ι) → ZMod (s i)) :=
  (smithPresentationEquiv B C Q (diagonal (fun i => (s i : ℤ)))
    U V hB hBC hSmith).symm.trans (diagonalQuotientEquiv s)

/-- The order equals the product of the positive Smith divisors. -/
theorem smith_group_order [Fintype ι]
    (B C Q : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (U V : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (hB : Function.Injective B) (hBC : B.comp C = Q)
    (hSmith : U.toLinearMap.comp (C.comp V.toLinearMap) =
      diagonal (fun i => (s i : ℤ))) :
    Nat.card (LinearMap.range (residueMap Q (changedBasis B U))) = ∏ i, s i := by
  letI : ∀ i, NeZero (s i) := fun i => ⟨ne_of_gt (hs i)⟩
  rw [Nat.card_congr (smithGroupEquiv B C Q U V s hB hBC hSmith).toEquiv,
    Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_eq_fintype_card, ZMod.card]

end Paper2.InvariantFactors
