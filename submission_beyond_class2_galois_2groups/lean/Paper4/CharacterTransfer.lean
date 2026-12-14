import Mathlib

/-!
# Character transfer over a genuine finite quotient

This module formalizes the character-transfer covariance and the transpose
Vandermonde noncancellation argument used in Paper IV.  The quotient theorem
starts with a section of the actual normal-subgroup quotient; its reindexing
and residual identities are proved, not postulated as covariance.

Coefficient extraction is treated as an equivariant linear map over the
character's scalar ring.  Such a map applies to formal coefficient coordinates;
it does not assert that automorphisms of a splitting field extend while fixing
an intersecting coefficient field.

Provenance: the finite-moment proof below follows the argument of
`Paper2.Resolvents.exists_nonzero_moment` in the existing Paper II package,
with that proof's use of mathlib's transpose Vandermonde theorem.  The present
file has no dependency on the Paper II package.  The quotient transfer and
coefficient-extraction theorems are provided here directly.

Constructing the Fourier coordinates, bounding the transfer's circuit size,
and proving algebraic-number approximation or bit complexity are outside this
module's scope.
-/

namespace Paper4.CharacterTransfer

open scoped BigOperators

section Reindexing

variable {G R V ι : Type*} [Group G] [CommRing R]
  [AddCommGroup V] [Module R V] [Fintype ι]

/-- Inverse-character weighted transfer over the displayed representatives. -/
noncomputable def transfer (χ : G →* Rˣ) (ρ : Representation R G V)
    (r : ι → G) (v : V) : V :=
  ∑ i : ι, (↑((χ (r i))⁻¹) : R) • ρ (r i) v

/-- The summand identity follows from a representative product and the
kernel eigenvector identity.  It includes the nonsplit residual element. -/
theorem summand_covariance
    (χ : G →* Rˣ) (ρ : Representation R G V) (g r s n : G) (v : V)
    (hprod : g * r = s * n) (heigen : ρ n v = (χ n : R) • v) :
    ρ g ((↑((χ r)⁻¹) : R) • ρ r v) =
      (χ g : R) • ((↑((χ s)⁻¹) : R) • ρ s v) := by
  have hc : χ g * χ r = χ s * χ n := by
    simpa only [map_mul] using congrArg χ hprod
  have hn : χ n = (χ s)⁻¹ * (χ g * χ r) := by
    rw [hc]
    simp [mul_assoc]
  calc
    ρ g ((↑((χ r)⁻¹) : R) • ρ r v) =
        (↑((χ r)⁻¹) : R) • ρ (g * r) v := by
      simp [map_mul, Module.End.mul_apply]
    _ = (↑((χ r)⁻¹) : R) • ρ (s * n) v := by rw [hprod]
    _ = (↑((χ r)⁻¹) : R) • ((χ n : R) • ρ s v) := by
      simp [map_mul, Module.End.mul_apply, heigen]
    _ = (χ g : R) • ((↑((χ s)⁻¹) : R) • ρ s v) := by
      rw [hn]
      simp [smul_smul, mul_assoc, mul_comm, mul_left_comm]

/-- Reindexing by a permutation proves covariance of a finite transfer.
The hypothesis is a group product identity with actual residuals, rather
than the covariance conclusion. -/
theorem transfer_covariance_of_reindex
    (χ : G →* Rˣ) (ρ : Representation R G V) (r : ι → G) (v : V)
    (g : G) (e : Equiv.Perm ι) (n : ι → G)
    (hprod : ∀ i, g * r i = r (e i) * n i)
    (heigen : ∀ i, ρ (n i) v = (χ (n i) : R) • v) :
    ρ g (transfer χ ρ r v) = (χ g : R) • transfer χ ρ r v := by
  classical
  unfold transfer
  calc
    ρ g (∑ i : ι, (↑((χ (r i))⁻¹) : R) • ρ (r i) v) =
        ∑ i : ι, ρ g ((↑((χ (r i))⁻¹) : R) • ρ (r i) v) := by
      rw [map_sum]
    _ = ∑ i : ι, (χ g : R) •
          ((↑((χ (r (e i)))⁻¹) : R) • ρ (r (e i)) v) := by
      apply Finset.sum_congr rfl
      intro i _
      exact summand_covariance χ ρ g (r i) (r (e i)) (n i) v
        (hprod i) (heigen i)
    _ = (χ g : R) • ∑ i : ι,
          (↑((χ (r (e i)))⁻¹) : R) • ρ (r (e i)) v := by
      rw [Finset.smul_sum]
    _ = (χ g : R) • ∑ i : ι,
          (↑((χ (r i))⁻¹) : R) • ρ (r i) v := by
      apply congrArg (fun z : V => (χ g : R) • z)
      exact Equiv.sum_comp e (fun i : ι => (↑((χ (r i))⁻¹) : R) • ρ (r i) v)

end Reindexing

section Quotient

variable {G R V : Type*} [Group G] [CommRing R]
  [AddCommGroup V] [Module R V]
variable (N : Subgroup G) [N.Normal]

/-- The residual associated to multiplication of a chosen quotient section. -/
def sectionResidual (r : G ⧸ N → G) (g : G) (i : G ⧸ N) : G :=
  (r ((g : G ⧸ N) * i))⁻¹ * (g * r i)

theorem sectionResidual_mem (r : G ⧸ N → G)
    (hr : ∀ i, (r i : G ⧸ N) = i) (g : G) (i : G ⧸ N) :
    sectionResidual N r g i ∈ N := by
  apply (QuotientGroup.eq_one_iff _).mp
  simp [sectionResidual, hr, mul_assoc]

theorem sectionResidual_product (r : G ⧸ N → G) (g : G) (i : G ⧸ N) :
    g * r i = r ((g : G ⧸ N) * i) * sectionResidual N r g i := by
  simp [sectionResidual, mul_assoc]

variable [Fintype (G ⧸ N)]

/-- Covariance over a genuine normal-subgroup quotient.  Only a section and
the kernel's eigenvector equations are supplied.  The permutation of cosets
and the nonsplit residuals are constructed in the proof. -/
theorem quotient_transfer_covariance
    (χ : G →* Rˣ) (ρ : Representation R G V)
    (r : G ⧸ N → G) (hr : ∀ i, (r i : G ⧸ N) = i) (v : V)
    (hv : ∀ n ∈ N, ρ n v = (χ n : R) • v) (g : G) :
    ρ g (transfer χ ρ r v) = (χ g : R) • transfer χ ρ r v := by
  apply transfer_covariance_of_reindex χ ρ r v g
    (Equiv.mulLeft (g : G ⧸ N)) (sectionResidual N r g)
  · intro i
    exact sectionResidual_product N r g i
  · intro i
    exact hv _ (sectionResidual_mem N r hr g i)

end Quotient

section CoefficientExtraction

variable {G R V W : Type*} [Group G] [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- An equivariant linear coefficient map preserves a character eigenvector.
The scalar ring can be Q while the input is a formal coefficient expansion. -/
theorem linear_map_eigenvector
    (χ : G →* Rˣ) (ρ : Representation R G V) (σ : Representation R G W)
    (L : V →ₗ[R] W)
    (hL : ∀ g v, L (ρ g v) = σ g (L v))
    (v : V) (hv : ∀ g, ρ g v = (χ g : R) • v) (g : G) :
    σ g (L v) = (χ g : R) • L v := by
  rw [← hL, hv, map_smul]

/-- Coefficient maps which jointly separate vectors detect a nonzero
component, and every such component retains the sign character. -/
theorem exists_nonzero_eigencomponent {ι : Type*}
    (χ : G →* Rˣ) (ρ : Representation R G V) (σ : Representation R G W)
    (L : ι → V →ₗ[R] W)
    (hL : ∀ i g v, L i (ρ g v) = σ g (L i v))
    (hsep : ∀ v, (∀ i, L i v = 0) → v = 0)
    (v : V) (hne : v ≠ 0) (hv : ∀ g, ρ g v = (χ g : R) • v) :
    ∃ i, L i v ≠ 0 ∧ ∀ g, σ g (L i v) = (χ g : R) • L i v := by
  classical
  have hi : ∃ i, L i v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (hsep v h)
  obtain ⟨i, hi⟩ := hi
  exact ⟨i, hi, linear_map_eigenvector χ ρ σ (L i) (hL i) v hv⟩

/-- A supplied coordinate linear equivalence gives the separation property
automatically; no nonzero-coordinate conclusion is assumed. -/
theorem linearEquiv_exists_nonzero_eigencomponent {ι : Type*}
    (χ : G →* Rˣ) (ρ : Representation R G V) (σ : Representation R G W)
    (E : V ≃ₗ[R] (ι → W))
    (hE : ∀ g v i, E (ρ g v) i = σ g (E v i))
    (v : V) (hne : v ≠ 0) (hv : ∀ g, ρ g v = (χ g : R) • v) :
    ∃ i, E v i ≠ 0 ∧ ∀ g, σ g (E v i) = (χ g : R) • E v i := by
  classical
  have he : E v ≠ 0 := by
    intro h
    apply hne
    apply E.injective
    simpa using h
  have hi : ∃ i, E v i ≠ 0 := by
    by_contra h
    push_neg at h
    apply he
    funext i
    exact h i
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, hi, ?_⟩
  intro g
  rw [← hE, hv]
  simp

end CoefficientExtraction

section Vandermonde

variable {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]

/-- The transpose Vandermonde matrix detects every nonzero weight vector.
This is the moment lemma underlying the sharp parity-shear transfer. -/
theorem exists_nonzero_moment (x w : ι → R) (hx : Function.Injective x)
    (hw : w ≠ 0) :
    ∃ e : Fin (Fintype.card ι), (∑ i : ι, w i * x i ^ (e : ℕ)) ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  let bij : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hzero : (fun i : Fin (Fintype.card ι) => w (bij i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i : Fin (Fintype.card ι) => x (bij i))
      (hx.comp bij.injective)
    intro e
    calc
      (∑ i : Fin (Fintype.card ι), w (bij i) * x (bij i) ^ (e : ℕ)) =
          ∑ i : ι, w i * x i ^ (e : ℕ) :=
        bij.sum_comp (fun i : ι => w i * x i ^ (e : ℕ))
      _ = 0 := hn e
  apply hw
  funext i
  have hi := congrFun hzero (bij.symm i)
  simpa using hi

/-- Inserting nonzero unit character coefficients cannot make all weighted
power transfers vanish at distinct selector values. -/
theorem exists_nonzero_weighted_transfer
    (x a : ι → R) (c : ι → Rˣ) (hx : Function.Injective x) (ha : a ≠ 0) :
    ∃ e : Fin (Fintype.card ι),
      (∑ i : ι, ((↑((c i)⁻¹) : R) * a i) * x i ^ (e : ℕ)) ≠ 0 := by
  apply exists_nonzero_moment x (fun i => (↑((c i)⁻¹) : R) * a i) hx
  intro hz
  apply ha
  funext i
  have hi := congrFun hz i
  have hc : (↑((c i)⁻¹) : R) ≠ 0 := Units.ne_zero _
  exact (mul_eq_zero.mp hi).resolve_left hc

end Vandermonde

section AlgebraPowerTransfer

variable {G R A : Type*} [Group G] [CommRing R] [CommRing A] [Algebra R A]

/-- A genuine algebra-automorphism action gives the linear representation
needed by the quotient-transfer theorem. -/
def algebraLinearAction (ρ : G →* (A ≃ₐ[R] A)) : Representation R G A where
  toFun g := (ρ g).toLinearMap
  map_one' := by
    ext a
    simp
  map_mul' g h := by
    ext a
    simp [AlgEquiv.mul_apply]

@[simp]
theorem algebraLinearAction_apply (ρ : G →* (A ≃ₐ[R] A)) (g : G) (a : A) :
    algebraLinearAction ρ g a = ρ g a := rfl

/-- Transfer of the kernel eigenvector times a power of a kernel-fixed
selector.  The same representatives and character enter every exponent. -/
noncomputable def powerTransfer {ι : Type*} [Fintype ι]
    (χ : G →* Rˣ) (ρ : G →* (A ≃ₐ[R] A)) (r : ι → G)
    (a z : A) (e : ℕ) : A :=
  transfer χ (algebraLinearAction ρ) r (a * z ^ e)

theorem powerTransfer_eq_sum {ι : Type*} [Fintype ι]
    (χ : G →* Rˣ) (ρ : G →* (A ≃ₐ[R] A)) (r : ι → G)
    (a z : A) (e : ℕ) :
    powerTransfer χ ρ r a z e =
      ∑ i : ι, (algebraMap R A (↑((χ (r i))⁻¹) : R) * ρ (r i) a) *
        (ρ (r i) z) ^ e := by
  simp [powerTransfer, transfer, Algebra.smul_def, mul_assoc]

variable (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]

/-- Every power transfer has the required covariance, including all section
defects, when the selector is fixed by the kernel. -/
theorem powerTransfer_covariance
    (χ : G →* Rˣ) (ρ : G →* (A ≃ₐ[R] A))
    (r : G ⧸ N → G) (hr : ∀ i, (r i : G ⧸ N) = i)
    (a z : A)
    (ha : ∀ n ∈ N, ρ n a = (χ n : R) • a)
    (hz : ∀ n ∈ N, ρ n z = z) (e : ℕ) (g : G) :
    ρ g (powerTransfer χ ρ r a z e) =
      (χ g : R) • powerTransfer χ ρ r a z e := by
  have hv : ∀ n ∈ N, algebraLinearAction ρ n (a * z ^ e) =
      (χ n : R) • (a * z ^ e) := by
    intro n hn
    simp [ha n hn, hz n hn, Algebra.smul_def, mul_assoc]
  simpa only [powerTransfer, algebraLinearAction_apply] using
    quotient_transfer_covariance N χ (algebraLinearAction ρ) r hr
      (a * z ^ e) hv g

/-- For a sign character, the square of every power transfer is fixed. -/
theorem powerTransfer_square_fixed
    (χ : G →* Rˣ) (hχ : ∀ g, χ g ^ 2 = 1) (ρ : G →* (A ≃ₐ[R] A))
    (r : G ⧸ N → G) (hr : ∀ i, (r i : G ⧸ N) = i)
    (a z : A)
    (ha : ∀ n ∈ N, ρ n a = (χ n : R) • a)
    (hz : ∀ n ∈ N, ρ n z = z) (e : ℕ) (g : G) :
    ρ g (powerTransfer χ ρ r a z e ^ 2) = powerTransfer χ ρ r a z e ^ 2 := by
  have hrScalar : (χ g : R) ^ 2 = 1 := by
    simpa using congrArg (fun u : Rˣ => (u : R)) (hχ g)
  have haScalar : algebraMap R A (χ g : R) ^ 2 = 1 := by
    simpa using congrArg (algebraMap R A) hrScalar
  rw [map_pow, powerTransfer_covariance N χ ρ r hr a z ha hz e g]
  rw [Algebra.smul_def, mul_pow, haScalar, one_mul]

variable [IsDomain A]

/-- Distinct selector values and a nonzero kernel eigenvector yield a
nonzero covariant transfer at an exponent below the actual quotient size.
This is the integrated Vandermonde statement for the sharp parity transfer. -/
theorem exists_nonzero_covariant_powerTransfer
    (χ : G →* Rˣ) (ρ : G →* (A ≃ₐ[R] A))
    (r : G ⧸ N → G) (hr : ∀ i, (r i : G ⧸ N) = i)
    (a z : A) (ha0 : a ≠ 0)
    (ha : ∀ n ∈ N, ρ n a = (χ n : R) • a)
    (hz : ∀ n ∈ N, ρ n z = z)
    (hsep : Function.Injective (fun i : G ⧸ N => ρ (r i) z)) :
    ∃ e : Fin (Fintype.card (G ⧸ N)),
      powerTransfer χ ρ r a z (e : ℕ) ≠ 0 ∧
      ∀ g, ρ g (powerTransfer χ ρ r a z (e : ℕ)) =
        (χ g : R) • powerTransfer χ ρ r a z (e : ℕ) := by
  let c : G ⧸ N → Aˣ := fun i =>
    Units.map (algebraMap R A).toMonoidHom (χ (r i))
  have hweights : (fun i : G ⧸ N => ρ (r i) a) ≠ 0 := by
    intro h
    have hi := congrFun h (1 : G ⧸ N)
    apply ha0
    apply (ρ (r (1 : G ⧸ N))).injective
    simpa using hi
  obtain ⟨e, he⟩ := exists_nonzero_weighted_transfer
    (fun i : G ⧸ N => ρ (r i) z) (fun i : G ⧸ N => ρ (r i) a)
    c hsep hweights
  refine ⟨e, ?_, fun g => powerTransfer_covariance N χ ρ r hr a z ha hz e g⟩
  simpa [powerTransfer_eq_sum, c] using he

/-- For a sign character, the same Vandermonde construction supplies a
nonzero square fixed by every group element. -/
theorem exists_nonzero_fixed_square_powerTransfer
    (χ : G →* Rˣ) (hχ : ∀ g, χ g ^ 2 = 1) (ρ : G →* (A ≃ₐ[R] A))
    (r : G ⧸ N → G) (hr : ∀ i, (r i : G ⧸ N) = i)
    (a z : A) (ha0 : a ≠ 0)
    (ha : ∀ n ∈ N, ρ n a = (χ n : R) • a)
    (hz : ∀ n ∈ N, ρ n z = z)
    (hsep : Function.Injective (fun i : G ⧸ N => ρ (r i) z)) :
    ∃ e : Fin (Fintype.card (G ⧸ N)),
      powerTransfer χ ρ r a z (e : ℕ) ^ 2 ≠ 0 ∧
      ∀ g, ρ g (powerTransfer χ ρ r a z (e : ℕ) ^ 2) =
        powerTransfer χ ρ r a z (e : ℕ) ^ 2 := by
  obtain ⟨e, he, _⟩ :=
    exists_nonzero_covariant_powerTransfer N χ ρ r hr a z ha0 ha hz hsep
  exact ⟨e, pow_ne_zero 2 he,
    fun g => powerTransfer_square_fixed N χ hχ ρ r hr a z ha hz e g⟩

end AlgebraPowerTransfer

end Paper4.CharacterTransfer
