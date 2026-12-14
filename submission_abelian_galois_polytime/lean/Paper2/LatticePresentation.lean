import Mathlib

/-!
# Integral presentations and Smith-coordinate transport

This file checks the algebra of the lattice presentations in Paper II.
B, C, and Q are actual integer-linear maps, and the hypotheses
B.comp C = Q and U.comp C.comp V = S are explicit certificates.
No assumption states the quotient isomorphism or uniqueness conclusion.

This does not formalize algorithms producing HNF/SNF certificates, their
running time, or the arithmetic construction of the Galois group.
-/

namespace Paper2.LatticePresentation

section Presentation

variable {R : Type*} [Ring R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The actual map sending integral coordinates z to the residue of B z. -/
def residueMap (Q B : M →ₗ[R] M) :
    M →ₗ[R] (M ⧸ LinearMap.range Q) :=
  (LinearMap.range Q).mkQ.comp B

@[simp] theorem residueMap_apply (Q B : M →ₗ[R] M) (z : M) :
    residueMap Q B z = (LinearMap.range Q).mkQ (B z) := rfl

/-- An injective lattice embedding and B C = Q give the exact relation
module, not only an inclusion of relations. -/
theorem residueMap_ker (B C Q : M →ₗ[R] M)
    (hB : Function.Injective B) (hBC : B.comp C = Q) :
    LinearMap.ker (residueMap Q B) = LinearMap.range C := by
  ext z
  simp only [LinearMap.mem_ker, residueMap_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, hB ?_⟩
    exact (LinearMap.congr_fun hBC x).trans hx
  · rintro ⟨x, rfl⟩
    exact ⟨x, (LinearMap.congr_fun hBC x).symm⟩

/-- The integral quotient presentation of the represented subgroup. -/
noncomputable def presentationEquiv (B C Q : M →ₗ[R] M)
    (hB : Function.Injective B) (hBC : B.comp C = Q) :
    (M ⧸ LinearMap.range C) ≃ₗ[R] LinearMap.range (residueMap Q B) :=
  (Submodule.quotEquivOfEq _ _ (residueMap_ker B C Q hB hBC).symm).trans
    (residueMap Q B).quotKerEquivRange

/-- The map W = B U⁻¹ used to decode Smith coordinates. -/
def changedBasis (B : M →ₗ[R] M) (U : M ≃ₗ[R] M) : M →ₗ[R] M :=
  B.comp U.symm.toLinearMap

@[simp] theorem changedBasis_apply (B : M →ₗ[R] M) (U : M ≃ₗ[R] M) (x : M) :
    changedBasis B U x = B (U.symm x) := rfl

theorem changedBasis_injective (B : M →ₗ[R] M) (U : M ≃ₗ[R] M)
    (hB : Function.Injective B) : Function.Injective (changedBasis B U) :=
  hB.comp U.symm.injective

theorem changedBasis_range (B : M →ₗ[R] M) (U : M ≃ₗ[R] M) :
    LinearMap.range (changedBasis B U) = LinearMap.range B := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨U.symm y, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨U y, ?_⟩
    simp

/-- The explicit Smith certificate transports the relation equation:
W S = Q V. This is the linear-map version of the manuscript's matrix
identity with W = B U⁻¹. -/
theorem changedBasis_smith_relation (B C Q S : M →ₗ[R] M)
    (U V : M ≃ₗ[R] M) (hBC : B.comp C = Q)
    (hSmith : U.toLinearMap.comp (C.comp V.toLinearMap) = S) :
    (changedBasis B U).comp S = Q.comp V.toLinearMap := by
  ext x
  change B (U.symm (S x)) = Q (V x)
  have hs : U (C (V x)) = S x := LinearMap.congr_fun hSmith x
  rw [← hs, U.symm_apply_apply]
  exact LinearMap.congr_fun hBC (V x)

/-- The Smith certificate gives precisely the kernel of the encoded
changed basis. Surjectivity of V recovers every relation. -/
theorem smith_residueMap_ker (B C Q S : M →ₗ[R] M)
    (U V : M ≃ₗ[R] M) (hB : Function.Injective B)
    (hBC : B.comp C = Q)
    (hSmith : U.toLinearMap.comp (C.comp V.toLinearMap) = S) :
    LinearMap.ker (residueMap Q (changedBasis B U)) = LinearMap.range S := by
  ext z
  simp only [LinearMap.mem_ker, residueMap_apply, changedBasis_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    have hc : C x = U.symm z := hB ((LinearMap.congr_fun hBC x).trans hx)
    refine ⟨V.symm x, ?_⟩
    have hs := LinearMap.congr_fun hSmith (V.symm x)
    simpa [hc] using hs.symm
  · rintro ⟨x, rfl⟩
    refine ⟨V x, ?_⟩
    have hs : U (C (V x)) = S x := LinearMap.congr_fun hSmith x
    rw [← hs, U.symm_apply_apply]
    exact (LinearMap.congr_fun hBC (V x)).symm

/-- The exact Smith-coordinate quotient isomorphism, derived from the
two certificates rather than supplied as an assumption. -/
noncomputable def smithPresentationEquiv (B C Q S : M →ₗ[R] M)
    (U V : M ≃ₗ[R] M) (hB : Function.Injective B)
    (hBC : B.comp C = Q)
    (hSmith : U.toLinearMap.comp (C.comp V.toLinearMap) = S) :
    (M ⧸ LinearMap.range S) ≃ₗ[R]
      LinearMap.range (residueMap Q (changedBasis B U)) :=
  (Submodule.quotEquivOfEq _ _
    (smith_residueMap_ker B C Q S U V hB hBC hSmith).symm).trans
      (residueMap Q (changedBasis B U)).quotKerEquivRange

/-- Because all ambient relations lie in the lattice, membership of a
residue is equivalent to membership of any integral lift in the lattice. -/
theorem residue_membership_iff (B C Q : M →ₗ[R] M)
    (hBC : B.comp C = Q) (v : M) :
    (LinearMap.range Q).mkQ v ∈ LinearMap.range (residueMap Q B) ↔
      v ∈ LinearMap.range B := by
  constructor
  · rintro ⟨z, hz⟩
    have hdiff : B z - v ∈ LinearMap.range Q := by
      apply (Submodule.Quotient.eq (LinearMap.range Q)).mp
      exact hz
    obtain ⟨x, hx⟩ := hdiff
    refine ⟨z - C x, ?_⟩
    have hb : B (C x) = Q x := LinearMap.congr_fun hBC x
    rw [map_sub, hb, hx]
    abel
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

end Presentation

section DiagonalCoordinates

variable {ι : Type*}

/-- An actual diagonal relation map on integral coordinate vectors. -/
def diagonal (s : ι → ℤ) : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun x i := s i * x i
  map_add' x y := by
    funext i
    simp [mul_add]
  map_smul' c x := by
    funext i
    simp [mul_assoc, mul_comm, mul_left_comm]

@[simp] theorem diagonal_apply (s x : ι → ℤ) (i : ι) :
    diagonal s x i = s i * x i := rfl

theorem mem_range_diagonal (s x : ι → ℤ) :
    x ∈ LinearMap.range (diagonal s) ↔ ∀ i, s i ∣ x i := by
  constructor
  · rintro ⟨z, hz⟩ i
    exact ⟨z i, (congrFun hz i).symm⟩
  · intro hx
    choose z hz using hx
    exact ⟨z, funext fun i => (hz i).symm⟩

theorem diagonal_injective (s : ι → ℤ) (hs : ∀ i, 0 < s i) :
    Function.Injective (diagonal s) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (ne_of_gt (hs i)) (congrFun h i)

/-- A relation supported in one coordinate is precisely a multiple of
that coordinate's Smith divisor. -/
theorem single_mem_range_diagonal [DecidableEq ι]
    (s : ι → ℤ) (i : ι) (a : ℤ) :
    Pi.single i a ∈ LinearMap.range (diagonal s) ↔ s i ∣ a := by
  rw [mem_range_diagonal]
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases hj : j = i
    · subst j
      simpa using h
    · simp [Pi.single_apply, hj, Ne.symm hj]

/-- The canonical residue vector used for the integer discrete logarithms. -/
def canonicalCoordinates (s x : ι → ℤ) : ι → ℤ := fun i => x i % s i

theorem canonicalCoordinates_bounds (s x : ι → ℤ) (hs : ∀ i, 0 < s i) :
    ∀ i, 0 ≤ canonicalCoordinates s x i ∧ canonicalCoordinates s x i < s i := by
  intro i
  exact ⟨Int.emod_nonneg _ (ne_of_gt (hs i)), Int.emod_lt_of_pos _ (hs i)⟩

theorem diagonal_quotient_eq_iff (s x y : ι → ℤ) :
    (LinearMap.range (diagonal s)).mkQ x =
      (LinearMap.range (diagonal s)).mkQ y ↔
      ∀ i, x i % s i = y i % s i := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_range_diagonal]
  simp only [Pi.sub_apply, Int.dvd_iff_emod_eq_zero]
  exact forall_congr' fun i => Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

variable {N : Type*} [AddCommGroup N] [Module ℤ N]

theorem encoding_eq_iff_residues (s : ι → ℤ) (encode : (ι → ℤ) →ₗ[ℤ] N)
    (hker : LinearMap.ker encode = LinearMap.range (diagonal s))
    (x y : ι → ℤ) :
    encode x = encode y ↔ ∀ i, x i % s i = y i % s i := by
  have h : encode x = encode y ↔ x - y ∈ LinearMap.ker encode := by
    simp [LinearMap.mem_ker, map_sub, sub_eq_zero]
  rw [h, hker, mem_range_diagonal]
  simp only [Pi.sub_apply, Int.dvd_iff_emod_eq_zero]
  exact forall_congr' fun i => Int.emod_eq_emod_iff_emod_sub_eq_zero.symm

/-- Exact annihilator of each decoded diagonal column. Thus its order
is the corresponding positive Smith divisor, rather than just a divisor
of that number. -/
theorem encoding_column_annihilator [DecidableEq ι]
    (s : ι → ℤ) (encode : (ι → ℤ) →ₗ[ℤ] N)
    (hker : LinearMap.ker encode = LinearMap.range (diagonal s))
    (i : ι) (a : ℤ) :
    a • encode (Pi.single i 1) = 0 ↔ s i ∣ a := by
  have hsingle : a • (Pi.single i (1 : ℤ) : ι → ℤ) = Pi.single i a := by
    ext j
    by_cases hj : i = j
    · subst j
      simp
    · simp [Pi.single_apply, hj]
  rw [← map_zsmul encode a (Pi.single i 1), hsingle]
  change Pi.single i a ∈ LinearMap.ker encode ↔ s i ∣ a
  rw [hker, single_mem_range_diagonal]

/-- The exact additive order of each encoded Smith column. -/
theorem encoding_column_order [DecidableEq ι]
    (s : ι → ℤ) (encode : (ι → ℤ) →ₗ[ℤ] N)
    (hker : LinearMap.ker encode = LinearMap.range (diagonal s))
    (i : ι) (hs : 0 < s i) :
    addOrderOf (encode (Pi.single i 1)) = (s i).toNat := by
  have hcast : ((s i).toNat : ℤ) = s i := by
    rw [Int.ofNat_toNat, max_eq_left (le_of_lt hs)]
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd_natCast.mp
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    apply (encoding_column_annihilator s encode hker i _).mpr
    rw [hcast]
  · apply Int.natCast_dvd_natCast.mp
    rw [hcast]
    apply (encoding_column_annihilator s encode hker i _).mp
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mp (dvd_refl _)

/-- Existence and uniqueness of bounded integral coordinates, with the
canonical representative computed by coordinatewise Euclidean remainder. -/
theorem unique_bounded_coordinates (s : ι → ℤ) (hs : ∀ i, 0 < s i)
    (encode : (ι → ℤ) →ₗ[ℤ] N)
    (hker : LinearMap.ker encode = LinearMap.range (diagonal s))
    (x : ι → ℤ) :
    ∃! a : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < s i) ∧ encode a = encode x := by
  refine ⟨canonicalCoordinates s x, ⟨canonicalCoordinates_bounds s x hs, ?_⟩, ?_⟩
  · apply (encoding_eq_iff_residues s encode hker _ _).mpr
    intro i
    exact Int.emod_emod _ _
  · intro a ha
    have he := (encoding_eq_iff_residues s encode hker a x).mp ha.2
    funext i
    change a i = x i % s i
    rw [← Int.emod_eq_of_lt (ha.1 i).1 (ha.1 i).2]
    exact he i

/-- The complete unique-coordinate conclusion follows from the explicit
Smith certificate. No quotient isomorphism is assumed here. -/
theorem smith_unique_bounded_coordinates
    (B C Q : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (U V : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ))
    (s : ι → ℤ) (hs : ∀ i, 0 < s i)
    (hB : Function.Injective B) (hBC : B.comp C = Q)
    (hSmith : U.toLinearMap.comp (C.comp V.toLinearMap) = diagonal s)
    (x : ι → ℤ) :
    ∃! a : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < s i) ∧
      residueMap Q (changedBasis B U) a = residueMap Q (changedBasis B U) x :=
  unique_bounded_coordinates s hs _ (smith_residueMap_ker B C Q
    (diagonal s) U V hB hBC hSmith) x

/-- The precise common-modulus specialization used in Paper II:
Q is multiplication by q, C is the certified integral map q B⁻¹,
and the encoded coordinates are taken modulo q. -/
theorem smith_modulus_unique_coordinates
    (q : ℤ) (B C : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (U V : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ))
    (s : ι → ℤ) (hs : ∀ i, 0 < s i)
    (hB : Function.Injective B)
    (hBC : B.comp C = q • LinearMap.id)
    (hSmith : U.toLinearMap.comp (C.comp V.toLinearMap) = diagonal s)
    (x : ι → ℤ) :
    ∃! a : ι → ℤ, (∀ i, 0 ≤ a i ∧ a i < s i) ∧
      residueMap (q • LinearMap.id) (changedBasis B U) a =
        residueMap (q • LinearMap.id) (changedBasis B U) x :=
  smith_unique_bounded_coordinates B C (q • LinearMap.id) U V s hs hB hBC hSmith x

end DiagonalCoordinates

section RationalMembership

variable {ι : Type*}

def intVector (x : ι → ℤ) : ι → ℚ := fun i => x i

theorem intVector_injective : Function.Injective (intVector (ι := ι)) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i)

def HasIntegralCoordinates (x : ι → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, (z : ℚ) = x i

/-- The rational inverse membership test is derived from an explicit
compatibility certificate between the rational matrix and integral map. -/
theorem range_iff_integral_inverse
    (B : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (BQ : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ))
    (hcompat : ∀ z, BQ (intVector z) = intVector (B z)) (v : ι → ℤ) :
    v ∈ LinearMap.range B ↔ HasIntegralCoordinates (BQ.symm (intVector v)) := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [← hcompat z, BQ.symm_apply_apply]
    intro i
    exact ⟨z i, rfl⟩
  · intro h
    choose z hz using h
    have hz' : intVector z = BQ.symm (intVector v) := funext hz
    refine ⟨z, intVector_injective ?_⟩
    rw [← hcompat z, hz', BQ.apply_symm_apply]

/-- Combined membership criterion for a subgroup represented modulo the
ambient relation lattice: test integrality of the rational inverse. -/
theorem residue_membership_iff_integral_inverse
    (B C Q : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (BQ : (ι → ℚ) ≃ₗ[ℚ] (ι → ℚ))
    (hBC : B.comp C = Q)
    (hcompat : ∀ z, BQ (intVector z) = intVector (B z)) (v : ι → ℤ) :
    (LinearMap.range Q).mkQ v ∈ LinearMap.range (residueMap Q B) ↔
      HasIntegralCoordinates (BQ.symm (intVector v)) := by
  rw [residue_membership_iff B C Q hBC v,
    range_iff_integral_inverse B BQ hcompat v]

end RationalMembership

end Paper2.LatticePresentation
