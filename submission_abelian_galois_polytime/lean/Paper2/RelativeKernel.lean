import Mathlib

/-!
# Relative restriction kernels as integral quotient presentations

For an actual linear map A and two relation submodules, this file constructs
the induced map on quotients. It then proves that its kernel is the quotient
of the preimage lattice by the original relations.

The block map (x,y) ↦ A x - D' y is explicit: projection of its kernel has
exactly the preimage-lattice image. An injective lattice-basis map P with
P C = Q produces an actual coordinate presentation of the relative kernel.

The results apply to integer modules in Paper II, and are proved over an
arbitrary ring. No number-field restriction maps, integer-kernel algorithm,
HNF/SNF algorithm, or complexity bound is claimed to be formalized here.
-/

namespace Paper2.RelativeKernel

section QuotientKernel

variable {R : Type*} [Ring R]
variable {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

def preimageLattice (A : M →ₗ[R] N) (T : Submodule R N) : Submodule R M :=
  T.comap A

@[simp] theorem mem_preimageLattice (A : M →ₗ[R] N) (T : Submodule R N) (x : M) :
    x ∈ preimageLattice A T ↔ A x ∈ T := Iff.rfl

/-- The map on quotient groups is constructed from A and its relation
compatibility certificate, not supplied as an unrelated map. -/
def inducedMap (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) : (M ⧸ D) →ₗ[R] (N ⧸ T) :=
  D.mapQ T A h

@[simp] theorem inducedMap_mkQ
    (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) (x : M) :
    inducedMap D T A h (D.mkQ x) = T.mkQ (A x) := rfl

theorem inducedMap_kernel_membership
    (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) (x : M) :
    D.mkQ x ∈ LinearMap.ker (inducedMap D T A h) ↔ A x ∈ T := by
  change T.mkQ (A x) = 0 ↔ A x ∈ T
  exact Submodule.Quotient.mk_eq_zero T

/-- Restriction of the source quotient map to the preimage lattice,
with codomain restricted to the actual quotient-map kernel. -/
def kernelPreimageMap
    (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) :
    preimageLattice A T →ₗ[R] LinearMap.ker (inducedMap D T A h) where
  toFun x := ⟨D.mkQ x, (inducedMap_kernel_membership D T A h x).mpr x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact D.mkQ.map_add x y
  map_smul' c x := by
    apply Subtype.ext
    exact D.mkQ.map_smul c x

@[simp] theorem kernelPreimageMap_coe
    (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) (x : preimageLattice A T) :
    (kernelPreimageMap D T A h x : M ⧸ D) = D.mkQ (x : M) := rfl

theorem kernelPreimageMap_surjective
    (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) :
    Function.Surjective (kernelPreimageMap D T A h) := by
  intro y
  obtain ⟨x, hx⟩ := D.mkQ_surjective (y : M ⧸ D)
  have hxpre : x ∈ preimageLattice A T := by
    apply (inducedMap_kernel_membership D T A h x).mp
    rw [hx]
    exact y.property
  refine ⟨⟨x, hxpre⟩, ?_⟩
  apply Subtype.ext
  exact hx

/-- The only relations on the preimage lattice are the original source
relations, pulled back through its inclusion in the ambient module. -/
theorem kernelPreimageMap_ker
    (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) :
    LinearMap.ker (kernelPreimageMap D T A h) =
      D.comap (preimageLattice A T).subtype := by
  ext x
  change kernelPreimageMap D T A h x = 0 ↔ (x : M) ∈ D
  constructor
  · intro hx
    have hz : D.mkQ (x : M) = 0 := congrArg Subtype.val hx
    exact (Submodule.Quotient.mk_eq_zero D).mp hz
  · intro hx
    apply Subtype.ext
    exact (Submodule.Quotient.mk_eq_zero D).mpr hx

/-- The relative-kernel quotient isomorphism. The numerator is the
computed preimage submodule; the denominator is the original relation
submodule viewed inside it. -/
noncomputable def relativeKernelEquiv
    (D : Submodule R M) (T : Submodule R N) (A : M →ₗ[R] N)
    (h : D ≤ preimageLattice A T) :
    (preimageLattice A T ⧸ D.comap (preimageLattice A T).subtype) ≃ₗ[R]
      LinearMap.ker (inducedMap D T A h) :=
  (Submodule.quotEquivOfEq _ _ (kernelPreimageMap_ker D T A h).symm).trans
    ((kernelPreimageMap D T A h).quotKerEquivOfSurjective
      (kernelPreimageMap_surjective D T A h))

/-- A matrix-style certificate A Q = D' K ensures compatibility with the
two source/target relation lattices. -/
theorem relationCertificate_compatible
    (A : M →ₗ[R] N) (Q : M →ₗ[R] M) (D' : N →ₗ[R] N)
    (K : M →ₗ[R] N) (hcert : A.comp Q = D'.comp K) :
    LinearMap.range Q ≤ preimageLattice A (LinearMap.range D') := by
  rintro _ ⟨x, rfl⟩
  exact ⟨K x, (LinearMap.congr_fun hcert x).symm⟩

end QuotientKernel

section BlockKernel

variable {R : Type*} [Ring R]
variable {M N P : Type*}
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- The block linear map with matrix [A | -D']. -/
def blockMap (A : M →ₗ[R] N) (D' : P →ₗ[R] N) : (M × P) →ₗ[R] N :=
  A.comp (LinearMap.fst R M P) - D'.comp (LinearMap.snd R M P)

@[simp] theorem blockMap_apply (A : M →ₗ[R] N) (D' : P →ₗ[R] N) (x : M × P) :
    blockMap A D' x = A x.1 - D' x.2 := rfl

def blockProjection (A : M →ₗ[R] N) (D' : P →ₗ[R] N) :
    LinearMap.ker (blockMap A D') →ₗ[R] M :=
  (LinearMap.fst R M P).comp (LinearMap.ker (blockMap A D')).subtype

@[simp] theorem blockProjection_apply (A : M →ₗ[R] N) (D' : P →ₗ[R] N)
    (x : LinearMap.ker (blockMap A D')) :
    blockProjection A D' x = (x : M × P).1 := rfl

/-- Projecting the block kernel gives precisely the preimage lattice used
to compute the relative Galois group. -/
theorem range_blockProjection (A : M →ₗ[R] N) (D' : P →ₗ[R] N) :
    LinearMap.range (blockProjection A D') =
      preimageLattice A (LinearMap.range D') := by
  ext x
  constructor
  · rintro ⟨z, hz⟩
    change A x ∈ LinearMap.range D'
    have hrel : A (z : M × P).1 - D' (z : M × P).2 = 0 := z.property
    refine ⟨(z : M × P).2, ?_⟩
    rw [← hz]
    exact (sub_eq_zero.mp hrel).symm
  · intro hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨⟨(x, y), ?_⟩, rfl⟩
    change A x - D' y = 0
    rw [hy, sub_self]

/-- When the target relation map is injective, projection does not lose
any vectors of the block kernel; this justifies projecting an integer
kernel basis before Hermite reduction. -/
theorem blockProjection_injective (A : M →ₗ[R] N) (D' : P →ₗ[R] N)
    (hD' : Function.Injective D') : Function.Injective (blockProjection A D') := by
  intro x y hxy
  have hfirst : (x : M × P).1 = (y : M × P).1 := hxy
  have hx : A (x : M × P).1 = D' (x : M × P).2 :=
    sub_eq_zero.mp x.property
  have hy : A (y : M × P).1 = D' (y : M × P).2 :=
    sub_eq_zero.mp y.property
  have hsecond : (x : M × P).2 = (y : M × P).2 := by
    apply hD'
    rw [← hx, ← hy, hfirst]
  apply Subtype.ext
  exact Prod.ext hfirst hsecond

end BlockKernel

section BasisPresentation

variable {R : Type*} [Ring R]
variable {M N : Type*}
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- If P spans the preimage lattice and P C = Q, the source relations
automatically belong to that preimage lattice. -/
theorem basisRelations_compatible
    (A : M →ₗ[R] N) (T : Submodule R N)
    (P C Q : M →ₗ[R] M)
    (hPC : P.comp C = Q)
    (hP : LinearMap.range P = preimageLattice A T) :
    LinearMap.range Q ≤ preimageLattice A T := by
  rintro _ ⟨x, rfl⟩
  rw [← hP]
  exact ⟨C x, LinearMap.congr_fun hPC x⟩

/-- The actual coordinate map into the relative kernel obtained from a
preimage-lattice basis P. -/
def basisKernelMap
    (A : M →ₗ[R] N) (T : Submodule R N)
    (P C Q : M →ₗ[R] M)
    (hPC : P.comp C = Q)
    (hP : LinearMap.range P = preimageLattice A T) :
    M →ₗ[R] LinearMap.ker (inducedMap (LinearMap.range Q) T A
      (basisRelations_compatible A T P C Q hPC hP)) where
  toFun x := ⟨(LinearMap.range Q).mkQ (P x), by
    apply (inducedMap_kernel_membership _ _ _ _ _).mpr
    have hx : P x ∈ LinearMap.range P := ⟨x, rfl⟩
    rw [hP] at hx
    exact hx⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    simp only [map_smul]
    rfl

@[simp] theorem basisKernelMap_coe
    (A : M →ₗ[R] N) (T : Submodule R N)
    (P C Q : M →ₗ[R] M)
    (hPC : P.comp C = Q)
    (hP : LinearMap.range P = preimageLattice A T) (x : M) :
    (basisKernelMap A T P C Q hPC hP x : M ⧸ LinearMap.range Q) =
      (LinearMap.range Q).mkQ (P x) := rfl

theorem basisKernelMap_surjective
    (A : M →ₗ[R] N) (T : Submodule R N)
    (P C Q : M →ₗ[R] M)
    (hPC : P.comp C = Q)
    (hP : LinearMap.range P = preimageLattice A T) :
    Function.Surjective (basisKernelMap A T P C Q hPC hP) := by
  intro y
  obtain ⟨x, hx⟩ := (LinearMap.range Q).mkQ_surjective (y : M ⧸ LinearMap.range Q)
  have hpre : x ∈ preimageLattice A T := by
    apply (inducedMap_kernel_membership _ _ _ _ _).mp
    rw [hx]
    exact y.property
  rw [← hP] at hpre
  obtain ⟨z, hz⟩ := hpre
  refine ⟨z, ?_⟩
  apply Subtype.ext
  change (LinearMap.range Q).mkQ (P z) = (y : M ⧸ LinearMap.range Q)
  rw [hz, hx]

/-- The relation matrix for kernel coordinates is C = P⁻¹ Q in the
manuscript. The exact relation identity and injectivity of P prove it. -/
theorem basisKernelMap_ker
    (A : M →ₗ[R] N) (T : Submodule R N)
    (P C Q : M →ₗ[R] M)
    (hPC : P.comp C = Q)
    (hP : LinearMap.range P = preimageLattice A T)
    (hinj : Function.Injective P) :
    LinearMap.ker (basisKernelMap A T P C Q hPC hP) = LinearMap.range C := by
  ext z
  constructor
  · intro hz
    have hz' : (LinearMap.range Q).mkQ (P z) = 0 := congrArg Subtype.val hz
    have hm : P z ∈ LinearMap.range Q := (Submodule.Quotient.mk_eq_zero _).mp hz'
    obtain ⟨x, hx⟩ := hm
    exact ⟨x, hinj ((LinearMap.congr_fun hPC x).trans hx)⟩
  · rintro ⟨x, rfl⟩
    change basisKernelMap A T P C Q hPC hP (C x) = 0
    apply Subtype.ext
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x, (LinearMap.congr_fun hPC x).symm⟩

/-- A complete coordinate quotient presentation of the relative kernel
from an actual preimage basis and actual relation certificate. -/
noncomputable def basisKernelEquiv
    (A : M →ₗ[R] N) (T : Submodule R N)
    (P C Q : M →ₗ[R] M)
    (hPC : P.comp C = Q)
    (hP : LinearMap.range P = preimageLattice A T)
    (hinj : Function.Injective P) :
    (M ⧸ LinearMap.range C) ≃ₗ[R]
      LinearMap.ker (inducedMap (LinearMap.range Q) T A
        (basisRelations_compatible A T P C Q hPC hP)) :=
  (Submodule.quotEquivOfEq _ _
    (basisKernelMap_ker A T P C Q hPC hP hinj).symm).trans
      ((basisKernelMap A T P C Q hPC hP).quotKerEquivOfSurjective
        (basisKernelMap_surjective A T P C Q hPC hP))

end BasisPresentation

end Paper2.RelativeKernel
