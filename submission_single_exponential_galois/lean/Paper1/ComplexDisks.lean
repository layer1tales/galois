import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Complex-disk arithmetic for the Paper I verification companion

This file formalizes the mathematical enclosures used by the revised verifier:
addition, subtraction, multiplication, replacement of a center by a rounded
center, and the L1 upper / maximum-coordinate lower norm bounds.

The quadratic residual certificate is proved here by an elementary argument,
without invoking Rouché's theorem.  If `u^2 = t`, the two distances from the
candidate center to `u` and `-u` have product `‖s^2-t‖` and sum at least `2‖s‖`.
The strict certificate forces those distances to lie on opposite sides of `R`.
Consequently every input value in the certified input disk has exactly one
square root in the output disk.  This is pointwise existence and uniqueness;
analytic branch continuity is not asserted.

The file does not formalize general polynomial root isolation, Rouché's theorem,
Python/Decimal execution, Galois reconstruction, or the main complexity result.
The arithmetic is exact mathematics over the standard real and complex fields.
-/

noncomputable section

namespace Paper1.ComplexDisks

/-- Membership in a closed Euclidean disk. -/
def InDisk (center : ℂ) (radius : ℝ) (value : ℂ) : Prop :=
  ‖value - center‖ ≤ radius

/-- A rationally evaluable upper bound when both coordinates are rational. -/
def upperNorm (z : ℂ) : ℝ := |z.re| + |z.im|

/-- A rationally evaluable lower bound when both coordinates are rational. -/
def lowerNorm (z : ℂ) : ℝ := max |z.re| |z.im|

theorem norm_le_upperNorm (z : ℂ) : ‖z‖ ≤ upperNorm z := by
  exact Complex.norm_le_abs_re_add_abs_im z

theorem lowerNorm_le_norm (z : ℂ) : lowerNorm z ≤ ‖z‖ := by
  exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem upperNorm_nonneg (z : ℂ) : 0 ≤ upperNorm z := by
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem lowerNorm_nonneg (z : ℂ) : 0 ≤ lowerNorm z := by
  exact (abs_nonneg z.re).trans (le_max_left _ _)

theorem radius_nonneg {a z : ℂ} {r : ℝ} (h : InDisk a r z) : 0 ≤ r :=
  (norm_nonneg _).trans h

theorem inDisk_center (a : ℂ) {r : ℝ} (hr : 0 ≤ r) : InDisk a r a := by
  simpa [InDisk] using hr

theorem inDisk_widen {a z : ℂ} {r s : ℝ}
    (h : InDisk a r z) (hrs : r ≤ s) : InDisk a s z :=
  h.trans hrs

theorem inDisk_add {a b z w : ℂ} {r s : ℝ}
    (hz : InDisk a r z) (hw : InDisk b s w) :
    InDisk (a + b) (r + s) (z + w) := by
  change ‖z + w - (a + b)‖ ≤ r + s
  calc
    ‖z + w - (a + b)‖ = ‖(z - a) + (w - b)‖ := by congr 1; ring
    _ ≤ ‖z - a‖ + ‖w - b‖ := norm_add_le _ _
    _ ≤ r + s := add_le_add hz hw

theorem inDisk_sub {a b z w : ℂ} {r s : ℝ}
    (hz : InDisk a r z) (hw : InDisk b s w) :
    InDisk (a - b) (r + s) (z - w) := by
  change ‖z - w - (a - b)‖ ≤ r + s
  calc
    ‖z - w - (a - b)‖ = ‖(z - a) - (w - b)‖ := by congr 1; ring
    _ ≤ ‖z - a‖ + ‖w - b‖ := norm_sub_le _ _
    _ ≤ r + s := add_le_add hz hw

theorem inDisk_neg {a z : ℂ} {r : ℝ}
    (hz : InDisk a r z) : InDisk (-a) r (-z) := by
  change ‖-z - (-a)‖ ≤ r
  calc
    ‖-z - (-a)‖ = ‖-(z - a)‖ := by congr 1; ring
    _ = ‖z - a‖ := norm_neg _
    _ ≤ r := hz

/-- Add the exact error of replacing center `a` by center `b`. -/
theorem inDisk_recenter {a b z : ℂ} {r e : ℝ}
    (hz : InDisk a r z) (ha : InDisk b e a) :
    InDisk b (r + e) z := by
  change ‖z - b‖ ≤ r + e
  calc
    ‖z - b‖ = ‖(z - a) + (a - b)‖ := by congr 1; ring
    _ ≤ ‖z - a‖ + ‖a - b‖ := norm_add_le _ _
    _ ≤ r + e := add_le_add hz ha

/-- Full nonlinear disk-multiplication error bound. -/
theorem inDisk_mul {a b z w : ℂ} {r s : ℝ}
    (hz : InDisk a r z) (hw : InDisk b s w) :
    InDisk (a * b) (‖a‖ * s + ‖b‖ * r + r * s) (z * w) := by
  have hr := radius_nonneg hz
  change ‖z * w - a * b‖ ≤ ‖a‖ * s + ‖b‖ * r + r * s
  calc
    ‖z * w - a * b‖ =
        ‖(a * (w - b) + b * (z - a)) + (z - a) * (w - b)‖ := by
      congr 1
      ring
    _ ≤ (‖a * (w - b)‖ + ‖b * (z - a)‖) + ‖(z - a) * (w - b)‖ := by
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = (‖a‖ * ‖w - b‖ + ‖b‖ * ‖z - a‖) + ‖z - a‖ * ‖w - b‖ := by
      simp only [norm_mul]
    _ ≤ ‖a‖ * s + ‖b‖ * r + r * s := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
        (mul_le_mul hz hw (norm_nonneg _) hr)

/-- The verifier uses the larger, rationally computable L1 center bounds. -/
theorem inDisk_mul_upperNorm {a b z w : ℂ} {r s : ℝ}
    (hz : InDisk a r z) (hw : InDisk b s w) :
    InDisk (a * b) (upperNorm a * s + upperNorm b * r + r * s) (z * w) := by
  apply inDisk_widen (inDisk_mul hz hw)
  exact add_le_add_right
    (add_le_add
      (mul_le_mul_of_nonneg_right (norm_le_upperNorm a) (radius_nonneg hw))
      (mul_le_mul_of_nonneg_right (norm_le_upperNorm b) (radius_nonneg hz))) _

theorem inDisk_of_upperNorm {a z : ℂ} {r : ℝ}
    (h : upperNorm (z - a) ≤ r) : InDisk a r z :=
  (norm_le_upperNorm _).trans h

/-- Coordinate-wise rounding errors may be conservatively added. -/
theorem inDisk_of_coordinate_errors {a z : ℂ} {er ei : ℝ}
    (hre : |z.re - a.re| ≤ er) (him : |z.im - a.im| ≤ ei) :
    InDisk a (er + ei) z := by
  apply inDisk_of_upperNorm
  simpa [upperNorm] using add_le_add hre him

theorem inDisk_recenter_upperNorm {a b z : ℂ} {r : ℝ}
    (hz : InDisk a r z) : InDisk b (r + upperNorm (a - b)) z := by
  exact inDisk_recenter hz (inDisk_of_upperNorm (le_refl _))

/-- A rounded product center requires the arithmetic error AND the center error. -/
theorem inDisk_mul_then_round {a b rounded z w : ℂ} {r s e : ℝ}
    (hz : InDisk a r z) (hw : InDisk b s w)
    (hround : InDisk rounded e (a * b)) :
    InDisk rounded (upperNorm a * s + upperNorm b * r + r * s + e) (z * w) := by
  exact inDisk_recenter (inDisk_mul_upperNorm hz hw) hround

theorem rational_center_norm_bound (a b : ℚ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ≤ |(a : ℝ)| + |(b : ℝ)| := by
  simpa [upperNorm] using norm_le_upperNorm ((a : ℂ) + (b : ℂ) * Complex.I)

/-! ## Quadratic residual certificates, proved without Rouché -/

/-- The verifier's exact-zero-residual case needs no positive-radius test. -/
theorem exact_square_root_disk (s : ℂ) :
    ∃! z : ℂ, z ^ 2 = s ^ 2 ∧ InDisk s 0 z := by
  refine ⟨s, ⟨rfl, inDisk_center s (le_refl 0)⟩, ?_⟩
  intro z hz
  have hnorm : ‖z - s‖ = 0 := le_antisymm hz.2 (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Under the strict residual inequality, the two signed square roots lie on
opposite sides of the proposed output radius. -/
theorem signed_roots_straddle {s t u : ℂ} {R : ℝ}
    (hR : 0 ≤ R)
    (certificate : ‖s ^ 2 - t‖ + R ^ 2 < 2 * ‖s‖ * R)
    (hu : u ^ 2 = t) :
    (‖u - s‖ < R ∧ R < ‖-u - s‖) ∨
      (‖-u - s‖ < R ∧ R < ‖u - s‖) := by
  have hsum : 2 * ‖s‖ ≤ ‖u - s‖ + ‖-u - s‖ := by
    calc
      2 * ‖s‖ = ‖(-2 : ℂ) * s‖ := by simp [norm_mul]
      _ = ‖(u - s) + (-u - s)‖ := by congr 1; ring
      _ ≤ ‖u - s‖ + ‖-u - s‖ := norm_add_le _ _
  have hproduct : ‖u - s‖ * ‖-u - s‖ = ‖s ^ 2 - t‖ := by
    calc
      ‖u - s‖ * ‖-u - s‖ = ‖(u - s) * (-u - s)‖ := (norm_mul _ _).symm
      _ = ‖s ^ 2 - t‖ := by congr 1; rw [← hu]; ring
  have hnegative : (‖u - s‖ - R) * (‖-u - s‖ - R) < 0 := by
    have hmonotone := mul_nonneg hR (sub_nonneg.mpr hsum)
    nlinarith
  by_cases hp : ‖u - s‖ < R
  · left
    refine ⟨hp, ?_⟩
    by_contra! hq
    have hnonneg := mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hq)
    nlinarith
  · right
    have hpge : R ≤ ‖u - s‖ := le_of_not_gt hp
    have hq : ‖-u - s‖ < R := by
      by_contra! hq
      have hnonneg := mul_nonneg (sub_nonneg.mpr hpge) (sub_nonneg.mpr hq)
      nlinarith
    refine ⟨hq, ?_⟩
    by_contra! hpweak
    have heq : ‖u - s‖ = R := le_antisymm hpweak hpge
    rw [heq, sub_self, zero_mul] at hnegative
    exact (lt_irrefl 0) hnegative

/-- Pointwise existence and uniqueness of a quadratic root in the closed disk.
Existence of a complex square root uses the standard algebraic closure of ℂ. -/
theorem existsUnique_quadratic_root {s t : ℂ} {R : ℝ}
    (hR : 0 ≤ R)
    (certificate : ‖s ^ 2 - t‖ + R ^ 2 < 2 * ‖s‖ * R) :
    ∃! z : ℂ, z ^ 2 = t ∧ InDisk s R z := by
  have select (u : ℂ) (hu : u ^ 2 = t)
      (hin : ‖u - s‖ < R) (hout : R < ‖-u - s‖) :
      ∃! z : ℂ, z ^ 2 = t ∧ InDisk s R z := by
    refine ⟨u, ⟨hu, hin.le⟩, ?_⟩
    intro v hv
    have hfactor : (v - u) * (v + u) = 0 := by
      calc
        (v - u) * (v + u) = v ^ 2 - u ^ 2 := by ring
        _ = 0 := by rw [hv.1, hu]; ring
    rcases mul_eq_zero.mp hfactor with heq | hneg
    · exact sub_eq_zero.mp heq
    · have hvneg : v = -u := by linear_combination hneg
      have hvin : ‖v - s‖ ≤ R := hv.2
      rw [hvneg] at hvin
      exact False.elim ((not_le_of_gt hout) hvin)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < (2 : ℕ))
  rcases signed_roots_straddle hR certificate hu with h | h
  · exact select u hu h.1 h.2
  · exact select (-u) (by simpa using hu) h.1 (by simpa using h.2)

/-- The entire input disk is covered by the same output disk.  The result is
one square root per input value, not a statement of analytic continuity. -/
theorem quadratic_disk_certificate {c s : ℂ} {r R : ℝ}
    (hR : 0 ≤ R)
    (certificate : ‖s ^ 2 - c‖ + r + R ^ 2 < 2 * ‖s‖ * R) :
    ∀ t : ℂ, InDisk c r t → ∃! z : ℂ, z ^ 2 = t ∧ InDisk s R z := by
  intro t ht
  have hresidual : ‖s ^ 2 - t‖ ≤ ‖s ^ 2 - c‖ + r := by
    calc
      ‖s ^ 2 - t‖ = ‖(s ^ 2 - c) + (c - t)‖ := by congr 1; ring
      _ ≤ ‖s ^ 2 - c‖ + ‖c - t‖ := norm_add_le _ _
      _ = ‖s ^ 2 - c‖ + ‖t - c‖ := by rw [norm_sub_rev c t]
      _ ≤ ‖s ^ 2 - c‖ + r := add_le_add_left ht _
  exact existsUnique_quadratic_root hR (by linarith)

/-- Exact L1/max-coordinate sufficient condition matching the verifier.
For rational centers and radii, every scalar in this hypothesis is rational. -/
theorem quadratic_disk_certificate_upper_lower {c s : ℂ} {r R : ℝ}
    (hR : 0 ≤ R)
    (certificate : upperNorm (s ^ 2 - c) + r + R ^ 2 <
      2 * lowerNorm s * R) :
    ∀ t : ℂ, InDisk c r t → ∃! z : ℂ, z ^ 2 = t ∧ InDisk s R z := by
  apply quadratic_disk_certificate hR
  calc
    ‖s ^ 2 - c‖ + r + R ^ 2 ≤ upperNorm (s ^ 2 - c) + r + R ^ 2 := by
      exact add_le_add_right (add_le_add_right (norm_le_upperNorm _) _) _
    _ < 2 * lowerNorm s * R := certificate
    _ ≤ 2 * ‖s‖ * R := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lowerNorm_le_norm s) (by norm_num)) hR

#print axioms inDisk_mul
#print axioms inDisk_mul_then_round
#print axioms rational_center_norm_bound
#print axioms exact_square_root_disk
#print axioms signed_roots_straddle
#print axioms existsUnique_quadratic_root
#print axioms quadratic_disk_certificate_upper_lower

end Paper1.ComplexDisks
