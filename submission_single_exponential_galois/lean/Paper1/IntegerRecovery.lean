import Std

/-!
# Exact arithmetic for the Paper I verification companion

This file proves elementary arithmetic facts used by a denominator-cleared
integer-recovery certificate.  A finite rational center `a / D` is represented
by integers `a` and `D > 0`; a radius `r / D` is represented by `r >= 0`.

`Within a r (D * z)` means that the integer `z` is consistent with that
enclosure.  The main theorem `strict_quarter_certificate` proves uniqueness
under the verifier's conservative one-quarter margin.  No existence of an
integer in an enclosure is inferred from numerical proximity.

The enclosure propagation lemmas below concern exact integer-scaled scalar
arithmetic.  They do not formalize Python execution, complex disks, square-root
branches, Rouché's theorem, root isolation, Galois reconstruction, or the main
complexity theorem.  Those claims require separate proofs.

Only `Std` is imported.  There are no admitted proofs, new axioms, or native
decision procedures.  Concrete regressions use kernel-checked `decide`.
-/

namespace Paper1.IntegerRecovery

/-- An exact closed enclosure, with all quantities in a common integer scale. -/
def Within (center radius value : Int) : Prop :=
  center - radius ≤ value ∧ value ≤ center + radius

instance (center radius value : Int) : Decidable (Within center radius value) := by
  unfold Within
  infer_instance

/-- Integer absolute value, expressed through the standard natural absolute value. -/
def absZ (x : Int) : Int := (x.natAbs : Int)

theorem absZ_nonneg (x : Int) : 0 ≤ absZ x := by
  unfold absZ
  omega

theorem absZ_bounds (x : Int) : -absZ x ≤ x ∧ x ≤ absZ x := by
  have h := Int.natAbs_eq x
  have hn := absZ_nonneg x
  change x = absZ x ∨ x = -absZ x at h
  rcases h with h | h <;> omega

theorem radius_nonneg {c r x : Int} (h : Within c r x) : 0 ≤ r := by
  unfold Within at h
  omega

theorem within_center (c r : Int) (hr : 0 ≤ r) : Within c r c := by
  unfold Within
  omega

theorem within_widen {c r s x : Int}
    (h : Within c r x) (hrs : r ≤ s) : Within c s x := by
  unfold Within at *
  omega

/-- Add the errors of two enclosures. -/
theorem within_add {c d r s x y : Int}
    (hx : Within c r x) (hy : Within d s y) :
    Within (c + d) (r + s) (x + y) := by
  unfold Within at *
  omega

/-- Subtract centers and values; the radii still add. -/
theorem within_sub {c d r s x y : Int}
    (hx : Within c r x) (hy : Within d s y) :
    Within (c - d) (r + s) (x - y) := by
  unfold Within at *
  omega

theorem within_neg {c r x : Int} (hx : Within c r x) :
    Within (-c) r (-x) := by
  unfold Within at *
  omega

/-- A rounded center is safe when its exact rounding error is added to the radius. -/
theorem within_recenter {c d r s x : Int}
    (hx : Within c r x) (hc : Within d s c) :
    Within d (r + s) x := by
  unfold Within at *
  omega

/-- Multiplication by a known nonnegative scalar scales the error bound. -/
theorem within_scale_nonnegative {c r x k : Int}
    (hx : Within c r x) (hk : 0 ≤ k) :
    Within (k * c) (k * r) (k * x) := by
  rcases hx with ⟨hlo, hhi⟩
  constructor
  · have h := Int.mul_le_mul_of_nonneg_left hlo hk
    simpa [Int.mul_sub] using h
  · have h := Int.mul_le_mul_of_nonneg_left hhi hk
    simpa [Int.mul_add] using h

/-- The three-part error budget used when an operation has its own rounding error. -/
theorem within_add_then_round {c d rounded r s rounding x y : Int}
    (hx : Within c r x) (hy : Within d s y)
    (hc : Within rounded rounding (c + d)) :
    Within rounded ((r + s) + rounding) (x + y) := by
  exact within_recenter (within_add hx hy) hc

theorem within_from_abs (c x : Int) : Within c (absZ (x - c)) x := by
  have h := absZ_bounds (x - c)
  unfold Within
  omega

theorem center_within_absolute_error (c a : Int) :
    Within c (absZ (c - a)) a := by
  have h := absZ_bounds (c - a)
  unfold Within
  omega

/-- Different integer multiples of `D > 0` are at least `D` apart. -/
theorem grid_step {D z w : Int} (hD : 0 < D) (hzw : z < w) :
    D * z + D ≤ D * w := by
  have hstep : z + 1 ≤ w := by omega
  have h := Int.mul_le_mul_of_nonneg_left hstep (by omega : 0 ≤ D)
  simpa [Int.mul_add] using h

/-- A closed interval of width strictly less than `D` contains at most one
integer multiple of the positive denominator `D`. -/
theorem grid_interval_unique {D lower upper z w : Int}
    (hD : 0 < D) (hwidth : upper - lower < D)
    (hz : lower ≤ D * z ∧ D * z ≤ upper)
    (hw : lower ≤ D * w ∧ D * w ≤ upper) : z = w := by
  have no_lt : ¬z < w := by
    intro hlt
    have hstep := grid_step hD hlt
    omega
  have no_gt : ¬w < z := by
    intro hgt
    have hstep := grid_step hD hgt
    omega
  omega

/-- Two enclosures with a common center cannot contain different grid points
if their radii have sum less than the grid spacing. -/
theorem shared_center_grid_unique {D a r s z w : Int}
    (hD : 0 < D) (hwidth : r + s < D)
    (hz : Within a r (D * z)) (hw : Within a s (D * w)) : z = w := by
  unfold Within at hz hw
  have no_lt : ¬z < w := by
    intro hlt
    have hstep := grid_step hD hlt
    omega
  have no_gt : ¬w < z := by
    intro hgt
    have hstep := grid_step hD hgt
    omega
  omega

/-- Denominator-cleared version of uniqueness within strict distance `1/2`
of one rational center. -/
theorem strict_half_unique {D a z w : Int}
    (hD : 0 < D)
    (hz : 2 * absZ (D * z - a) < D)
    (hw : 2 * absZ (D * w - a) < D) : z = w := by
  apply shared_center_grid_unique hD
    (show absZ (D * z - a) + absZ (D * w - a) < D by omega)
  · exact within_from_abs a (D * z)
  · exact within_from_abs a (D * w)

/-- General error-budget form: the center is within `e` of the proposed
integer grid point, and the enclosed coefficient is within `r` of the center. -/
theorem quarter_budget_unique {D a e r z w : Int}
    (hD : 0 < D) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hcenter : Within (D * z) e a)
    (hmargin : 4 * e + 4 * r < D)
    (hw : Within a r (D * w)) : w = z := by
  have combined : Within (D * z) (r + e) (D * w) :=
    within_recenter hw hcenter
  have candidate : Within (D * z) (r + e) (D * z) :=
    within_center (D * z) (r + e) (by omega)
  exact shared_center_grid_unique hD (by omega) combined candidate

/-- Main denominator-cleared certificate.  Given a positive denominator and
a nonnegative radius, the verifier's strict one-quarter margin identifies
every integer consistent with the enclosure.  It does not assert existence. -/
theorem strict_quarter_certificate {D a r z w : Int}
    (hD : 0 < D) (hr : 0 ≤ r)
    (certificate : 4 * absZ (D * z - a) + 4 * r < D)
    (hw : Within a r (D * w)) : w = z := by
  exact quarter_budget_unique hD (absZ_nonneg _) hr
    (center_within_absolute_error (D * z) a) certificate hw

/-- A rational coefficient first has to be known to be an integer.  Once
that fact is supplied as `value = D*w`, the certificate recovers it exactly. -/
theorem recover_known_integer {D a r z value : Int}
    (hD : 0 < D) (hr : 0 ≤ r)
    (certificate : 4 * absZ (D * z - a) + 4 * r < D)
    (enclosed : Within a r value)
    (integral : ∃ w : Int, value = D * w) : value = D * z := by
  rcases integral with ⟨w, hvalue⟩
  have hw : Within a r (D * w) := by simpa [hvalue] using enclosed
  have h : w = z := strict_quarter_certificate hD hr certificate hw
  simpa [h] using hvalue

/-! ## Kernel-checked regression examples

At scale `10^220`, the exact lost summand `10^-110` is `10^110`,
whereas the old hardcoded radius `10^-220` is only `1`.
These examples concern the exact arithmetic model, not Python's implementation.
-/

set_option maxRecDepth 5000 in
theorem old_lost_summand_radius_fails :
    ¬Within (10 ^ 220) 1 ((10 ^ 220) + 10 ^ 110) := by
  decide

set_option maxRecDepth 5000 in
theorem accounted_lost_summand_radius_succeeds :
    Within (10 ^ 220) (10 ^ 110) ((10 ^ 220) + 10 ^ 110) := by
  decide

theorem concrete_recovery (w : Int)
    (hw : Within 1001 1 (1000 * w)) : w = 1 := by
  apply strict_quarter_certificate (D := 1000) (a := 1001) (r := 1)
    (z := 1) (w := w)
  · decide
  · decide
  · decide
  · exact hw

#eval decide (¬Within (10 ^ 220) 1 ((10 ^ 220) + 10 ^ 110))
#eval decide (Within (10 ^ 220) (10 ^ 110) ((10 ^ 220) + 10 ^ 110))

#print axioms within_add_then_round
#print axioms within_scale_nonnegative
#print axioms strict_half_unique
#print axioms strict_quarter_certificate
#print axioms recover_known_integer
#print axioms old_lost_summand_radius_fails
#print axioms accounted_lost_summand_radius_succeeds

end Paper1.IntegerRecovery
