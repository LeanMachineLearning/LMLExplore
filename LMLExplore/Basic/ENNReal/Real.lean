/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Operations

/-!
# Extended nonnegative reals of real numbers

## Main statements

* `ENNReal.ofReal_div_lt_of_ofReal_le_ofReal_mul`: if `ofReal θ ≤ ofReal N * I` with `0 < θ` and
  `0 ≤ N < b`, then `ofReal (θ / b) < I`.
* `ENNReal.ofReal_neg_min_of_nonneg`: truncating a real from above at a level `c ≥ 0` does not
  change its negative part.
* `ENNReal.one_sub_ofReal_add_ofReal_mul_ofReal`: `1 - t + t x` commutes with `ENNReal.ofReal`
  for `t ∈ [0, 1]` and `x ≥ 0`.
* `ENNReal.abs_toReal_sub_toReal_le`: if `x ≤ a` and `y ≤ b` with `a` and `b` finite, then
  `|y - x| ≤ b + a` for the real parts.
* `ENNReal.eNorm_toReal_sub_toReal`: for finite `x` and `y`, the distance of the real parts is
  the sum `(x - y) + (y - x)` of the truncated differences.
* `ENNReal.ofReal_sq_sub_div_add_two_mul_le`: `(x - y) ^ 2 / x + 2 y ≤ x + y (y / x)`, with infinite
  values included.
* `ENNReal.ofReal_sq_div_add_le_ofReal_sq_sub_div`: if `|x - y| ≥ δ > 0` and `y ≤ K`, then
  `δ ^ 2 / (K + δ) ≤ (x - y) ^ 2 / x`, for the real parts of `x` and `y` and a finite `x`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- If `θ ≤ N I` with `0 < θ` and `0 ≤ N < b`, then `θ / b < I`. In a peeling argument, a
deviation `θ` reached with fewer than `b` samples forces a rate `I` above `θ / b`. -/
theorem ofReal_div_lt_of_ofReal_le_ofReal_mul {N θ b : ℝ} {I : ℝ≥0∞} (hN : 0 ≤ N) (hθ : 0 < θ)
    (hb : N < b) (h : ENNReal.ofReal θ ≤ ENNReal.ofReal N * I) : ENNReal.ofReal (θ / b) < I := by
  by_contra! h'
  have hb0 : 0 < b := hN.trans_lt hb
  have hlt : N * (θ / b) < θ :=
    (mul_lt_mul_of_pos_right hb (div_pos hθ hb0)).trans_eq (mul_div_cancel₀ θ hb0.ne')
  refine (h.trans (mul_le_mul_right h' _)).not_gt ?_
  rw [← ENNReal.ofReal_mul hN]
  exact (ENNReal.ofReal_lt_ofReal_iff hθ).2 hlt

/-- Truncating a real `x` from above at a level `c ≥ 0` does not change its negative part:
`(min x c)⁻ = x⁻`. -/
theorem ofReal_neg_min_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    ENNReal.ofReal (-min x c) = ENNReal.ofReal (-x) := by
  rw [← max_neg_neg, ENNReal.ofReal_max, ENNReal.ofReal_of_nonpos (neg_nonpos.2 hc), max_zero]

/-- The point `1 - t + t x` of the segment from `1` to `x` commutes with `ENNReal.ofReal`, for
`t ∈ [0, 1]` and `x ≥ 0`. -/
theorem one_sub_ofReal_add_ofReal_mul_ofReal {t x : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    1 - ENNReal.ofReal t + ENNReal.ofReal t * ENNReal.ofReal x =
      ENNReal.ofReal (1 - t + t * x) := by
  rw [ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.ofReal_mul ht,
    ENNReal.ofReal_sub _ ht, ENNReal.ofReal_one]

/-- If `x ≤ a` and `y ≤ b` with `a` and `b` finite, then `|y - x| ≤ b + a` for the real parts. -/
theorem abs_toReal_sub_toReal_le {x y a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hx : x ≤ a)
    (hy : y ≤ b) : |y.toReal - x.toReal| ≤ b.toReal + a.toReal := by
  rw [abs_le]
  constructor <;> linarith [ENNReal.toReal_mono ha hx, ENNReal.toReal_mono hb hy,
    ENNReal.toReal_nonneg (a := x), ENNReal.toReal_nonneg (a := y)]

/-- For finite `x` and `y`, the distance `‖x.toReal - y.toReal‖ₑ` of the real parts is the sum
`(x - y) + (y - x)` of the truncated differences, one of which vanishes. -/
theorem eNorm_toReal_sub_toReal {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞) :
    ‖x.toReal - y.toReal‖ₑ = (x - y) + (y - x) := by
  rcases le_total y x with h | h
  · rw [tsub_eq_zero_of_le h, add_zero, ← toReal_sub_of_le h hx, Real.eNorm_of_nonneg toReal_nonneg,
      ofReal_toReal (sub_ne_top hx)]
  · rw [tsub_eq_zero_of_le h, zero_add, eNorm_sub_rev, ← toReal_sub_of_le h hy,
      Real.eNorm_of_nonneg toReal_nonneg, ofReal_toReal (sub_ne_top hy)]

/-- The expansion of the square in `(x - y) ^ 2 / x`, as an upper bound:
`(x - y) ^ 2 / x + 2 y ≤ x + y (y / x)` for all `x` and `y`, infinite values included. For `x` and
`y` positive and finite it is an equality. -/
theorem ofReal_sq_sub_div_add_two_mul_le (x y : ℝ≥0∞) :
    ENNReal.ofReal ((x.toReal - y.toReal) ^ 2) / x + 2 * y ≤ x + y * (y / x) := by
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rcases eq_or_ne y ∞ with rfl | hy
  · simp [ENNReal.top_div_of_ne_top hx]
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · simp [ENNReal.div_zero hy0, hy0]
  -- all the values are finite real numbers
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  have hx0' : (0 : ℝ) < x := by exact_mod_cast pos_iff_ne_zero.2 (ENNReal.coe_ne_zero.1 hx0)
  rw [← ENNReal.ofReal_coe_nnreal (p := x), ← ENNReal.ofReal_coe_nnreal (p := y),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_div_of_pos hx0',
    ← ENNReal.ofReal_div_of_pos hx0', ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp only [ENNReal.toReal_ofReal hx0'.le, ENNReal.toReal_ofReal y.coe_nonneg]
  field_simp
  ring

/-- The distance of `x` to `y ≤ K` is small when `(x - y) ^ 2 / x` is: if `|x - y| ≥ δ > 0` and
`y ≤ K`, with `x` and `y` finite, then `δ ^ 2 / (K + δ) ≤ (x - y) ^ 2 / x`. -/
theorem ofReal_sq_div_add_le_ofReal_sq_sub_div {x y : ℝ≥0∞} (hx : x ≠ ∞) {δ K : ℝ} (hδ : 0 < δ)
    (hK : y.toReal ≤ K) (h : δ ≤ |x.toReal - y.toReal|) :
    ENNReal.ofReal (δ ^ 2 / (K + δ)) ≤ ENNReal.ofReal ((x.toReal - y.toReal) ^ 2) / x := by
  have hy0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  have h_sq : 0 < (x.toReal - y.toReal) ^ 2 := by
    rw [← sq_abs]
    exact pow_pos (hδ.trans_le h) 2
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [ENNReal.div_zero (ENNReal.ofReal_pos.2 h_sq).ne']
    exact le_top
  have hx0' : 0 < x.toReal := ENNReal.toReal_pos hx0 hx
  nth_rw 2 [← ENNReal.ofReal_toReal hx]
  rw [← ENNReal.ofReal_div_of_pos hx0']
  refine ENNReal.ofReal_le_ofReal ((div_le_div_iff₀ (by linarith) hx0').2 ?_)
  have h_sq' : δ ^ 2 ≤ (x.toReal - y.toReal) ^ 2 := by
    rw [← sq_abs (x.toReal - y.toReal)]
    gcongr
  have h1 := mul_le_mul_of_nonneg_right h_sq' (by linarith : 0 ≤ K)
  rcases le_abs'.1 h with h | h
  · nlinarith [mul_le_mul_of_nonneg_right h_sq' hδ.le, mul_nonneg (sq_nonneg δ) hδ.le]
  · nlinarith [mul_nonneg (mul_nonneg hδ.le (hδ.le.trans h)) (sub_nonneg.2 h)]

end ENNReal
