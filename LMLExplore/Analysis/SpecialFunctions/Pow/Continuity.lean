/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of the powers of extended nonnegative reals in the exponent

A complement to `Mathlib/Analysis/SpecialFunctions/Pow/Continuity.lean`, which has the continuity of
`x ↦ x ^ y` on `ℝ≥0∞`, and that of `y ↦ x ^ y` for real numbers `x` only.

## Main statements

* `ENNReal.continuous_const_rpow`: `y ↦ x ^ y` is continuous for `x ≠ 0, ∞`.
* `ENNReal.continuousAt_const_rpow`: for every `x`, it is continuous at the exponents `y ≠ 0`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace ENNReal

/-- The power `y ↦ x ^ y` with a base `x ≠ 0, ∞` is continuous. -/
@[fun_prop]
theorem continuous_const_rpow {x : ℝ≥0∞} (h0 : x ≠ 0) (htop : x ≠ ∞) :
    Continuous fun y : ℝ ↦ x ^ y := by
  have hx : 0 < x.toReal := toReal_pos h0 htop
  refine (ENNReal.continuous_ofReal.comp (Real.continuous_const_rpow hx.ne')).congr fun y ↦ ?_
  rw [Function.comp_apply, ← ofReal_rpow_of_pos hx, ofReal_toReal htop]

/-- The power `y ↦ x ^ y` is continuous at every exponent `y ≠ 0`, for every base `x`. For `x = 0`
and `x = ∞` it is constant on the positive and on the negative exponents. -/
theorem continuousAt_const_rpow {x : ℝ≥0∞} {y : ℝ} (hy : y ≠ 0) :
    ContinuousAt (fun y : ℝ ↦ x ^ y) y := by
  by_cases hx : x = 0 ∨ x = ∞
  swap
  · rw [not_or] at hx
    exact (continuous_const_rpow hx.1 hx.2).continuousAt
  refine ContinuousAt.congr (f := fun _ ↦ x ^ y) continuousAt_const ?_
  rcases hx with rfl | rfl <;> rcases hy.lt_or_gt with h | h
  · filter_upwards [eventually_lt_nhds h] with z hz
    rw [zero_rpow_of_neg h, zero_rpow_of_neg hz]
  · filter_upwards [eventually_gt_nhds h] with z hz
    rw [zero_rpow_of_pos h, zero_rpow_of_pos hz]
  · filter_upwards [eventually_lt_nhds h] with z hz
    rw [top_rpow_of_neg h, top_rpow_of_neg hz]
  · filter_upwards [eventually_gt_nhds h] with z hz
    rw [top_rpow_of_pos h, top_rpow_of_pos hz]

end ENNReal
