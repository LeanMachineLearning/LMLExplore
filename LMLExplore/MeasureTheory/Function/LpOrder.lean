/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpOrder

/-!
# The negative part and the distance to the nonnegative functions of `Lᵖ`

The negative part of a real function `u` in `Lᵖ` is almost everywhere at most the distance
`|u - p|` to any nonnegative function `p` in `Lᵖ`.

## Main statements

* `MeasureTheory.Lp.ae_max_neg_zero_le_norm_sub`: `max (-u x) 0 ≤ ‖(u - p) x‖` for almost every
  `x`, when `0 ≤ p`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

/-- For `u` and `p` in `Lᵖ` with `0 ≤ p`, the negative part of `u` is almost everywhere at most the
norm of `u - p`. -/
theorem ae_max_neg_zero_le_norm_sub {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {q : ℝ≥0∞} (u : Lp ℝ q μ) {p : Lp ℝ q μ} (hp : 0 ≤ p) :
    ∀ᵐ x ∂μ, max (-u x) 0 ≤ ‖(u - p) x‖ := by
  filter_upwards [(coeFn_nonneg p).2 hp, coeFn_sub u p] with x h0 hsub
  rw [Pi.zero_apply] at h0
  rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
  exact max_le (by linarith [neg_le_abs (u x - p x)]) (abs_nonneg _)

end MeasureTheory.Lp
