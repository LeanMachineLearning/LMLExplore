/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers

A complement to `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`.

## Main statements

* `Real.max_rpow_add_rpow_sub`: `max (r ^ (ρ + δ)) (r ^ (ρ - δ)) = exp (ρ * log r + δ * |log r|)`
  for `r > 0` and `δ ≥ 0`.
-/

public section

namespace Real

/-- The largest of the powers `ρ + δ` and `ρ - δ` of `r > 0`, for `δ ≥ 0`, is
`exp (ρ * log r + δ * |log r|)`. -/
theorem max_rpow_add_rpow_sub {r : ℝ} (hr : 0 < r) (ρ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    max (r ^ (ρ + δ)) (r ^ (ρ - δ)) = exp (ρ * log r + δ * |log r|) := by
  rw [abs_eq_max_neg, mul_max_of_nonneg _ _ hδ, ← max_add_add_left, exp_monotone.map_max]
  simp only [rpow_def_of_pos hr]
  ring_nf

end Real
