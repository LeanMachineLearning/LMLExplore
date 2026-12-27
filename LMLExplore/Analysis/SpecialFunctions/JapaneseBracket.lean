/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrability of powers of `1 + ∑ i, s i ^ 2`

Mathlib's `integrable_rpow_neg_one_add_norm_sq` states that `(1 + ‖x‖ ^ 2) ^ (-r / 2)` is integrable
on a normed space of dimension less than `r`. This file writes it in coordinates for the Euclidean
norm: on `ι → ℝ`, whose norm is the supremum norm, `‖x‖ ^ 2` is replaced by `∑ i, s i ^ 2`.

## Main statements

* `LMLExplore.integrable_rpow_neg_one_add_sum_sq`: `(1 + ∑ i, s i ^ 2) ^ (-r / 2)` is integrable on
  `ι → ℝ`, for a finite type `ι` with fewer than `r` elements.

## Implementation notes

Adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory

namespace LMLExplore

/-- The function `(1 + ∑ i, s i ^ 2) ^ (-r / 2)` is integrable on `ι → ℝ` when `r` is larger than
the dimension. -/
theorem integrable_rpow_neg_one_add_sum_sq {ι : Type*} [Fintype ι] {r : ℝ}
    (hr : Fintype.card ι < r) :
    Integrable fun s : ι → ℝ ↦ (1 + ∑ i, s i ^ 2) ^ (-r / 2) := by
  have h := (PiLp.volume_preserving_toLp ι).integrable_comp_of_integrable
    (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ ι) (μ := volume) (r := r)
      (by simpa using hr))
  simpa only [Function.comp_def, EuclideanSpace.real_norm_sq_eq] using h

end LMLExplore
