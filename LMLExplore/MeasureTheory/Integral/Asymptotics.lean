/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals of negligible functions

A complement to `Mathlib/MeasureTheory/Integral/Asymptotics.lean`, for integrals that depend on a
parameter.

## Main statements

* `MeasureTheory.isLittleO_integral_of_forall_norm_le`: if for every `ε > 0`, eventually along `l`,
  `‖F k x‖ ≤ ε * H k x` for `μ`-almost every `x`, where the functions `H k` are eventually
  integrable, then `∫ x, F k x ∂μ` is negligible compared with `∫ x, H k x ∂μ`.

## Implementation notes

The statement is extracted from a proof of
`EValuesResearch/Results/MixtureMeanEstimator/LocalLimit.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open Filter

namespace MeasureTheory

variable {ι α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {l : Filter ι} {F : ι → α → E} {H : ι → α → ℝ}

/-- If for every `ε > 0`, eventually along `l`, `‖F k x‖ ≤ ε * H k x` for `μ`-almost every `x`,
where the functions `H k` are eventually integrable, then `∫ x, F k x ∂μ = o(∫ x, H k x ∂μ)` along
`l`. The functions `F k` need not be measurable. -/
theorem isLittleO_integral_of_forall_norm_le (hH : ∀ᶠ k in l, Integrable (H k) μ)
    (h : ∀ ε > 0, ∀ᶠ k in l, ∀ᵐ x ∂μ, ‖F k x‖ ≤ ε * H k x) :
    (fun k ↦ ∫ x, F k x ∂μ) =o[l] fun k ↦ ∫ x, H k x ∂μ := by
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  filter_upwards [hH, h ε hε] with k hHk hk
  calc ‖∫ x, F k x ∂μ‖ ≤ ∫ x, ε * H k x ∂μ := norm_integral_le_of_norm_le (hHk.const_mul ε) hk
    _ = ε * ∫ x, H k x ∂μ := integral_const_mul ε _
    _ ≤ ε * ‖∫ x, H k x ∂μ‖ := by
        gcongr
        exact Real.le_norm_self _

end MeasureTheory
