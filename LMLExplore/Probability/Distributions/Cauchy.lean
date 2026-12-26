/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.SmallBalls
public import Mathlib.Probability.Distributions.Cauchy

/-!
# Cauchy laws charge small intervals as the Lebesgue measure does

The density of a nondegenerate Cauchy law is continuous and positive, so the law gives to the small
intervals centered in a bounded set at least a constant times their length. By
`MeasureTheory.Measure.ChargesSmallBallsLike.pi`, a finite product of nondegenerate Cauchy laws
charges the small balls of `ι → ℝ` as the volume does.

## Main statements

* `ProbabilityTheory.continuous_cauchyPDFReal`, `ProbabilityTheory.continuous_cauchyPDF`: the
  Cauchy densities are continuous.
* `ProbabilityTheory.chargesSmallBallsLike_cauchyMeasure`: a Cauchy law of scale `γ ≠ 0` charges
  small balls as the volume does.

## Implementation notes

`ProbabilityTheory.chargesSmallBallsLike_cauchyMeasure` is adapted from a lower bound of the mass of
an interval, with an explicit constant, under the standard Cauchy law in
`EValuesResearch/ForLMLExplore/Probability/Distributions/Cauchy.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The real-valued density of a Cauchy law is continuous. It vanishes for the scale `0`. -/
@[fun_prop]
lemma continuous_cauchyPDFReal (x₀ : ℝ) (γ : ℝ≥0) : Continuous (cauchyPDFReal x₀ γ) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simpa using continuous_zero
  simp_rw [funext (cauchyPDFReal_def x₀ γ)]
  exact continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x ↦ by positivity)

/-- The density of a Cauchy law is continuous. It vanishes for the scale `0`. -/
@[fun_prop]
lemma continuous_cauchyPDF (x₀ : ℝ) (γ : ℝ≥0) : Continuous (cauchyPDF x₀ γ) :=
  (ENNReal.continuous_ofReal.comp (continuous_cauchyPDFReal x₀ γ)).congr
    fun x ↦ (cauchyPDF_def x₀ γ x).symm

/-- **Cauchy laws charge small balls as the volume does**, uniformly on bounded sets, when their
scale is not `0`. -/
theorem chargesSmallBallsLike_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (cauchyMeasure x₀ γ).ChargesSmallBallsLike volume := by
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ]
  refine Measure.chargesSmallBallsLike_withDensity_of_lowerSemicontinuous
    (continuous_cauchyPDF x₀ γ).lowerSemicontinuous fun x ↦ ?_
  simpa [cauchyPDF_def] using cauchyPDF_pos x₀ hγ x

end ProbabilityTheory
