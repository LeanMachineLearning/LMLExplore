/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.MeasureTheory.Measure.WithDensity

/-!
# The probability measure of a normalized bump function

Let `f` be a smooth bump function centered at a point `c` of a finite-dimensional real normed space
`E`, and `μ` a measure on `E`. Mathlib's `f.normed μ` is `f` divided by its integral. It is the
density with respect to `μ` of a probability measure, carried by the closed ball
`closedBall c f.rOut`. For a Haar measure `μ` and `f.rOut ≤ K * f.rIn`, this probability measure is
at most `K ^ d` times the uniform law on the ball, with `d` the dimension of `E`. So, up to a
constant that does not depend on the radii, the sets of small proportion in the ball are small for
the smooth law too.

## Main statements

* `ContDiffBump.isProbabilityMeasure_withDensity_normed`: `f.normed μ` is the density of a
  probability measure, for a locally finite measure `μ` that is positive on nonempty open sets.
* `ContDiffBump.withDensity_normed_le_smul_cond`: for a Haar measure `μ` and
  `f.rOut ≤ K * f.rIn`, this probability measure is at most `K ^ d` times the law `μ` conditioned on
  the ball `closedBall c f.rOut`.

## Implementation notes

The statements are adapted from `exists_contDiff_density` and `pi_withDensity_le_mul_div` in
`EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where `μ` is Lebesgue measure on `ℝ` and `f.rOut = 2 * f.rIn`.
-/

public section

open MeasureTheory Metric Module ProbabilityTheory
open scoped ENNReal

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {c : E} (f : ContDiffBump c)
  (μ : Measure E)

/-- For a locally finite measure `μ` that is positive on nonempty open sets, the normalized bump
function `f.normed μ` is the density with respect to `μ` of a probability measure. -/
theorem isProbabilityMeasure_withDensity_normed [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f.normed μ x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply_univ, ← ofReal_integral_eq_lintegral_ofReal f.integrable_normed
    (.of_forall f.nonneg_normed), f.integral_normed, ENNReal.ofReal_one]

/-- **A smooth law is at most a multiple of the uniform law on a ball.** For a Haar measure `μ` on a
space of dimension `d` and a bump function with `f.rOut ≤ K * f.rIn`, the probability measure of
density `f.normed μ` is at most `K ^ d` times the law `μ` conditioned on the closed ball of radius
`f.rOut`. -/
theorem withDensity_normed_le_smul_cond [μ.IsAddHaarMeasure] {K : ℝ} (h : f.rOut ≤ K * f.rIn) :
    μ.withDensity (fun x ↦ ENNReal.ofReal (f.normed μ x)) ≤
      ENNReal.ofReal (K ^ finrank ℝ E) • μ[|closedBall c f.rOut] := by
  have htop : μ (closedBall c f.rOut) ≠ ∞ := measure_closedBall_lt_top.ne
  have hpos : 0 < μ.real (closedBall c f.rOut) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ f.rOut_pos).ne' htop
  calc μ.withDensity (fun x ↦ ENNReal.ofReal (f.normed μ x))
  _ ≤ μ.withDensity ((closedBall c f.rOut).indicator fun _ ↦
      ENNReal.ofReal (K ^ finrank ℝ E / μ.real (closedBall c f.rOut))) := by
    refine withDensity_mono (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ closedBall c f.rOut
    · rw [Set.indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (f.normed_le_div_measure_closedBall_rOut μ K h x)
    · rw [← f.tsupport_normed_eq (μ := μ)] at hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  _ = ENNReal.ofReal (K ^ finrank ℝ E) • μ[|closedBall c f.rOut] := by
    rw [withDensity_indicator measurableSet_closedBall, withDensity_const,
      ENNReal.ofReal_div_of_pos hpos, ofReal_measureReal htop]
    simp only [ProbabilityTheory.cond, smul_smul, div_eq_mul_inv]

end ContDiffBump
