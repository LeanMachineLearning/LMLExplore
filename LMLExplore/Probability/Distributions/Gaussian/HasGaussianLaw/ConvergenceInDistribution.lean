/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Convergence in distribution to a centered Gaussian vector

A sequence of random vectors `S n` of a finite-dimensional real inner product space converges in
distribution to a centered Gaussian vector `Z` when, for every `u`, the characteristic function of
the real variable `⟪u, S n⟫` at `1` tends to `exp (-Var(⟪u, Z⟫) / 2)`. The vectors `S n` may be
defined on different probability spaces.

## Main statements

* `ProbabilityTheory.HasGaussianLaw.tendstoInDistribution_of_tendsto_integral_exp_inner`: this
  criterion.

## Implementation notes

The step is taken from the proof of a central limit theorem in `RemyDegenne/evalues_research` at
commit `6db2ef6` (`EValuesResearch/Results/SecondOrderIdentification/PlugInAverage.lean`).
-/

public section

open MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace ProbabilityTheory

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Convergence in distribution to a centered Gaussian vector.** Let `Z` be a centered Gaussian
vector of a finite-dimensional real inner product space, and let `S n` be random vectors of this
space, on probability spaces that may depend on `n`. If for every `u` the expectation of
`exp (i ⟪u, S n⟫)` tends to `exp (-Var(⟪u, Z⟫) / 2)`, then `S n` converges in distribution to
`Z`. -/
theorem HasGaussianLaw.tendstoInDistribution_of_tendsto_integral_exp_inner {Z : Ω' → E}
    (hZ : HasGaussianLaw Z P') (hZ0 : ∫ ω, Z ω ∂P' = 0) {S : ∀ n, Ω n → E}
    (hS : ∀ n, AEMeasurable (S n) (P n))
    (h : ∀ u : E, Tendsto (fun n ↦ ∫ ω, Complex.exp (⟪u, S n ω⟫ * Complex.I) ∂(P n)) atTop
      (𝓝 (Complex.exp (-Var[fun ω ↦ ⟪u, Z ω⟫; P'] / 2 : ℝ)))) :
    TendstoInDistribution S atTop Z P P' := by
  refine .of_tendsto_charFun hS hZ.aemeasurable fun u ↦ ?_
  rw [hZ.charFun_map_eq, integral_inner hZ.integrable, hZ0, inner_zero_right]
  convert! h u using 2 with n
  · rw [charFun_apply, integral_map (hS n) (by fun_prop)]
    simp only [real_inner_comm u]
  · push_cast
    ring_nf

end ProbabilityTheory
