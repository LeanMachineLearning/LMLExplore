/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Basic
import LMLExplore.Analysis.Analytic.ConvergenceRadius
import LMLExplore.Analysis.Analytic.ParametricIntegral
import LMLExplore.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The log-partition function of a vector statistic is analytic

Let `ρ` be a measure on a measurable space `𝓧` and `T : 𝓧 → E` a statistic with values in a real
inner product space. If `x ↦ exp (⟪η, T x⟫ + ε ‖T x‖)` is `ρ`-integrable for some `ε > 0`, then the
Laplace transform `η' ↦ ∫ exp ⟪η', T x⟫ ∂ρ` of `T` has a power series on the ball of radius `ε`
around `η`, the integral of the power series of `u ↦ exp ⟪η, T x⟫ * exp ⟪u, T x⟫`. In finite
dimension such an `ε` exists at every `η` in the interior of `ρ.vecIntegrableExpSet T`, so that the
Laplace transform of `T`, and the log-partition function of the exponential family of `ρ` and `T`,
are analytic there. For a real statistic, these are Mathlib's `ProbabilityTheory.analyticOnNhd_mgf`
and `ProbabilityTheory.analyticOnNhd_cgf`. The relative entropy between two members of the family,
the Bregman divergence of the log-partition function, is therefore a continuous function of the
natural parameter of the first one.

## Main statements

* `MeasureTheory.Measure.hasFPowerSeriesOnBall_integral_exp_inner`: the power series of the Laplace
  transform of `T` around `η`.
* `MeasureTheory.Measure.analyticAt_integral_exp_inner`,
  `MeasureTheory.Measure.analyticAt_vecLogPartition`: in finite dimension, the Laplace transform of
  `T` and the log-partition function are analytic on the interior of `ρ.vecIntegrableExpSet T`.
* `MeasureTheory.Measure.continuousOn_klDiv_vecExpFamily_left`: in finite dimension, for `η'` in
  `ρ.vecIntegrableExpSet T`, `η ↦ KL(ρ_η, ρ_η')` is continuous on the interior of this set.

## Implementation notes

The statements are adapted from the file `VectorStatistic/MeanMap.lean` of
`EValuesResearch/ForLMLExplore/Probability/Distributions/ExponentialFamily/` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and, for the continuity of the relative entropy,
from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyPlugIn.lean`.

## References

* [Bro86] L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9,
  1986, Chapter 2.
-/

public section

open InformationTheory Real

open scoped NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

variable {𝓧 E : Type*} {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : Measure 𝓧} {T : 𝓧 → E} {η η' : E}

/-- **Power series of the Laplace transform of a statistic.** If `x ↦ exp (⟪η, T x⟫ + ε ‖T x‖)` is
`ρ`-integrable for some `ε > 0`, the Laplace transform `η' ↦ ∫ exp ⟪η', T x⟫ ∂ρ` has on the ball of
center `η` and radius `ε` the power series whose term of degree `n` is the integral of
`exp ⟪η, T x⟫` times the term of degree `n` of the power series of `u ↦ exp ⟪T x, u⟫` at `0`. -/
theorem hasFPowerSeriesOnBall_integral_exp_inner {ε : ℝ≥0} (hε : 0 < ε)
    (hT : AEStronglyMeasurable T ρ)
    (h_int : Integrable (fun x ↦ exp (⟪η, T x⟫ + ε * ‖T x‖)) ρ) :
    HasFPowerSeriesOnBall (fun η ↦ ∫ x, exp ⟪η, T x⟫ ∂ρ)
      (fun n ↦ ∫ x, exp ⟪η, T x⟫ •
        (NormedSpace.expSeries ℝ ℝ).compContinuousLinearMap (innerSL ℝ (T x)) n ∂ρ) η ε := by
  have h_sum (a b : ℝ) : HasSum (fun n : ℕ ↦ exp a * (b ^ n / n.factorial)) (exp (a + b)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp b).mul_left (exp a)
    rwa [← exp_eq_exp_ℝ, ← exp_add] at h
  refine hasFPowerSeriesOnBall_integral_of_dominated
    (fun n x ↦ exp ⟪η, T x⟫ * ((ε * ‖T x‖) ^ n / n.factorial)) hε (fun n ↦ ?_)
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (h_sum _ _).summable) ?_
    fun u _ ↦ ae_of_all _ fun x ↦ ?_
  · exact (continuous_exp.comp_aestronglyMeasurable hT.const_inner).smul
      (((FormalMultilinearSeries.continuous_compContinuousLinearMap _ n).comp
        (innerSL ℝ).continuous).comp_aestronglyMeasurable hT)
  · rw [norm_smul, norm_of_nonneg (exp_pos _).le, mul_assoc]
    gcongr
    calc ‖(NormedSpace.expSeries ℝ ℝ).compContinuousLinearMap (innerSL ℝ (T x)) n‖ * (ε : ℝ) ^ n
      _ ≤ ‖T x‖ ^ n / n.factorial * ε ^ n := by
        gcongr
        simpa only [innerSL_apply_norm] using
          NormedSpace.norm_expSeries_compContinuousLinearMap_le (innerSL ℝ (T x)) n
      _ = (ε * ‖T x‖) ^ n / n.factorial := by ring
  · simpa only [(h_sum _ _).tsum_eq] using h_int
  · simpa only [smul_apply, inner_add_left, smul_eq_mul,
      FormalMultilinearSeries.compContinuousLinearMap_apply, Function.comp_def, innerSL_apply_apply,
      NormedSpace.expSeries_apply_eq_div, real_inner_comm u] using h_sum ⟪η, T x⟫ ⟪u, T x⟫

variable [FiniteDimensional ℝ E]

/-- **The Laplace transform of a statistic is analytic**: in finite dimension,
`η ↦ ∫ exp ⟪η, T x⟫ ∂ρ` is analytic at every `η` in the interior of `ρ.vecIntegrableExpSet T`. -/
theorem analyticAt_integral_exp_inner (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    AnalyticAt ℝ (fun η ↦ ∫ x, exp ⟪η, T x⟫ ∂ρ) η := by
  obtain ⟨ε, hε, h_int⟩ := exists_integrable_exp_inner_add_mul_norm hη
  lift ε to ℝ≥0 using hε.le
  exact (hasFPowerSeriesOnBall_integral_exp_inner (mod_cast hε)
    (aestronglyMeasurable_of_mem_interior_vecIntegrableExpSet hη) h_int).analyticAt

/-- **The log-partition function is analytic**: in finite dimension, `ψ` is analytic at every `η` in
the interior of `ρ.vecIntegrableExpSet T`. -/
theorem analyticAt_vecLogPartition (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    AnalyticAt ℝ (ρ.vecLogPartition T) η := by
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · exact (analyticAt_const (v := (0 : ℝ))).congr
      (.of_forall fun η ↦ (vecLogPartition_zero_measure T η).symm)
  · have h_pos : 0 < ∫ x, exp ⟪η, T x⟫ ∂ρ :=
      integral_exp_pos (mem_vecIntegrableExpSet_iff.1 (interior_subset hη))
    refine AnalyticAt.congr ?_ (.of_forall fun η ↦ (vecLogPartition_def ρ T η).symm)
    exact (analyticAt_log h_pos).comp (f := fun η ↦ ∫ x, exp ⟪η, T x⟫ ∂ρ)
      (analyticAt_integral_exp_inner hη)

/-- **The relative entropy is continuous in its first argument along the family**: in finite
dimension, for `η'` in `ρ.vecIntegrableExpSet T`, the relative entropy `KL(ρ_η, ρ_η')` between two
members of the family is a continuous function of `η` in the interior of this set. -/
theorem continuousOn_klDiv_vecExpFamily_left (hη' : η' ∈ ρ.vecIntegrableExpSet T) :
    ContinuousOn (fun η ↦ klDiv (ρ.vecExpFamily T η) (ρ.vecExpFamily T η'))
      (interior (ρ.vecIntegrableExpSet T)) := by
  refine ContinuousOn.congr (fun η hη ↦ ContinuousAt.continuousWithinAt ?_)
    fun η hη ↦ klDiv_vecExpFamily hη hη'
  have hψ := analyticAt_vecLogPartition hη
  simp only [bregDiv]
  exact ENNReal.continuous_ofReal.continuousAt.comp
    ((continuousAt_const.sub hψ.continuousAt).sub
      (hψ.fderiv.continuousAt.clm_apply (continuousAt_const.sub continuousAt_id)))

end MeasureTheory.Measure
