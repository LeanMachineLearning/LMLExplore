/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Probability.Moments.Variance
import LMLExplore.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Covariance with an event, on a product space, and with uncorrelated variables of bounded variance

The covariance of the indicator of an event `A` and of an integrable random variable `X` under a
probability measure `μ` is `∫ ω in A, X ω ∂μ - μ A * μ[X]`.

Under a finite product of probability measures, square-integrable functions of two distinct
coordinates are uncorrelated.

Pairwise uncorrelated square-integrable random variables `X i` whose variances are bounded are
orthogonal in `L²(μ)` once centred, so by Bessel's inequality they are asymptotically uncorrelated
with every square-integrable `Y`: `cov[Y, X i; μ]` tends to `0` along the cofinite filter. For the
indicator of an event `A`, this says that `∫ ω in A, X i ω ∂μ - μ A * μ[X i]` tends to `0`. If the
`X i` are the indicators of pairwise independent events, then these events are asymptotically
independent of `A` (`LMLExplore/Probability/Independence/Pairwise.lean`). If the `X i` are the
densities of the laws obtained from a product `μ` by replacing one factor, then these laws converge
setwise to `μ` (`LMLExplore/Probability/ProductMeasure/Update.lean`).

## Main statements

* `ProbabilityTheory.covariance_indicator_one_left`,
  `ProbabilityTheory.covariance_indicator_one_indicator_one`: the covariance of the indicator of an
  event with an integrable random variable, and with the indicator of another event.
* `ProbabilityTheory.covariance_pi`: the covariances of square-integrable functions of the
  coordinates, one function for each coordinate, under a finite product of probability measures.
* `ProbabilityTheory.tendsto_covariance_cofinite_zero_of_pairwise`: pairwise uncorrelated
  square-integrable variables of bounded variance are asymptotically uncorrelated with every
  square-integrable variable.

## Implementation notes

The convergence generalizes to square-integrable variables the theorem
`ProbabilityTheory.tendsto_withDensity_apply_of_pairwise`, for bounded densities, of
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Update.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, from which it is adapted.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The covariance of the indicator of a measurable event `A` and of an integrable random variable
`X` under a probability measure `μ` is `∫ ω in A, X ω ∂μ - μ A * μ[X]`. -/
theorem covariance_indicator_one_left [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A)
    {X : Ω → ℝ} (hX : Integrable X μ) :
    cov[A.indicator 1, X; μ] = ∫ ω in A, X ω ∂μ - μ.real A * μ[X] := by
  have hcenter : Integrable (fun ω ↦ X ω - μ[X]) μ := hX.sub (integrable_const _)
  have h (ω : Ω) : (A.indicator 1 ω - μ[A.indicator 1]) * (X ω - μ[X]) =
      A.indicator (fun ω ↦ X ω - μ[X]) ω - μ.real A * (X ω - μ[X]) := by
    rw [integral_indicator_one hA, sub_mul]
    by_cases hω : ω ∈ A <;> simp [hω]
  simp_rw [covariance, h]
  rw [integral_sub (hcenter.indicator hA) (hcenter.const_mul _), integral_indicator hA,
    integral_sub hX.integrableOn (integrable_const _).integrableOn, integral_const_mul,
    integral_sub hX (integrable_const _)]
  simp

/-- The covariance of the indicators of two measurable events `A` and `B` under a probability
measure `μ` is `μ (A ∩ B) - μ A * μ B`. -/
theorem covariance_indicator_one_indicator_one [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    cov[A.indicator 1, B.indicator 1; μ] = μ.real (A ∩ B) - μ.real A * μ.real B := by
  rw [covariance_indicator_one_left (X := B.indicator 1) hA ((integrable_const 1).indicator hB),
    setIntegral_indicator hB, integral_indicator_one hB]
  simp

/-- Under a finite product of probability measures `μ i`, the covariance of `X i (ω i)` and
`X j (ω j)`, for functions `X i` that are square-integrable for `μ i`, is the variance of `X i` if
`i = j`, and zero otherwise. -/
theorem covariance_pi [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {X : (i : ι) → Ω i → ℝ}
    (hX : ∀ i, MemLp (X i) 2 (μ i)) (i j : ι) :
    cov[fun ω ↦ X i (ω i), fun ω ↦ X j (ω j); Measure.pi μ] =
      if i = j then Var[X i; μ i] else 0 := by
  have h (k : ι) : MemLp (fun ω : (i : ι) → Ω i ↦ X k (ω k)) 2 (Measure.pi μ) :=
    (hX k).comp_measurePreserving (measurePreserving_eval μ k)
  split_ifs with hij
  · subst hij
    rw [covariance_self (h i).aemeasurable]
    exact (measurePreserving_eval μ i).variance_fun_comp (hX i).aemeasurable
  · exact ((iIndepFun_pi fun k ↦ (hX k).aemeasurable).indepFun hij).covariance_eq_zero (h i) (h j)

/-- **Uncorrelated variables of bounded variance are asymptotically uncorrelated with every
variable**: if the square-integrable random variables `X i` are pairwise uncorrelated under a finite
measure `μ`, and all but finitely many of them have variance at most `C`, then `cov[Y, X i; μ]`
tends to `0` along the cofinite filter, for every square-integrable `Y`. -/
theorem tendsto_covariance_cofinite_zero_of_pairwise [IsFiniteMeasure μ] {X : ι → Ω → ℝ}
    {Y : Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) (hcov : Pairwise fun i j ↦ cov[X i, X j; μ] = 0)
    {C : ℝ} (hC : ∀ᶠ i in cofinite, Var[X i; μ] ≤ C) (hY : MemLp Y 2 μ) :
    Tendsto (fun i ↦ cov[Y, X i; μ]) cofinite (𝓝 0) := by
  -- the centred variables in `L²(μ)`
  have hcenter {Z : Ω → ℝ} (hZ : MemLp Z 2 μ) : MemLp (fun ω ↦ Z ω - μ[Z]) 2 μ :=
    hZ.sub (memLp_const _)
  have hinner {Z W : Ω → ℝ} (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) :
      ⟪(hcenter hZ).toLp, (hcenter hW).toLp⟫_ℝ = cov[Z, W; μ] := by
    rw [L2.inner_toLp, covariance]
    refine integral_congr_ae ?_
    filter_upwards [(hcenter hZ).coeFn_toLp] with ω hω
    rw [hω, RCLike.inner_apply, conj_trivial, mul_comm]
  have h := LMLExplore.tendsto_inner_cofinite_zero_of_pairwise_inner_eq_zero (𝕜 := ℝ)
    (v := fun i ↦ (hcenter (hX i)).toLp) (C := √C)
    (fun i j hij ↦ (hinner (hX i) (hX j)).trans (hcov hij)) (hC.mono fun i hi ↦ ?_)
    (hcenter hY).toLp
  · exact h.congr fun i ↦ (hinner (hX i) hY).trans (covariance_comm _ _)
  · refine Real.le_sqrt_of_sq_le ?_
    rwa [← real_inner_self_eq_norm_sq, hinner (hX i) (hX i), covariance_self (hX i).aemeasurable]

end ProbabilityTheory
