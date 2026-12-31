/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Moments.Empirical
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem

/-!
# Consequences of the central limit theorem on the real line

Mathlib's central limit theorem `ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub`
states the convergence in distribution of the normalized sums of i.i.d. square integrable random
variables. A Gaussian law of nonzero variance has no atoms, so the probability that a normalized
sum exceeds a level converges as well. Moreover, an estimator of the mean whose difference with the
empirical mean is equivalent to `c / √n` is asymptotically normal, with the variance of the
empirical mean and the bias `c / √n`.

## Main statements

* `ProbabilityTheory.iIndepFun.tendsto_measure_mul_sqrt_lt_sum_sub`: for i.i.d. real random
  variables `X i` of nonzero variance `v`, the probability of
  `u √n < ∑ i < n, X i - n E[X 0]` converges to the probability of `(u, ∞)` under `N(0, v)`.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sqrt_mul_sub_integral`: for i.i.d. square
  integrable real random variables `X i` with variance `v`, if `√n` times the difference between
  `T n` and the empirical mean tends to `c` in measure, then `√n (T n - E[X 0])` converges in
  distribution to `N(c, v)`.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/Probability/Independence/IteratedLogarithm.lean` and
`EValuesResearch/Results/MixtureMeanEstimator/Efficiency.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-- **The central limit theorem for a half-line.** Let the real random variables `X i` be
independent and identically distributed, with a nonzero variance `v`. For every real `u`, the
probability of `u √n < ∑ i < n, X i - n E[X 0]` converges to the probability of the half-line
`(u, ∞)` under the Gaussian law `N(0, v)`. -/
theorem iIndepFun.tendsto_measure_mul_sqrt_lt_sum_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hv : Var[X 0; P] ≠ 0) (u : ℝ) :
    Tendsto (fun n : ℕ ↦ P {ω | u * √n < ∑ i ∈ Finset.range n, X i ω - n * P[X 0]}) atTop
      (𝓝 (gaussianReal 0 Var[X 0; P].toNNReal (Ioi u))) := by
  have := hX.isProbabilityMeasure
  set v := Var[X 0; P].toNNReal
  have hv0 : v ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact (variance_nonneg _ _).lt_of_ne' hv
  have := nullSingletonClass_gaussianReal (μ := 0) hv0
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (HasLaw.id (μ := gaussianReal 0 v))
    (memLp_two_of_variance_ne_zero (hid 0).aemeasurable_fst.aestronglyMeasurable hv) hX hid
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hclt.tendsto
    (E := Ioi u) (by simp)
  simp only [Measure.coe_toProbabilityMeasure, Measure.map_id] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < √(n : ℝ) := by positivity
  rw [Measure.map_apply_of_aemeasurable (hclt.forall_aemeasurable n) measurableSet_Ioi]
  congr 1 with ω
  rw [mem_preimage, mem_Ioi, lt_inv_mul_iff₀' hn', mem_ofPred_eq]

/-- **The central limit theorem for an estimator of the mean close to the empirical mean.** Let the
real random variables `X i` be independent, identically distributed and square integrable, with
variance `v`, and let `m n` be the empirical mean of the first `n` of them. Let `T n` be random
variables such that `√n (T n - m n)` tends to `c` in measure. Then `√n (T n - E[X 0])` converges in
distribution to the Gaussian law of mean `c` and variance `v`. For `T n = m n` and `c = 0`, this is
the limit law of the empirical mean. -/
theorem iIndepFun.tendstoInDistribution_sqrt_mul_sub_integral {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P) {T : ℕ → Ω → ℝ}
    (hT : ∀ n, AEMeasurable (T n) P) {c : ℝ}
    (hTX : TendstoInMeasure P (fun (n : ℕ) ω ↦ √n * (T n ω - empiricalMean (X · ω) n)) atTop
      fun _ ↦ c)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal c Var[X 0; P].toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (T n ω - P[X 0])) atTop Y (fun _ ↦ P) P' := by
  have hmean := aemeasurable_empiricalMean fun i ↦ (hident i).aemeasurable_fst
  -- the central limit theorem for the empirical mean, with the centered limit `Y - c`
  have hY' : HasLaw (fun ω ↦ Y ω - c) (gaussianReal 0 Var[X 0; P].toNNReal) P' := by
    simpa using gaussianReal_sub_const hY c
  have h := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY' hX hindep hident
    ).add_of_tendstoInMeasure_const hTX fun n ↦ ((hT n).sub (hmean n)).const_mul _
  simp only [sub_add_cancel] at h
  convert h using 3 with n ω
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : 0 < √(n : ℝ) := by positivity
  rw [Pi.add_apply, ← mul_empiricalMean, ← mul_sub, ← mul_assoc,
    inv_mul_eq_div, Real.div_sqrt]
  ring

end ProbabilityTheory
