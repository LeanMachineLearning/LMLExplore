/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.Independence.RandomWalkSupremum
import LMLExplore.Probability.Moments.Variance
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.StrongLaw
import LeanMachineLearning.ForMathlib.Probability.HasLaw

/-!
# Sums of a function along an i.i.d. sequence

Let `Q` be a probability measure on `𝓧`. Under `Measure.infinitePi fun _ : ℕ ↦ Q`, the values
`f (ω k)` of a function `f` along the coordinates are independent, with the law of `f` under `Q`.
This file states the limit theorems for the sums `∑ k < n, f (ω k)` with hypotheses on `f` under
`Q`.

## Main statements

* `ProbabilityTheory.tendsto_integral_norm_sum_sub_div_infinitePi`: the law of large numbers in
  `L¹`, for an integrable function with values in a Banach space.
* `ProbabilityTheory.eLpNorm_two_sum_sub_infinitePi`: the norm in `L²` of the centered sum of a
  square integrable real function.
* `ProbabilityTheory.ae_tendsto_sum_infinitePi_atBot`: the sums of an almost everywhere measurable
  real function with `∫ f⁺ dQ < ∫ f⁻ dQ ≤ ∞` tend almost surely to `-∞`.
* `ProbabilityTheory.lintegral_iSup_sum_infinitePi_ne_top`: if moreover the positive part is square
  integrable, the supremum of the sums is integrable.

## Implementation notes

This file is adapted from `EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Sums.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧}

/-- **The law of large numbers in `L¹`, for the sums along an i.i.d. sequence**: for an integrable
function `f` with values in a Banach space, the mean distance between `∑ k < n, f (ω k)` and
`n • ∫ f dQ` is negligible with respect to `n`. -/
theorem tendsto_integral_norm_sum_sub_div_infinitePi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure Q] {f : 𝓧 → E}
    (hf : Integrable f Q) :
    Tendsto (fun n : ℕ ↦ (∫ ω, ‖∑ k ∈ Finset.range n, f (ω k) - (n : ℝ) • ∫ x, f x ∂Q‖
      ∂Measure.infinitePi fun _ : ℕ ↦ Q) / n) atTop (𝓝 0) := by
  borelize E
  have hid (k : ℕ) := (hasLaw_eval_infinitePi (fun _ ↦ Q) k).identDistrib_comp hf.aemeasurable
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf.aemeasurable
  have h := tendsto_integral_norm_sum_sub_div ((hid 0).integrable_iff.2 hf)
    (fun i j hij ↦ hind.indepFun hij) fun k ↦ (hid k).trans (hid 0).symm
  simpa only [(hid 0).integral_eq] using h

/-- **The norm in `L²` of a centered sum along an i.i.d. sequence**: for a square integrable real
function `f`, the `L²` norm of `∑ k < n, f (ω k) - n ∫ f dQ` is `√n` times the standard deviation of
`f` under `Q`. -/
theorem eLpNorm_two_sum_sub_infinitePi [IsProbabilityMeasure Q] {f : 𝓧 → ℝ} (hf : MemLp f 2 Q)
    (n : ℕ) :
    eLpNorm (fun ω : ℕ → 𝓧 ↦ ∑ k ∈ Finset.range n, f (ω k) - n * ∫ x, f x ∂Q) 2
      (Measure.infinitePi fun _ : ℕ ↦ Q) = ENNReal.ofReal (√n * √Var[f; Q]) := by
  have hid (k : ℕ) := (hasLaw_eval_infinitePi (fun _ ↦ Q) k).identDistrib_comp hf.aemeasurable
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf.aemeasurable
  have h := eLpNorm_two_sum_sub_integral (s := Finset.range n)
    (fun k _ ↦ (hid k).memLp_iff.2 hf) fun i _ j _ hij ↦ hind.indepFun hij
  simpa [(hid _).integral_eq, (hid _).variance_eq, Real.sqrt_mul (Nat.cast_nonneg n)] using h

/-- **The random walks with a negative drift tend to `-∞`**: for an almost everywhere measurable
real function `f` with `∫ f⁺ dQ < ∫ f⁻ dQ ≤ ∞`, the sums of `f` along an i.i.d. sequence tend almost
surely to `-∞`. The negative part may have an infinite mean. -/
theorem ae_tendsto_sum_infinitePi_atBot [IsProbabilityMeasure Q] {f : 𝓧 → ℝ}
    (hf : AEMeasurable f Q)
    (hdrift : ∫⁻ x, ENNReal.ofReal (f x) ∂Q < ∫⁻ x, ENNReal.ofReal (-f x) ∂Q) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, f (ω k)) atTop atBot := by
  have hlaw := hasLaw_eval_infinitePi (fun _ : ℕ ↦ Q)
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf
  refine ae_tendsto_sum_atBot (fun i j hij ↦ hind.indepFun hij)
    (fun k ↦ ((hlaw k).identDistrib_comp hf).trans ((hlaw 0).identDistrib_comp hf).symm) ?_
  rwa [(hlaw 0).lintegral_comp hf.ennreal_ofReal, (hlaw 0).lintegral_comp hf.fun_neg.ennreal_ofReal]

/-- **The supremum of a random walk with a negative drift is integrable**: for an almost everywhere
measurable real function `f` with `∫ f⁺ dQ < ∫ f⁻ dQ ≤ ∞` and a square integrable positive part, the
supremum over `n` of the sums of `f` along an i.i.d. sequence, which is nonnegative, is
integrable. -/
theorem lintegral_iSup_sum_infinitePi_ne_top [IsProbabilityMeasure Q] {f : 𝓧 → ℝ}
    (hf : AEMeasurable f Q)
    (hdrift : ∫⁻ x, ENNReal.ofReal (f x) ∂Q < ∫⁻ x, ENNReal.ofReal (-f x) ∂Q)
    (hsq : ∫⁻ x, ENNReal.ofReal (f x) ^ 2 ∂Q ≠ ∞) :
    ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (∑ k ∈ Finset.range n, f (ω k))
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ∞ := by
  have hlaw := hasLaw_eval_infinitePi (fun _ : ℕ ↦ Q)
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf
  refine hind.lintegral_iSup_sum_ne_top
    (fun k ↦ ((hlaw k).identDistrib_comp hf).trans ((hlaw 0).identDistrib_comp hf).symm) ?_ ?_
  · rwa [(hlaw 0).lintegral_comp hf.ennreal_ofReal,
      (hlaw 0).lintegral_comp hf.fun_neg.ennreal_ofReal]
  · rwa [(hlaw 0).lintegral_comp (hf.ennreal_ofReal.pow_const 2)]

end ProbabilityTheory
