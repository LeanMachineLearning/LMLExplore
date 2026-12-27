/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Variance
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Probability.Independence.RandomWalkSupremum
import LMLExplore.Probability.Moments.Variance
import LMLExplore.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sums of a function along an i.i.d. sequence

Let `Q` be a probability measure on `𝓧`. Under `Measure.infinitePi fun _ : ℕ ↦ Q`, the values
`f (ω k)` of a function `f` along the coordinates are independent, with the law of `f` under `Q`.
This file states the limit theorems for the sums `∑ k < n, f (ω k)` with hypotheses on `f` under
`Q`.

## Main statements

* `ProbabilityTheory.identDistrib_comp_eval_infinitePi`,
  `ProbabilityTheory.iIndepFun_comp_eval_infinitePi`: the laws and the independence of the values,
  for almost everywhere measurable functions.
* `ProbabilityTheory.tendsto_integral_norm_sum_sub_div_infinitePi`: the law of large numbers in
  `L¹`, for an integrable function with values in a Banach space.
* `ProbabilityTheory.eLpNorm_sum_sub_infinitePi`: the norm in `L²` of the centered sum of a square
  integrable real function.
* `ProbabilityTheory.ae_tendsto_sum_infinitePi_atBot`: the sums of an integrable real function with
  a negative mean tend almost surely to `-∞`.
* `ProbabilityTheory.lintegral_iSup_sum_infinitePi_ne_top`: if moreover the function is square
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

/-- The values of an almost everywhere measurable function along the coordinates of a sample of `Q`
have the law of the function under `Q`. -/
lemma identDistrib_comp_eval_infinitePi {ι E : Type*} [MeasurableSpace E] [IsProbabilityMeasure Q]
    {f : 𝓧 → E} (hf : AEMeasurable f Q) (i : ι) :
    IdentDistrib (fun ω : ι → 𝓧 ↦ f (ω i)) f (Measure.infinitePi fun _ ↦ Q) Q := by
  have h := measurePreserving_eval_infinitePi (fun _ : ι ↦ Q) i
  have hf' : AEMeasurable f ((Measure.infinitePi fun _ : ι ↦ Q).map fun ω ↦ ω i) := by
    rwa [h.map_eq]
  refine ⟨hf'.comp_aemeasurable h.aemeasurable, hf, ?_⟩
  rw [← Function.comp_def f, ← AEMeasurable.map_map_of_aemeasurable hf' h.aemeasurable, h.map_eq]

/-- Under a product of probability measures, almost everywhere measurable functions of the
coordinates are independent. Mathlib's `iIndepFun_infinitePi` is for measurable functions. -/
lemma iIndepFun_comp_eval_infinitePi {ι : Type*} {X E : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (E i)] {μ : (i : ι) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (i : ι) → X i → E i} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    iIndepFun (fun i ω ↦ f i (ω i)) (Measure.infinitePi μ) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi μ).comp₀ f
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    fun i ↦ by rw [(measurePreserving_eval_infinitePi μ i).map_eq]; exact hf i

/-- **The law of large numbers in `L¹`, for the sums along an i.i.d. sequence**: for an integrable
function `f` with values in a Banach space, the mean distance between `∑ k < n, f (ω k)` and
`n • ∫ f dQ` is negligible with respect to `n`. -/
theorem tendsto_integral_norm_sum_sub_div_infinitePi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [IsProbabilityMeasure Q] {f : 𝓧 → E}
    (hf : Integrable f Q) :
    Tendsto (fun n : ℕ ↦ (∫ ω, ‖∑ k ∈ Finset.range n, f (ω k) - (n : ℝ) • ∫ x, f x ∂Q‖
      ∂Measure.infinitePi fun _ : ℕ ↦ Q) / n) atTop (𝓝 0) := by
  borelize E
  have hid (k : ℕ) := identDistrib_comp_eval_infinitePi (Q := Q) hf.aemeasurable k
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf.aemeasurable
  have h := tendsto_integral_norm_sum_sub_div ((hid 0).integrable_iff.2 hf)
    (fun i j hij ↦ hind.indepFun hij) fun k ↦ (hid k).trans (hid 0).symm
  simpa only [(hid 0).integral_eq] using h

/-- **The norm in `L²` of a centered sum along an i.i.d. sequence**: `√n` times the standard
deviation of `f`. -/
theorem eLpNorm_sum_sub_infinitePi [IsProbabilityMeasure Q] {f : 𝓧 → ℝ} (hf : MemLp f 2 Q)
    (n : ℕ) :
    eLpNorm (fun ω : ℕ → 𝓧 ↦ ∑ k ∈ Finset.range n, f (ω k) - n * ∫ x, f x ∂Q) 2
      (Measure.infinitePi fun _ : ℕ ↦ Q) = ENNReal.ofReal (√n * √Var[f; Q]) := by
  have hid (k : ℕ) := identDistrib_comp_eval_infinitePi (Q := Q) hf.aemeasurable k
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf.aemeasurable
  have h := eLpNorm_sum_sub_integral_two (s := Finset.range n)
    (fun k _ ↦ (hid k).memLp_iff.2 hf) fun i _ j _ hij ↦ hind.indepFun hij
  simpa [(hid _).integral_eq, (hid _).variance_eq, Real.sqrt_mul (Nat.cast_nonneg n)] using h

/-- **The random walks with a negative drift tend to `-∞`**: for an integrable real function `f`
with a negative mean, the sums of `f` along an i.i.d. sequence tend almost surely to `-∞`. -/
theorem ae_tendsto_sum_infinitePi_atBot [IsProbabilityMeasure Q] {f : 𝓧 → ℝ}
    (hf : Integrable f Q) (hneg : ∫ x, f x ∂Q < 0) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, f (ω k)) atTop atBot := by
  have hid (k : ℕ) := identDistrib_comp_eval_infinitePi (Q := Q) hf.aemeasurable k
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf.aemeasurable
  exact ae_tendsto_sum_atBot (fun i j hij ↦ hind.indepFun hij)
    (fun k ↦ (hid k).trans (hid 0).symm)
    (((hid 0).integrable_iff.2 hf).integral_neg_iff_lintegral_ofReal_lt.1
      (by rwa [(hid 0).integral_eq]))

/-- **The supremum of a random walk with a negative drift is integrable**: for a square integrable
real function `f` with a negative mean, the supremum over `n` of the sums of `f` along an i.i.d.
sequence, which is nonnegative, is integrable. -/
theorem lintegral_iSup_sum_infinitePi_ne_top [IsProbabilityMeasure Q] {f : 𝓧 → ℝ}
    (hf : MemLp f 2 Q) (hneg : ∫ x, f x ∂Q < 0) :
    ∫⁻ ω, ⨆ n : ℕ, ENNReal.ofReal (∑ k ∈ Finset.range n, f (ω k))
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ∞ := by
  have hid (k : ℕ) := identDistrib_comp_eval_infinitePi (Q := Q) hf.aemeasurable k
  have hind := iIndepFun_comp_eval_infinitePi (μ := fun _ : ℕ ↦ Q) fun _ ↦ hf.aemeasurable
  exact hind.lintegral_iSup_sum_ne_top_of_memLp (fun k ↦ (hid k).trans (hid 0).symm)
    ((hid 0).memLp_iff.2 hf) (by rwa [(hid 0).integral_eq])

end ProbabilityTheory
