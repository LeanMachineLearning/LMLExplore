/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Power series of parametric integrals

Let `f a z`, for `a` in a measure space and `z` in a normed space, have for almost every `a` a power
series `p a` in `z` at a point `y`. If the terms `‖p a n‖ * r ^ n` are dominated by terms whose sum
over `n` is integrable in `a`, then `z ↦ ∫ a, f a z ∂μ` has the power series `n ↦ ∫ a, p a n ∂μ` on
the ball of radius `r` around `y`. This is the counterpart for power series of Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le`.

## Main statements

* `MeasureTheory.hasFPowerSeriesOnBall_integral_of_dominated`: the power series of a parametric
  integral.

## Implementation notes

The proof is adapted from that of the lemma `analyticAt_integral_exp_inner` of the file
`MeanMap.lean`, in the folder
`EValuesResearch/ForLMLExplore/Probability/Distributions/ExponentialFamily/VectorStatistic/` of
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Filter Metric

open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α 𝕜 E F : Type*} {mα : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F]

/-- **Power series of a parametric integral.** Let `p a`, for `a : α`, be power series such that,
at each `z` with `‖z‖ < r`, the series `p a` has sum `f a (y + z)` for almost every `a`. If
`‖p a n‖ * r ^ n ≤ bound n a` almost everywhere for each `n`, and `a ↦ ∑' n, bound n a` is
integrable, with series that are summable almost everywhere, then `z ↦ ∫ a, f a z ∂μ` has the power
series `n ↦ ∫ a, p a n ∂μ` on the ball of center `y` and radius `r`. -/
theorem hasFPowerSeriesOnBall_integral_of_dominated {f : α → E → F}
    {p : α → FormalMultilinearSeries 𝕜 E F} (bound : ℕ → α → ℝ) {y : E} {r : ℝ≥0} (hr : 0 < r)
    (hp_meas : ∀ n, AEStronglyMeasurable (fun a ↦ p a n) μ)
    (h_bound : ∀ n, ∀ᵐ a ∂μ, ‖p a n‖ * r ^ n ≤ bound n a)
    (bound_summable : ∀ᵐ a ∂μ, Summable fun n ↦ bound n a)
    (bound_integrable : Integrable (fun a ↦ ∑' n, bound n a) μ)
    (h_lim : ∀ z ∈ eball (0 : E) r, ∀ᵐ a ∂μ, HasSum (fun n ↦ p a n fun _ ↦ z) (f a (y + z))) :
    HasFPowerSeriesOnBall (fun z ↦ ∫ a, f a z ∂μ) (fun n ↦ ∫ a, p a n ∂μ) y r := by
  have h_le_tsum (n : ℕ) : ∀ᵐ a ∂μ, ‖p a n‖ * r ^ n ≤ ∑' n, bound n a := by
    filter_upwards [ae_all_iff.2 h_bound, bound_summable] with a ha ha'
    exact (ha n).trans (ha'.le_tsum n fun k _ ↦ le_trans (by positivity) (ha k))
  have h_int (n : ℕ) : Integrable (fun a ↦ p a n) μ := by
    refine (bound_integrable.const_mul (r ^ n : ℝ)⁻¹).mono' (hp_meas n) ?_
    filter_upwards [h_le_tsum n] with a ha
    rwa [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine ⟨?_, ENNReal.coe_pos.2 hr, fun {z} hz ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (∫ a, ∑' n, bound n a ∂μ) fun n ↦ ?_
    calc ‖∫ a, p a n ∂μ‖ * r ^ n
    _ ≤ (∫ a, ‖p a n‖ ∂μ) * r ^ n := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ = ∫ a, ‖p a n‖ * r ^ n ∂μ := (integral_mul_const _ _).symm
    _ ≤ ∫ a, ∑' n, bound n a ∂μ :=
      integral_mono_ae ((h_int n).norm.mul_const _) bound_integrable (h_le_tsum n)
  · have hz' : ‖z‖ ≤ r := by
      rw [mem_eball_zero_iff] at hz
      exact_mod_cast hz.le
    have h_apply (n : ℕ) :
        (∫ a, p a n ∂μ) (fun _ ↦ z) = ∫ a, p a n (fun _ ↦ z) ∂μ :=
      ContinuousMultilinearMap.integral_apply (h_int n) _
    simp only [h_apply]
    refine hasSum_integral_of_dominated_convergence bound (fun n ↦ ?_) (fun n ↦ ?_) bound_summable
      bound_integrable (h_lim z hz)
    · exact (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin n ↦ E) F fun _ ↦ z).continuous
        |>.comp_aestronglyMeasurable (hp_meas n)
    · filter_upwards [h_bound n] with a ha
      calc ‖p a n fun _ ↦ z‖ ≤ ‖p a n‖ * ∏ _ : Fin n, ‖z‖ := (p a n).le_opNorm _
      _ ≤ ‖p a n‖ * r ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
      _ ≤ bound n a := ha

end MeasureTheory
