/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.InnerProductSpace.LeastSquares
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Confidence bounds of least squares with a fixed design

Let `x 0, …, x (t - 1)` be a fixed design in a finite-dimensional real inner product space, let
`V_t = ∑_{s < t} x s ⊗ x s` be its Gram operator (`designOp 0 x t`), which may be singular, and
let the responses follow the linear model `Y s = ⟪θ, x s⟫ + η s` with independent
σ²-sub-Gaussian noises `η s`, `s < t`. For every nonzero `v` in the span of the design, the
unregularized least-squares estimate `θ̂_t = V_t⁺ ∑_{s < t} Y s • x s` satisfies [LS, (20.2)]
`P(√(2 σ² ‖v‖²_{V_t⁺} log (1 / δ)) ≤ ⟪v, θ̂_t - θ⟫) ≤ δ` for `δ > 0`,
where `‖v‖²_{V_t⁺} = ⟪v, V_t⁺ v⟫`. Indeed `⟪v, θ̂_t - θ⟫ = ∑_{s < t} ⟪V_t⁺ v, x s⟫ η s` is
sub-Gaussian with variance proxy `σ² ∑_{s < t} ⟪V_t⁺ v, x s⟫² = σ² ‖v‖²_{V_t⁺}`, and the bound is
Hoeffding's inequality. The lower deviations follow by applying it to `-v`.

This is the confidence bound of phased elimination with optimal designs, whose designs need not
span the space: the directions `v` outside the span of the design are not estimated.

## Main statements

* `LMLExplore.hasSubgaussianMGF_inner_leastSquaresEstimate_sub`: `⟪v, θ̂_t - θ⟫` is
  sub-Gaussian with variance proxy `σ² ‖v‖²_{V_t⁺}`.
* `LMLExplore.measureReal_sqrt_le_inner_leastSquaresEstimate_sub_le`: [LS, (20.2)].
* `LMLExplore.measureReal_sqrt_le_inner_leastSquaresEstimate_sub_le_pi`: the same bound for
  independent observations `y s`, `s < t`, of σ²-sub-Gaussian laws `μ s` around `⟪x s, θ⟫`, under
  the product measure `Measure.pi μ`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 20.1, equation (20.2).
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open ContinuousLinearMap (isPositive_zero)
open scoped InnerProductSpace NNReal

namespace LMLExplore

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {x : ℕ → E} {t : ℕ} {η : ℕ → Ω → ℝ} {σ2 : ℝ≥0}

/-- In the linear model `Y s = ⟪θ, x s⟫ + η s` with a fixed design `x` and independent
σ²-sub-Gaussian noise, the error `⟪v, θ̂_t - θ⟫` of the unregularized least-squares estimate in a
direction `v` of the span of the design is sub-Gaussian with variance proxy `σ² ‖v‖²_{V_t⁺}`,
where `V_t = designOp 0 x t`. -/
theorem hasSubgaussianMGF_inner_leastSquaresEstimate_sub
    (h_indep : iIndepFun (fun s : Fin t ↦ η s) P)
    (h_subG : ∀ s < t, HasSubgaussianMGF (η s) σ2 P) (θ : E) {v : E}
    (hv : v ∈ Submodule.span ℝ (x '' Set.Iio t)) :
    HasSubgaussianMGF
      (fun ω ↦ ⟪v, leastSquaresEstimate 0 x (fun s ↦ ⟪θ, x s⟫_ℝ + η s ω) t - θ⟫_ℝ)
      ((⟪v, (designOp 0 x t : E →ₗ[ℝ] E).moorePenroseInverse v⟫_ℝ).toNNReal * σ2) P := by
  set c : ℕ → ℝ := fun s ↦ ⟪(designOp 0 x t : E →ₗ[ℝ] E).moorePenroseInverse v, x s⟫_ℝ
  have h := HasSubgaussianMGF.sum_of_iIndepFun (s := univ)
    (h_indep.comp (fun s r ↦ c s * r) fun s ↦ measurable_const_mul (c s))
    fun s _ ↦ (h_subG s s.isLt).const_mul (c s)
  -- the sums over `Fin t` are the sums over the rounds `s < t`
  simp only [Function.comp_apply] at h
  rw [show (fun ω ↦ ∑ s : Fin t, c s * η s ω) = fun ω ↦ ∑ s ∈ range t, c s * η s ω from
      funext fun ω ↦ Fin.sum_univ_eq_sum_range (fun s ↦ c s * η s ω) t,
    Fin.sum_univ_eq_sum_range (fun s ↦ (⟨c s ^ 2, sq_nonneg _⟩ * σ2 : ℝ≥0)) t] at h
  convert h.congr (ae_of_all _ fun ω ↦
    (inner_leastSquaresEstimate_sub_eq_sum θ (fun _ ↦ rfl) hv).symm) using 1
  -- the variance proxy `σ² ∑_{s < t} c s ^ 2` is `σ² ‖v‖²_{V_t⁺}`
  have hw := (isPositive_designOp isPositive_zero x t).toLinearMap.moorePenroseInverse
    |>.inner_nonneg_right v
  refine NNReal.eq ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hw, NNReal.coe_sum,
    ← sum_inner_moorePenroseInverse_designOp_sq, sum_mul]
  -- `HasSubgaussianMGF.const_mul` writes its constant `r ^ 2` as the literal `⟨r ^ 2, _⟩`, on
  -- which `rw [NNReal.coe_mul]` does not fire, so the lemma is applied to it explicitly
  exact sum_congr rfl fun s _ ↦ (NNReal.coe_mul ⟨c s ^ 2, sq_nonneg _⟩ σ2).symm

/-- **Fixed-design confidence bound of least squares** [LS, (20.2)]: in the linear model
`Y s = ⟪θ, x s⟫ + η s` with a fixed design `x` and independent σ²-sub-Gaussian noise, `σ² ≠ 0`,
for every nonzero `v` in the span of the design and `δ > 0`, the unregularized least-squares
estimate satisfies `P(√(2 σ² ‖v‖²_{V_t⁺} log (1 / δ)) ≤ ⟪v, θ̂_t - θ⟫) ≤ δ`, where
`V_t = designOp 0 x t` and `‖v‖²_{V_t⁺} = ⟪v, V_t⁺ v⟫`. -/
theorem measureReal_sqrt_le_inner_leastSquaresEstimate_sub_le
    (h_indep : iIndepFun (fun s : Fin t ↦ η s) P)
    (h_subG : ∀ s < t, HasSubgaussianMGF (η s) σ2 P) (hσ2 : σ2 ≠ 0) (θ : E) {v : E}
    (hv : v ∈ Submodule.span ℝ (x '' Set.Iio t)) (hv0 : v ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | √(2 * σ2 * ⟪v, (designOp 0 x t : E →ₗ[ℝ] E).moorePenroseInverse v⟫_ℝ *
        log (1 / δ)) ≤ ⟪v, leastSquaresEstimate 0 x (fun s ↦ ⟪θ, x s⟫_ℝ + η s ω) t - θ⟫_ℝ} ≤ δ := by
  set w := ⟪v, (designOp 0 x t : E →ₗ[ℝ] E).moorePenroseInverse v⟫_ℝ
  have hw : 0 < w := inner_moorePenroseInverse_designOp_pos hv hv0
  have hc : 0 < 2 * σ2 * w := by positivity
  refine ((hasSubgaussianMGF_inner_leastSquaresEstimate_sub h_indep h_subG θ hv).measure_ge_le
    (sqrt_nonneg _)).trans ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hw.le]
  rcases le_or_gt (log (1 / δ)) 0 with hlog | hlog
  · -- for `δ ≥ 1` the bound `1` of Hoeffding's inequality is at most `δ`
    rw [sqrt_eq_zero'.2 (mul_nonpos_of_nonneg_of_nonpos hc.le hlog)]
    simpa using (div_le_one hδ).1 ((log_nonpos_iff (by positivity)).1 hlog)
  · rw [sq_sqrt (by positivity), show -(2 * σ2 * w * log (1 / δ)) / (2 * (w * σ2)) =
      -log (1 / δ) by field_simp, exp_neg, exp_log (by positivity), one_div, inv_inv]

/-- **Fixed-design confidence bound of least squares for independent observations** [LS, (20.2)].
Let the observations `y s`, `s < t`, be independent with laws `μ s`, under the product measure
`Measure.pi μ`, each σ²-sub-Gaussian around `⟪x s, θ⟫`, with `σ² ≠ 0`. For every nonzero `v` in the
span of the design and `δ > 0`, the unregularized least-squares estimate from these observations
satisfies `P(√(2 σ² ‖v‖²_{V_t⁺} log (1 / δ)) ≤ ⟪v, θ̂_t - θ⟫) ≤ δ`, where `V_t = designOp 0 x t`
and `‖v‖²_{V_t⁺} = ⟪v, V_t⁺ v⟫`. -/
theorem measureReal_sqrt_le_inner_leastSquaresEstimate_sub_le_pi {μ : Fin t → Measure ℝ}
    [∀ s, IsProbabilityMeasure (μ s)] {θ : E}
    (hμ : ∀ s : Fin t, HasSubgaussianMGF (fun y ↦ y - ⟪x s, θ⟫_ℝ) σ2 (μ s)) (hσ2 : σ2 ≠ 0) {v : E}
    (hv : v ∈ Submodule.span ℝ (x '' Set.Iio t)) (hv0 : v ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi μ).real {y | √(2 * σ2 * ⟪v, (designOp 0 x t : E →ₗ[ℝ] E).moorePenroseInverse v⟫_ℝ *
        log (1 / δ)) ≤ ⟪v, leastSquaresEstimate 0 x
          (fun s ↦ if hs : s < t then y ⟨s, hs⟩ else 0) t - θ⟫_ℝ} ≤ δ := by
  -- Step 1: the noises `y s - ⟪θ, x s⟫` are independent and σ²-sub-Gaussian
  set η : ℕ → (Fin t → ℝ) → ℝ := fun s y ↦ if hs : s < t then y ⟨s, hs⟩ - ⟪θ, x s⟫_ℝ else 0
  have h_indep : iIndepFun (fun s : Fin t ↦ η s) (Measure.pi μ) := by
    have heq : (fun s : Fin t ↦ η s) =
        fun s y ↦ (fun (s : Fin t) (u : ℝ) ↦ u - ⟪θ, x s⟫_ℝ) s (y s) := by
      funext s y
      simp [η, s.isLt]
    rw [heq]
    exact iIndepFun_pi (X := fun (s : Fin t) (u : ℝ) ↦ u - ⟪θ, x s⟫_ℝ) fun _ ↦ by fun_prop
  have h_subG (s : ℕ) (hs : s < t) : HasSubgaussianMGF (η s) σ2 (Measure.pi μ) := by
    have h := hμ ⟨s, hs⟩
    rw [← (measurePreserving_eval μ ⟨s, hs⟩).map_eq] at h
    have heq : η s = (fun u ↦ u - ⟪x s, θ⟫_ℝ) ∘ fun y ↦ y ⟨s, hs⟩ := by
      funext y
      simp [η, hs, real_inner_comm]
    rw [heq]
    exact h.of_map (measurable_pi_apply _).aemeasurable
  -- Step 2: the estimate is the least-squares estimate of the linear model with these noises
  refine le_trans (measureReal_mono fun y hy ↦ ?_)
    (measureReal_sqrt_le_inner_leastSquaresEstimate_sub_le h_indep h_subG hσ2 θ hv hv0 hδ)
  rw [Set.mem_ofPred_eq] at hy ⊢
  rwa [leastSquaresEstimate_congr (fun _ _ ↦ rfl) fun s hs ↦ (by simp [η, hs] :
    (if hs : s < t then y ⟨s, hs⟩ else 0) = ⟪θ, x s⟫_ℝ + η s y)] at hy

end LMLExplore
