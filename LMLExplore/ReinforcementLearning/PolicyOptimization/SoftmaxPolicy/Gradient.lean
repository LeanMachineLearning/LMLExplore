/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.ReinforcementLearning.PolicyOptimization.PolicyGradient
public import LMLExplore.ReinforcementLearning.PolicyOptimization.SoftmaxPolicy.Basic

import LMLExplore.Analysis.Real.Sqrt

/-!
# The gradient of the value of softmax policies

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with finite state and action spaces and bounded rewards, let
`0 ≤ γ < 1` and let `μ` be a probability measure on the states. Policy gradient methods with the
softmax parametrization ascend the value `V(θ) = ∫ v^{π_θ} dμ` of the softmax policy
`π_θ (a | s) = exp (θ s a) / ∑ b, exp (θ s b)` (`LMLExplore.ReinforcementLearning.softmaxPolicy`)
as a function of the parameter `θ : 𝓢 → 𝓐 → ℝ`. This file computes its gradient and proves the
non-uniform Łojasiewicz inequality, which bounds the suboptimality of `π_θ` by the norm of the
gradient and drives the convergence analysis of softmax policy gradient [MXSS20].

Write `d` for the state marginal of the occupancy measure of `π_θ` from `μ` and `A^{π_θ}` for
the advantage of `π_θ`.

* **Softmax policy gradient** [MXSS20, Lemma 1]: the partial derivative of `V` in the coordinate
  `θ s a` is `(1 - γ)⁻¹ * d {s} * π_θ (a | s) * A^{π_θ} (s, a)`.
* **Non-uniform Łojasiewicz inequality** [MXSS20, Lemma 8]: for a deterministic stationary
  policy `σ : 𝓢 → 𝓐`, an evaluation law `ρ` and a bound `D` on the mismatch coefficient, in the
  form `d^σ_ρ ≤ D • d`, the Euclidean norm `‖∇V(θ)‖₂` of the gradient satisfies
  `(min_s π_θ (σ s | s)) * (∫ v^σ dρ - ∫ v^{π_θ} dρ) ≤ D * √|𝓢| * ‖∇V(θ)‖₂`.
  For an optimal `σ`, the left-hand side is `(min_s π_θ (σ s | s)) * (V*(ρ) - V^{π_θ}(ρ))`.

The parameter space `𝓢 → 𝓐 → ℝ` carries the sup norm, so the Euclidean norm of the gradient is
written through the partial derivatives, as `√(∑ s, ∑ a, (∂V / ∂θ s a) ^ 2)`.

## Main statements

* `LMLExplore.ReinforcementLearning.hasFDerivAt_integral_value_softmaxPolicy`: the derivative of
  `V` at `θ` is `u ↦ (1 - γ)⁻¹ * ∑ s, ∑ a, d {s} * π_θ (a | s) * A^{π_θ} (s, a) * u s a`.
* `LMLExplore.ReinforcementLearning.fderiv_integral_value_softmaxPolicy_single`: the softmax
  policy gradient [MXSS20, Lemma 1].
* `LMLExplore.ReinforcementLearning.iInf_softmax_mul_integral_value_sub_le`: the non-uniform
  Łojasiewicz inequality [MXSS20, Lemma 8].

## Implementation notes

The gradient follows from the policy gradient theorem in its advantage form
(`Learning.MDP.hasFDerivAt_integral_value_advantage`) and the Jacobian
`diag (π_θ (· | s)) - π_θ (· | s) π_θ (· | s)ᵀ` of the softmax
(`LMLExplore.OnlineLearning.hasFDerivAt_softmax`): the term of the Jacobian that is constant in
the action drops out, since the advantage has mean zero under `π_θ`.

## References

* [J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans, *On the global convergence rates of softmax
  policy gradient methods*, ICML 2020, arXiv:2005.06392v3][MXSS20], Lemmas 1 and 8
-/

public section

open MeasureTheory ProbabilityTheory Learning Learning.MDP LMLExplore.OnlineLearning
open scoped NNReal

namespace LMLExplore.ReinforcementLearning

variable {𝓢 𝓐 : Type*} [MeasurableSpace 𝓢] [MeasurableSpace 𝓐] [Fintype 𝓢] [Nonempty 𝓢]
  [MeasurableSingletonClass 𝓢] [Fintype 𝓐] [Nonempty 𝓐] [MeasurableSingletonClass 𝓐]
  {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {C : ℝ} {μ : Measure 𝓢} [IsProbabilityMeasure μ]

/-- **The derivative of the value of softmax policies**: on finite state and action spaces, with
bounded rewards and `γ < 1`, the value `θ' ↦ ∫ v^{π_θ'} dμ` of the softmax policies has at `θ`
the derivative `u ↦ (1 - γ)⁻¹ * ∑ s, ∑ a, d {s} * π_θ (a | s) * A^{π_θ} (s, a) * u s a`, where
`d` is the state marginal of the occupancy measure of `π_θ` from `μ` and `A^{π_θ}` is the
advantage of `π_θ`. -/
theorem hasFDerivAt_integral_value_softmaxPolicy (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (θ : 𝓢 → 𝓐 → ℝ) :
    HasFDerivAt (fun θ' ↦ ∫ s, M.value γ (softmaxPolicy θ') s ∂μ)
      ((1 - γ : ℝ)⁻¹ • ∑ s, ∑ a,
        ((M.occupancy γ (Algorithm.markov fun _ ↦ softmaxPolicy θ) μ).fst.real {s} *
          softmax (θ s) a * M.advantage γ (softmaxPolicy θ) (s, a)) •
          (ContinuousLinearMap.proj a).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : 𝓢 ↦ 𝓐 → ℝ) s)) θ := by
  set d := (M.occupancy γ (Algorithm.markov fun _ ↦ softmaxPolicy θ) μ).fst
  -- the action probabilities `θ' ↦ π_θ' (a | s)` have the Jacobian of the softmax at `θ s`
  have hπ (s : 𝓢) (a : 𝓐) : HasFDerivAt (fun θ' ↦ (softmaxPolicy θ' s).real {a})
      ((softmax (θ s) a • (ContinuousLinearMap.proj a -
        ∑ b, softmax (θ s) b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : 𝓐 ↦ ℝ) b)).comp
        (ContinuousLinearMap.proj s)) θ := by
    simp_rw [measureReal_softmaxPolicy_singleton]
    exact (hasFDerivAt_softmax (θ s) a).comp θ (hasFDerivAt_apply (𝕜 := ℝ) s θ)
  -- the advantage has mean zero under `π_θ`
  have hA (s : 𝓢) : ∑ a, softmax (θ s) a * M.advantage γ (softmaxPolicy θ) (s, a) = 0 := by
    simpa [integral_softmaxPolicy] using integral_advantage (π := softmaxPolicy θ) hγ hR s
  refine (hasFDerivAt_integral_value_advantage (μ := μ) hγ hR hπ).congr_fderiv
    (ContinuousLinearMap.ext fun u ↦ ?_)
  rw [integral_fintype .of_finite]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  set T := ∑ b, softmax (θ s) b * u s b
  calc d.real {s} * ∑ a, M.advantage γ (softmaxPolicy θ) (s, a) * (softmax (θ s) a * (u s a - T))
      = d.real {s} * (∑ a, softmax (θ s) a * M.advantage γ (softmaxPolicy θ) (s, a) * u s a -
          (∑ a, softmax (θ s) a * M.advantage γ (softmaxPolicy θ) (s, a)) * T) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by ring)
    _ = _ := by
        rw [hA, zero_mul, sub_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring

variable [DecidableEq 𝓢] [DecidableEq 𝓐]

omit [Fintype 𝓢] in
/-- **Softmax policy gradient** [MXSS20, Lemma 1]: on finite state and action spaces, with
bounded rewards and `γ < 1`, the partial derivative of the value `θ' ↦ ∫ v^{π_θ'} dμ` of the
softmax policies at `θ` in the coordinate `θ s a` is
`(1 - γ)⁻¹ * d {s} * π_θ (a | s) * A^{π_θ} (s, a)`, where `d` is the state marginal of the
occupancy measure of `π_θ` from `μ` and `A^{π_θ}` is the advantage of `π_θ`. -/
theorem fderiv_integral_value_softmaxPolicy_single [Finite 𝓢] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (θ : 𝓢 → 𝓐 → ℝ) (s : 𝓢) (a : 𝓐) :
    fderiv ℝ (fun θ' ↦ ∫ s, M.value γ (softmaxPolicy θ') s ∂μ) θ (Pi.single s (Pi.single a 1)) =
      (1 - γ : ℝ)⁻¹ * (M.occupancy γ (Algorithm.markov fun _ ↦ softmaxPolicy θ) μ).fst.real {s} *
        softmax (θ s) a * M.advantage γ (softmaxPolicy θ) (s, a) := by
  have := Fintype.ofFinite 𝓢
  rw [(hasFDerivAt_integral_value_softmaxPolicy hγ hR θ).fderiv]
  simp [Pi.single_apply, ite_apply, mul_assoc]

/-- **Non-uniform Łojasiewicz inequality** [MXSS20, Lemma 8]: on finite state and action spaces,
with bounded rewards and `γ < 1`, let `σ : 𝓢 → 𝓐` be a deterministic stationary policy, `ρ` a
probability measure on the states and `D` a bound on the mismatch coefficient, in the form
`d^σ_ρ ≤ D • d^{π_θ}_μ` for the state marginals of the occupancy measures of `σ` from `ρ` and of
the softmax policy `π_θ` from `μ`. Then the Euclidean norm
`‖∇V(θ)‖₂ = √(∑ s, ∑ a, (∂V / ∂θ s a) ^ 2)` of the gradient of `V(θ') = ∫ v^{π_θ'} dμ` satisfies
`(min_s π_θ (σ s | s)) * (∫ v^σ dρ - ∫ v^{π_θ} dρ) ≤ D * √|𝓢| * ‖∇V(θ)‖₂`. -/
theorem iInf_softmax_mul_integral_value_sub_le (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (θ : 𝓢 → 𝓐 → ℝ) (σ : 𝓢 → 𝓐) {ρ : Measure 𝓢}
    [IsProbabilityMeasure ρ] {D : ℝ≥0}
    (hD : (M.occupancy γ (Algorithm.markov fun _ ↦ Kernel.deterministic σ .of_discrete) ρ).fst ≤
      D • (M.occupancy γ (Algorithm.markov fun _ ↦ softmaxPolicy θ) μ).fst) :
    (⨅ s, softmax (θ s) (σ s)) *
        (∫ s, M.value γ (Kernel.deterministic σ .of_discrete) s ∂ρ -
          ∫ s, M.value γ (softmaxPolicy θ) s ∂ρ) ≤
      D * √(Fintype.card 𝓢) * √(∑ s, ∑ a,
        fderiv ℝ (fun θ' ↦ ∫ s, M.value γ (softmaxPolicy θ') s ∂μ) θ
          (Pi.single s (Pi.single a 1)) ^ 2) := by
  set dσ := (M.occupancy γ (Algorithm.markov fun _ ↦ Kernel.deterministic σ .of_discrete) ρ).fst
  set d := (M.occupancy γ (Algorithm.markov fun _ ↦ softmaxPolicy θ) μ).fst
  set A : 𝓢 → ℝ := fun s ↦ M.advantage γ (softmaxPolicy θ) (s, σ s)
  set g : 𝓢 → 𝓐 → ℝ := fun s a ↦
    fderiv ℝ (fun θ' ↦ ∫ s, M.value γ (softmaxPolicy θ') s ∂μ) θ (Pi.single s (Pi.single a 1))
  set c := ⨅ s, softmax (θ s) (σ s)
  have h1γ : (0 : ℝ) < (1 - γ : ℝ)⁻¹ := inv_pos.2 (sub_pos.2 (by exact_mod_cast hγ))
  have hc0 : 0 ≤ c := le_ciInf fun s ↦ softmax_nonneg (θ s) (σ s)
  have hc (s : 𝓢) : c ≤ softmax (θ s) (σ s) := ciInf_le (Finite.bddBelow_range _) s
  -- Step 1: the performance difference lemma against `π_θ`, along the occupancy measure of `σ`
  have hPD : ∫ s, M.value γ (Kernel.deterministic σ .of_discrete) s ∂ρ -
      ∫ s, M.value γ (softmaxPolicy θ) s ∂ρ = (1 - γ : ℝ)⁻¹ * ∑ s, dσ.real {s} * A s := by
    rw [integral_value_sub_integral_value hγ hR, integral_fintype .of_finite]
    simp [A, dσ, Kernel.deterministic_apply]
  -- Step 2: the mismatch coefficient moves the weights from `dσ` to `d`
  have hD' (s : 𝓢) : dσ.real {s} ≤ D * d.real {s} := by
    have := ENNReal.toReal_mono
      (by simpa using ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top d {s})) (hD {s})
    simpa [measureReal_def] using this
  -- Step 3: the weights `d {s} * π_θ (σ s | s) * |A s| / (1 - γ)` are the partial derivatives
  have hg (s : 𝓢) : c * ((1 - γ : ℝ)⁻¹ * (d.real {s} * |A s|)) ≤ |g s (σ s)| := by
    simp only [g]
    rw [fderiv_integral_value_softmaxPolicy_single hγ hR θ s (σ s), abs_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg h1γ.le measureReal_nonneg) (softmax_nonneg _ _))]
    have := mul_le_mul_of_nonneg_right (hc s)
      (mul_nonneg h1γ.le (mul_nonneg (measureReal_nonneg (μ := d) (s := {s})) (abs_nonneg (A s))))
    linarith [this]
  -- Step 4: Cauchy–Schwarz over the states, then the partial derivatives in the actions `σ s`
  have hCS : ∑ s, |g s (σ s)| ≤ √(Fintype.card 𝓢) * √(∑ s, ∑ a, g s a ^ 2) := by
    simp_rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine (Real.sum_sqrt_le_sqrt_card_mul_sum fun s _ ↦ sq_nonneg _).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by simp)))
    exact Finset.single_le_sum (f := fun a ↦ g s a ^ 2) (fun a _ ↦ sq_nonneg _)
      (Finset.mem_univ (σ s))
  calc c * (∫ s, M.value γ (Kernel.deterministic σ .of_discrete) s ∂ρ -
        ∫ s, M.value γ (softmaxPolicy θ) s ∂ρ)
      ≤ c * ((1 - γ : ℝ)⁻¹ * ∑ s, D * d.real {s} * |A s|) := by
        rw [hPD]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun s _ ↦ ?_) h1γ.le) hc0
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) measureReal_nonneg).trans
          (mul_le_mul_of_nonneg_right (hD' s) (abs_nonneg _))
    _ = D * ∑ s, c * ((1 - γ : ℝ)⁻¹ * (d.real {s} * |A s|)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
    _ ≤ D * ∑ s, |g s (σ s)| := by gcongr with s; exact hg s
    _ ≤ D * (√(Fintype.card 𝓢) * √(∑ s, ∑ a, g s a ^ 2)) := by gcongr
    _ = _ := by ring

end LMLExplore.ReinforcementLearning
