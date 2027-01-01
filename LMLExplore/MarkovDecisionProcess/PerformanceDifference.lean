/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Comparison
public import LMLExplore.MarkovDecisionProcess.FlowPolytope
public import LMLExplore.Probability.Kernel.Composition.IntegralCompProd

import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# The performance difference lemma and the discounted value-difference identity

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards, mean reward `r` and transition kernel `P`, and
let `0 ≤ γ < 1`. The value of an algorithm and a bounded measurable `v : 𝓢 → ℝ` differ by the
discounted sum, along the runs of the algorithm, of the Bellman residuals
`r (s, a) + γ * ∫ v dP (s, a) - v s` (`Learning.MDP.runValue_eq_integral_add_tsum`). Expressed
with the occupancy measure `d = M.occupancy γ alg μ` of the algorithm, this is

`runValue γ alg μ - ∫ v dμ = (1 - γ)⁻¹ * ∫ (r + γ P v - v) dd`.

It follows from the flow equation of `d` alone: every finite measure `x` of the flow polytope
`M.flowPolytope γ μ` satisfies
`(1 - γ)⁻¹ * ∫ r dx - ∫ v dμ = (1 - γ)⁻¹ * ∫ (r + γ P v - v) dx`.

Two choices of `v` give the basic identities of the value-difference calculus:
* for `v = v^π'` the value of a stationary policy `π'`, the residual is the advantage
  `A^π' (s, a) = Q^π' (s, a) - v^π' s`: this is the **performance difference lemma**
  [AJKS, Lemma 1.16], `runValue γ alg μ - ∫ v^π' dμ = (1 - γ)⁻¹ * ∫ A^π' dd`, valid for every
  history-dependent algorithm;
* for `v = V̂`, where `V̂ s = ∫ Q̂ (s, a) ∂π' s` for a bounded measurable `Q̂ : 𝓢 × 𝓐 → ℝ` and a
  stationary policy `π'`, and for the runs of a stationary policy `π`, the residual splits into a
  policy-mismatch term and a Bellman-error term of `Q̂`: this is the discounted form of the
  **extended value-difference identity** [JYW21, Lemma A.1],
  `∫ V̂ dμ - ∫ v^π dμ = (1 - γ)⁻¹ * (∫ (∫ Q̂ (s, ·) dπ' s - ∫ Q̂ (s, ·) dπ s) dd.fst (s)
    + ∫ (Q̂ - r - γ P V̂) dd)`.

These identities compare values without any reduction to Markov policies, and are the starting
point of the analyses of policy optimization, of planning with an estimated model and of offline
reinforcement learning.

## Main statements

* `Learning.MDP.inv_mul_integral_meanReward_sub_integral_eq`: the scaled mean reward
  `(1 - γ)⁻¹ * ∫ r dx` of a measure `x` of the flow polytope of a finite measure `μ` minus `∫ v dμ`
  is `(1 - γ)⁻¹` times the integral of the Bellman residual of `v` against `x`.
* `Learning.MDP.runValue_sub_integral_eq_integral_occupancy`: the value of every algorithm minus
  `∫ v dμ` is `(1 - γ)⁻¹` times the integral of the Bellman residual of `v` against the occupancy
  measure of the algorithm.
* `Learning.MDP.runValue_sub_integral_value`: the performance difference lemma [AJKS, Lemma 1.16];
  `Learning.MDP.integral_value_sub_integral_value`: its form for two stationary policies, with the
  advantage averaged over the actions of the first one.
* `Learning.MDP.integral_integral_advantage_le_integral_value_sub`: if the advantage of `π` has
  nonnegative mean under `π'` in every state, the values increase from `π` to `π'` by at least
  the integral of that mean against the initial law.
* `Learning.MDP.integral_value_sub_integral_value_le_mul_integral_iSup_advantage`: on countable
  action sets, the suboptimality from `ρ` of `π` against a stationary policy `σ` is at most the
  mismatch coefficient of `σ` with respect to `μ` times `(1 - γ) ^ {-2}` times the mean greedy
  advantage `⨆ a, A^π (s, a)` along `d^π_μ` [KL02, §6].
* `Learning.MDP.integral_integral_sub_integral_value`: the discounted extended value-difference
  identity [JYW21, Lemma A.1].

## References

* [A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, 2022][AJKS], Lemma 1.16
* [S. Kakade and J. Langford, *Approximately optimal approximate reinforcement learning*,
  ICML 2002][KL02], §6, Lemma 6.1
* [A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, JMLR 22 (2021), arXiv:1908.00261][AKLM21],
  Lemma 4.1
* [Y. Jin, Z. Yang and Z. Wang, *Is pessimism provably efficient for offline RL?*, ICML 2021,
  arXiv:2012.15085][JYW21], Lemma A.1
-/

public section

open MeasureTheory ProbabilityTheory Learning LMLExplore
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {C B : ℝ} {v : 𝓢 → ℝ} {μ : Measure 𝓢}

/-- **Value difference along a flow measure**: with bounded rewards and `γ < 1`, for every finite
measure `x` satisfying the flow equation of the finite measure `μ` and every bounded measurable
`v`, the scaled mean reward `(1 - γ)⁻¹ * ∫ r dx` exceeds `∫ v dμ` by `(1 - γ)⁻¹` times the integral
of the Bellman residual `r (s, a) + γ * ∫ v dP (s, a) - v s` against `x`. -/
theorem inv_mul_integral_meanReward_sub_integral_eq [IsFiniteMeasure μ] {x : Measure (𝓢 × 𝓐)}
    (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (hx : x ∈ M.flowPolytope γ μ) :
    (1 - γ : ℝ)⁻¹ * ∫ p, meanReward M.R p ∂x - ∫ s, v s ∂μ =
      (1 - γ : ℝ)⁻¹ * ∫ p, (M.lookahead γ v p - v p.1) ∂x := by
  obtain ⟨_, hx⟩ := mem_flowPolytope_iff.1 hx
  have h0 : (1 - γ : ℝ) ≠ 0 := (one_sub_coe_pos hγ).ne'
  have hvi (ν : Measure 𝓢) [IsFiniteMeasure ν] : Integrable v ν := integrable_of_abs_le hv hvB ν
  have hPv : Integrable (fun p ↦ ∫ s', v s' ∂(M.P p)) x :=
    integrable_of_abs_le (hv.stronglyMeasurable.integral_kernel (κ := M.P)).measurable
      (fun _ ↦ abs_integral_le_of_abs_le hvB) x
  -- integrate `v` against both sides of the flow equation
  have h_flow : ∫ p, v p.1 ∂x = (1 - γ) * ∫ s, v s ∂μ + γ * ∫ p, ∫ s', v s' ∂(M.P p) ∂x := by
    rw [← Measure.integral_bind M.P.aemeasurable (hvi _),
      ← integral_map measurable_fst.aemeasurable hv.aestronglyMeasurable, ← Measure.fst, hx,
      integral_add_measure (hvi _) (hvi _)]
    simp [integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_sub hγ.le]
  have h_look : ∫ p, M.lookahead γ v p ∂x =
      ∫ p, meanReward M.R p ∂x + γ * ∫ p, ∫ s', v s' ∂(M.P p) ∂x := by
    simp only [lookahead_def]
    rw [integral_add (integrable_of_abs_le (measurable_meanReward M.R) (abs_meanReward_le hR) x)
      (hPv.const_mul _), integral_const_mul]
  rw [integral_sub (integrable_of_abs_le (measurable_lookahead hv) (abs_lookahead_le hR hvB) x)
    (integrable_of_abs_le (by fun_prop) (fun p ↦ hvB p.1) x), h_look, h_flow]
  field_simp
  ring

variable [Nonempty 𝓢] [IsProbabilityMeasure μ]

/-- **Value difference along the occupancy measure**: with bounded rewards and `γ < 1`, for every
algorithm `alg` and every bounded measurable `v`, the discounted value of `alg` from the
probability measure `μ` exceeds `∫ v dμ` by `(1 - γ)⁻¹` times the integral of the Bellman residual
`r (s, a) + γ * ∫ v dP (s, a) - v s` against the occupancy measure of `alg`. -/
theorem runValue_sub_integral_eq_integral_occupancy (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (alg : Algorithm 𝓢 𝓐 ℝ) :
    M.runValue γ alg μ - ∫ s, v s ∂μ =
      (1 - γ : ℝ)⁻¹ * ∫ p, (M.lookahead γ v p - v p.1) ∂(M.occupancy γ alg μ) := by
  rw [runValue_eq_integral_occupancy hγ hR]
  exact inv_mul_integral_meanReward_sub_integral_eq hγ hR hv hvB (occupancy_mem_flowPolytope alg)

/-- **Performance difference lemma** [AJKS, Lemma 1.16]: with bounded rewards and `γ < 1`, for
every algorithm `alg` and every stationary policy `π`, the discounted value of `alg` from the
probability measure `μ` exceeds `∫ v^π dμ` by `(1 - γ)⁻¹` times the integral of the advantage
`A^π` of `π` against the occupancy measure of `alg`. -/
theorem runValue_sub_integral_value (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (alg : Algorithm 𝓢 𝓐 ℝ) (π : Kernel 𝓢 𝓐) [IsMarkovKernel π] :
    M.runValue γ alg μ - ∫ s, M.value γ π s ∂μ =
      (1 - γ : ℝ)⁻¹ * ∫ p, M.advantage γ π p ∂(M.occupancy γ alg μ) := by
  simp_rw [advantage_def, qValue_eq_lookahead]
  exact runValue_sub_integral_eq_integral_occupancy hγ hR (measurable_value hγ hR)
    (abs_value_le hγ hR) alg

/-- **Performance difference lemma for stationary policies** [AJKS, Lemma 1.16]: with bounded
rewards and `γ < 1`, for stationary policies `π'` and `π` and the state marginal `d` of the
occupancy measure of `π'` from the probability measure `μ`,
`∫ v^π' dμ - ∫ v^π dμ = (1 - γ)⁻¹ * ∫ (∫ A^π (s, ·) dπ' s) dd (s)`. -/
theorem integral_value_sub_integral_value (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (π π' : Kernel 𝓢 𝓐) [IsMarkovKernel π] [IsMarkovKernel π'] :
    ∫ s, M.value γ π' s ∂μ - ∫ s, M.value γ π s ∂μ =
      (1 - γ : ℝ)⁻¹ * ∫ s, ∫ a, M.advantage γ π (s, a) ∂(π' s)
        ∂(M.occupancy γ (Algorithm.markov fun _ ↦ π') μ).fst := by
  rw [← runValue_markov_const hγ hR, runValue_sub_integral_value hγ hR]
  -- the occupancy measure of `π'` disintegrates along `π'`
  conv_lhs => rw [← Measure.IsCondKernel.disintegrate
    (ρ := M.occupancy γ (Algorithm.markov fun _ ↦ π') μ) (ρCond := π')]
  rw [Measure.integral_compProd
    (integrable_of_abs_le (measurable_advantage hγ hR) (abs_advantage_le hγ hR) _)]

/-- **Improvement lower bound**: with bounded rewards and `γ < 1`, if the advantage of the
stationary policy `π` has nonnegative mean `g s = ∫ A^π (s, ·) dπ' s` under the stationary policy
`π'` in every state, then `∫ g dμ ≤ ∫ v^π' dμ - ∫ v^π dμ` for every initial law `μ`. -/
theorem integral_integral_advantage_le_integral_value_sub (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {π π' : Kernel 𝓢 𝓐} [IsMarkovKernel π]
    [IsMarkovKernel π'] (hA : ∀ s, 0 ≤ ∫ a, M.advantage γ π (s, a) ∂(π' s)) :
    ∫ s, ∫ a, M.advantage γ π (s, a) ∂(π' s) ∂μ ≤
      ∫ s, M.value γ π' s ∂μ - ∫ s, M.value γ π s ∂μ := by
  -- by the performance difference lemma the right-hand side is `(1 - γ)⁻¹ ∫ g dd`, for the state
  -- occupancy measure `d` of `π'` from `μ`
  have h1γ := one_sub_coe_pos hγ
  have := isProbabilityMeasure_occupancy (M := M) (alg := Algorithm.markov fun _ ↦ π') (μ := μ) hγ
  have h_int : Integrable (fun s ↦ ∫ a, M.advantage γ π (s, a) ∂(π' s))
      (M.occupancy γ (Algorithm.markov fun _ ↦ π') μ).fst :=
    integrable_of_abs_le (measurable_integral_advantage hγ hR π')
      (fun _ ↦ abs_integral_le_of_abs_le fun _ ↦ abs_advantage_le hγ hR _) _
  -- the state occupancy measure of `π'` dominates `(1 - γ) • μ`
  have h_dom := mul_integral_le_integral_occupancy_fst hγ.le (ae_of_all _ hA) h_int
  rw [integral_value_sub_integral_value hγ hR π π', le_inv_mul_iff₀ h1γ]
  exact h_dom

/-- **Suboptimality from the greedy advantage** [KL02, §6], [AKLM21, proof of Lemma 4.1]: on a
countable action set, with bounded rewards and `γ < 1`, let `π` and `σ` be stationary policies, `ρ`
and `μ` probability measures on the states, and `D` bound the mismatch coefficient of `σ`, in the
form `d^σ_ρ ≤ D • μ` for the state occupancy measure of `σ` from `ρ`. Then
`∫ v^σ dρ - ∫ v^π dρ ≤ D / (1 - γ) ^ 2 * ∫ (⨆ a, A^π (s, a)) dd^π_μ (s)`. -/
theorem integral_value_sub_integral_value_le_mul_integral_iSup_advantage [Countable 𝓐]
    [Nonempty 𝓐] (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {π : Kernel 𝓢 𝓐}
    [IsMarkovKernel π] (σ : Kernel 𝓢 𝓐) [IsMarkovKernel σ] {ρ : Measure 𝓢}
    [IsProbabilityMeasure ρ] {D : ℝ≥0}
    (hD : (M.occupancy γ (Algorithm.markov fun _ ↦ σ) ρ).fst ≤ D • μ) :
    ∫ s, M.value γ σ s ∂ρ - ∫ s, M.value γ π s ∂ρ ≤
      D / (1 - γ) ^ 2 * ∫ s, ⨆ a, M.advantage γ π (s, a)
        ∂(M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst := by
  have h1γ : (0 : ℝ) < 1 - γ := sub_pos.2 (by exact_mod_cast hγ)
  set dσ := (M.occupancy γ (Algorithm.markov fun _ ↦ σ) ρ).fst
  set d := (M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst
  set g : 𝓢 → ℝ := fun s ↦ ⨆ a, M.advantage γ π (s, a)
  have := isProbabilityMeasure_occupancy (M := M) (alg := Algorithm.markov fun _ ↦ σ) (μ := ρ)
    hγ
  have := isProbabilityMeasure_occupancy (M := M) (alg := Algorithm.markov fun _ ↦ π) (μ := μ) hγ
  have hgint (ν : Measure 𝓢) [IsFiniteMeasure ν] : Integrable g ν :=
    integrable_of_abs_le (measurable_iSup_advantage hγ hR) (abs_iSup_advantage_le hγ hR) ν
  have hg0 (s : 𝓢) : 0 ≤ g s := iSup_advantage_nonneg hγ hR s
  -- the performance difference lemma, then three comparisons of integrals of `g`
  rw [integral_value_sub_integral_value (μ := ρ) hγ hR π σ]
  have h_star : ∫ s, ∫ a, M.advantage γ π (s, a) ∂(σ s) ∂dσ ≤ ∫ s, g s ∂dσ :=
    integral_mono (integrable_of_abs_le (measurable_integral_advantage hγ hR σ)
      (fun s ↦ abs_integral_le_of_abs_le fun a ↦ abs_advantage_le hγ hR (s, a)) _) (hgint _)
      fun s ↦ integral_advantage_le_iSup hγ hR s (σ s)
  have h_D : ∫ s, g s ∂dσ ≤ D * ∫ s, g s ∂μ :=
    integral_le_mul_integral_of_le_smul hD (ae_of_all _ hg0) (hgint _)
  have h_μ : (1 - γ) * ∫ s, g s ∂μ ≤ ∫ s, g s ∂d :=
    mul_integral_le_integral_occupancy_fst hγ.le (ae_of_all _ hg0) (hgint d)
  calc (1 - γ : ℝ)⁻¹ * ∫ s, ∫ a, M.advantage γ π (s, a) ∂(σ s) ∂dσ
      ≤ (1 - γ : ℝ)⁻¹ * (D * ∫ s, g s ∂μ) := by gcongr; exact h_star.trans h_D
    _ = D / (1 - γ) ^ 2 * ((1 - γ) * ∫ s, g s ∂μ) := by field_simp
    _ ≤ D / (1 - γ) ^ 2 * ∫ s, g s ∂d := by gcongr

/-- **Extended value-difference identity**, discounted form [JYW21, Lemma A.1]: let `Q̂` be bounded
and measurable, `π'` a stationary policy and `V̂ s = ∫ Q̂ (s, a) ∂π' s`. With bounded rewards and
`γ < 1`, for every stationary policy `π` with occupancy measure `d` from the probability measure
`μ`, the difference `∫ V̂ dμ - ∫ v^π dμ` is `(1 - γ)⁻¹` times the sum of
* the policy-mismatch term `∫ (∫ Q̂ (s, ·) dπ' s - ∫ Q̂ (s, ·) dπ s) dd.fst (s)`, integrated
  against the state occupancy measure of `π`;
* the Bellman-error term `∫ (Q̂ - r - γ P V̂) dd`. -/
theorem integral_integral_sub_integral_value (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    {π π' : Kernel 𝓢 𝓐} [IsMarkovKernel π] [IsMarkovKernel π'] {Q : 𝓢 × 𝓐 → ℝ}
    (hQ : Measurable Q) (hQB : ∀ p, |Q p| ≤ B) :
    ∫ s, ∫ a, Q (s, a) ∂(π' s) ∂μ - ∫ s, M.value γ π s ∂μ =
      (1 - γ : ℝ)⁻¹ *
        (∫ s, (∫ a, Q (s, a) ∂(π' s) - ∫ a, Q (s, a) ∂(π s))
            ∂(M.occupancy γ (Algorithm.markov fun _ ↦ π) μ).fst +
          ∫ p, (Q p - M.lookahead γ (fun s ↦ ∫ a, Q (s, a) ∂(π' s)) p)
            ∂(M.occupancy γ (Algorithm.markov fun _ ↦ π) μ)) := by
  set d := M.occupancy γ (Algorithm.markov fun _ ↦ π) μ
  set V : 𝓢 → ℝ := fun s ↦ ∫ a, Q (s, a) ∂(π' s)
  have hV : Measurable V :=
    (hQ.stronglyMeasurable.integral_kernel_prod_right' (κ := π')).measurable
  have hVB (s : 𝓢) : |V s| ≤ B := abs_integral_le_of_abs_le fun a ↦ hQB (s, a)
  have hVQ (ν : Measure (𝓢 × 𝓐)) [IsFiniteMeasure ν] : Integrable (fun p ↦ V p.1 - Q p) ν :=
    integrable_of_abs_le ((hV.comp measurable_fst).sub hQ)
      (fun p ↦ (abs_sub _ _).trans (add_le_add (hVB _) (hQB p))) ν
  have hQL : Integrable (fun p ↦ Q p - M.lookahead γ V p) d :=
    integrable_of_abs_le (hQ.sub (measurable_lookahead hV))
      (fun p ↦ (abs_sub _ _).trans (add_le_add (hQB p) (abs_lookahead_le hR hVB p))) d
  -- the policy-mismatch term is the integral of `V̂ s - Q̂ (s, a)` against `d = d.fst ⊗ₘ π`
  have h_mismatch : ∫ s, (V s - ∫ a, Q (s, a) ∂(π s)) ∂d.fst = ∫ p, (V p.1 - Q p) ∂d := by
    conv_rhs => rw [← d.disintegrate π]
    exact Measure.integral_sub_integral_eq_integral_compProd (integrable_of_abs_le hV hVB _)
      (integrable_of_abs_le hQ hQB _)
  -- the Bellman residual of `V̂` is minus the sum of the mismatch and Bellman-error integrands
  have h_res : ∫ p, (M.lookahead γ V p - V p.1) ∂d =
      -(∫ p, (V p.1 - Q p) ∂d + ∫ p, (Q p - M.lookahead γ V p) ∂d) := by
    rw [← integral_add (hVQ d) hQL, ← integral_neg]
    congr with p
    ring
  have h := runValue_sub_integral_eq_integral_occupancy (μ := μ) hγ hR hV hVB
    (Algorithm.markov fun _ ↦ π)
  rw [runValue_markov_const hγ hR, h_res] at h
  rw [h_mismatch]
  linear_combination -h

end Learning.MDP
