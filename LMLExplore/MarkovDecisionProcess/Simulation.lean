/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Optimality
public import LMLExplore.MarkovDecisionProcess.ReturnVariance
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.MarkovDecisionProcess.ValueIteration.Greedy

/-!
# The simulation lemma

Let `M` and `M'` be two MDPs on the same state and action spaces, with mean rewards `r` and `r'`
and transition kernels `P` and `P'`; typically `M'` is a model of `M` estimated from samples of its
rewards and transitions. For a stationary policy `π` and `0 ≤ γ < 1`, the action values of `π` in
the two models are the resolvents of their state-action kernels applied to their mean rewards,
`Q^π_M = R_γ(P^π_SA) r` and `Q^π_M' = R_γ(P'^π_SA) r'`. The simulation identity for resolvents
with two rewards (`ProbabilityTheory.Kernel.integral_resolvent_sub_integral_resolvent`) compares
them through the reward error and the one-step difference of the transition kernels acting on the
value of `π` in `M`:

`Q^π_M - Q^π_M' = R_γ(P'^π_SA) ((r - r') + γ (P - P') v^π_M)`.

Since `R_γ(P'^π_SA)` has mass `(1 - γ)⁻¹`, a reward error of at most `δ`, `|r - r'| ≤ δ`, and an
error of at most `ε` in the one-step predictions `|∫ v^π_M dP (s, a) - ∫ v^π_M dP' (s, a)| ≤ ε`
of the model result in an error of at most `δ / (1 - γ) + γ ε / (1 - γ)` in the action values and
the values of `π`. This is the basic tool for planning with an estimated model: errors in the
transitions are measured only through the value of the policy, not uniformly over all functions.

With countably many actions, there is also an exact identity for the optimal action values, along
any stationary policy `π`. Write `v*` and `v'*` for the optimal values of `M` and `M'`, `T_π` and
`T'_π` for the evaluation operators of `π` in the two MDPs, and `g = v* - T_π v*` and
`g' = v'* - T'_π v'*` for the Bellman suboptimality gaps of `π`, which are nonnegative. Then

`Q*_M - Q*_M' = R_γ(P'^π_SA) ((r - r') + γ (P - P') v*) + γ R_γ(P'^π_SA) P' (g - g')`.

If `g ≤ ε`, the last term is at most `γ ε / (1 - γ)`; if `g' ≤ ε`, it is at least
`-γ ε / (1 - γ)`. For every `ε > 0` there are such policies, the measurable `ε`-greedy ones, even
when no optimal stationary policy exists. For an optimal stationary policy `π*` of `M` and an
optimal stationary policy `π'*` of `M'`, if they exist, the gaps vanish and these are the
componentwise bounds

`R_γ(P'^π'*_SA) ((r - r') + γ (P - P') v*) ≤ Q*_M - Q*_M'` and
`Q*_M - Q*_M' ≤ R_γ(P'^π*_SA) ((r - r') + γ (P - P') v*)`.

Only the fixed function `v*` of `M` enters the transition error. Under the optimality operator of
`M'`, `v*` moves by at most `δ + γ ε` if the reward error is at most `δ` and the error in the
one-step predictions of `v*` is at most `ε`, so that the optimal action values and the optimal
values of the two MDPs differ by at most `δ / (1 - γ) + γ ε / (1 - γ)`. When the two MDPs have the
same transition kernel, the optimal action values and the optimal values are monotone in the mean
rewards.

When the transition kernels are within `η` in total variation, `tvDist (P (s, a)) (P' (s, a)) ≤ η`
(Mathlib's `tvDist`, with values in `[0, 2]`), and the rewards of `M` satisfy `|r| ≤ C`, the
one-step predictions of every function bounded by `C / (1 - γ)`, such as `v^π_M` and `v*`, differ
by at most `C η / (1 - γ)` (`MeasureTheory.norm_integral_sub_integral_le_mul_tvDist`). The action
values, values, optimal action values and optimal values of the two MDPs then differ by at most
`δ / (1 - γ) + γ C η / (1 - γ) ^ 2`. This is the form in which the simulation lemma is used for a
model estimated from samples, whose kernels concentrate in total variation around the true ones.
Models with the true mean reward, such as the empirical MDP of a generative model, are the case
`δ = 0`.

A variance-aware version [AJKS, §2.4] holds for two MDPs with rewards bounded by `C` and mean
rewards within `δ`. If the one-step predictions of `v*` satisfy the Bernstein-type bound
`|∫ v* dP q - ∫ v* dP' q| ≤ a √(Var_{P' q}(v*)) + b`, the componentwise bounds control
`Q*_M - Q*_M'`, up to `γ ε / (1 - γ)`, through the resolvents `R_γ(P'^π_SA)` of an `ε`-greedy policy
`π` for `v*` in `M` and of an `ε`-greedy policy for `v'*` in `M'`, applied to the reward errors plus
these one-step errors, and `ε` tends to `0`. The standard deviation of `v*` is within `‖v* - v'^π‖`
of the standard deviation of the value `v'^π` of `π` in `M'`, and the total-variance lemma
(`Learning.MDP.integral_sqrt_variance_value_resolvent_le`) in `M'` bounds the resolvent of the
latter by `C √(2 / (1 - γ) ^ 3)`. Besides the term `δ / (1 - γ)` of the reward error, the leading
term of the resulting bound on `|Q*_M - Q*_M'|` is `γ a C √(2 / (1 - γ) ^ 3)`, a factor `√(1 - γ)`
better than the one given by the uniform bound `√(Var_{P' q}(v*)) ≤ C / (1 - γ)`.

The same argument applies to the action values of a stationary policy `π` [AKY20, Lemma 10], with
the variances under the transitions `P` of `M`. If a function `u` within `ε` of the value `v'^π` of
`π` in `M'` satisfies `|∫ u dP q - ∫ u dP' q| ≤ a √(Var_{P q}(u)) + b`, the simulation lemma
expresses `Q^π_M' - Q^π_M` through the resolvent of `P^π_SA` in `M`, the standard deviation of `u`
is within `ε + ‖Q^π_M - Q^π_M'‖` of that of `v^π_M`, and the total-variance lemma in `M` applies.
With mean rewards within `δ`, this bounds `‖Q^π_M - Q^π_M'‖` by a constant plus
`α ‖Q^π_M - Q^π_M'‖`, with `α = γ a / (1 - γ)`, so that for `α < 1` it is at most
`(δ / (1 - γ) + γ (a C √(2 / (1 - γ) ^ 3) + ((2 + a) ε + b) / (1 - γ))) / (1 - α)`. Applied to
an optimal policy `π'` of `M`, with `u = v'^π'`, and to a policy `π` whose value in `M'` is within
`ε` of the optimal value `v'*` of `M'`, with `u = v'*`, this shows that the near-optimal policies
of `M'` are near-optimal in `M` [AKY20, Lemma 2]. This is the deterministic part of the analysis
of the plug-in policy of a generative model, whose empirical MDP has the true mean rewards,
`δ = 0`.

## Main statements

* `Learning.MDP.qValue_sub_qValue`: **the simulation lemma** [AJKS, Lemma 2.2] with a reward
  error [KS02], `Q^π_M - Q^π_M' = R_γ(P'^π_SA) ((r - r') + γ (P - P') v^π_M)`.
* `Learning.MDP.abs_value_sub_value_le_of_abs_qValue_sub_qValue_le`: a bound on the differences
  of the action values of `π` at `s`, uniform in the action, bounds the difference of its values
  at `s`.
* `Learning.MDP.abs_qValue_sub_qValue_le`, `Learning.MDP.abs_value_sub_value_le`: if
  `|r - r'| ≤ δ` and `|(P - P') v^π_M| ≤ ε`, the action values and the values of `π` in the two
  models differ by at most `δ / (1 - γ) + γ ε / (1 - γ)`.
* `Learning.MDP.optQValue_sub_optQValue`: **the simulation lemma for the optimal action values**,
  the identity above for `Q*_M - Q*_M'` along any stationary policy.
* `Learning.MDP.optQValue_sub_optQValue_le_of_sub_le_bellmanEval`,
  `Learning.MDP.le_optQValue_sub_optQValue_of_sub_le_bellmanEval`: the componentwise bounds on
  `Q*_M - Q*_M'` for a nearly greedy policy, `v* - ε ≤ T_π v*` in `M` or in `M'`, with the
  additional error `γ ε / (1 - γ)`.
* `Learning.MDP.optQValue_sub_optQValue_le`, `Learning.MDP.le_optQValue_sub_optQValue`:
  **the componentwise bounds** [AJKS, Lemma 2.5] on `Q*_M - Q*_M'` for an optimal stationary
  policy, with a reward error.
* `Learning.MDP.optQValue_le_optQValue_of_meanReward_le`,
  `Learning.MDP.optValue_le_optValue_of_meanReward_le`: for two MDPs with the same transition
  kernel, the optimal action values and the optimal values are monotone in the mean rewards.
* `Learning.MDP.abs_optQValue_sub_optQValue_le`, `Learning.MDP.abs_optValue_sub_optValue_le`: if
  `|r - r'| ≤ δ` and `|(P - P') v*| ≤ ε`, the optimal action values and the optimal values of the
  two models differ by at most `δ / (1 - γ) + γ ε / (1 - γ)`.
* `Learning.MDP.abs_qValue_sub_qValue_le_of_tvDist_le`,
  `Learning.MDP.abs_value_sub_value_le_of_tvDist_le`,
  `Learning.MDP.abs_optQValue_sub_optQValue_le_of_tvDist_le`,
  `Learning.MDP.abs_optValue_sub_optValue_le_of_tvDist_le`: if `|r - r'| ≤ δ`, the transition
  kernels are within `η` in total variation and `|r| ≤ C`, these four pairs differ by at most
  `δ / (1 - γ) + γ C η / (1 - γ) ^ 2`.
* `Learning.MDP.abs_optQValue_sub_optQValue_le_of_le_sqrt_variance`: the variance-aware bound on
  the optimal action values [AJKS, §2.4], with a reward error.
* `Learning.MDP.abs_qValue_sub_qValue_le_of_le_sqrt_variance`,
  `Learning.MDP.abs_value_sub_value_le_of_le_sqrt_variance`: the variance-aware bounds on the
  action values and the values of a policy [AKY20, Lemma 10], with a reward error.
* `Learning.MDP.optQValue_sub_qValue_le_of_le_sqrt_variance`,
  `Learning.MDP.optValue_sub_value_le_of_le_sqrt_variance`: the near-optimal policies of `M'` are
  near-optimal in `M` [AKY20, Lemmas 2 and 10], with a reward error.

## References

* [A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, 2022][AJKS], Lemmas 2.2 and 2.5 and §2.4
* [A. Agarwal, S. Kakade and L. F. Yang, *Model-based reinforcement learning with a generative
  model is minimax optimal*, COLT 2020][AKY20], Lemmas 2 and 10
* [M. Kearns and S. Singh, *Near-optimal reinforcement learning in polynomial time*, Machine
  Learning 49, 2002][KS02]
-/

public section

open MeasureTheory ProbabilityTheory LMLExplore Learning
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {M M' : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {π : Kernel 𝓢 𝓐} [IsMarkovKernel π] {C C' δ ε : ℝ}

/-- **The simulation lemma** [AJKS, Lemma 2.2], with a reward error [KS02]: for two MDPs `M` and
`M'` with bounded rewards, `γ < 1` and a stationary policy `π`, the action values of `π` differ by
the resolvent of the state-action kernel of `π` in `M'` applied to the difference of the mean
rewards plus the discounted one-step difference of the transition kernels acting on the value of
`π` in `M`: `Q^π_M - Q^π_M' = R_γ(P'^π_SA) ((r - r') + γ (P - P') v^π_M)`. -/
theorem qValue_sub_qValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (p : 𝓢 × 𝓐) :
    M.qValue γ π p - M'.qValue γ π p =
      ∫ q, (meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.value γ π s ∂(M.P q) - ∫ s, M.value γ π s ∂(M'.P q)))
        ∂(Kernel.resolvent γ (M'.saKernel π) p) := by
  have h := Kernel.integral_resolvent_sub_integral_resolvent (κ := M.saKernel π) (M'.saKernel π)
    hγ (measurable_meanReward M.R) (abs_meanReward_le hR) (measurable_meanReward M'.R)
    (abs_meanReward_le hR') p
  simpa only [← qValue_eq_integral_resolvent hγ hR, ← qValue_eq_integral_resolvent hγ hR',
    integral_qValue_saKernel _ hγ hR] using h

/-- For two MDPs `M` and `M'` with bounded rewards, `γ < 1` and a stationary policy `π`, if the
action values of `π` at a state `s` differ by at most `B` for every action, then so do its values
at `s`. -/
theorem abs_value_sub_value_le_of_abs_qValue_sub_qValue_le (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') {s : 𝓢} {B : ℝ}
    (h : ∀ a, |M.qValue γ π (s, a) - M'.qValue γ π (s, a)| ≤ B) :
    |M.value γ π s - M'.value γ π s| ≤ B := by
  rw [← integral_qValue hγ hR, ← integral_qValue hγ hR',
    ← integral_sub (integrable_qValue_prodMk_left hγ hR s _)
      (integrable_qValue_prodMk_left hγ hR' s _)]
  exact abs_integral_le_of_abs_le h

/-- **The simulation bound**, with a reward error: for two MDPs `M` and `M'` with bounded
rewards, `γ < 1` and a stationary policy `π`, if the mean rewards differ by at most `δ` and the
one-step predictions of the value of `π` in `M` differ by at most `ε`,
`|∫ v^π_M dP (s, a) - ∫ v^π_M dP' (s, a)| ≤ ε`, then the action values of `π` differ by at most
`δ / (1 - γ) + γ ε / (1 - γ)`. -/
theorem abs_qValue_sub_qValue_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    (hε : ∀ q, |∫ s, M.value γ π s ∂(M.P q) - ∫ s, M.value γ π s ∂(M'.P q)| ≤ ε)
    (p : 𝓢 × 𝓐) :
    |M.qValue γ π p - M'.qValue γ π p| ≤ δ / (1 - γ) + γ * ε / (1 - γ) := by
  rw [qValue_sub_qValue hγ hR hR']
  exact Kernel.abs_integral_resolvent_add_mul_le hγ hδ hε p

/-- For two MDPs `M` and `M'` with bounded rewards, `γ < 1` and a stationary policy `π`, if the
mean rewards differ by at most `δ` and the one-step predictions of the value of `π` in `M` differ
by at most `ε`, `|∫ v^π_M dP (s, a) - ∫ v^π_M dP' (s, a)| ≤ ε`, then the values of `π` differ by at
most `δ / (1 - γ) + γ ε / (1 - γ)`. -/
theorem abs_value_sub_value_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    (hε : ∀ q, |∫ s, M.value γ π s ∂(M.P q) - ∫ s, M.value γ π s ∂(M'.P q)| ≤ ε) (s : 𝓢) :
    |M.value γ π s - M'.value γ π s| ≤ δ / (1 - γ) + γ * ε / (1 - γ) :=
  abs_value_sub_value_le_of_abs_qValue_sub_qValue_le hγ hR hR' fun a ↦
    abs_qValue_sub_qValue_le hγ hR hR' hδ hε (s, a)

/-! ### Bounds in total variation -/

/-- If the transition kernels of `M` and `M'` are within `η` in total variation, the one-step
predictions of a measurable function bounded by `B` differ by at most `B * η`. -/
private lemma abs_integral_sub_integral_le_of_tvDist_le {v : 𝓢 → ℝ} {B η : ℝ}
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (hη : ∀ q, tvDist (M.P q) (M'.P q) ≤ η)
    (q : 𝓢 × 𝓐) :
    |∫ s, v s ∂(M.P q) - ∫ s, v s ∂(M'.P q)| ≤ B * η :=
  (norm_integral_sub_integral_le_mul_tvDist hv.aestronglyMeasurable hv.aestronglyMeasurable
    (.of_forall hvB) (.of_forall hvB)).trans
    (mul_le_mul_of_nonneg_left (hη q) ((abs_nonneg _).trans (hvB q.1)))

/-- **The simulation bound in total variation**, a consequence of the simulation lemma
[AJKS, Lemma 2.2]: for two MDPs `M` and `M'` with bounded rewards, `|r| ≤ C` for `M`, `γ < 1` and
a stationary policy `π`, if the mean rewards differ by at most `δ` and the transition kernels are
within `η` in total variation, `tvDist (P (s, a)) (P' (s, a)) ≤ η`, then the action values of `π`
differ by at most `δ / (1 - γ) + γ C η / (1 - γ) ^ 2`. -/
theorem abs_qValue_sub_qValue_le_of_tvDist_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    {η : ℝ} (hη : ∀ q, tvDist (M.P q) (M'.P q) ≤ η) (p : 𝓢 × 𝓐) :
    |M.qValue γ π p - M'.qValue γ π p| ≤ δ / (1 - γ) + γ * C * η / (1 - γ) ^ 2 :=
  (abs_qValue_sub_qValue_le hγ hR hR' hδ (abs_integral_sub_integral_le_of_tvDist_le
    (measurable_value hγ hR) (abs_value_le hγ hR) hη) p).trans_eq (by rw [sq, ← div_div]; ring)

/-- **The simulation bound in total variation**, for values: for two MDPs `M` and `M'` with
bounded rewards, `|r| ≤ C` for `M`, `γ < 1` and a stationary policy `π`, if the mean rewards
differ by at most `δ` and the transition kernels are within `η` in total variation, then the
values of `π` differ by at most `δ / (1 - γ) + γ C η / (1 - γ) ^ 2`. -/
theorem abs_value_sub_value_le_of_tvDist_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    {η : ℝ} (hη : ∀ q, tvDist (M.P q) (M'.P q) ≤ η) (s : 𝓢) :
    |M.value γ π s - M'.value γ π s| ≤ δ / (1 - γ) + γ * C * η / (1 - γ) ^ 2 :=
  (abs_value_sub_value_le hγ hR hR' hδ (abs_integral_sub_integral_le_of_tvDist_le
    (measurable_value hγ hR) (abs_value_le hγ hR) hη) s).trans_eq (by rw [sq, ← div_div]; ring)

/-! ### Componentwise bounds on the optimal action values -/

section Optimal

variable [Nonempty 𝓢] [Nonempty 𝓐] [Countable 𝓐] {π' : Kernel 𝓢 𝓐} [IsMarkovKernel π']

/-- With bounded rewards, countably many actions and `γ < 1`, the one-step error
`(r - r') + γ (P - P') v*_M` between two MDPs is a bounded measurable function. -/
private lemma measurable_and_exists_abs_le_oneStepError (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') :
    Measurable (fun q ↦ meanReward M.R q - meanReward M'.R q +
      γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q))) ∧
      ∃ B, ∀ q, |meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q))| ≤ B := by
  have hv := (measurable_optValue hγ hR).stronglyMeasurable
  have hvB := abs_optValue_le hγ hR
  refine ⟨((measurable_meanReward M.R).sub (measurable_meanReward M'.R)).add
    (((hv.integral_kernel (κ := M.P)).measurable.sub
      (hv.integral_kernel (κ := M'.P)).measurable).const_mul _),
    C + C' + γ * (C / (1 - γ) + C / (1 - γ)), fun q ↦ ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (abs_meanReward_le hR q) (abs_meanReward_le hR' q))) ?_)
  rw [abs_mul, NNReal.abs_eq]
  gcongr
  exact (abs_sub _ _).trans
    (add_le_add (abs_integral_le_of_abs_le hvB) (abs_integral_le_of_abs_le hvB))

/-- With bounded rewards, countably many actions and `γ < 1`, the difference between the Bellman
suboptimality gaps `v* - T_π v*` of a stationary policy `π` in two MDPs is a bounded measurable
function, where `T_π` is the evaluation operator of `π`. -/
private lemma measurable_and_exists_abs_le_gap_sub_gap (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') :
    Measurable (fun s ↦ (M.optValue γ s - M.bellmanEval γ π (M.optValue γ) s) -
      (M'.optValue γ s - M'.bellmanEval γ π (M'.optValue γ) s)) ∧
      ∃ B, ∀ s, |(M.optValue γ s - M.bellmanEval γ π (M.optValue γ) s) -
        (M'.optValue γ s - M'.bellmanEval γ π (M'.optValue γ) s)| ≤ B := by
  have hv := measurable_optValue hγ hR
  have hv' := measurable_optValue hγ hR'
  have hvB := abs_optValue_le hγ hR
  have hvB' := abs_optValue_le hγ hR'
  exact ⟨(hv.sub (measurable_bellmanEval hv)).sub (hv'.sub (measurable_bellmanEval hv')), _,
    fun s ↦ (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (hvB s) (abs_bellmanEval_le hR hvB s)))
      ((abs_sub _ _).trans (add_le_add (hvB' s) (abs_bellmanEval_le hR' hvB' s))))⟩

/-- **The simulation lemma for the optimal action values**, with a reward error: for two MDPs `M`
and `M'` with countably many actions, bounded rewards and `γ < 1`, and a stationary policy `π`,
`Q*_M - Q*_M' = R_γ(P'^π_SA) ((r - r') + γ (P - P') v*_M) + γ R_γ(P'^π_SA) P' (g - g')`,
where `g = v*_M - T_π v*_M` and `g' = v*_M' - T'_π v*_M'` are the Bellman suboptimality gaps of `π`
in the two MDPs, with `T_π` and `T'_π` the evaluation operators of `π`. -/
theorem optQValue_sub_optQValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (π : Kernel 𝓢 𝓐) [IsMarkovKernel π] (p : 𝓢 × 𝓐) :
    M.optQValue γ p - M'.optQValue γ p =
      ∫ q, (meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)))
        ∂(Kernel.resolvent γ (M'.saKernel π) p) +
      γ * ∫ q, (∫ s, ((M.optValue γ s - M.bellmanEval γ π (M.optValue γ) s) -
        (M'.optValue γ s - M'.bellmanEval γ π (M'.optValue γ) s)) ∂(M'.P q))
        ∂(Kernel.resolvent γ (M'.saKernel π) p) := by
  have := Kernel.isFiniteKernel_resolvent (κ := M'.saKernel π) hγ
  have hQ := measurable_optQValue hγ hR
  have hQB := abs_optQValue_le hγ hR
  have hQ' := measurable_optQValue hγ hR'
  have hQB' := abs_optQValue_le hγ hR'
  obtain ⟨hf, B, hfB⟩ := measurable_and_exists_abs_le_oneStepError hγ hR hR'
  obtain ⟨hg, B', hgB⟩ := measurable_and_exists_abs_le_gap_sub_gap (π := π) hγ hR hR'
  have hPg := (hg.stronglyMeasurable.integral_kernel (κ := M'.P)).measurable
  have hPgB (q : 𝓢 × 𝓐) := abs_integral_le_of_abs_le (μ := M'.P q) hgB
  rw [← integral_const_mul, ← integral_add (integrable_of_abs_le hf hfB _)
    ((integrable_of_abs_le hPg hPgB _).const_mul _)]
  -- `u = Q*_M - Q*_M'` solves `u = (r - r') + γ (P - P') v*_M + γ P' (g - g') + γ P'^π_SA u`
  refine congrFun (Kernel.eq_integral_resolvent_of_eq_add hγ (hf.add (hPg.const_mul _))
    (fun q ↦ (abs_add_le _ _).trans (add_le_add (hfB q) ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hPgB q) (abs_nonneg _)))))
    (u := fun q ↦ M.optQValue γ q - M'.optQValue γ q) (hQ.sub hQ')
    (fun q ↦ (abs_sub _ _).trans (add_le_add (hQB q) (hQB' q))) fun q ↦ ?_) p
  have hTv := integrable_bellmanEval (γ := γ) (π := π) hR (measurable_optValue hγ hR)
    (abs_optValue_le hγ hR) (M'.P q)
  have hTv' := integrable_bellmanEval (γ := γ) (π := π) hR' (measurable_optValue hγ hR')
    (abs_optValue_le hγ hR') (M'.P q)
  have hvi := integrable_optValue hγ hR (M'.P q)
  have hvi' := integrable_optValue hγ hR' (M'.P q)
  simp only [Pi.add_apply]
  rw [integral_sub (integrable_of_abs_le hQ hQB _) (integrable_of_abs_le hQ' hQB' _),
    integral_optQValue_saKernel M' hγ hR, integral_optQValue_saKernel M' hγ hR']
  have hgap := integral_sub (hvi.sub hTv) (hvi'.sub hTv')
  simp only [Pi.sub_apply] at hgap
  rw [hgap, integral_sub hvi hTv, integral_sub hvi' hTv', optQValue_def, optQValue_def]
  ring

omit [Nonempty 𝓢] [Nonempty 𝓐] [Countable 𝓐] in
/-- The resolvent of the state-action kernel of `π` in `M'` maps the one-step predictions `P' h` of
a bounded measurable function `h ≤ ε` to at most `ε / (1 - γ)`. -/
private lemma integral_resolvent_integral_le (hγ : γ < 1) {h : 𝓢 → ℝ} (hh : Measurable h) {B : ℝ}
    (hB : ∀ s, |h s| ≤ B) (hε : ∀ s, h s ≤ ε) (p : 𝓢 × 𝓐) :
    ∫ q, ∫ s, h s ∂(M'.P q) ∂(Kernel.resolvent γ (M'.saKernel π) p) ≤ ε / (1 - γ) := by
  have := Kernel.isFiniteKernel_resolvent (κ := M'.saKernel π) hγ
  have hle (q : 𝓢 × 𝓐) : ∫ s, h s ∂(M'.P q) ≤ ε :=
    (integral_mono (integrable_of_abs_le hh hB _) (integrable_const ε) hε).trans_eq (by simp)
  refine (integral_mono (integrable_of_abs_le
    (hh.stronglyMeasurable.integral_kernel (κ := M'.P)).measurable
    (fun q ↦ abs_integral_le_of_abs_le hB) _) (integrable_const ε) hle).trans_eq ?_
  rw [integral_const, Kernel.measureReal_resolvent_univ hγ, smul_eq_mul, inv_mul_eq_div]

/-- **Componentwise upper bound for a nearly greedy policy**, with a reward error: for two MDPs `M`
and `M'` with countably many actions, bounded rewards and `γ < 1`, and a stationary policy `π`
with `v*_M - ε ≤ T_π v*_M`, where `T_π` is the evaluation operator of `π` in `M`, the optimal
action values satisfy
`Q*_M - Q*_M' ≤ R_γ(P'^π_SA) ((r - r') + γ (P - P') v*_M) + γ ε / (1 - γ)`. -/
theorem optQValue_sub_optQValue_le_of_sub_le_bellmanEval (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hπ : ∀ s, M.optValue γ s - ε ≤ M.bellmanEval γ π (M.optValue γ) s) (p : 𝓢 × 𝓐) :
    M.optQValue γ p - M'.optQValue γ p ≤
      ∫ q, (meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)))
        ∂(Kernel.resolvent γ (M'.saKernel π) p) + γ * ε / (1 - γ) := by
  obtain ⟨hg, B, hgB⟩ := measurable_and_exists_abs_le_gap_sub_gap (π := π) hγ hR hR'
  rw [optQValue_sub_optQValue hγ hR hR' π p, mul_div_assoc]
  gcongr
  exact integral_resolvent_integral_le hγ hg hgB
    (fun s ↦ by linarith [hπ s, bellmanEval_optValue_le (π := π) hγ hR' s]) p

/-- **Componentwise lower bound for a nearly greedy policy**, with a reward error: for two MDPs `M`
and `M'` with countably many actions, bounded rewards and `γ < 1`, and a stationary policy `π'`
with `v*_M' - ε ≤ T'_π' v*_M'`, where `T'_π'` is the evaluation operator of `π'` in `M'`, the
optimal action values satisfy
`R_γ(P'^π'_SA) ((r - r') + γ (P - P') v*_M) - γ ε / (1 - γ) ≤ Q*_M - Q*_M'`. -/
theorem le_optQValue_sub_optQValue_of_sub_le_bellmanEval (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hπ' : ∀ s, M'.optValue γ s - ε ≤ M'.bellmanEval γ π' (M'.optValue γ) s) (p : 𝓢 × 𝓐) :
    ∫ q, (meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)))
        ∂(Kernel.resolvent γ (M'.saKernel π') p) - γ * ε / (1 - γ) ≤
      M.optQValue γ p - M'.optQValue γ p := by
  obtain ⟨hg, B, hgB⟩ := measurable_and_exists_abs_le_gap_sub_gap (π := π') hγ hR hR'
  have h := integral_resolvent_integral_le (M' := M') (π := π') (ε := ε) hγ hg.neg
    (fun s ↦ (abs_neg _).trans_le (hgB s))
    (fun s ↦ by
      simp only [Pi.neg_apply]
      linarith [hπ' s, bellmanEval_optValue_le (π := π') hγ hR s]) p
  simp only [Pi.neg_apply, integral_neg] at h
  rw [optQValue_sub_optQValue hγ hR hR' π' p, sub_eq_add_neg, mul_div_assoc, ← mul_neg]
  gcongr
  exact neg_le.1 h

omit [Nonempty 𝓐] [Countable 𝓐] in
/-- With bounded rewards and `γ < 1`, the evaluation operator of an optimal stationary policy fixes
the optimal value: if `v^π = v*`, then `T_π v* = v*`. -/
private lemma bellmanEval_optValue_of_value_eq (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hπ : M.value γ π = M.optValue γ) :
    M.bellmanEval γ π (M.optValue γ) = M.optValue γ := by
  rw [← hπ, bellmanEval_value hγ hR]

/-- **Componentwise upper bound** [AJKS, Lemma 2.5], with a reward error: for two MDPs `M` and
`M'` with countably many actions, bounded rewards and `γ < 1`, and an optimal stationary policy
`π` of `M`, the optimal action values satisfy
`Q*_M - Q*_M' ≤ R_γ(P'^π_SA) ((r - r') + γ (P - P') v*_M)`. -/
theorem optQValue_sub_optQValue_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hπ : M.value γ π = M.optValue γ) (p : 𝓢 × 𝓐) :
    M.optQValue γ p - M'.optQValue γ p ≤
      ∫ q, (meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)))
        ∂(Kernel.resolvent γ (M'.saKernel π) p) := by
  simpa using optQValue_sub_optQValue_le_of_sub_le_bellmanEval (ε := 0) hγ hR hR'
    (fun s ↦ by rw [bellmanEval_optValue_of_value_eq hγ hR hπ, sub_zero]) p

/-- **Componentwise lower bound** [AJKS, Lemma 2.5], with a reward error: for two MDPs `M` and
`M'` with countably many actions, bounded rewards and `γ < 1`, and an optimal stationary policy
`π'` of `M'`, the optimal action values satisfy
`R_γ(P'^π'_SA) ((r - r') + γ (P - P') v*_M) ≤ Q*_M - Q*_M'`. -/
theorem le_optQValue_sub_optQValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hπ' : M'.value γ π' = M'.optValue γ) (p : 𝓢 × 𝓐) :
    ∫ q, (meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)))
        ∂(Kernel.resolvent γ (M'.saKernel π') p) ≤
      M.optQValue γ p - M'.optQValue γ p := by
  simpa using le_optQValue_sub_optQValue_of_sub_le_bellmanEval (ε := 0) hγ hR hR'
    (fun s ↦ by rw [bellmanEval_optValue_of_value_eq hγ hR' hπ', sub_zero]) p

/-! ### Uniform bounds on the optimal values -/

/-- For two MDPs with countably many actions, bounded rewards, the same transition kernel and
`γ < 1`, if the mean rewards of `M'` are at least those of `M`, so are its optimal values. -/
theorem optValue_le_optValue_of_meanReward_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hP : M'.P = M.P)
    (hr : ∀ q, meanReward M.R q ≤ meanReward M'.R q) :
    M.optValue γ ≤ M'.optValue γ := by
  -- the optimal value of `M'` is a supersolution of the optimality equation of `M`
  refine optValue_le_of_lookahead_le hγ hR (measurable_optValue hγ hR') (abs_optValue_le hγ hR')
    fun q ↦ le_trans ?_ (optQValue_le_optValue hγ hR' q.1 q.2)
  rw [lookahead_def, optQValue_def, hP]
  gcongr
  exact hr q

/-- For two MDPs with countably many actions, bounded rewards, the same transition kernel and
`γ < 1`, if the mean rewards of `M'` are at least those of `M`, so are its optimal action values. -/
theorem optQValue_le_optQValue_of_meanReward_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hP : M'.P = M.P)
    (hr : ∀ q, meanReward M.R q ≤ meanReward M'.R q) :
    M.optQValue γ ≤ M'.optQValue γ := fun q ↦ by
  rw [optQValue_def, optQValue_def, hP]
  gcongr
  exacts [hr q, integrable_optValue hγ hR _, integrable_optValue hγ hR' _,
    optValue_le_optValue_of_meanReward_le hγ hR hR' hP hr]

omit [Nonempty 𝓢] [Nonempty 𝓐] [Countable 𝓐] in
/-- If the mean rewards of two MDPs differ by at most `δ` and the one-step predictions of `v` by at
most `ε`, then the lookaheads of `v` differ by at most `δ + γ ε`. -/
private lemma abs_lookahead_sub_lookahead_le {v : 𝓢 → ℝ}
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    (hε : ∀ q, |∫ s, v s ∂(M.P q) - ∫ s, v s ∂(M'.P q)| ≤ ε) (q : 𝓢 × 𝓐) :
    |M.lookahead γ v q - M'.lookahead γ v q| ≤ δ + γ * ε := by
  rw [lookahead_def, lookahead_def, add_sub_add_comm, ← mul_sub]
  refine (abs_add_le _ _).trans (add_le_add (hδ q) ?_)
  rw [abs_mul, NNReal.abs_eq]
  exact mul_le_mul_of_nonneg_left (hε q) γ.coe_nonneg

/-- For two MDPs `M` and `M'` with countably many actions, bounded rewards and `γ < 1`, if the mean
rewards differ by at most `δ` and the one-step predictions of the optimal value `v*` of `M` differ
by at most `ε`, `|∫ v* dP (s, a) - ∫ v* dP' (s, a)| ≤ ε`, then the optimal values of the two MDPs
differ by at most `δ / (1 - γ) + γ ε / (1 - γ)`. -/
theorem abs_optValue_sub_optValue_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    (hε : ∀ q, |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤ ε) (s : 𝓢) :
    |M.optValue γ s - M'.optValue γ s| ≤ δ / (1 - γ) + γ * ε / (1 - γ) := by
  have hvB := abs_optValue_le hγ hR
  rw [abs_sub_comm, ← add_div]
  -- `v*` moves by at most `δ + γ ε` under the optimality operator of `M'`
  refine abs_optValue_sub_le hγ hR' (measurable_optValue hγ hR) hvB (fun s ↦ ?_) s
  nth_rw 2 [← bellman_optValue hγ hR]
  rw [abs_sub_comm, bellman_def, bellman_def]
  exact abs_ciSup_sub_ciSup_le (bddAbove_range_lookahead hR' hvB s) fun a ↦
    abs_lookahead_sub_lookahead_le hδ hε (s, a)

/-- For two MDPs `M` and `M'` with countably many actions, bounded rewards and `γ < 1`, if the mean
rewards differ by at most `δ` and the one-step predictions of the optimal value `v*` of `M` differ
by at most `ε`, `|∫ v* dP (s, a) - ∫ v* dP' (s, a)| ≤ ε`, then the optimal action values of the two
MDPs differ by at most `δ / (1 - γ) + γ ε / (1 - γ)`. -/
theorem abs_optQValue_sub_optQValue_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C') (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    (hε : ∀ q, |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤ ε)
    (p : 𝓢 × 𝓐) :
    |M.optQValue γ p - M'.optQValue γ p| ≤ δ / (1 - γ) + γ * ε / (1 - γ) := by
  have h1γ : (0 : ℝ) < 1 - γ := sub_pos.2 (NNReal.coe_lt_one.2 hγ)
  -- the lookahead of `v*` in `M'` is within `δ + γ ε` of `Q*_M`, and within
  -- `γ (δ + γ ε) / (1 - γ)` of `Q*_M'`
  have h₁ := abs_lookahead_sub_lookahead_le (γ := γ) hδ hε p
  have h₂ : |M'.lookahead γ (M.optValue γ) p - M'.lookahead γ (M'.optValue γ) p| ≤
      γ * (δ / (1 - γ) + γ * ε / (1 - γ)) := by
    rw [lookahead_def, lookahead_def, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, NNReal.abs_eq,
      ← integral_sub (integrable_optValue hγ hR _) (integrable_optValue hγ hR' _)]
    gcongr
    exact abs_integral_le_of_abs_le (abs_optValue_sub_optValue_le hγ hR hR' hδ hε)
  rw [optQValue_eq_lookahead, optQValue_eq_lookahead]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  field_simp
  ring

/-- **The simulation bound in total variation**, for optimal action values: for two MDPs `M` and
`M'` with countably many actions, bounded rewards, `|r| ≤ C` for `M`, and `γ < 1`, if the mean
rewards differ by at most `δ` and the transition kernels are within `η` in total variation, then
the optimal action values of the two MDPs differ by at most `δ / (1 - γ) + γ C η / (1 - γ) ^ 2`. -/
theorem abs_optQValue_sub_optQValue_le_of_tvDist_le (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) {η : ℝ}
    (hη : ∀ q, tvDist (M.P q) (M'.P q) ≤ η) (p : 𝓢 × 𝓐) :
    |M.optQValue γ p - M'.optQValue γ p| ≤ δ / (1 - γ) + γ * C * η / (1 - γ) ^ 2 :=
  (abs_optQValue_sub_optQValue_le hγ hR hR' hδ (abs_integral_sub_integral_le_of_tvDist_le
    (measurable_optValue hγ hR) (abs_optValue_le hγ hR) hη) p).trans_eq
    (by rw [sq, ← div_div]; ring)

/-- **The simulation bound in total variation**, for optimal values: for two MDPs `M` and `M'`
with countably many actions, bounded rewards, `|r| ≤ C` for `M`, and `γ < 1`, if the mean rewards
differ by at most `δ` and the transition kernels are within `η` in total variation, then the
optimal values of the two MDPs differ by at most `δ / (1 - γ) + γ C η / (1 - γ) ^ 2`. -/
theorem abs_optValue_sub_optValue_le_of_tvDist_le (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) {η : ℝ}
    (hη : ∀ q, tvDist (M.P q) (M'.P q) ≤ η) (s : 𝓢) :
    |M.optValue γ s - M'.optValue γ s| ≤ δ / (1 - γ) + γ * C * η / (1 - γ) ^ 2 :=
  (abs_optValue_sub_optValue_le hγ hR hR' hδ (abs_integral_sub_integral_le_of_tvDist_le
    (measurable_optValue hγ hR) (abs_optValue_le hγ hR) hη) s).trans_eq
    (by rw [sq, ← div_div]; ring)

end Optimal

/-! ### Variance-aware accuracy of the action values of a policy -/

section PolicyVarianceAware

variable {a b : ℝ}

/-- The resolvent step of the variance-aware bounds: for an MDP `M` with rewards bounded by `C`,
`γ < 1` and a stationary policy `π`, if a function `g` satisfies
`|g q| ≤ a √(Var_{P q}(v^π)) + c` at every pair `q`, with `a ≥ 0`, then the resolvent of the
state-action kernel of `π` maps `g` to at most `a C √(2 / (1 - γ) ^ 3) + c / (1 - γ)`, by the
total-variance lemma. -/
private lemma abs_integral_resolvent_le_of_abs_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (ha : 0 ≤ a) {g : 𝓢 × 𝓐 → ℝ} {c : ℝ}
    (hg : ∀ q, |g q| ≤ a * √(Var[M.value γ π; M.P q]) + c) (p : 𝓢 × 𝓐) :
    |∫ q, g q ∂(Kernel.resolvent γ (M.saKernel π) p)| ≤
      a * C * √(2 / (1 - γ) ^ 3) + c / (1 - γ) := by
  have := Kernel.isFiniteKernel_resolvent (κ := M.saKernel π) hγ
  have hB : 0 ≤ C / (1 - γ) := (abs_nonneg _).trans (abs_value_le (π := π) hγ hR p.1)
  have hv := measurable_value (π := π) hγ hR
  have hvB := abs_value_le (π := π) hγ hR
  set ρ := Kernel.resolvent γ (M.saKernel π) p
  -- the standard deviation `σ` of `v^π` under `P` is bounded by `C / (1 - γ)`
  set σ : 𝓢 × 𝓐 → ℝ := fun q ↦ √(Var[M.value γ π; M.P q])
  have hσ : Measurable σ := (hv.variance_kernel (η := M.P)).sqrt
  have hσB (q : 𝓢 × 𝓐) : |σ q| ≤ C / (1 - γ) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_variance_le_of_abs_le hv.aemeasurable hB (.of_forall hvB)
  have hσi := (integrable_of_abs_le hσ hσB ρ).const_mul a
  have h_int : ∫ q, σ q ∂ρ ≤ C * √(2 / (1 - γ) ^ 3) :=
    integral_sqrt_variance_value_resolvent_le hγ hR p
  calc |∫ q, g q ∂ρ| ≤ ∫ q, |g q| ∂ρ := abs_integral_le_integral_abs
    _ ≤ ∫ q, (a * σ q + c) ∂ρ := integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
        (hσi.add (integrable_const _)) (.of_forall hg)
    _ = a * ∫ q, σ q ∂ρ + c / (1 - γ) := by
        rw [integral_add hσi (integrable_const _), integral_const_mul, integral_const, smul_eq_mul,
          Kernel.measureReal_resolvent_univ hγ, inv_mul_eq_div]
    _ ≤ a * (C * √(2 / (1 - γ) ^ 3)) + c / (1 - γ) := by gcongr
    _ = a * C * √(2 / (1 - γ) ^ 3) + c / (1 - γ) := by ring

/-- The resolvent step of the variance-aware bounds with a reward error: under the hypotheses of
`abs_integral_resolvent_le_of_abs_le_sqrt_variance`, if `|r q| ≤ δ` and
`|e q| ≤ a √(Var_{P q}(v^π)) + c` at every pair `q`, with `a ≥ 0`, then the resolvent of the
state-action kernel of `π` maps `r + γ e` to at most
`δ / (1 - γ) + γ (a C √(2 / (1 - γ) ^ 3) + c / (1 - γ))`. -/
private lemma abs_integral_resolvent_add_le_of_abs_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (ha : 0 ≤ a) {r e : 𝓢 × 𝓐 → ℝ} {c : ℝ}
    (hr : ∀ q, |r q| ≤ δ) (he : ∀ q, |e q| ≤ a * √(Var[M.value γ π; M.P q]) + c)
    (p : 𝓢 × 𝓐) :
    |∫ q, (r q + γ * e q) ∂(Kernel.resolvent γ (M.saKernel π) p)| ≤
      δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) + c / (1 - γ)) := by
  refine (abs_integral_resolvent_le_of_abs_le_sqrt_variance hγ hR (mul_nonneg γ.coe_nonneg ha)
    (c := δ + γ * c) (fun q ↦ ?_) p).trans_eq (by ring)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, NNReal.abs_eq]
  calc _ ≤ δ + γ * (a * √(Var[M.value γ π; M.P q]) + c) := by
        gcongr
        exacts [hr q, he q]
    _ = _ := by ring

/-- **Variance-aware accuracy of the action values of a policy** [AKY20, Lemma 10], with a reward
error: for two MDPs `M` and `M'` with mean rewards within `δ`, bounded rewards, rewards of `M`
bounded by `C`, `γ < 1` and a stationary policy `π`, let `u` be a measurable function within `ε`
of the value `v'^π` of `π` in `M'` whose one-step predictions satisfy the Bernstein-type bound
`|∫ u dP q - ∫ u dP' q| ≤ a √(Var_{P q}(u)) + b`, with the variance under the transitions `P` of
`M`, at every pair `q`. If `α = γ a / (1 - γ) < 1`, the action values of `π` in the two MDPs
differ by at most
`(δ / (1 - γ) + γ (a C √(2 / (1 - γ) ^ 3) + ((2 + a) ε + b) / (1 - γ))) / (1 - α)`.

[AKY20] applies this with `δ = 0`, with `u = v'^π` and `ε = 0`, for a policy `π` that does not
depend on `M'`, and with `u` the optimal value of `M'`, for a policy `π` whose value in `M'` is
`ε`-optimal. -/
theorem abs_qValue_sub_qValue_le_of_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hα : γ * a / (1 - γ) < 1) {u : 𝓢 → ℝ} (hu : Measurable u)
    (hπu : ∀ s, |M'.value γ π s - u s| ≤ ε)
    (hε : ∀ q, |∫ s, u s ∂(M.P q) - ∫ s, u s ∂(M'.P q)| ≤ a * √(Var[u; M.P q]) + b)
    (p : 𝓢 × 𝓐) :
    |M.qValue γ π p - M'.qValue γ π p| ≤
      (δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) + ((2 + a) * ε + b) / (1 - γ))) /
        (1 - γ * a / (1 - γ)) := by
  have : Nonempty (𝓢 × 𝓐) := ⟨p⟩
  have hv := measurable_value (π := π) hγ hR
  have hvB := abs_value_le (π := π) hγ hR
  have hv' := measurable_value (π := π) hγ hR'
  have hvB' := abs_value_le (π := π) hγ hR'
  have huB (s : 𝓢) : |u s| ≤ C' / (1 - γ) + ε := by
    have h₁ := abs_le.1 (hπu s)
    have h₂ := abs_le.1 (hvB' s)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hmem {f : 𝓢 → ℝ} {B' : ℝ} (hf : Measurable f) (hfB : ∀ s, |f s| ≤ B') (q : 𝓢 × 𝓐) :
      MemLp f 2 (M.P q) :=
    MemLp.of_bound hf.aestronglyMeasurable _
      (.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hfB s))
  -- the largest error `Δ` of the action values, which bounds the error of the values
  set x : 𝓢 × 𝓐 → ℝ := fun q ↦ |M.qValue γ π q - M'.qValue γ π q|
  have hxB : BddAbove (Set.range x) := ⟨C / (1 - γ) + C' / (1 - γ), Set.forall_mem_range.2
    fun q ↦ (abs_sub _ _).trans (add_le_add (abs_qValue_le hγ hR q) (abs_qValue_le hγ hR' q))⟩
  set Δ := ⨆ q, x q
  have hxΔ (q : 𝓢 × 𝓐) : x q ≤ Δ := le_ciSup hxB q
  have hvΔ (s : 𝓢) : |M'.value γ π s - M.value γ π s| ≤ Δ :=
    abs_value_sub_value_le_of_abs_qValue_sub_qValue_le hγ hR' hR fun a ↦
      (abs_sub_comm _ _).trans_le (hxΔ (s, a))
  -- pointwise, the one-step error `(P' - P) v'^π` is at most `a σ + (a Δ + (2 + a) ε + b)`, with
  -- `σ` the standard deviation of `v^π` under `P`
  have h_pt (q : 𝓢 × 𝓐) :
      |∫ s, M'.value γ π s ∂(M'.P q) - ∫ s, M'.value γ π s ∂(M.P q)| ≤
        a * √(Var[M.value γ π; M.P q]) + (a * Δ + ((2 + a) * ε + b)) := by
    have h := abs_integral_sub_integral_le_of_abs_sub_le (hmem hv' hvB' q) (hmem hu huB q)
      (integrable_of_abs_le hv' hvB' _) (integrable_of_abs_le hu huB _) ha hπu (hε q)
    have h_sd := sqrt_variance_le_sqrt_variance_add_of_abs_sub_le (hmem hv' hvB' q)
      (hmem hv hvB q) (.of_forall hvΔ)
    calc _ ≤ a * √Var[M'.value γ π; M.P q] + (2 + a) * ε + b := (abs_sub_comm _ _).trans_le h
      _ ≤ a * (√(Var[M.value γ π; M.P q]) + Δ) + (2 + a) * ε + b := by gcongr
      _ = a * √(Var[M.value γ π; M.P q]) + (a * Δ + ((2 + a) * ε + b)) := by ring
  -- every action value error is at most `K + α Δ`, by the simulation lemma and the
  -- total-variance lemma
  have h_step (q : 𝓢 × 𝓐) : x q ≤ (δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) +
      ((2 + a) * ε + b) / (1 - γ))) + γ * a / (1 - γ) * Δ := by
    simp only [x]
    rw [abs_sub_comm, qValue_sub_qValue hγ hR' hR q]
    exact (abs_integral_resolvent_add_le_of_abs_le_sqrt_variance hγ hR ha
      (fun q ↦ (abs_sub_comm _ _).trans_le (hδ q)) h_pt q).trans_eq (by ring)
  -- hence `Δ ≤ K + α Δ`, that is `Δ ≤ K / (1 - α)`
  have hΔ := ciSup_le h_step
  refine (hxΔ p).trans ?_
  rw [le_div_iff₀ (sub_pos.2 hα)]
  linarith

/-- **Variance-aware accuracy of the values of a policy** [AKY20, Lemma 10]: under the hypotheses
of `Learning.MDP.abs_qValue_sub_qValue_le_of_le_sqrt_variance`, the values of `π` in the two MDPs
differ by at most
`(δ / (1 - γ) + γ (a C √(2 / (1 - γ) ^ 3) + ((2 + a) ε + b) / (1 - γ))) / (1 - α)`. -/
theorem abs_value_sub_value_le_of_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hα : γ * a / (1 - γ) < 1) {u : 𝓢 → ℝ} (hu : Measurable u)
    (hπu : ∀ s, |M'.value γ π s - u s| ≤ ε)
    (hε : ∀ q, |∫ s, u s ∂(M.P q) - ∫ s, u s ∂(M'.P q)| ≤ a * √(Var[u; M.P q]) + b) (s : 𝓢) :
    |M.value γ π s - M'.value γ π s| ≤
      (δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) + ((2 + a) * ε + b) / (1 - γ))) /
        (1 - γ * a / (1 - γ)) :=
  abs_value_sub_value_le_of_abs_qValue_sub_qValue_le hγ hR hR' fun a ↦
    abs_qValue_sub_qValue_le_of_le_sqrt_variance hγ hR hR' hδ ha hα hu hπu hε (s, a)

end PolicyVarianceAware

section VarianceAware

variable [Nonempty 𝓢] [Nonempty 𝓐] [Countable 𝓐] {a b : ℝ}

/-- For two MDPs with mean rewards within `δ` and a one-step error of the optimal value `v*` of `M`
bounded by `a √(Var_{P' q}(v*)) + b`, the resolvent of the state-action kernel in `M'` of a
stationary policy `π` whose value in `M'` is within `D` of `v*` maps the right-hand side of the
componentwise bounds to at most `δ / (1 - γ) + γ (a C √(2 / (1 - γ) ^ 3) + (a D + b) / (1 - γ))`.
-/
private lemma abs_integral_resolvent_le_of_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C)
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hε : ∀ q, |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤
      a * √(Var[M.optValue γ; M'.P q]) + b)
    (π : Kernel 𝓢 𝓐) [IsMarkovKernel π] {D : ℝ}
    (hD : ∀ s, |M.optValue γ s - M'.value γ π s| ≤ D) (p : 𝓢 × 𝓐) :
    |∫ q, (meanReward M.R q - meanReward M'.R q +
        γ * (∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)))
        ∂(Kernel.resolvent γ (M'.saKernel π) p)| ≤
      δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) + (a * D + b) / (1 - γ)) := by
  have hv := measurable_optValue hγ hR
  have hvB := abs_optValue_le hγ hR
  have hv' := measurable_value (π := π) hγ hR'
  have hvB' := abs_value_le (π := π) hγ hR'
  -- pointwise, the one-step error `(P - P') v*` is at most `a σ + (a D + b)`, with `σ` the
  -- standard deviation of `v^π_M'` under `P'`: the standard deviations of `v*` and `v^π_M'` are
  -- within `D`
  have h_pt (q : 𝓢 × 𝓐) :
      |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤
        a * √(Var[M'.value γ π; M'.P q]) + (a * D + b) := by
    have hmem {f : 𝓢 → ℝ} (hf : Measurable f) (hfB : ∀ s, |f s| ≤ C / (1 - γ)) :
        MemLp f 2 (M'.P q) :=
      MemLp.of_bound hf.aestronglyMeasurable _
        (.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hfB s))
    have h_sd := sqrt_variance_le_sqrt_variance_add_of_abs_sub_le (hmem hv hvB) (hmem hv' hvB')
      (.of_forall hD)
    calc _ ≤ a * √(Var[M.optValue γ; M'.P q]) + b := hε q
      _ ≤ a * (√(Var[M'.value γ π; M'.P q]) + D) + b := by gcongr
      _ = a * √(Var[M'.value γ π; M'.P q]) + (a * D + b) := by ring
  exact abs_integral_resolvent_add_le_of_abs_le_sqrt_variance hγ hR' ha hδ h_pt p

/-- For two MDPs with rewards bounded by `C`, mean rewards within `δ` and `γ < 1`, if the one-step
predictions of the optimal value `v*` of `M` differ by at most `ε` and a stationary policy `π`
satisfies `v* - ε₀ ≤ T_π v*`, where `T_π` is its evaluation operator in `M`, then the value of `π`
in `M'` is within `(δ + γ ε + ε₀) / (1 - γ)` of `v*`. -/
private lemma abs_optValue_sub_value_le_of_sub_le_bellmanEval (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C)
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ)
    (hε : ∀ q, |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤ ε) {ε₀ : ℝ}
    (hπ : ∀ s, M.optValue γ s - ε₀ ≤ M.bellmanEval γ π (M.optValue γ) s) (s : 𝓢) :
    |M.optValue γ s - M'.value γ π s| ≤ (δ + γ * ε + ε₀) / (1 - γ) := by
  have hv := measurable_optValue hγ hR
  have hvB := abs_optValue_le hγ hR
  rw [abs_sub_comm]
  refine abs_value_sub_le hγ hR' hv hvB (fun s ↦ (abs_sub_le _ (M.bellmanEval γ π (M.optValue γ) s)
    _).trans (add_le_add ?_ ?_)) s
  · rw [abs_sub_comm, bellmanEval_def, bellmanEval_def, ← integral_sub
      (integrable_lookahead_prodMk_left hR hv hvB s _)
      (integrable_lookahead_prodMk_left hR' hv hvB s _)]
    exact abs_integral_le_of_abs_le fun a ↦ abs_lookahead_sub_lookahead_le hδ hε (s, a)
  · exact abs_sub_le_iff.2 ⟨by linarith [hπ s, bellmanEval_optValue_le (π := π) hγ hR s],
      by linarith [hπ s]⟩

/-- The variance-aware bound of
`Learning.MDP.abs_optQValue_sub_optQValue_le_of_le_sqrt_variance`, up to an error
`γ (a / (1 - γ) + 1) / (1 - γ) ε₀` for every `ε₀ > 0`. -/
private lemma abs_optQValue_sub_optQValue_le_add_of_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C)
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hε : ∀ q, |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤
      a * √(Var[M.optValue γ; M'.P q]) + b) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (p : 𝓢 × 𝓐) :
    |M.optQValue γ p - M'.optQValue γ p| ≤ δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) +
      (a * (δ / (1 - γ) + γ * (a * (C / (1 - γ)) + b) / (1 - γ)) + b) / (1 - γ)) +
      γ * (a / (1 - γ) + 1) / (1 - γ) * ε₀ := by
  have hv := measurable_optValue hγ hR
  have hvB := abs_optValue_le hγ hR
  have hB : 0 ≤ C / (1 - γ) := (abs_nonneg _).trans (hvB (Classical.arbitrary 𝓢))
  -- the uniform bound on the one-step error, from `√(Var_{P' q}(v*)) ≤ C / (1 - γ)`
  have hε' (q : 𝓢 × 𝓐) : |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤
      a * (C / (1 - γ)) + b := by
    refine (hε q).trans ?_
    gcongr
    exact sqrt_variance_le_of_abs_le hv.aemeasurable hB (.of_forall hvB)
  -- policies `π` and `π'`, nearly greedy for the optimal values of `M` and of `M'`
  obtain ⟨π, _, hπ⟩ := exists_sub_le_bellmanEval_optValue hγ hR hε₀
  obtain ⟨π', _, hπ'⟩ := exists_sub_le_bellmanEval_optValue hγ hR' hε₀
  -- their values in `M'` are within `D` of `v*`
  set D := (δ + γ * (a * (C / (1 - γ)) + b) + ε₀) / (1 - γ) with hD_def
  have hD := abs_optValue_sub_value_le_of_sub_le_bellmanEval hγ hR hR' hδ hε' hπ
  have hD' (s : 𝓢) : |M.optValue γ s - M'.value γ π' s| ≤ D := by
    refine (abs_sub_le _ (M'.optValue γ s) _).trans ((add_le_add
      (abs_optValue_sub_optValue_le hγ hR hR' hδ hε' s) ?_).trans_eq
      (by rw [hD_def, add_div, add_div]))
    rw [abs_of_nonneg (sub_nonneg.2 (value_le_optValue hγ hR' s)), sub_le_comm]
    exact sub_div_le_value_of_sub_le_bellmanEval hγ hR' (measurable_optValue hγ hR')
      (abs_optValue_le hγ hR') hπ' s
  have h₁ := abs_le.1 (abs_integral_resolvent_le_of_le_sqrt_variance hγ hR hR' hδ ha hε π hD p)
  have h₂ := abs_le.1 (abs_integral_resolvent_le_of_le_sqrt_variance hγ hR hR' hδ ha hε π' hD' p)
  have h₃ := optQValue_sub_optQValue_le_of_sub_le_bellmanEval hγ hR hR' hπ p
  have h₄ := le_optQValue_sub_optQValue_of_sub_le_bellmanEval hγ hR hR' hπ' p
  refine (abs_le.2 ⟨by linarith [h₂.1], by linarith [h₁.2]⟩ :
    _ ≤ δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) + (a * D + b) / (1 - γ)) +
      γ * ε₀ / (1 - γ)).trans_eq ?_
  rw [hD_def]
  ring

/-- **Variance-aware accuracy of the optimal action values** [AJKS, §2.4], with a reward error: for
two MDPs `M` and `M'` with countably many actions, mean rewards within `δ`, rewards bounded by `C`
and `γ < 1`, if the one-step predictions of the optimal value `v*` of `M` satisfy, for some
`a ≥ 0` and `b`, the Bernstein-type bound `|∫ v* dP q - ∫ v* dP' q| ≤ a √(Var_{P' q}(v*)) + b` at
every pair `q`, then the optimal action values satisfy
`|Q*_M - Q*_M'| ≤ δ / (1 - γ) + γ (a C √(2 / (1 - γ) ^ 3) + (a D + b) / (1 - γ))`, with
`D = δ / (1 - γ) + γ (a C / (1 - γ) + b) / (1 - γ)`. For a small `a`, the leading term
`γ a C √(2 / (1 - γ) ^ 3)` is smaller by the factor `√(1 - γ)` than the bound
`γ a C / (1 - γ) ^ 2` obtained from the uniform bound `√(Var_{P' q}(v*)) ≤ C / (1 - γ)`. -/
theorem abs_optQValue_sub_optQValue_le_of_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C)
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hε : ∀ q, |∫ s, M.optValue γ s ∂(M.P q) - ∫ s, M.optValue γ s ∂(M'.P q)| ≤
      a * √(Var[M.optValue γ; M'.P q]) + b) (p : 𝓢 × 𝓐) :
    |M.optQValue γ p - M'.optQValue γ p| ≤ δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) +
      (a * (δ / (1 - γ) + γ * (a * (C / (1 - γ)) + b) / (1 - γ)) + b) / (1 - γ)) := by
  have h1γ : (0 : ℝ) < 1 - γ := sub_pos.2 (NNReal.coe_lt_one.2 hγ)
  set K := γ * (a / (1 - γ) + 1) / (1 - γ)
  have hK : 0 < K + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦
    (abs_optQValue_sub_optQValue_le_add_of_le_sqrt_variance hγ hR hR' hδ ha hε (div_pos hη hK)
      p).trans (add_le_add_right ?_ _)
  -- `K (η / (K + 1)) ≤ η`
  rw [mul_div_assoc', div_le_iff₀ hK]
  linarith

/-- The common bound of `Learning.MDP.optQValue_sub_qValue_le_of_le_sqrt_variance` and
`Learning.MDP.optValue_sub_value_le_of_le_sqrt_variance`: the action values and the values of
`π` and of an optimal policy `π'` of `M` are accurate in `M'`. -/
private lemma abs_qValue_sub_qValue_add_abs_qValue_sub_qValue_le (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hα : γ * a / (1 - γ) < 1) {π' : Kernel 𝓢 𝓐} [IsMarkovKernel π']
    (hε' : ∀ q, |∫ s, M'.value γ π' s ∂(M.P q) - ∫ s, M'.value γ π' s ∂(M'.P q)| ≤
      a * √(Var[M'.value γ π'; M.P q]) + b)
    (hε : ∀ q, |∫ s, M'.optValue γ s ∂(M.P q) - ∫ s, M'.optValue γ s ∂(M'.P q)| ≤
      a * √(Var[M'.optValue γ; M.P q]) + b)
    (hπ : ∀ s, |M'.value γ π s - M'.optValue γ s| ≤ ε) :
    (∀ p, |M.qValue γ π' p - M'.qValue γ π' p| + |M'.qValue γ π p - M.qValue γ π p| ≤
      (2 * δ / (1 - γ) + 2 * γ * (a * C * √(2 / (1 - γ) ^ 3) + b / (1 - γ)) +
        γ * (2 + a) * ε / (1 - γ)) /
        (1 - γ * a / (1 - γ))) ∧
    ∀ s, |M.value γ π' s - M'.value γ π' s| + |M'.value γ π s - M.value γ π s| ≤
      (2 * δ / (1 - γ) + 2 * γ * (a * C * √(2 / (1 - γ) ^ 3) + b / (1 - γ)) +
        γ * (2 + a) * ε / (1 - γ)) /
        (1 - γ * a / (1 - γ)) := by
  have hv' := measurable_value (π := π') hγ hR'
  have h₀ (s : 𝓢) : |M'.value γ π' s - M'.value γ π' s| ≤ 0 := by simp
  have hu := measurable_optValue hγ hR'
  have he : (δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) + ((2 + a) * 0 + b) / (1 - γ))) /
        (1 - γ * a / (1 - γ)) +
      (δ / (1 - γ) + γ * (a * C * √(2 / (1 - γ) ^ 3) + ((2 + a) * ε + b) / (1 - γ))) /
        (1 - γ * a / (1 - γ)) =
      (2 * δ / (1 - γ) + 2 * γ * (a * C * √(2 / (1 - γ) ^ 3) + b / (1 - γ)) +
        γ * (2 + a) * ε / (1 - γ)) /
        (1 - γ * a / (1 - γ)) := by
    ring
  refine ⟨fun p ↦ ?_, fun s ↦ ?_⟩
  · rw [abs_sub_comm (M'.qValue γ π p), ← he]
    exact add_le_add
      (abs_qValue_sub_qValue_le_of_le_sqrt_variance hγ hR hR' hδ ha hα hv' h₀ hε' p)
      (abs_qValue_sub_qValue_le_of_le_sqrt_variance hγ hR hR' hδ ha hα hu hπ hε p)
  · rw [abs_sub_comm (M'.value γ π s), ← he]
    exact add_le_add
      (abs_value_sub_value_le_of_le_sqrt_variance hγ hR hR' hδ ha hα hv' h₀ hε' s)
      (abs_value_sub_value_le_of_le_sqrt_variance hγ hR hR' hδ ha hα hu hπ hε s)

/-- **Accuracy of the action values of a near-optimal policy of a model** [AKY20, Lemmas 2 and
10], with a reward error: for two MDPs `M` and `M'` with countably many actions, mean rewards within
`δ`, bounded rewards, rewards of `M` bounded by `C` and `γ < 1`, let `π'` be an optimal stationary
policy of `M`, and assume that the values `v'^π'` of `π'` and `v'*` of `M'` satisfy the
Bernstein-type bounds `|∫ v dP q - ∫ v dP' q| ≤ a √(Var_{P q}(v)) + b` at every pair `q`, with the
variance under the transitions `P` of `M`. If `α = γ a / (1 - γ) < 1`, every stationary policy
`π` whose value in `M'` is within `ε` of `v'*` has action values in `M` at least
`Q*_M - (2 δ / (1 - γ) + 2 γ (a C √(2 / (1 - γ) ^ 3) + b / (1 - γ)) + γ (2 + a) ε / (1 - γ)) /
(1 - α) - γ ε`. -/
theorem optQValue_sub_qValue_le_of_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hα : γ * a / (1 - γ) < 1) {π' : Kernel 𝓢 𝓐} [IsMarkovKernel π']
    (hπ' : M.value γ π' = M.optValue γ)
    (hε' : ∀ q, |∫ s, M'.value γ π' s ∂(M.P q) - ∫ s, M'.value γ π' s ∂(M'.P q)| ≤
      a * √(Var[M'.value γ π'; M.P q]) + b)
    (hε : ∀ q, |∫ s, M'.optValue γ s ∂(M.P q) - ∫ s, M'.optValue γ s ∂(M'.P q)| ≤
      a * √(Var[M'.optValue γ; M.P q]) + b)
    (hπ : ∀ s, |M'.value γ π s - M'.optValue γ s| ≤ ε) (p : 𝓢 × 𝓐) :
    M.optQValue γ p - M.qValue γ π p ≤
      (2 * δ / (1 - γ) + 2 * γ * (a * C * √(2 / (1 - γ) ^ 3) + b / (1 - γ)) +
        γ * (2 + a) * ε / (1 - γ)) /
        (1 - γ * a / (1 - γ)) + γ * ε := by
  have h := (abs_qValue_sub_qValue_add_abs_qValue_sub_qValue_le hγ hR hR' hδ ha hα hε' hε hπ).1 p
  -- `π'` is suboptimal in `M'`
  have h₁ := qValue_le_optQValue (π := π') hγ hR' p
  -- the action values of `π` in `M'` are `γ ε`-optimal
  have h₂ := optQValue_sub_qValue_le_of_optValue_sub_value_le hγ hR'
    (fun s ↦ (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hπ s))) p
  rw [← qValue_eq_optQValue hπ']
  linarith [le_abs_self (M.qValue γ π' p - M'.qValue γ π' p),
    le_abs_self (M'.qValue γ π p - M.qValue γ π p)]

/-- **Accuracy of the values of a near-optimal policy of a model** [AKY20, Lemmas 2 and 10]:
under the hypotheses of `Learning.MDP.optQValue_sub_qValue_le_of_le_sqrt_variance`, every
stationary policy `π` whose value in `M'` is within `ε` of `v'*` has values in `M` at least
`v*_M - (2 δ / (1 - γ) + 2 γ (a C √(2 / (1 - γ) ^ 3) + b / (1 - γ)) + γ (2 + a) ε / (1 - γ)) /
(1 - α) - ε`. -/
theorem optValue_sub_value_le_of_le_sqrt_variance (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hR' : ∀ p, ∀ᵐ x ∂(M'.R p), |x| ≤ C')
    (hδ : ∀ q, |meanReward M.R q - meanReward M'.R q| ≤ δ) (ha : 0 ≤ a)
    (hα : γ * a / (1 - γ) < 1) {π' : Kernel 𝓢 𝓐} [IsMarkovKernel π']
    (hπ' : M.value γ π' = M.optValue γ)
    (hε' : ∀ q, |∫ s, M'.value γ π' s ∂(M.P q) - ∫ s, M'.value γ π' s ∂(M'.P q)| ≤
      a * √(Var[M'.value γ π'; M.P q]) + b)
    (hε : ∀ q, |∫ s, M'.optValue γ s ∂(M.P q) - ∫ s, M'.optValue γ s ∂(M'.P q)| ≤
      a * √(Var[M'.optValue γ; M.P q]) + b)
    (hπ : ∀ s, |M'.value γ π s - M'.optValue γ s| ≤ ε) (s : 𝓢) :
    M.optValue γ s - M.value γ π s ≤
      (2 * δ / (1 - γ) + 2 * γ * (a * C * √(2 / (1 - γ) ^ 3) + b / (1 - γ)) +
        γ * (2 + a) * ε / (1 - γ)) /
        (1 - γ * a / (1 - γ)) + ε := by
  have h := (abs_qValue_sub_qValue_add_abs_qValue_sub_qValue_le hγ hR hR' hδ ha hα hε' hε hπ).2 s
  have h₁ := value_le_optValue (π := π') hγ hR' s
  rw [← hπ']
  linarith [le_abs_self (M.value γ π' s - M'.value γ π' s),
    le_abs_self (M'.value γ π s - M.value γ π s), neg_le_of_abs_le (hπ s)]

end VarianceAware

end Learning.MDP
