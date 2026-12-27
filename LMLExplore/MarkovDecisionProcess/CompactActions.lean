/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.BackwardInduction
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import LMLExplore.MarkovDecisionProcess.ValueIteration.Basic
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Optimal policies for compact action sets

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards, mean reward `r` and transition kernel `P`, and
write `T` for the Bellman optimality operator `M.bellman γ`. With infinitely many actions, the
supremum `T v s = ⨆ a, (r (s, a) + γ * ∫ v dP (s, a))` need not be attained, and there may be no
optimal policy. This file proves that optimal policies exist when the action set is compact and the
model is regular enough in the action, in two settings.

* **Countably many states.** For every state `s`, the reward `r (s, ·)` is upper semicontinuous and
  the transition probabilities `a ↦ P (s, a) {s'}` are lower semicontinuous. The probabilities out
  of `(s, a)` sum to `1`, so they are then continuous, and `a ↦ ∫ v dP (s, a)` is continuous for
  every bounded `v`. The lookahead is therefore upper semicontinuous in the action and attains its
  maximum. Every policy is measurable.
* **Continuous models.** The states form a topological space, `r` is continuous and `P` is weakly
  continuous (Feller). Then `T` preserves bounded continuous functions, and for a compact Polish
  action set a measurable policy maximizing the lookahead exists by measurable selection.

In both settings the iterates `T^[n] 0` are measurable, so for `γ < 1` they converge uniformly to a
bounded measurable solution of the optimality equation (`Learning.MDP.exists_bellman_eq`). A
measurable policy is greedy for this solution, which is therefore the optimal value
`M.optValue γ`, and the policy is optimal among all history-dependent policies.

## Main statements

* `Learning.MDP.exists_isApproxGreedy_zero`: a lookahead which is upper semicontinuous in an action
  from a compact set has a greedy policy.
* With countably many states:
  * `Learning.MDP.upperSemicontinuous_lookahead`: the lookahead of a bounded function is upper
    semicontinuous in the action;
  * `Learning.MDP.exists_isGreatest_runReturn_markov`: in finite horizon, the maxima in the backward
    induction are attained, and a Markov deterministic policy is optimal from every initial law
    [P, Proposition 4.4.3 (c)];
  * `Learning.MDP.bellman_optValue_of_lowerSemicontinuous`: for `γ < 1`, the optimal value solves
    the optimality equation;
  * `Learning.MDP.exists_value_eq_optValue_of_lowerSemicontinuous`: for `γ < 1`, a deterministic
    stationary policy is optimal from every initial law [P, Theorem 6.2.10 (c)].
* For continuous models:
  * `Learning.MDP.continuous_lookahead`, `Learning.MDP.continuous_bellman`,
    `Learning.MDP.continuous_bellman_iterate`: the lookahead of a bounded continuous function, its
    image by the optimality operator and its iterates are continuous;
  * `Learning.MDP.exists_measurable_isApproxGreedy_zero`: a continuous lookahead has a measurable
    greedy policy;
  * `Learning.MDP.continuous_optValue`, `Learning.MDP.bellman_optValue_of_continuous`: for `γ < 1`,
    the optimal value is continuous and solves the optimality equation;
  * `Learning.MDP.exists_value_eq_optValue_of_continuous`: for `γ < 1`, a measurable deterministic
    stationary policy is optimal from every initial law.

## Implementation notes

The topology and the σ-algebra of the actions are unrelated in the results for countably many
states, where the topology only serves to maximize the lookahead.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], Proposition 4.4.3 and Theorem 6.2.10
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Learning LMLExplore
open scoped NNReal BoundedContinuousFunction

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {C B : ℝ} {u v : 𝓢 → ℝ} [TopologicalSpace 𝓐]

/-- If the action set is compact and the lookahead of `v` is upper semicontinuous in the action at
every state, then some deterministic policy is greedy for `v`. -/
theorem exists_isApproxGreedy_zero [CompactSpace 𝓐] [Nonempty 𝓐]
    (h : ∀ s, UpperSemicontinuous fun a ↦ M.lookahead γ v (s, a)) :
    ∃ d : 𝓢 → 𝓐, M.IsApproxGreedy γ 0 v d := by
  choose d _ hd using fun s ↦
    ((h s).upperSemicontinuousOn univ).exists_isMaxOn univ_nonempty isCompact_univ
  refine ⟨d, (isApproxGreedy_def M γ _ _ _).2 fun s ↦ ?_⟩
  rw [sub_zero, bellman_def]
  exact ciSup_le fun a ↦ hd s (mem_univ a)

/-! ### Countably many states -/

section CountableStates

variable [Countable 𝓢] [MeasurableSingletonClass 𝓢]

/-- With countably many states, if the mean reward at `s` is upper semicontinuous in the action and
the transition probabilities out of `s` are lower semicontinuous in the action, then the lookahead
at `s` of a bounded function is upper semicontinuous in the action. -/
theorem upperSemicontinuous_lookahead {s : 𝓢}
    (hr : UpperSemicontinuous fun a ↦ meanReward M.R (s, a))
    (hP : ∀ s', LowerSemicontinuous fun a ↦ M.P (s, a) {s'}) (hvB : ∀ s, |v s| ≤ B) :
    UpperSemicontinuous fun a ↦ M.lookahead γ v (s, a) := by
  have hint : Continuous fun a ↦ ∫ s', v s' ∂(M.P (s, a)) := continuous_iff_continuousAt.2 fun a ↦
    tendsto_integral_of_tendsto_measure
      (fun t _ ↦ (continuous_measure_of_lowerSemicontinuous_singleton hP t).tendsto a)
      (measurable_of_countable v) (.of_forall fun _ ↦ .of_forall hvB)
  simp_rw [lookahead_def]
  exact hr.add (hint.const_mul _).upperSemicontinuous

variable [CompactSpace 𝓐] [Nonempty 𝓐] [Nonempty 𝓢]

/-- **Finite horizon with compact action sets** [P, Proposition 4.4.3 (c)]: with countably many
states, a compact action set, bounded rewards, mean rewards upper semicontinuous in the action and
transition probabilities lower semicontinuous in the action, let `u` be a bounded terminal value and
`T` the Bellman optimality operator. There are policies `d n` such that, for `n < N`, `d n` attains
the suprema defining `T (T^[N - n - 1] u)`, and from every probability measure `μ`, the Markov
deterministic policy playing `d n` at round `n` has the largest `N`-step return of all algorithms,
`∫ T^[N] u dμ`. -/
theorem exists_isGreatest_runReturn_markov (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : ∀ s, UpperSemicontinuous fun a ↦ meanReward M.R (s, a))
    (hP : ∀ s s', LowerSemicontinuous fun a ↦ M.P (s, a) {s'}) (huB : ∀ s, |u s| ≤ B) (N : ℕ) :
    ∃ d : ℕ → 𝓢 → 𝓐,
      (∀ n < N, ∀ s, M.lookahead γ ((M.bellman γ)^[N - n - 1] u) (s, d n s) =
        M.bellman γ ((M.bellman γ)^[N - n - 1] u) s) ∧
      ∀ μ : Measure 𝓢, IsProbabilityMeasure μ →
        M.runReturn γ N u (Algorithm.markov fun n ↦
          Kernel.deterministic (d n) (measurable_of_countable _)) μ =
            ∫ s, (M.bellman γ)^[N] u s ∂μ ∧
        IsGreatest (range fun alg : Algorithm 𝓢 𝓐 ℝ ↦ M.runReturn γ N u alg μ)
          (∫ s, (M.bellman γ)^[N] u s ∂μ) := by
  choose K hK using exists_abs_bellman_iterate_le (M := M) (γ := γ) hR huB
  have hm (n : ℕ) : Measurable ((M.bellman γ)^[n] u) := measurable_of_countable _
  choose d hd using fun n ↦ exists_isApproxGreedy_zero (M := M) (γ := γ)
    fun s ↦ upperSemicontinuous_lookahead (hr s) (hP s) (hK (N - n - 1))
  refine ⟨d, fun n _ ↦ (isApproxGreedy_zero_iff (bddAbove_range_lookahead hR (hK _))).1 (hd n),
    fun μ _ ↦ ?_⟩
  have hret := runReturn_markov_of_isApproxGreedy (μ := μ) (N := N) hR hm huB
    (fun n ↦ measurable_of_countable (d n)) fun n _ ↦ hd n
  exact ⟨hret, ⟨_, hret⟩, forall_mem_range.2 (runReturn_le_integral_bellman_iterate hR hm huB)⟩

/-- **The optimality equation with compact action sets**: with countably many states, a compact
action set, bounded rewards, mean rewards upper semicontinuous in the action, transition
probabilities lower semicontinuous in the action and `γ < 1`, the optimal value is a fixed point of
the Bellman optimality operator. -/
theorem bellman_optValue_of_lowerSemicontinuous (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : ∀ s, UpperSemicontinuous fun a ↦ meanReward M.R (s, a))
    (hP : ∀ s s', LowerSemicontinuous fun a ↦ M.P (s, a) {s'}) :
    M.bellman γ (M.optValue γ) = M.optValue γ := by
  obtain ⟨u, hu, huB, hTu, -⟩ :=
    exists_bellman_eq (M := M) hγ hR fun _ ↦ measurable_of_countable _
  obtain ⟨d, hd⟩ := exists_isApproxGreedy_zero (M := M) (γ := γ)
    fun s ↦ upperSemicontinuous_lookahead (hr s) (hP s) huB
  rwa [← eq_optValue_of_isApproxGreedy hγ hR hu huB hTu (measurable_of_countable d) hd]

/-- **Existence of an optimal policy with compact action sets** [P, Theorem 6.2.10 (c)]: with
countably many states, a compact action set, bounded rewards, mean rewards upper semicontinuous in
the action, transition probabilities lower semicontinuous in the action and `γ < 1`, there is a
deterministic stationary policy whose value is the optimal value, and whose runs from every
probability measure `μ` have the largest discounted value of all algorithms. -/
theorem exists_value_eq_optValue_of_lowerSemicontinuous (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : ∀ s, UpperSemicontinuous fun a ↦ meanReward M.R (s, a))
    (hP : ∀ s s', LowerSemicontinuous fun a ↦ M.P (s, a) {s'}) :
    ∃ (d : 𝓢 → 𝓐) (hd : Measurable d), M.value γ (Kernel.deterministic d hd) = M.optValue γ ∧
      ∀ μ : Measure 𝓢, IsProbabilityMeasure μ →
        IsGreatest (range fun alg : Algorithm 𝓢 𝓐 ℝ ↦ M.runValue γ alg μ)
          (M.runValue γ (policyAlg d hd) μ) := by
  have hB := abs_optValue_le (M := M) hγ hR
  have hT := bellman_optValue_of_lowerSemicontinuous hγ hR hr hP
  have hm : Measurable (M.optValue γ) := measurable_of_countable _
  obtain ⟨d, hg⟩ := exists_isApproxGreedy_zero (M := M) (γ := γ)
    fun s ↦ upperSemicontinuous_lookahead (hr s) (hP s) hB
  have hd : Measurable d := measurable_of_countable d
  exact ⟨d, hd, (eq_value_of_isApproxGreedy hγ hR hm hB hT hd hg).symm,
    fun μ _ ↦ isGreatest_runValue_policyAlg hγ hR hm hB hT hd hg⟩

end CountableStates

/-! ### Continuous models -/

section Continuous

variable [TopologicalSpace 𝓢]

/-- If the mean reward is continuous and the transition kernel is weakly continuous, then the
lookahead of a bounded continuous function is continuous in the state and the action. -/
theorem continuous_lookahead (hr : Continuous (meanReward M.R))
    (hP : ∀ f : 𝓢 →ᵇ ℝ, Continuous fun p ↦ ∫ s', f s' ∂(M.P p)) (hv : Continuous v)
    (hvB : ∀ s, |v s| ≤ B) :
    Continuous (M.lookahead γ v) := by
  simp_rw [funext (lookahead_def M γ v)]
  exact hr.add ((hP (.ofNormedAddCommGroup v hv B hvB)).const_mul _)

/-- If the lookahead of `v` is continuous in the state and the action and the action set is compact,
then the image of `v` by the Bellman optimality operator is continuous. -/
theorem continuous_bellman [CompactSpace 𝓐] (hv : Continuous (M.lookahead γ v)) :
    Continuous (M.bellman γ v) := by
  have h := isCompact_univ.continuous_sSup (f := fun s a ↦ M.lookahead γ v (s, a)) hv
  simpa only [image_univ, sSup_range, ← bellman_def] using h

/-- With a compact action set, bounded rewards, a continuous mean reward and a weakly continuous
transition kernel, the iterates of the Bellman optimality operator at a bounded continuous function
are continuous. -/
theorem continuous_bellman_iterate [CompactSpace 𝓐] [Nonempty 𝓐]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hr : Continuous (meanReward M.R))
    (hP : ∀ f : 𝓢 →ᵇ ℝ, Continuous fun p ↦ ∫ s', f s' ∂(M.P p)) (hv : Continuous v)
    (hvB : ∀ s, |v s| ≤ B) (n : ℕ) :
    Continuous ((M.bellman γ)^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    obtain ⟨K, hK⟩ := exists_abs_bellman_iterate_le (M := M) (γ := γ) hR hvB n
    rw [Function.iterate_succ_apply']
    exact continuous_bellman (continuous_lookahead hr hP ih hK)

variable [OpensMeasurableSpace 𝓢] [CompactSpace 𝓐] [Nonempty 𝓐] [PolishSpace 𝓐] [BorelSpace 𝓐]

/-- If the lookahead of `v` is continuous in the state and the action and the action set is a
compact Polish space, then some measurable deterministic policy is greedy for `v`. -/
theorem exists_measurable_isApproxGreedy_zero (hv : Continuous (M.lookahead γ v)) :
    ∃ d : 𝓢 → 𝓐, Measurable d ∧ M.IsApproxGreedy γ 0 v d := by
  obtain ⟨d, hd, hmin⟩ :=
    Continuous.exists_measurable_isMinOn (F := fun s a ↦ -M.lookahead γ v (s, a)) hv.neg fun s ↦ by
      obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (hv.neg.comp (.prodMk_right s)).continuousOn
      exact ⟨a, ha⟩
  refine ⟨d, hd, (isApproxGreedy_def M γ _ _ _).2 fun s ↦ ?_⟩
  rw [sub_zero, bellman_def]
  exact ciSup_le fun a ↦ neg_le_neg_iff.1 (hmin s (mem_univ a))

variable [Nonempty 𝓢]

/-- The optimal value of a continuous model is a continuous solution of the optimality equation. -/
private lemma continuous_optValue_and_bellman_optValue (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hr : Continuous (meanReward M.R))
    (hP : ∀ f : 𝓢 →ᵇ ℝ, Continuous fun p ↦ ∫ s', f s' ∂(M.P p)) :
    Continuous (M.optValue γ) ∧ M.bellman γ (M.optValue γ) = M.optValue γ := by
  have hT (n : ℕ) : Continuous ((M.bellman γ)^[n] 0) :=
    continuous_bellman_iterate hR hr hP continuous_zero (B := 0) (by simp) n
  obtain ⟨u, hum, huB, hTu, hlim⟩ := exists_bellman_eq (M := M) hγ hR fun n ↦ (hT n).measurable
  have hu : Continuous u := hlim.continuous (.of_forall hT)
  obtain ⟨d, hd, hg⟩ :=
    exists_measurable_isApproxGreedy_zero (continuous_lookahead (γ := γ) hr hP hu huB)
  rw [← eq_optValue_of_isApproxGreedy hγ hR hum huB hTu hd hg]
  exact ⟨hu, hTu⟩

/-- With a compact Polish action set, bounded rewards, a continuous mean reward, a weakly continuous
transition kernel and `γ < 1`, the optimal value is continuous. -/
theorem continuous_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : Continuous (meanReward M.R))
    (hP : ∀ f : 𝓢 →ᵇ ℝ, Continuous fun p ↦ ∫ s', f s' ∂(M.P p)) :
    Continuous (M.optValue γ) :=
  (continuous_optValue_and_bellman_optValue hγ hR hr hP).1

/-- **The optimality equation for continuous models**: with a compact Polish action set, bounded
rewards, a continuous mean reward, a weakly continuous transition kernel and `γ < 1`, the optimal
value is a fixed point of the Bellman optimality operator. -/
theorem bellman_optValue_of_continuous (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : Continuous (meanReward M.R))
    (hP : ∀ f : 𝓢 →ᵇ ℝ, Continuous fun p ↦ ∫ s', f s' ∂(M.P p)) :
    M.bellman γ (M.optValue γ) = M.optValue γ :=
  (continuous_optValue_and_bellman_optValue hγ hR hr hP).2

/-- **Existence of an optimal policy for continuous models**: with a compact Polish action set,
bounded rewards, a continuous mean reward, a weakly continuous transition kernel and `γ < 1`, there
is a measurable deterministic stationary policy whose value is the optimal value, and whose runs
from every probability measure `μ` have the largest discounted value of all algorithms. -/
theorem exists_value_eq_optValue_of_continuous (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : Continuous (meanReward M.R))
    (hP : ∀ f : 𝓢 →ᵇ ℝ, Continuous fun p ↦ ∫ s', f s' ∂(M.P p)) :
    ∃ (d : 𝓢 → 𝓐) (hd : Measurable d), M.value γ (Kernel.deterministic d hd) = M.optValue γ ∧
      ∀ μ : Measure 𝓢, IsProbabilityMeasure μ →
        IsGreatest (range fun alg : Algorithm 𝓢 𝓐 ℝ ↦ M.runValue γ alg μ)
          (M.runValue γ (policyAlg d hd) μ) := by
  have hB := abs_optValue_le (M := M) hγ hR
  have hc := continuous_optValue hγ hR hr hP
  have hT := bellman_optValue_of_continuous hγ hR hr hP
  obtain ⟨d, hd, hg⟩ :=
    exists_measurable_isApproxGreedy_zero (continuous_lookahead (γ := γ) hr hP hc hB)
  exact ⟨d, hd, (eq_value_of_isApproxGreedy hγ hR hc.measurable hB hT hd hg).symm,
    fun μ _ ↦ isGreatest_runValue_policyAlg hγ hR hc.measurable hB hT hd hg⟩

end Continuous

end Learning.MDP
