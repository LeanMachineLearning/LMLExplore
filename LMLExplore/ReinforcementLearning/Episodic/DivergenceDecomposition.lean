/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Episodic.EpisodeEnv
public import LMLExplore.ReinforcementLearning.EmpiricalTransitions
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.SequentialLearning.Wald
import LeanMachineLearning.SequentialLearning.DivergenceDecomposition
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The divergence decomposition of runs of episodes

One algorithm plays `K` episodes in two episodic MDPs `M` and `M'` with the same horizon `H` and
the same initial law `μ`, through the episode-level environments `M.statesEnv H μ` and
`M'.statesEnv H μ`: at each episode it chooses an `H`-step policy from the previous episodes and
observes the state sequence of the episode. The relative entropy between the laws of the
histories of the `K` episodes in the two MDPs is

`KL = ∑_{h < H} ∑_{(s, a)} E_M[N^K_h(s, a)] KL(P_h(s, a) ‖ P'_h(s, a))`,

where `N^K_h(s, a)` is the number of episodes `k < K` whose step `h` visits the state-action pair
`(s, a)`, the `pullCount` of the process `k ↦ stepPair (X k) (Y k) h` of the policies `X k` and
state sequences `Y k` of the episodes. The rewards play no role: in `statesEnv` they are known to
the learner and are not part of the observations.

This is the change of measure behind the minimax lower bounds of episodic reinforcement learning:
the case of a fixed number of episodes of [DMKV21, Lemma 5], which is stated at a stopping time.
It combines the divergence decomposition of stationary bandits, the policies being the arms (LML's
`IsAlgEnvSeq.klDiv_map_history_bandit`), with the chain rule within an episode
(`EpisodicMDP.klDiv_statesKernel_eq_sum`), and regroups the visits of the steps by their
state-action pairs.

## Main statements

* `Learning.MDP.Episodic.EpisodicMDP.klDiv_map_history_statesEnv_eq_sum_tsum`: the decomposition
  for the histories of the first `K` episodes.

## References

* [DMKV21] O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning
  in finite MDPs: minimax lower bounds revisited*, ALT 2021, arXiv:2010.03531.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Finset
open scoped ENNReal

namespace Learning.MDP.Episodic.EpisodicMDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  [Nonempty 𝓢] [Finite 𝓢] [Countable 𝓐] [MeasurableSingletonClass 𝓢]
  [MeasurableSingletonClass 𝓐] [Nonempty 𝓐]
  {M M' : EpisodicMDP 𝓢 𝓐} {H : ℕ} {μ : Measure 𝓢} [IsProbabilityMeasure μ]
  {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → Policy 𝓢 𝓐 H} {Y : ℕ → Ω → Fin (H + 1) → 𝓢}
  {O' : ℕ → Ω' → Unit} {X' : ℕ → Ω' → Policy 𝓢 𝓐 H} {Y' : ℕ → Ω' → Fin (H + 1) → 𝓢}
  {alg : Algorithm Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}

/-- In a run of `M.statesEnv H μ`, the expected relative entropy between the episode laws of the
policy of the episode `t` under `M` and `M'` is the sum over the steps `h` of the expected
relative entropy between `P_h` and `P'_h` at the state-action pair visited at the step `h` of the
episode `t`. -/
private lemma lintegral_klDiv_statesKernel_eq_sum
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P) (M' : EpisodicMDP 𝓢 𝓐) (t : ℕ) :
    ∫⁻ ω, klDiv (M.statesKernel H μ (X t ω)) (M'.statesKernel H μ (X t ω)) ∂P =
      ∑ h : Fin H, ∫⁻ ω, klDiv (M.trans h (stepPair (X t ω) (Y t ω) h))
        (M'.trans h (stepPair (X t ω) (Y t ω) h)) ∂P := by
  have hf (h : Fin H) : Measurable fun q : Policy 𝓢 𝓐 H × (Fin (H + 1) → 𝓢) ↦
      klDiv (M.trans h (stepPair q.1 q.2 h)) (M'.trans h (stepPair q.1 q.2 h)) :=
    (Kernel.measurable_klDiv _ _).comp (measurable_stepPair h)
  simp_rw [klDiv_statesKernel_eq_sum, ← stepPair_def]
  rw [lintegral_finsetSum _ fun h _ ↦ ?_]
  · refine sum_congr rfl fun h _ ↦ ?_
    exact ((hasCondDistrib_feedback_statesEnv hr t).lintegral_comp_prodMk_eq_lintegral_lintegral
      (hf h)).symm
  · -- a function of the policy, which ranges over a countable type
    exact (measurable_of_countable fun π : Policy 𝓢 𝓐 H ↦ ∫⁻ τ,
      klDiv (M.trans h (stepPair π τ h)) (M'.trans h (stepPair π τ h)) ∂(M.statesKernel H μ π)).comp
      (hr.measurable_action t)

variable [DecidableEq 𝓢] [DecidableEq 𝓐]

/-- **Divergence decomposition for runs of episodes**, the case of a fixed number of episodes of
[DMKV21, Lemma 5]: for one algorithm run in the episode-level environments of two episodic MDPs
`M` and `M'` with the same horizon `H` and the same initial law `μ`, a finite state space and a
countable action space, the relative entropy between the laws of the histories of the first `K`
episodes is `∑_{h < H} ∑_{(s, a)} E_M[N^K_h(s, a)] KL(P_h(s, a) ‖ P'_h(s, a))`, where
`N^K_h(s, a)` is the number of episodes `k < K` whose step `h` visits `(s, a)`. -/
theorem klDiv_map_history_statesEnv_eq_sum_tsum
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P)
    (hr' : IsAlgEnvSeq O' X' Y' alg (M'.statesEnv H μ) P') (K : ℕ) :
    klDiv (P.map (history O X Y K)) (P'.map (history O' X' Y' K)) =
      ∑ h : Fin H, ∑' p : 𝓢 × 𝓐,
        (∫⁻ ω, (pullCount (fun k ω ↦ stepPair (X k ω) (Y k ω) h) p K ω : ℝ≥0∞) ∂P) *
          klDiv (M.trans h p) (M'.trans h p) := by
  have hA (h : Fin H) (k : ℕ) : Measurable fun ω ↦ stepPair (X k ω) (Y k ω) h :=
    (measurable_stepPair h).comp ((hr.measurable_action k).prodMk (hr.measurable_feedback k))
  have hround := lintegral_klDiv_statesKernel_eq_sum hr M'
  -- the decomposition of stationary bandits, the arms being the policies
  rw [statesEnv_def] at hr hr'
  rw [hr.klDiv_map_history_bandit hr' K]
  -- the chain rule within each episode, then the regrouping of the episodes by the
  -- state-action pairs of each step
  simp_rw [hround]
  rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [LMLExplore.tsum_lintegral_pullCount_mul (hA h) measurable_const
    (fun p ↦ klDiv (M.trans h p) (M'.trans h p))]
  exact (lintegral_finsetSum _ fun k _ ↦ (Kernel.measurable_klDiv _ _).comp (hA h k)).symm

end Learning.MDP.Episodic.EpisodicMDP
