/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Episodic.EpisodeEnv
public import LMLExplore.ReinforcementLearning.EmpiricalTransitions

import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.Pigeonhole

/-!
# Visit counts and occupancy measures of episodes

A learner plays episodes of an episodic MDP `M` with horizon `H`, choosing an `H`-step policy `π_k`
at the start of each episode `k` from the previous ones. Let `N^k_h(s, a)` be the number of episodes
before `k` whose step `h` visits the state-action pair `(s, a)`. The regret of optimistic algorithms
is bounded by the integrals of confidence widths of order `max(1, N^k_h(s, a))^{-1/2}` against the
occupancy measures `d^{π_k}_h` of the policies played. This file bounds their sum over the episodes:
in expectation, the occupancy measure of `π_k` can be replaced by the pair that the step `h` of the
episode `k` visits, and the pigeonhole principle bounds the sum of the widths at the visited pairs.

## Main statements

In the namespace `Learning.MDP.Episodic.EpisodicMDP`:

* `integrable_integral_occupancy_inv_sqrt_max_one_pullCount`: the integrals
  `∫ max(1, N^k_h)^{-1/2} dd^{π_k}_h` are integrable, for every algorithm and environment.
* `sum_integral_occupancy_inv_sqrt_max_one_pullCount_le`: for every algorithm in
  `M.statesEnv H μ`, `∑_{k < K} E[∫ max(1, N^k_h)^{-1/2} dd^{π_k}_h] ≤ 2 √(2 S A K)`.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Chapter 7 (Lemma 7.5 and its proof, with other
  constants).
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset LMLExplore

namespace Learning.MDP.Episodic.EpisodicMDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  [MeasurableSingletonClass 𝓢] [MeasurableSingletonClass 𝓐] [Nonempty 𝓢] [Nonempty 𝓐]
  [DecidableEq 𝓢] [DecidableEq 𝓐] {M : EpisodicMDP 𝓢 𝓐} {H : ℕ} {μ : Measure 𝓢}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → Policy 𝓢 𝓐 H} {Y : ℕ → Ω → Fin (H + 1) → 𝓢}
  {alg : Algorithm Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}

/-- The width `max(1, N^k_h(p))^{-1/2}` as a function of the history of the first `k` episodes. -/
private noncomputable def histWidth (h : Fin H) {k : ℕ}
    (x : Hist Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢) k) (p : 𝓢 × 𝓐) : ℝ :=
  (√(max 1 (pullCount (fun i x ↦ stepPair (Hist.actionSeq x i) (Hist.feedbackSeq x i) h) p k x :
    ℝ)))⁻¹

omit [MeasurableSingletonClass 𝓢] [MeasurableSingletonClass 𝓐] mΩ in
private lemma histWidth_history (h : Fin H) (k : ℕ) (ω : Ω) (p : 𝓢 × 𝓐) :
    histWidth h (history O X Y k ω) p =
      (√(max 1 (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹ := by
  rw [histWidth, pullCount_congr_of_forall_lt fun i hi ↦ ?_]
  rw [actionSeq_history_of_lt O X Y hi, feedbackSeq_history_of_lt O X Y hi]

omit [MeasurableSingletonClass 𝓢] [MeasurableSingletonClass 𝓐] in
private lemma abs_histWidth_le (h : Fin H) {k : ℕ}
    (x : Hist Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢) k) (p : 𝓢 × 𝓐) : |histWidth h x p| ≤ 1 := by
  rw [histWidth, abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (le_max_left _ _))

/-- In a run of any algorithm whose actions are `H`-step policies and whose feedbacks are state
sequences, let `N^k_h(p)` be the number of episodes before `k` whose step `h` visits `p`. The
integral of `max(1, N^k_h)^{-1/2}` against the occupancy measure in `M` at the step `h` of the
policy of the episode `k` is integrable. -/
lemma integrable_integral_occupancy_inv_sqrt_max_one_pullCount [Finite 𝓢] [Countable 𝓐]
    [IsFiniteMeasure P] [IsProbabilityMeasure μ]
    {env : Environment Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}
    (hr : IsAlgEnvSeq O X Y alg env P) (k : ℕ) (h : Fin H) :
    Integrable (fun ω ↦ ∫ p, (√(max 1
        (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹
      ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h)) P := by
  simpa only [histWidth_history] using
    integrable_integral_occupancy_history (M := M) (μ := μ) hr k h (abs_histWidth_le h)

/-- In a run of any algorithm whose actions are `H`-step policies and whose feedbacks are state
sequences, the width `max(1, N^k_h)^{-1/2}` at the pair visited by the step `h` of the episode `k`
is integrable. -/
private lemma integrable_inv_sqrt_max_one_pullCount_stepPair [Finite 𝓢] [Countable 𝓐]
    [IsFiniteMeasure P] {env : Environment Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}
    (hr : IsAlgEnvSeq O X Y alg env P) (k : ℕ) (h : Fin H) :
    Integrable (fun ω ↦ (√(max 1 (pullCount
      (fun i ω ↦ stepPair (X i ω) (Y i ω) h) (stepPair (X k ω) (Y k ω) h) k ω : ℝ)))⁻¹) P := by
  have h_pair : Measurable fun ω ↦ stepPair (X k ω) (Y k ω) h :=
    (measurable_stepPair h).comp ((hr.measurable_action k).prodMk (hr.measurable_feedback k))
  have h_width := (measurable_of_countable fun z : Hist Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢) k ×
    (𝓢 × 𝓐) ↦ histWidth h z.1 z.2).comp ((hr.measurable_history k).prodMk h_pair)
  simpa only [Function.comp_def, histWidth_history] using
    integrable_of_abs_le h_width (fun ω ↦ abs_histWidth_le h _ _) P

/-- **Sum of the widths along the occupancy measures**: in a run of any algorithm in
`M.statesEnv H μ`, let `N^k_h(p)` be the number of episodes before `k` whose step `h` visits `p`.
The sum over the episodes `k < K` of the expected integral of `max(1, N^k_h)^{-1/2}` against the
occupancy measure at the step `h` of the policy of the episode `k` is at most
`2 √(2 card 𝓢 card 𝓐 K)`. -/
theorem sum_integral_occupancy_inv_sqrt_max_one_pullCount_le [Fintype 𝓢] [Fintype 𝓐]
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P) (h : Fin H) (K : ℕ) :
    ∑ k ∈ range K, ∫ ω, ∫ p, (√(max 1
        (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹
      ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h) ∂P ≤
      2 * √(2 * (Fintype.card 𝓢 * Fintype.card 𝓐) * K) := by
  -- Step 1: replace the occupancy measure by the visited pair
  have h_eq (k : ℕ) := integral_integral_occupancy_statesEnv hr k h (abs_histWidth_le h)
  simp only [histWidth_history, ← stepPair_def] at h_eq
  have hint (k : ℕ) := integrable_inv_sqrt_max_one_pullCount_stepPair hr k h
  -- Step 2: the pigeonhole principle along every trajectory
  simp only [h_eq]
  rw [← integral_finsetSum _ fun k _ ↦ hint k]
  refine (integral_mono (integrable_finsetSum _ fun k _ ↦ hint k) (integrable_const _) fun ω ↦
    sum_inv_sqrt_max_one_pullCount_le_sqrt (A := fun i ω ↦ stepPair (X i ω) (Y i ω) h) ω
      K).trans_eq ?_
  simp

end Learning.MDP.Episodic.EpisodicMDP
