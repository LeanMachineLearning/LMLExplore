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
is bounded by the integrals of confidence widths of order `max(1, N^k_h(s, a))^{-1/2}` or
`max(1, N^k_h(s, a))^{-1}` against the occupancy measures `d^{π_k}_h` of the policies played. This
file bounds their sum over the episodes: in expectation, the occupancy measure of `π_k` can be
replaced by the pair that the step `h` of the episode `k` visits, and the pigeonhole principle
bounds the sum of the widths at the visited pairs.

## Main statements

In the namespace `Learning.MDP.Episodic.EpisodicMDP`:

* `integrable_integral_occupancy_pullCount`: the integrals `∫ w (N^k_h) dd^{π_k}_h` are integrable,
  for every weight `w : ℕ → ℝ`, algorithm and environment.
* `sum_integral_occupancy_pullCount_eq`: for every algorithm in `M.statesEnv H μ`, the sum over the
  episodes `k < K` of `E[∫ w (N^k_h) dd^{π_k}_h]` is the expected sum of the weights `w (N^k_h)` at
  the pairs visited by the step `h`.
* `sum_integral_occupancy_inv_sqrt_max_one_pullCount_le`: for every algorithm in
  `M.statesEnv H μ`, `∑_{k < K} E[∫ max(1, N^k_h)^{-1/2} dd^{π_k}_h] ≤ 2 √(2 S A K)`.
* `sum_integral_occupancy_inv_max_one_pullCount_le`: for every algorithm in `M.statesEnv H μ`,
  `∑_{k < K} E[∫ max(1, N^k_h)^{-1} dd^{π_k}_h] ≤ S A (2 + log K)`.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Chapter 7 (Lemma 7.5, and the proofs of
  Theorems 7.1 and 7.6, with other constants).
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

/-- The weight `w (N^k_h(p))` as a function of the history of the first `k` episodes. -/
private noncomputable def histWeight (w : ℕ → ℝ) (h : Fin H) {k : ℕ}
    (x : Hist Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢) k) (p : 𝓢 × 𝓐) : ℝ :=
  w (pullCount (fun i x ↦ stepPair (Hist.actionSeq x i) (Hist.feedbackSeq x i) h) p k x)

omit [MeasurableSingletonClass 𝓢] [MeasurableSingletonClass 𝓐] mΩ in
private lemma histWeight_history (w : ℕ → ℝ) (h : Fin H) (k : ℕ) (ω : Ω) (p : 𝓢 × 𝓐) :
    histWeight w h (history O X Y k ω) p =
      w (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω) := by
  rw [histWeight, pullCount_congr_of_forall_lt fun i hi ↦ ?_]
  rw [actionSeq_history_of_lt O X Y hi, feedbackSeq_history_of_lt O X Y hi]

omit [MeasurableSingletonClass 𝓢] [MeasurableSingletonClass 𝓐] in
/-- The counts of `k` episodes take the values `0, …, k`, on which `w` is bounded. -/
private lemma abs_histWeight_le (w : ℕ → ℝ) (h : Fin H) {k : ℕ}
    (x : Hist Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢) k) (p : 𝓢 × 𝓐) :
    |histWeight w h x p| ≤ ∑ n ∈ range (k + 1), |w n| :=
  single_le_sum (f := fun n ↦ |w n|) (fun _ _ ↦ abs_nonneg _)
    (mem_range.2 (Nat.lt_succ_of_le (pullCount_le _ _ _)))

/-- In a run of any algorithm whose actions are `H`-step policies and whose feedbacks are state
sequences, let `N^k_h(p)` be the number of episodes before `k` whose step `h` visits `p`. For every
weight `w : ℕ → ℝ`, the integral of `w (N^k_h)` against the occupancy measure in `M` at the step `h`
of the policy of the episode `k` is integrable. -/
lemma integrable_integral_occupancy_pullCount [Finite 𝓢] [Countable 𝓐]
    [IsFiniteMeasure P] [IsProbabilityMeasure μ]
    {env : Environment Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}
    (hr : IsAlgEnvSeq O X Y alg env P) (w : ℕ → ℝ) (k : ℕ) (h : Fin H) :
    Integrable (fun ω ↦ ∫ p, w (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω)
      ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h)) P := by
  simpa only [histWeight_history] using
    integrable_integral_occupancy_history (M := M) (μ := μ) hr k h (abs_histWeight_le w h)

/-- In a run of any algorithm whose actions are `H`-step policies and whose feedbacks are state
sequences, the weight `w (N^k_h)` at the pair visited by the step `h` of the episode `k` is
integrable. -/
private lemma integrable_pullCount_stepPair [Finite 𝓢] [Countable 𝓐]
    [IsFiniteMeasure P] {env : Environment Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}
    (hr : IsAlgEnvSeq O X Y alg env P) (w : ℕ → ℝ) (k : ℕ) (h : Fin H) :
    Integrable (fun ω ↦ w (pullCount
      (fun i ω ↦ stepPair (X i ω) (Y i ω) h) (stepPair (X k ω) (Y k ω) h) k ω)) P := by
  have h_pair : Measurable fun ω ↦ stepPair (X k ω) (Y k ω) h :=
    (measurable_stepPair h).comp ((hr.measurable_action k).prodMk (hr.measurable_feedback k))
  have h_weight := (measurable_of_countable fun z : Hist Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢) k ×
    (𝓢 × 𝓐) ↦ histWeight w h z.1 z.2).comp ((hr.measurable_history k).prodMk h_pair)
  simpa only [Function.comp_def, histWeight_history] using
    integrable_of_abs_le h_weight (fun ω ↦ abs_histWeight_le w h _ _) P

/-- **Sum of weights along the occupancy measures**: in a run of any algorithm in
`M.statesEnv H μ`, let `N^k_h(p)` be the number of episodes before `k` whose step `h` visits `p`.
For every weight `w : ℕ → ℝ`, the sum over the episodes `k < K` of the expected integral of
`w (N^k_h)` against the occupancy measure at the step `h` of the policy of the episode `k` is the
expectation of the sum of the weights `w (N^k_h)` at the pairs that the step `h` visits. -/
theorem sum_integral_occupancy_pullCount_eq [Finite 𝓢] [Countable 𝓐]
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P) (w : ℕ → ℝ) (h : Fin H) (K : ℕ) :
    ∑ k ∈ range K, ∫ ω, ∫ p, w (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω)
      ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h) ∂P =
      ∫ ω, ∑ k ∈ range K, w (pullCount
        (fun i ω ↦ stepPair (X i ω) (Y i ω) h) (stepPair (X k ω) (Y k ω) h) k ω) ∂P := by
  have h_eq (k : ℕ) := integral_integral_occupancy_statesEnv hr k h (abs_histWeight_le w h)
  simp only [histWeight_history, ← stepPair_def] at h_eq
  simp only [h_eq]
  exact (integral_finsetSum _ fun k _ ↦ integrable_pullCount_stepPair hr w k h).symm

/-- If the sum of the weights at the visited pairs is at most `B` along every trajectory, then so is
the sum of the expected integrals of the weights against the occupancy measures. -/
private lemma sum_integral_occupancy_pullCount_le [Finite 𝓢] [Countable 𝓐]
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P) {w : ℕ → ℝ} (h : Fin H) {K : ℕ} {B : ℝ}
    (hw : ∀ ω, ∑ k ∈ range K, w (pullCount
      (fun i ω ↦ stepPair (X i ω) (Y i ω) h) (stepPair (X k ω) (Y k ω) h) k ω) ≤ B) :
    ∑ k ∈ range K, ∫ ω, ∫ p, w (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω)
      ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h) ∂P ≤ B := by
  rw [sum_integral_occupancy_pullCount_eq hr]
  exact (integral_mono (integrable_finsetSum _ fun k _ ↦ integrable_pullCount_stepPair hr w k h)
    (integrable_const _) hw).trans_eq (by simp)

variable [Fintype 𝓢] [Fintype 𝓐] [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- **Sum of the widths along the occupancy measures**: in a run of any algorithm in
`M.statesEnv H μ`, let `N^k_h(p)` be the number of episodes before `k` whose step `h` visits `p`.
The sum over the episodes `k < K` of the expected integral of `max(1, N^k_h)^{-1/2}` against the
occupancy measure at the step `h` of the policy of the episode `k` is at most
`2 √(2 card 𝓢 card 𝓐 K)`. -/
theorem sum_integral_occupancy_inv_sqrt_max_one_pullCount_le
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P) (h : Fin H) (K : ℕ) :
    ∑ k ∈ range K, ∫ ω, ∫ p, (√(max 1
        (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹
      ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h) ∂P ≤
      2 * √(2 * (Fintype.card 𝓢 * Fintype.card 𝓐) * K) :=
  sum_integral_occupancy_pullCount_le hr (w := fun n ↦ (√(max 1 (n : ℝ)))⁻¹) h fun ω ↦ by
    simpa using
      sum_inv_sqrt_max_one_pullCount_le_sqrt (A := fun i ω ↦ stepPair (X i ω) (Y i ω) h) ω K

/-- **Sum of the inverse counts along the occupancy measures**: in a run of any algorithm in
`M.statesEnv H μ`, let `N^k_h(p)` be the number of episodes before `k` whose step `h` visits `p`.
The sum over the episodes `k < K` of the expected integral of `max(1, N^k_h)^{-1}` against the
occupancy measure at the step `h` of the policy of the episode `k` is at most
`card 𝓢 card 𝓐 (2 + log K)`. -/
theorem sum_integral_occupancy_inv_max_one_pullCount_le
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P) (h : Fin H) (K : ℕ) :
    ∑ k ∈ range K, ∫ ω, ∫ p, (max 1
        (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ))⁻¹
      ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h) ∂P ≤
      Fintype.card 𝓢 * Fintype.card 𝓐 * (2 + Real.log K) :=
  sum_integral_occupancy_pullCount_le hr (w := fun n ↦ (max 1 (n : ℝ))⁻¹) h fun ω ↦ by
    simpa using sum_inv_max_one_pullCount_le (A := fun i ω ↦ stepPair (X i ω) (Y i ω) h) ω K

end Learning.MDP.Episodic.EpisodicMDP
