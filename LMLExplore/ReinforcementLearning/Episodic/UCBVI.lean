/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.Deterministic
public import LMLExplore.MarkovDecisionProcess.Episodic.Optimism
public import LMLExplore.ReinforcementLearning.EmpiricalTransitions
public import LMLExplore.ReinforcementLearning.Episodic.Regret

import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.ReinforcementLearning.Episodic.VisitCount
import LMLExplore.ReinforcementLearning.Episodic.VisitStream
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FiniteActions

/-!
# The UCBVI algorithm

A learner plays `K` episodes of an episodic MDP `M` with `S` states, `A` actions, horizon `H` and
rewards in `[0, 1]`, whose mean rewards are known and whose transitions are not. Before the episode
`k`, let `N^k_h (s, a)` be the number of previous episodes whose step `h` visits `(s, a)`, and let
`P̂^k_h (s, a)` be the empirical law of the states that follow these visits. **UCBVI** (upper
confidence bound value iteration) plays in the episode `k` the greedy policy of the optimistic value
iteration in the empirical MDP `P̂^k`, with the bonus

`b^k_h (s, a) = 2 H √(L / max(1, N^k_h (s, a)))`

and action values clipped at `H`.

The analysis has three steps.

* **Confidence event.** With probability at least `1 - 2 S A H K exp (-L)`, before every episode
  `k < K`, for all visited `(h, s, a)`, the empirical kernel `P̂^k_h (s, a)` is close to
  `P_h (s, a)` on the optimal value `V*_{h+1}`, by Hoeffding's inequality, and in total variation.
* **Regret of an episode.** On this event the bonus dominates the error of the empirical MDP on the
  optimal values, so that the values of the algorithm are optimistic. The regret of the episode `k`
  is then at most `∑_h ∫ 3 H √(S L) max(1, N^k_h)^{-1/2} dd^{π_k}_h`, with `d^{π_k}_h` the occupancy
  measure of the policy played.
* **Sum over the episodes.** The pigeonhole principle bounds the expected sum of these integrals
  by `9 H² S √(A K L)`.

## Main definitions

* `LMLExplore.ReinforcementLearning.ucbviBonus L π τ k ω`: the bonus before the episode `k`.
* `LMLExplore.ReinforcementLearning.ucbviPolicy r L π τ k ω`: the policy of the episode `k`.
* `LMLExplore.ReinforcementLearning.ucbvi r H L`: the algorithm UCBVI, for the mean rewards `r`,
  the horizon `H` and the bonus parameter `L`.

## Main statements

* `LMLExplore.ReinforcementLearning.expectedRegret_ucbvi_le_add_exp`: for `1 ≤ L`, the expected
  regret of UCBVI is at most `9 H² S √(A K L) + 2 S A H² K² exp (-L)`.
* `LMLExplore.ReinforcementLearning.expectedRegret_ucbvi_le`: for `L = log (S A H² K²)`, the
  expected regret of UCBVI is at most `9 H² S √(A K L) + 2`.

## Implementation notes

[AJKS, Theorem 7.1] is the second bound with the constant `10` instead of `9`. The end of the
source's proof of Lemma 7.5 drops a factor `2`, so that the argument given there proves the constant
`20`. The constant `9` comes from the bound `|∫ f dμ - ∫ f dν| ≤ (H / 2) ‖μ - ν‖₁` for `f` with
values in `[0, H]`, where the source has the factor `H`.

The transitions of the empirical MDP at unvisited pairs are uniform. The confidence event does not
constrain them: for `N^k_h (s, a) = 0`, the bonus `2 H √L` exceeds the range `H` of the values.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Chapter 7.
-/

public section

open MeasureTheory ProbabilityTheory Learning Learning.MDP.Episodic Finset

namespace LMLExplore.ReinforcementLearning

variable {𝓢 𝓐 Ω : Type*} {H : ℕ}

/-! ### The algorithm -/

section Bonus

variable [DecidableEq 𝓢] [DecidableEq 𝓐] {L : ℝ} {π : ℕ → Ω → Policy 𝓢 𝓐 H}
  {τ : ℕ → Ω → Fin (H + 1) → 𝓢} {k : ℕ} {ω : Ω}

/-- The bonus `2 H √(L / max(1, N^k_h (s, a)))` of UCBVI before the episode `k`, for the policies
`π i` and the state sequences `τ i` of the episodes `i`, where `N^k_h (s, a)` is the number of
episodes `i < k` whose step `h` visits `(s, a)`. It is zero for `h ≥ H`. -/
noncomputable def ucbviBonus (L : ℝ) (π : ℕ → Ω → Policy 𝓢 𝓐 H) (τ : ℕ → Ω → Fin (H + 1) → 𝓢)
    (k : ℕ) (ω : Ω) (h : ℕ) (s : 𝓢) (a : 𝓐) : ℝ :=
  if hh : h < H then
    2 * H * √(L / max 1 (pullCount (fun i ω ↦ stepPair (π i ω) (τ i ω) ⟨h, hh⟩) (s, a) k ω : ℝ))
  else 0

/-- The bonus at a step before the horizon. -/
lemma ucbviBonus_fin (h : Fin H) (s : 𝓢) (a : 𝓐) :
    ucbviBonus L π τ k ω h s a =
      2 * H * √(L / max 1 (pullCount (fun i ω ↦ stepPair (π i ω) (τ i ω) h) (s, a) k ω : ℝ)) := by
  simp [ucbviBonus]

/-- From the horizon on, the bonus is zero. -/
lemma ucbviBonus_of_le {h : ℕ} (hh : H ≤ h) (s : 𝓢) (a : 𝓐) : ucbviBonus L π τ k ω h s a = 0 := by
  simp [ucbviBonus, not_lt.2 hh]

/-- The bonus lies in `[0, 2 H √L]`. -/
lemma ucbviBonus_mem_Icc (h : ℕ) (s : 𝓢) (a : 𝓐) :
    ucbviBonus L π τ k ω h s a ∈ Set.Icc 0 (2 * H * √L) := by
  rcases lt_or_ge h H with hh | hh
  · rw [ucbviBonus_fin ⟨h, hh⟩]
    refine ⟨by positivity, ?_⟩
    rw [Real.sqrt_div' _ (by positivity)]
    gcongr
    exact div_le_self (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 (le_max_left _ _))
  · rw [ucbviBonus_of_le hh]
    exact ⟨le_rfl, by positivity⟩

/-- The bonus before the episode `k` only depends on the episodes before `k`, possibly of another
process. -/
lemma ucbviBonus_congr {Ω' : Type*} {π' : ℕ → Ω' → Policy 𝓢 𝓐 H} {τ' : ℕ → Ω' → Fin (H + 1) → 𝓢}
    {ω' : Ω'} (hπ : ∀ i < k, π i ω = π' i ω') (hτ : ∀ i < k, τ i ω = τ' i ω') :
    ucbviBonus L π τ k ω = ucbviBonus L π' τ' k ω' := by
  funext h s a
  rcases lt_or_ge h H with hh | hh
  · rw [ucbviBonus_fin ⟨h, hh⟩, ucbviBonus_fin ⟨h, hh⟩,
      pullCount_congr_of_forall_lt (A' := fun i ω ↦ stepPair (π' i ω) (τ' i ω) ⟨h, hh⟩)
        fun i hi ↦ by rw [hπ i hi, hτ i hi]]
  · rw [ucbviBonus_of_le hh, ucbviBonus_of_le hh]

end Bonus

section Algorithm

variable [Finite 𝓢] [Fintype 𝓐] [Nonempty 𝓢] [Nonempty 𝓐] [DecidableEq 𝓢] [DecidableEq 𝓐]
  {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [MeasurableSingletonClass 𝓢]
  [MeasurableSingletonClass 𝓐]

/-- The policy of UCBVI in the episode `k`, for the mean rewards `r`, the bonus parameter `L`, and
the policies `π i` and state sequences `τ i` of the episodes `i`: the optimistic policy of the
empirical MDP before the episode `k`, with the bonus `ucbviBonus L π τ k ω`. -/
noncomputable def ucbviPolicy (r : ℕ → 𝓢 → 𝓐 → ℝ) (L : ℝ) (π : ℕ → Ω → Policy 𝓢 𝓐 H)
    (τ : ℕ → Ω → Fin (H + 1) → 𝓢) (k : ℕ) (ω : Ω) : Policy 𝓢 𝓐 H :=
  (empiricalMDP r π τ k ω).optimisticPolicy H (ucbviBonus L π τ k ω)

lemma ucbviPolicy_def (r : ℕ → 𝓢 → 𝓐 → ℝ) (L : ℝ) (π : ℕ → Ω → Policy 𝓢 𝓐 H)
    (τ : ℕ → Ω → Fin (H + 1) → 𝓢) (k : ℕ) (ω : Ω) :
    ucbviPolicy r L π τ k ω =
      (empiricalMDP r π τ k ω).optimisticPolicy H (ucbviBonus L π τ k ω) :=
  (rfl)

/-- The policy of UCBVI in the episode `k` only depends on the episodes before `k`, possibly of
another process. -/
lemma ucbviPolicy_congr {r : ℕ → 𝓢 → 𝓐 → ℝ} {L : ℝ} {π : ℕ → Ω → Policy 𝓢 𝓐 H}
    {τ : ℕ → Ω → Fin (H + 1) → 𝓢} {k : ℕ} {ω : Ω} {Ω' : Type*} {π' : ℕ → Ω' → Policy 𝓢 𝓐 H}
    {τ' : ℕ → Ω' → Fin (H + 1) → 𝓢} {ω' : Ω'} (hπ : ∀ i < k, π i ω = π' i ω')
    (hτ : ∀ i < k, τ i ω = τ' i ω') : ucbviPolicy r L π τ k ω = ucbviPolicy r L π' τ' k ω' := by
  rw [ucbviPolicy_def, ucbviPolicy_def, empiricalMDP_congr r hπ hτ, ucbviBonus_congr hπ hτ]

/-- The algorithm **UCBVI** for the mean rewards `r`, the horizon `H` and the bonus parameter `L`:
in every episode, it plays the policy `ucbviPolicy r L` of the policies and of the state sequences
of the previous episodes. -/
noncomputable def ucbvi (r : ℕ → 𝓢 → 𝓐 → ℝ) (H : ℕ) (L : ℝ) :
    Algorithm Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢) :=
  Algorithm.deterministic
    (fun k x ↦
      ucbviPolicy r L (fun i x ↦ Hist.actionSeq x i) (fun i x ↦ Hist.feedbackSeq x i) k x.1)
    fun _ ↦ measurable_of_countable _

/-- UCBVI is the deterministic algorithm that plays `ucbviPolicy r L`. -/
lemma ucbvi_eq_deterministic (r : ℕ → 𝓢 → 𝓐 → ℝ) (H : ℕ) (L : ℝ) :
    ucbvi r H L = Algorithm.deterministic
      (fun k x ↦
        ucbviPolicy r L (fun i x ↦ Hist.actionSeq x i) (fun i x ↦ Hist.feedbackSeq x i) k x.1)
      fun _ ↦ measurable_of_countable _ :=
  (rfl)

instance (r : ℕ → 𝓢 → 𝓐 → ℝ) (H : ℕ) (L : ℝ) : (ucbvi r H L).IsDeterministic :=
  inferInstanceAs (Algorithm.deterministic _ _).IsDeterministic

/-- In a run of UCBVI against any environment, almost surely, the policy of every episode is
`ucbviPolicy r L` of the policies and of the state sequences of the previous episodes. -/
lemma ae_forall_eq_ucbviPolicy {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {O : ℕ → Ω → Unit} {X : ℕ → Ω → Policy 𝓢 𝓐 H} {Y : ℕ → Ω → Fin (H + 1) → 𝓢}
    {r : ℕ → 𝓢 → 𝓐 → ℝ} {L : ℝ}
    {env : Environment Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}
    (hr : IsAlgEnvSeq O X Y (ucbvi r H L) env P) :
    ∀ᵐ ω ∂P, ∀ k, X k ω = ucbviPolicy r L X Y k ω := by
  rw [ucbvi_eq_deterministic] at hr
  filter_upwards [hr.action_ae_all_eq_deterministic] with ω hω k
  exact (hω k).trans (ucbviPolicy_congr (fun i hi ↦ actionSeq_history_of_lt O X Y hi ω)
    fun i hi ↦ feedbackSeq_history_of_lt O X Y hi ω)

end Algorithm

/-! ### The confidence event -/

section Regret

variable [Fintype 𝓢] [Fintype 𝓐] [Nonempty 𝓢] [Nonempty 𝓐] [DecidableEq 𝓢] [DecidableEq 𝓐]
  {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [MeasurableSingletonClass 𝓢]
  [MeasurableSingletonClass 𝓐] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {O : ℕ → Ω → Unit}
  {X : ℕ → Ω → Policy 𝓢 𝓐 H} {Y : ℕ → Ω → Fin (H + 1) → 𝓢} {L : ℝ} {M : EpisodicMDP 𝓢 𝓐}

/-- The confidence event of UCBVI before the episode `k`: at every pair `p` that the step `h` of
`N ≠ 0` previous episodes visits, the empirical kernel is close to `M.trans h p` on the optimal
values, and in total variation. -/
private def IsConfident (M : EpisodicMDP 𝓢 𝓐) (L : ℝ) (X : ℕ → Ω → Policy 𝓢 𝓐 H)
    (Y : ℕ → Ω → Fin (H + 1) → 𝓢) (k : ℕ) (ω : Ω) : Prop :=
  ∀ (h : Fin H) (p : 𝓢 × 𝓐), pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω ≠ 0 →
    |∫ s, M.optValue H (h + 1) s ∂(M.trans h p) -
        ∫ s, M.optValue H (h + 1) s ∂(stepEmpTrans X Y h k ω p)| ≤
      H * √((Real.log 2 + L) / (2 * pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω)) ∧
    tvDist (M.trans h p) (stepEmpTrans X Y h k ω p) ≤
      √(2 * (L + Fintype.card 𝓢 * Real.log 2) /
        pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω)

omit [Fintype 𝓢] [Nonempty 𝓢] [DecidableEq 𝓢] [DecidableEq 𝓐] [Fintype 𝓐]
  [MeasurableSingletonClass 𝓐] [MeasurableSingletonClass 𝓢] in
/-- For rewards in `[0, 1]`, the optimal values lie in `[0, H]`. -/
private lemma optValue_mem_Icc_horizon [Countable 𝓐] (hM : M.RewardsIn (Set.Icc 0 1)) (h : ℕ)
    (s : 𝓢) : M.optValue H h s ∈ Set.Icc 0 (H : ℝ) :=
  ⟨EpisodicMDP.optValue_nonneg hM h s,
    (EpisodicMDP.optValue_le hM h s).trans (by exact_mod_cast Nat.sub_le H h)⟩

/-- In a run of any algorithm, the confidence event of UCBVI fails before some episode `k < K` with
probability at most `2 S A H K exp (-L)`. -/
private lemma measureReal_not_isConfident_le [IsProbabilityMeasure P] {μ : Measure 𝓢}
    [IsProbabilityMeasure μ] (hM : M.RewardsIn (Set.Icc 0 1))
    {alg : Algorithm Unit (Policy 𝓢 𝓐 H) (Fin (H + 1) → 𝓢)}
    (hr : IsAlgEnvSeq O X Y alg (M.statesEnv H μ) P) (K : ℕ) :
    P.real {ω | ∃ k < K, ¬ IsConfident M L X Y k ω} ≤
      2 * Fintype.card 𝓢 * Fintype.card 𝓐 * H * K * Real.exp (-L) := by
  have hδ := Real.exp_pos (-L)
  have hlog2 : Real.log (2 / Real.exp (-L)) = Real.log 2 + L := by
    rw [Real.log_div two_ne_zero hδ.ne', Real.log_exp, sub_neg_eq_add]
  have hlog1 : Real.log (1 / Real.exp (-L)) = L := by simp
  -- the confidence event fails at a step and a pair, for one of its two inequalities
  have h1 (q : Fin H × (𝓢 × 𝓐)) :=
    EpisodicMDP.measureReal_exists_lt_sqrt_lt_abs_integral_sub_stepEmpTrans_statesEnv_le
      hr q.1 q.2 K (optValue_mem_Icc_horizon (H := H) hM (q.1 + 1)) hδ
  have h2 (q : Fin H × (𝓢 × 𝓐)) :=
    EpisodicMDP.measureReal_exists_lt_sqrt_le_tvDist_stepEmpTrans_statesEnv_le hr q.1 q.2 K hδ
  simp only [hlog2, sub_zero] at h1
  simp only [hlog1, Nat.card_eq_fintype_card] at h2
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans <|
    (measureReal_iUnion_fintype_le _).trans <| (sum_le_sum fun q _ ↦
      (measureReal_union_le _ _).trans (add_le_add (h1 q) (h2 q))).trans_eq ?_
  · obtain ⟨k, hk, hω⟩ := hω
    simp only [IsConfident, not_forall, not_and_or, not_le] at hω
    obtain ⟨h, p, hN, hω⟩ := hω
    exact Set.mem_iUnion.2 ⟨(h, p), hω.imp (fun h' ↦ ⟨k, hk, hN, h'⟩) fun h' ↦ ⟨k, hk, hN, h'.le⟩⟩
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-! ### The regret of an episode -/

omit [Nonempty 𝓢] in
/-- On the confidence event, the bonus dominates the error of the empirical kernel on the optimal
values. -/
private lemma IsConfident.integral_sub_integral_le_ucbviBonus
    (hM : M.RewardsIn (Set.Icc 0 1)) (hL : 1 ≤ L) {k : ℕ} {ω : Ω}
    (hω : IsConfident M L X Y k ω) (h : Fin H) (s : 𝓢) (a : 𝓐) :
    ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a)) -
      ∫ s', M.optValue H (h + 1) s' ∂(stepEmpTrans X Y h k ω (s, a)) ≤
        ucbviBonus L X Y k ω h s a := by
  rw [ucbviBonus_fin]
  have hV := optValue_mem_Icc_horizon (H := H) hM (h + 1)
  set N := pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) (s, a) k ω with hN_def
  rcases eq_or_ne N 0 with hN | hN
  · -- at an unvisited pair, the bonus is at least the range of the values
    have h1 : ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a)) ≤ H :=
      (integral_mono (.of_finite) (integrable_const _) fun s' ↦ (hV s').2).trans_eq (by simp)
    have h2 : 0 ≤ ∫ s', M.optValue H (h + 1) s' ∂(stepEmpTrans X Y h k ω (s, a)) :=
      integral_nonneg fun s' ↦ (hV s').1
    have h3 : (H : ℝ) * 1 ≤ H * √L := by gcongr; exact Real.one_le_sqrt.2 hL
    simp only [hN, Nat.cast_zero, zero_le_one, sup_of_le_left, div_one]
    linarith
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    refine (le_abs_self _).trans ((hω h (s, a) hN).1.trans ?_)
    rw [← hN_def, max_eq_right hN', mul_comm 2 (H : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (Real.sqrt_le_sqrt ?_)
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) one_le_two)) H.cast_nonneg
    rw [mul_comm 2 (N : ℝ), ← div_div, div_right_comm]
    gcongr
    linarith [Real.log_two_lt_d9]

omit [Nonempty 𝓐] in
/-- On the confidence event, the total variation distance between the empirical kernel and the
transition kernel is at most `2 √(S L) max(1, N^k_h)^{-1/2}`. -/
private lemma IsConfident.tvDist_le (hL : 1 ≤ L) {k : ℕ} {ω : Ω}
    (hω : IsConfident M L X Y k ω) (h : Fin H) (p : 𝓢 × 𝓐) :
    tvDist (M.trans h p) (stepEmpTrans X Y h k ω p) ≤ 2 * √(Fintype.card 𝓢 * L) *
      (√(max 1 (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹ := by
  have hS : (1 : ℝ) ≤ Fintype.card 𝓢 := by exact_mod_cast Fintype.card_pos (α := 𝓢)
  set N := pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω with hN_def
  rcases eq_or_ne N 0 with hN | hN
  · have h1 : 1 ≤ √(Fintype.card 𝓢 * L) := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le hS hL)
    simp only [hN, Nat.cast_zero, zero_le_one, sup_of_le_left, Real.sqrt_one, inv_one, mul_one]
    linarith [tvDist_le_two (μ := M.trans h p) (ν := stepEmpTrans X Y h k ω p)]
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    refine (hω h p hN).2.trans ?_
    rw [← hN_def, max_eq_right hN', ← div_eq_mul_inv, Real.sqrt_div' _ (by positivity)]
    gcongr
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [Real.log_two_lt_d9]

/-- **Regret of an episode of UCBVI**: on the confidence event, the suboptimality of the policy of
the episode `k` is at most `∑_h ∫ 3 H √(S L) max(1, N^k_h)^{-1/2} dd_h`, with `d_h` its occupancy
measures. -/
private lemma IsConfident.integral_optValue_sub_integral_value_le {μ : Measure 𝓢}
    [IsProbabilityMeasure μ] (hM : M.RewardsIn (Set.Icc 0 1)) (hL : 1 ≤ L) {k : ℕ} {ω : Ω}
    (hω : IsConfident M L X Y k ω) (hX : X k ω = ucbviPolicy M.meanReward L X Y k ω) :
    ∫ s, M.optValue H 0 s ∂μ -
        ∫ s, M.value H ((X k ω).toKernel fun _ ↦ measurable_of_countable _) 0 s ∂μ ≤
      3 * H * √(Fintype.card 𝓢 * L) * ∑ h : Fin H, ∫ p, (√(max 1
          (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹
        ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h) := by
  have hb (h : ℕ) : Measurable fun p : 𝓢 × 𝓐 ↦ ucbviBonus L X Y k ω h p.1 p.2 :=
    measurable_of_countable _
  have hr := meanReward_empiricalMDP M.meanReward (π := X) (τ := Y) (k := k) (ω := ω)
  have h_opt (h : Fin H) (s : 𝓢) (a : 𝓐) : ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a)) -
      ∫ s', M.optValue H (h + 1) s' ∂((empiricalMDP M.meanReward X Y k ω).trans h (s, a)) ≤
        ucbviBonus L X Y k ω h s a := by
    rw [empiricalMDP_trans]
    exact hω.integral_sub_integral_le_ucbviBonus hM hL h s a
  have hmain := EpisodicMDP.integral_optValue_sub_integral_value_optimisticPolicy_le (μ := μ) hM hr
    hb ucbviBonus_mem_Icc fun h hh ↦ h_opt ⟨h, hh⟩
  rw [hX, ucbviPolicy_def]
  refine hmain.trans ?_
  rw [mul_sum, Finset.sum_range]
  refine sum_le_sum fun h _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_mono .of_finite .of_finite fun p ↦ ?_
  -- the values of the algorithm lie in `[0, H]`
  have hV := EpisodicMDP.optimisticValue_mem_Icc (M := empiricalMDP M.meanReward X Y k ω) (H := H)
    (b := ucbviBonus L X Y k ω)
    (fun h s a ↦ by rw [hr]; exact (EpisodicMDP.meanReward_mem_Icc hM h s a).1)
    (fun h s a ↦ (ucbviBonus_mem_Icc h s a).1) (h + 1)
  have h_tv := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc
    (μ := M.trans h p) (ν := stepEmpTrans X Y h k ω p) (by simp)
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable (.of_forall hV) (.of_forall hV)
  have h_tv' := hω.tvDist_le hL h p
  have hS : (1 : ℝ) ≤ Fintype.card 𝓢 := by exact_mod_cast Fintype.card_pos (α := 𝓢)
  have hL' : √L ≤ √(Fintype.card 𝓢 * L) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left (by linarith) hS)
  set w := (√(max 1 (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹
  have hw : 0 ≤ w := by positivity
  have h_bonus : ucbviBonus L X Y k ω h p.1 p.2 = 2 * H * (√L * w) := by
    rw [ucbviBonus_fin, Real.sqrt_div' _ (by positivity), div_eq_mul_inv]
  simp only [empiricalMDP_trans, h_bonus]
  rw [sub_zero] at h_tv
  calc _ ≤ 2 * H * (√L * w) + H / 2 * (2 * √(Fintype.card 𝓢 * L) * w) := by
        have := (abs_le.1 (h_tv.trans (mul_le_mul_of_nonneg_left h_tv' (by positivity)))).1
        linarith
    _ ≤ 2 * H * (√(Fintype.card 𝓢 * L) * w) + H / 2 * (2 * √(Fintype.card 𝓢 * L) * w) := by
        gcongr
    _ = 3 * H * √(Fintype.card 𝓢 * L) * w := by ring

/-! ### The regret bound -/

/-- The bound `3 H √(S L) ∑_{h < H} 2 √(2 S A K) ≤ 9 H² S √(A K L)`. -/
private lemma mul_sqrt_mul_sum_sqrt_le (H S A K : ℕ) (hL : 0 ≤ L) :
    3 * H * √(S * L) * ∑ _h : Fin H, 2 * √(2 * (S * A) * K) ≤ 9 * H ^ 2 * S * √(A * K * L) := by
  have h_sqrt : √(S * L) * √(2 * (S * A) * K) = √2 * (S * √(A * K * L)) := by
    rw [← Real.sqrt_mul (by positivity),
      show S * L * (2 * (S * A) * K) = 2 * ((S : ℝ) ^ 2 * (A * K * L)) by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq S.cast_nonneg]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ = 6 * √2 * (H ^ 2 * (S * √(A * K * L))) := by
        linear_combination (6 * H ^ 2 : ℝ) * h_sqrt
    _ ≤ 9 * (H ^ 2 * (S * √(A * K * L))) := by
        gcongr
        linarith [Real.sqrt_two_lt_three_halves]
    _ = _ := by ring

variable {μ : Measure 𝓢} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]

/-- **Regret of UCBVI** for a general bonus parameter: in an episodic MDP `M` with rewards in
`[0, 1]`, `S = card 𝓢` states, `A = card 𝓐` actions and horizon `H`, for `1 ≤ L`, the expected
regret of UCBVI with the mean rewards of `M` after `K` episodes is at most
`9 H² S √(A K L) + 2 S A H² K² exp (-L)`. -/
theorem expectedRegret_ucbvi_le_add_exp (hM : M.RewardsIn (Set.Icc 0 1)) (hL : 1 ≤ L)
    (hr : IsAlgEnvSeq O X Y (ucbvi M.meanReward H L) (M.statesEnv H μ) P) (K : ℕ) :
    M.expectedRegret H μ P X K ≤
      9 * H ^ 2 * Fintype.card 𝓢 * √(Fintype.card 𝓐 * K * L) +
        2 * Fintype.card 𝓢 * Fintype.card 𝓐 * H ^ 2 * K ^ 2 * Real.exp (-L) := by
  set bad := toMeasurable P {ω | ∃ k < K, ¬ IsConfident M L X Y k ω}
  set C := 3 * H * √(Fintype.card 𝓢 * L)
  set W : ℕ → Fin H → Ω → ℝ := fun k h ω ↦ ∫ p, (√(max 1
      (pullCount (fun i ω ↦ stepPair (X i ω) (Y i ω) h) p k ω : ℝ)))⁻¹
    ∂(M.occupancy ((X k ω).toKernel fun _ ↦ measurable_of_countable _) μ h)
  have hW0 (k h ω) : 0 ≤ W k h ω := integral_nonneg fun p ↦ by positivity
  have hW (k h) : Integrable (W k h) P :=
    EpisodicMDP.integrable_integral_occupancy_inv_sqrt_max_one_pullCount hr k h
  have hW_sum : Integrable (fun ω ↦ C * ∑ k ∈ range K, ∑ h, W k h ω) P :=
    (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun h _ ↦ hW k h).const_mul C
  have h_bad : Integrable (bad.indicator fun _ ↦ (K * H : ℝ)) P :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  -- Step 1: the regret is at most the sum of the widths on the confidence event, and `K H` else
  have h_path : ∀ᵐ ω ∂P, M.pseudoRegret H μ (fun k ↦ X k ω) K ≤
      C * ∑ k ∈ range K, ∑ h, W k h ω + bad.indicator (fun _ ↦ (K * H : ℝ)) ω := by
    filter_upwards [ae_forall_eq_ucbviPolicy hr] with ω hX
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      exact (EpisodicMDP.pseudoRegret_le hM).trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (sum_nonneg fun k _ ↦ sum_nonneg fun h _ ↦ hW0 k h ω)))
    · have hconf : ∀ k < K, IsConfident M L X Y k ω := by
        simpa using fun h ↦ hω (subset_toMeasurable P _ h)
      rw [Set.indicator_of_notMem hω, add_zero, EpisodicMDP.pseudoRegret_def, mul_sum]
      exact sum_le_sum fun k hk ↦
        (hconf k (mem_range.1 hk)).integral_optValue_sub_integral_value_le hM hL (hX k)
  -- Step 2: the expected sum of the widths is bounded by the pigeonhole principle
  have h_width : ∫ ω, C * ∑ k ∈ range K, ∑ h, W k h ω ∂P ≤
      9 * H ^ 2 * Fintype.card 𝓢 * √(Fintype.card 𝓐 * K * L) := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun h _ ↦ hW k h]
    simp only [integral_finsetSum _ fun h _ ↦ hW _ h]
    rw [sum_comm]
    refine le_trans ?_ (mul_sqrt_mul_sum_sqrt_le H _ _ K (zero_le_one.trans hL))
    gcongr with h
    exact EpisodicMDP.sum_integral_occupancy_inv_sqrt_max_one_pullCount_le hr h K
  -- Step 3: the failure of the confidence event
  have h_fail : ∫ ω, bad.indicator (fun _ ↦ (K * H : ℝ)) ω ∂P ≤
      2 * Fintype.card 𝓢 * Fintype.card 𝓐 * H ^ 2 * K ^ 2 * Real.exp (-L) := by
    rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul, measureReal_def,
      measure_toMeasurable, ← measureReal_def]
    calc _ ≤ 2 * Fintype.card 𝓢 * Fintype.card 𝓐 * H * K * Real.exp (-L) * (K * H) := by
          gcongr
          exact measureReal_not_isConfident_le hM hr K
      _ = _ := by ring
  rw [EpisodicMDP.expectedRegret_def]
  refine (integral_mono_ae (EpisodicMDP.integrable_pseudoRegret hM hr.measurable_action)
    (hW_sum.add h_bad) h_path).trans ?_
  rw [integral_add' hW_sum h_bad]
  exact add_le_add h_width h_fail

/-- **Regret of UCBVI** [AJKS, Theorem 7.1], with a corrected constant: in an episodic MDP `M` with
rewards in `[0, 1]`, `S = card 𝓢` states, `A = card 𝓐` actions and horizon `H`, let
`L = log (S A H² K²)`. The expected regret after `K` episodes of UCBVI with the mean rewards of `M`
and the bonus `2 H √(L / max(1, N^k_h (s, a)))` is at most `9 H² S √(A K L) + 2`. -/
theorem expectedRegret_ucbvi_le (hM : M.RewardsIn (Set.Icc 0 1)) (K : ℕ)
    (hL : L = Real.log (Fintype.card 𝓢 * Fintype.card 𝓐 * H ^ 2 * K ^ 2))
    (hr : IsAlgEnvSeq O X Y (ucbvi M.meanReward H L) (M.statesEnv H μ) P) :
    M.expectedRegret H μ P X K ≤
      9 * H ^ 2 * Fintype.card 𝓢 * √(Fintype.card 𝓐 * K * L) + 2 := by
  rcases le_or_gt (K * H) 2 with hKH | hKH
  · -- the regret is at most `K H`
    have : (K * H : ℝ) ≤ 2 := by exact_mod_cast hKH
    exact ((EpisodicMDP.expectedRegret_le hM).trans this).trans
      (le_add_of_nonneg_left (by positivity))
  · have hKH' : (3 : ℝ) ≤ K * H := by exact_mod_cast hKH
    have hSA : (1 : ℝ) ≤ Fintype.card 𝓢 * Fintype.card 𝓐 := by
      exact_mod_cast Nat.mul_pos (Fintype.card_pos (α := 𝓢)) (Fintype.card_pos (α := 𝓐))
    set B : ℝ := Fintype.card 𝓢 * Fintype.card 𝓐 * H ^ 2 * K ^ 2 with hB_def
    have hB : 9 ≤ B := by
      calc (9 : ℝ) ≤ 1 * (K * H) ^ 2 := by nlinarith
        _ ≤ Fintype.card 𝓢 * Fintype.card 𝓐 * (K * H) ^ 2 := by gcongr
        _ = B := by ring
    have hL1 : 1 ≤ L := by
      rw [hL, Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    refine (expectedRegret_ucbvi_le_add_exp hM hL1 hr K).trans_eq ?_
    rw [hL, Real.exp_neg, Real.exp_log (by linarith), add_right_inj]
    field_simp
    rw [hB_def]

end Regret

end LMLExplore.ReinforcementLearning
