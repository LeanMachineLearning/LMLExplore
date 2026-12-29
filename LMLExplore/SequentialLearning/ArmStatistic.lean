/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.Comap
public import LeanMachineLearning.SequentialLearning.SumRewards
public import LMLExplore.SequentialLearning.Algorithm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import LMLExplore.SequentialLearning.SumRewards

/-!
# Statistics of the arms along a run

Let `T a : 𝓨 → E a` be a statistic of the feedback of the arm `a`, with values in a space `E a` that
can depend on the arm. For arms in exponential families, for instance, `T a` is the sufficient
statistic of the family of the arm `a`. For a sequence of actions `A` and a sequence of feedbacks
`Y`, with `N_a(n) = pullCount A a n ω` the number of pulls of the arm `a` in the first `n` rounds,
this file defines

* the empirical mean of the statistic of the arm `a`, `N_a(n)⁻¹ ∑ k < n, 𝟙{A k = a} T a (Y k)`,
* the noise of the statistic of the arm `a` for a vector `m`,
  `∑ k < n, 𝟙{A k = a} (T a (Y k) - m a)`. The name is for the case where `m a` is the mean of the
  statistic of the arm `a`.

Both are vectors with one coordinate for each arm. They satisfy
`N_a(n) (mean_a(n) - m a) = noise_a(n)`, the equations through which the empirical means enter the
statements of `LMLExplore.SequentialLearning.VectorEmpiricalMean`. The noise is also a single sum
over the rounds, `∑ k < n, Pi.single (A k) (T (A k) (Y k) - m (A k))`. Nothing is assumed on the
actions and the feedbacks.

LML's `sumRewards` is a sum of rewards in one space, the same for all the arms, and LML's `empMean`
is a mean of real rewards. For real statistics, the empirical mean of the statistic of the arm `a`
is LML's empirical mean of `a` for the rewards `T a (Y k)`.

## Main definitions

* `Learning.statMean T A Y n ω a`: the empirical mean of the statistic `T a` in the first `n`
  rounds.
* `Learning.statMean' T n h a`: the same mean, as a function of the history `h` of `n` rounds.
* `Learning.statNoise T m A Y n ω a`: the noise of the statistic `T a` in the first `n` rounds.

## Main statements

* `Learning.pullCount_smul_statMean_sub`: `N_a(n) (mean_a(n) - m a) = noise_a(n)`.
* `Learning.pullCount'_smul_statMean'`: the empirical mean times the number of pulls is the sum of
  the statistics.
* `Learning.statMean_eq_empMean`, `Learning.statMean'_eq_empMean'`: for real statistics, the
  empirical means are LML's `empMean` and `empMean'`.
* `Learning.statNoise_eq_sum_single`, `Learning.sum_apply_statNoise`: the noise, and its images by
  additive maps, for finitely many arms, as sums over the rounds.
* `Learning.IsAlgEnvSeq.adapted_statMean_filtrationAction`,
  `Learning.IsAlgEnvSeq.adapted_statNoise_filtrationAction`: along a run of an algorithm, for
  measurable statistics, the empirical means and the noise in the first `n` rounds are known when
  the action of round `n` is chosen.

## Implementation notes

The definitions are adapted from the files `ExpFamilyNoise.lean` and `ExpFamilyPlugIn.lean` of
`EValuesResearch/Results/SecondOrderIdentification/` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the run is the canonical one, on the space
of the sequences of rounds.
-/

public section

open MeasureTheory Finset

namespace Learning

variable {𝓞 α 𝓨 Ω : Type*} {E : α → Type*} [DecidableEq α] {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
  {T : (a : α) → 𝓨 → E a} {n : ℕ} {ω : Ω}

/-! ### The empirical means -/

section Mean

variable [∀ a, AddCommMonoid (E a)] [∀ a, Module ℝ (E a)]

/-- The empirical means of the statistics `T a` of the arms in the first `n` rounds: the coordinate
of the arm `a` is `N_a(n)⁻¹ ∑ k < n, 𝟙{A k = a} T a (Y k)`, which is `0` before the first pull of
`a`. -/
noncomputable def statMean (T : (a : α) → 𝓨 → E a) (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω)
    (a : α) : E a :=
  (pullCount A a n ω : ℝ)⁻¹ • sumRewards A (fun k ω ↦ T a (Y k ω)) a n ω

/-- The empirical means of the statistics `T a` of the arms in a history of `n` rounds. The
coordinate of an arm that is not pulled is `0`. -/
noncomputable def statMean' (T : (a : α) → 𝓨 → E a) (n : ℕ) (h : Hist 𝓞 α 𝓨 n) (a : α) : E a :=
  (pullCount' n h a : ℝ)⁻¹ • ∑ t with (h t).action = a, T a (h t).feedback

/-- The empirical mean of a statistic is the inverse of the number of pulls times the sum over the
pulls. -/
lemma statMean_apply (T : (a : α) → 𝓨 → E a) (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω)
    (a : α) : statMean T A Y n ω a =
      (pullCount A a n ω : ℝ)⁻¹ • sumRewards A (fun k ω ↦ T a (Y k ω)) a n ω :=
  (rfl)

/-- The empirical mean of a statistic in a history is the inverse of the number of pulls times the
sum over the pulls. -/
lemma statMean'_apply (T : (a : α) → 𝓨 → E a) (n : ℕ) (h : Hist 𝓞 α 𝓨 n) (a : α) :
    statMean' T n h a =
      (pullCount' n h a : ℝ)⁻¹ • ∑ t with (h t).action = a, T a (h t).feedback :=
  (rfl)

@[simp]
lemma statMean_zero : statMean T A Y 0 = 0 := by
  ext ω a
  simp [statMean]

/-- The empirical means along a sequence of rounds are those of the history. -/
lemma statMean_eq_comp_history (O : ℕ → Ω → 𝓞) (n : ℕ) :
    statMean T A Y n = statMean' T n ∘ history O A Y n := by
  ext ω a
  rw [Function.comp_apply, statMean, statMean', pullCount_eq_pullCount' (O := O) (R' := Y),
    LMLExplore.sumRewards_eq_sum_filter_fin]
  refine congrArg _ (sum_congr (filter_congr fun i _ ↦ ?_) fun i _ ↦ ?_)
  · rw [history_apply, Round.action_mk]
  · rw [history_apply, Round.feedback_mk]

/-- The empirical mean of the statistic of an arm times the number of its pulls is the sum of the
statistics of its feedbacks. -/
lemma pullCount'_smul_statMean' (h : Hist 𝓞 α 𝓨 n) (a : α) :
    (pullCount' n h a : ℝ) • statMean' T n h a = ∑ t with (h t).action = a, T a (h t).feedback := by
  rcases eq_or_ne (pullCount' n h a) 0 with h0 | h0
  · rw [h0, Nat.cast_zero, zero_smul]
    rw [pullCount', card_eq_zero] at h0
    rw [h0, sum_empty]
  · rw [statMean', smul_inv_smul₀ (Nat.cast_ne_zero.2 h0)]

/-- The empirical mean of the statistic of an arm times the number of its pulls is the sum of the
statistics of its feedbacks. -/
lemma pullCount_smul_statMean (a : α) :
    (pullCount A a n ω : ℝ) • statMean T A Y n ω a =
      sumRewards A (fun k ω ↦ T a (Y k ω)) a n ω := by
  rcases eq_or_ne (pullCount A a n ω) 0 with h0 | h0
  · rw [h0, Nat.cast_zero, zero_smul]
    rw [pullCount, card_eq_zero] at h0
    rw [sumRewards, ← sum_filter, h0, sum_empty]
  · rw [statMean, smul_inv_smul₀ (Nat.cast_ne_zero.2 h0)]

/-- For real statistics, the empirical mean of the statistic of the arm `a` is LML's empirical mean
of `a` for the rewards `T a (Y k)`. -/
lemma statMean_eq_empMean {T : α → 𝓨 → ℝ} (a : α) :
    statMean T A Y n ω a = empMean A (fun k ω ↦ T a (Y k ω)) a n ω := by
  rw [statMean, empMean, smul_eq_mul, div_eq_inv_mul]

/-- For real statistics, the empirical mean of the statistic of the arm `a` in a history is LML's
empirical mean of `a` in the history with the feedbacks transformed by `T a`. -/
lemma statMean'_eq_empMean' {T : α → 𝓨 → ℝ} (h : Hist 𝓞 α 𝓨 n) (a : α) :
    statMean' T n h a = empMean' n (Hist.mapFeedback (T a) h) a := by
  simp only [statMean', empMean', sumRewards', pullCount', Hist.map_apply, Round.action_map,
    Round.feedback_map, id_eq, sum_filter, smul_eq_mul, div_eq_inv_mul]
  -- the two sides differ only in the instances that decide `(h t).action = a`
  congr!

end Mean

/-! ### The noise -/

section Noise

variable [∀ a, AddCommGroup (E a)] {m : (a : α) → E a}

/-- The noise of the statistics `T a` of the arms in the first `n` rounds, for a vector `m`: the
coordinate of the arm `a` is the sum `∑ k < n, 𝟙{A k = a} (T a (Y k) - m a)`. -/
noncomputable def statNoise (T : (a : α) → 𝓨 → E a) (m : (a : α) → E a) (A : ℕ → Ω → α)
    (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) (a : α) : E a :=
  sumRewards A (fun k ω ↦ T a (Y k ω) - m a) a n ω

/-- The noise of the statistic of an arm is the sum over its pulls of the differences between the
statistic and `m a`. -/
lemma statNoise_apply (T : (a : α) → 𝓨 → E a) (m : (a : α) → E a) (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨)
    (n : ℕ) (ω : Ω) (a : α) :
    statNoise T m A Y n ω a = sumRewards A (fun k ω ↦ T a (Y k ω) - m a) a n ω :=
  (rfl)

@[simp]
lemma statNoise_zero : statNoise T m A Y 0 = 0 := by
  ext ω a
  simp [statNoise]

/-- Round `n` adds the difference between the statistic and `m` to the coordinate of the arm that is
pulled. -/
lemma statNoise_add_one : statNoise T m A Y (n + 1) ω =
    statNoise T m A Y n ω + Pi.single (A n ω) (T (A n ω) (Y n ω) - m (A n ω)) := by
  ext a
  rw [Pi.add_apply, statNoise, statNoise, sumRewards_add_one]
  congr 1
  split_ifs with h
  · subst h
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (Ne.symm h)]

/-- The noise as a single sum over the rounds. -/
lemma statNoise_eq_sum_single : statNoise T m A Y n ω =
    ∑ k ∈ range n, Pi.single (A k ω) (T (A k ω) (Y k ω) - m (A k ω)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih, statNoise_add_one]

/-- For finitely many arms, a sum over the arms of additive functions of the noise is a sum over the
rounds. -/
lemma sum_apply_statNoise [Fintype α] {F : Type*} [AddCommMonoid F] (G : (a : α) → E a →+ F) :
    ∑ a, G a (statNoise T m A Y n ω a) =
      ∑ k ∈ range n, G (A k ω) (T (A k ω) (Y k ω) - m (A k ω)) := by
  simp only [statNoise_apply, sumRewards, map_sum, apply_ite (G _), map_zero]
  rw [sum_comm]
  simp

/-- **The number of pulls times the error of the empirical mean is the noise.** For the empirical
mean of the statistic of the arm `a` and any vector `m`,
`N_a(n) (mean_a(n) - m a) = noise_a(n)`. -/
lemma pullCount_smul_statMean_sub [∀ a, Module ℝ (E a)] (a : α) :
    (pullCount A a n ω : ℝ) • (statMean T A Y n ω a - m a) = statNoise T m A Y n ω a := by
  rw [smul_sub, pullCount_smul_statMean, statNoise, sumRewards, sumRewards, ← sum_filter,
    ← sum_filter, sum_sub_distrib, sum_const, Nat.cast_smul_eq_nsmul, pullCount]

end Noise

/-! ### Measurability -/

section Measurability

variable {m𝓞 : MeasurableSpace 𝓞} {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {O : ℕ → Ω → 𝓞}
  {alg : Algorithm 𝓞 α 𝓨} {env : Environment 𝓞 α 𝓨} [∀ a, MeasurableSpace (E a)]

/-- The empirical means of measurable statistics are a measurable function of the history. -/
@[fun_prop]
lemma measurable_statMean' [∀ a, AddCommMonoid (E a)] [∀ a, Module ℝ (E a)]
    [∀ a, MeasurableAdd₂ (E a)] [∀ a, MeasurableSMul₂ ℝ (E a)] (hT : ∀ a, Measurable (T a))
    (n : ℕ) : Measurable (statMean' (𝓞 := 𝓞) T n) := by
  refine .of_eval fun a ↦ ?_
  simp only [statMean'_apply, sum_filter]
  refine (measurable_from_top.comp (measurable_pullCount' n a)).inv.smul
    (Finset.measurable_fun_sum _ fun t _ ↦ ?_)
  exact .ite ((measurableSet_singleton a).preimage (by fun_prop)) ((hT a).comp (by fun_prop))
    measurable_const

/-- Along a run of an algorithm, the empirical means of measurable statistics in the first `n`
rounds are known when the action of round `n` is chosen. -/
lemma IsAlgEnvSeq.adapted_statMean_filtrationAction [∀ a, AddCommMonoid (E a)]
    [∀ a, Module ℝ (E a)] [∀ a, MeasurableAdd₂ (E a)] [∀ a, MeasurableSMul₂ ℝ (E a)]
    (h : IsAlgEnvSeq O A Y alg env P) (hT : ∀ a, Measurable (T a)) :
    Adapted h.filtrationAction (statMean T A Y) := fun n ↦ by
  rw [statMean_eq_comp_history O]
  exact (measurable_statMean' hT n).comp (h.measurable_history_filtrationAction n)

/-- Along a run of an algorithm, the noise of measurable statistics in the first `n` rounds is known
when the action of round `n` is chosen. -/
lemma IsAlgEnvSeq.adapted_statNoise_filtrationAction [∀ a, AddCommGroup (E a)]
    [∀ a, MeasurableAdd₂ (E a)] [∀ a, MeasurableSub (E a)] {m : (a : α) → E a}
    (h : IsAlgEnvSeq O A Y alg env P) (hT : ∀ a, Measurable (T a)) :
    Adapted h.filtrationAction (statNoise T m A Y) := fun n ↦ by
  have hmeas (a : α) : Measurable[h.filtrationAction n] fun ω ↦ statNoise T m A Y n ω a := by
    simp only [statNoise_apply, sumRewards]
    refine Finset.measurable_fun_sum _ fun k hk ↦ ?_
    have hk := h.measurable_action_feedback_filtrationAction_of_lt (mem_range.1 hk)
    exact .ite (hk.fst (measurableSet_singleton a)) (((hT a).comp hk.snd).sub_const _)
      measurable_const
  let : MeasurableSpace Ω := h.filtrationAction n
  exact .of_eval hmeas

end Measurability

end Learning
