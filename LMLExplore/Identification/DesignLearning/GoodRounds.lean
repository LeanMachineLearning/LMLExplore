/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.Correctness
public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.Base
import LMLExplore.Probability.Martingale.SubGaussian
import LMLExplore.Probability.Moments.SubGaussian.Bounded
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The algorithm that learns the design: good rounds

Along a run of the sampling rule of a decision rule `dec`
(`LMLExplore.Identification.DesignLearning.samplingRule`) against the laws of the arms at a model
`θ` of an identification task, round `t` is *good* for the tolerance `η`
(`DesignLearning.IsGoodRound`) if the estimates of all the admitted experts are within `η` of their
values at `θ` (`LMLExplore.Identification.IdentTask.expertValue`), and, if some expert is admitted,
the sums of the values of the expert that `dec` selects on its first exploitation blocks are never
below their means by more than `η 2 ^ t` [DS26, proof of Theorem 6.10]. The bounds on the
probabilities of the bad rounds assume that the functions `g e` are measurable with `|g e| ≤ c e`
for every expert and that `η ≥ 0`, with `η > 0` for their summability. They do not depend on the
decision rule, which is any measurable choice of an admitted expert from the feedbacks before the
decision of the round. The algorithm that learns the design is the case of the selection
`DesignLearning.sel` of the largest estimate.

* **The records.** The `t²` blocks that an admitted expert reads in the exploration of round `t`
  are i.i.d., so that by Hoeffding's inequality its estimate is more than `η` away from its value
  with probability at most `2 exp (-t² η² / (2 C²))`, for `|g e| ≤ C`.
* **The exploitation.** On the event that the expert `e` is selected in round `t`, its exploitation
  blocks are i.i.d., and Hoeffding's maximal inequality bounds the probability that some partial
  sum of its values on them is below its mean by more than `η 2 ^ t` by
  `exp (-η² 2 ^ t / (2 C²))` times the probability of selecting `e`.
* **Summability.** For an admitted expert, `C = log₂ t` is a bound of `g e`. The probability of a
  bad round `t` is therefore at most
  `2 (log₂ t + 1) exp (-t² η² / (2 log₂² t)) + exp (-η² 2 ^ t / (2 log₂² t))`, at most
  `(2 t + 3) 2 ^ (-(M + 1) t)` for large `t` and any `M`, while round `M t + M` starts at time at
  most `(M t + M + 1)⁵ 2 ^ (M t + M)`. So the bounds are summable against
  `roundStart (M t + M)`, and the probabilities that some round between `roundOf n / d` and
  `roundOf n` is bad are summable over the times `n`, for every `d ≠ 0`.

## Main definitions

* `DesignLearning.exploitSum S g dec t k y`: the sum of the values of the expert selected in round
  `t` on its first `k` exploitation blocks.
* `DesignLearning.IsGoodRound S c g dec task θ η t y`: round `t` is good.
* `DesignLearning.badRoundBound η t`: the bound on the probability that round `t` is bad.

## Main statements

* `DesignLearning.summable_badRoundBound_mul_roundStart`,
  `DesignLearning.tsum_sum_badRoundBound_ne_top`: for `η > 0`, the bounds on the probabilities of
  the bad rounds are summable against the lengths of windows of rounds, and their sums over the
  windows of the times `n` are summable over `n`.
* `DesignLearning.eventually_sel_of_isGoodRound`: in a large good round, the expert with the largest
  estimate has the answer `i` and a value close to the largest one, if the experts of the other
  answers have nonpositive values.
* `DesignLearning.IsGoodRound.sel_eq`: in a good round, an admitted expert whose value exceeds those
  of the other admitted experts by more than twice the tolerance has the largest estimate.
* `Learning.IsAlgEnvSeq.measure_lt_abs_estimate_sub_le`: Hoeffding's inequality for the records.
* `Learning.IsAlgEnvSeq.measure_dec_eq_and_exploitSum_lt_le`: the maximal inequality for the
  exploitation.
* `Learning.IsAlgEnvSeq.measure_not_isGoodRound_le`,
  `Learning.IsAlgEnvSeq.measure_exists_not_isGoodRound_le`: the bounds on the probability of a bad
  round, and of a bad round in a finite set of rounds.
* `Learning.IsAlgEnvSeq.ae_forall_eventually_isGoodRound`: almost surely, for every `η > 0`, all
  large enough rounds are good.
* `Learning.IsAlgEnvSeq.ae_eventually_forall_ge_isGoodRound`: almost surely, for every large enough
  `k`, all the rounds from `T k` on are good for the tolerance `η k`, if the bounds on the
  probabilities of the bad rounds are summable over `k` and these rounds.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearningAux4.lean`
(commit `cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore: the deviations come from the i.i.d. law of consecutive blocks
(`Learning.IsAlgEnvSeq.measure_mem_and_seq_readBlock_mem`) and from the Hoeffding and maximal
inequalities for independent variables. The case of any decision rule is adapted from
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/GoodRounds.lean` and
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/Expectation.lean` in the same project at
commit `6db2ef6`, and `DesignLearning.IsGoodRound.sel_eq` from
`EValuesResearch/Results/SeveralAnswers/SwitchingExperts.lean` at the same commit.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Filter LMLExplore.Identification
open scoped ENNReal

namespace LMLExplore.Identification.DesignLearning

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] {m𝓨 : MeasurableSpace 𝓨} {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {dec : ℕ → (ℕ → 𝓨) → ℕ}

/-! ### Good rounds -/

variable (S g dec) in
/-- The sum of the values of the expert selected in round `t` on its first `k` exploitation
blocks. -/
noncomputable def exploitSum (t k : ℕ) (y : ℕ → 𝓨) : ℝ :=
  ∑ l ∈ range k, g (dec t y)
    (readBlock (S (dec t y)) (decisionTime t + l * ∑ a, S (dec t y) a) y)

/-- If the expert `e` is selected in round `t`, the exploitation sum is the sum of the values of
`e` on its first exploitation blocks. -/
lemma exploitSum_of_dec_eq {t e : ℕ} {y : ℕ → 𝓨} (hy : dec t y = e) (k : ℕ) :
    exploitSum S g dec t k y =
      ∑ l ∈ range k, g e (readBlock (S e) (decisionTime t + l * ∑ a, S e a) y) := by
  rw [exploitSum, hy]

/-- The exploitation sum over no block is `0`. -/
@[simp]
lemma exploitSum_zero (t : ℕ) (y : ℕ → 𝓨) : exploitSum S g dec t 0 y = 0 :=
  sum_range_zero _

/-- The exploitation sum over `k + 1` blocks adds the value of the selected expert on the block
`k`. -/
lemma exploitSum_succ (t k : ℕ) (y : ℕ → 𝓨) : exploitSum S g dec t (k + 1) y =
    exploitSum S g dec t k y + g (dec t y)
      (readBlock (S (dec t y)) (decisionTime t + k * ∑ a, S (dec t y) a) y) :=
  sum_range_succ _ _

/-- The exploitation sum over `k` blocks is at most `k C` in absolute value, if the function of the
selected expert is bounded by `C`. -/
lemma abs_exploitSum_le {t : ℕ} {y : ℕ → 𝓨} {C : ℝ} (hC : ∀ x, |g (dec t y) x| ≤ C) (k : ℕ) :
    |exploitSum S g dec t k y| ≤ k * C :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C fun _ _ ↦ hC _).trans_eq
    (by rw [card_range, nsmul_eq_mul]))

variable (S c g dec) in
/-- Round `t` is *good* for the tolerance `η` at the sequence of feedbacks `y` under the model `θ`
[DS26, proof of Theorem 6.10]. -/
structure IsGoodRound [MeasurableSpace α] (task : IdentTask α Θ ℐ 𝓨) (θ : Θ) (η : ℝ) (t : ℕ)
    (y : ℕ → 𝓨) : Prop where
  /-- The estimates of the admitted experts are within `η` of their values. -/
  abs_estimate_sub_le : ∀ e ∈ admittedSet S c t,
    |estimate S g t e y - task.expertValue (S e) (g e) θ| ≤ η
  /-- If some expert is admitted, no sum of the values of the selected expert on its first
  exploitation blocks is below its mean by more than `η 2 ^ t`. -/
  sub_le_exploitSum : (admittedSet S c t).Nonempty → ∀ k ≤ exploitCount S t (dec t y),
    k * (∑ a, S (dec t y) a : ℕ) *
      task.expertValue (S (dec t y)) (g (dec t y)) θ - η * 2 ^ t ≤
        exploitSum S g dec t k y

/-- A round that is good for a tolerance is good for every larger tolerance. -/
lemma IsGoodRound.mono [MeasurableSpace α] {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {η η' : ℝ} {t : ℕ}
    {y : ℕ → 𝓨} (h : IsGoodRound S c g dec task θ η t y) (hη : η ≤ η') :
    IsGoodRound S c g dec task θ η' t y where
  abs_estimate_sub_le e he := (h.abs_estimate_sub_le e he).trans hη
  sub_le_exploitSum hA k hk := le_trans (by gcongr) (h.sub_le_exploitSum hA k hk)

/-- In a good round for the tolerance `η`, an admitted expert whose estimate is at most that of the
admitted expert `e'` has a value at most that of `e'` plus `2 η`. -/
lemma IsGoodRound.expertValue_sub_le_of_estimate_le [MeasurableSpace α]
    {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {η : ℝ} {t e e' : ℕ} {y : ℕ → 𝓨}
    (h : IsGoodRound S c g dec task θ η t y) (he : e ∈ admittedSet S c t)
    (he' : e' ∈ admittedSet S c t) (hle : estimate S g t e y ≤ estimate S g t e' y) :
    task.expertValue (S e) (g e) θ - 2 * η ≤ task.expertValue (S e') (g e') θ := by
  have h1 := abs_le.1 (h.abs_estimate_sub_le e he)
  have h2 := abs_le.1 (h.abs_estimate_sub_le e' he')
  linarith

/-- In a good round for the tolerance `η`, an admitted expert whose value exceeds those of the other
admitted experts by more than `2 η` is the admitted expert with the largest estimate. -/
lemma IsGoodRound.sel_eq [MeasurableSpace α] {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {η : ℝ} {t e : ℕ}
    {y : ℕ → 𝓨} (h : IsGoodRound S c g dec task θ η t y) (he : e ∈ admittedSet S c t)
    (hlt : ∀ e' ∈ admittedSet S c t, e' ≠ e →
      task.expertValue (S e') (g e') θ + 2 * η < task.expertValue (S e) (g e) θ) :
    sel S c g t y = e := by
  by_contra hne
  have hsel := sel_mem_admittedSet (g := g) ⟨e, he⟩ y
  linarith [hlt _ hsel hne,
    h.expertValue_sub_le_of_estimate_le he hsel (estimate_le_estimate_sel he y)]

/-- **The selection of the largest estimate in a good round.** Let the expert `e₀` have a value
above `2 η`, and let the experts of the answers other than `i` have nonpositive values. In every
large enough round, if it is good for the tolerance `η`, the admitted expert with the largest
estimate has the answer `i` and a value at least that of `e₀` minus `2 η`. -/
lemma eventually_sel_of_isGoodRound [MeasurableSpace α] {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {η : ℝ}
    {j : ℕ → ℐ} {i : ℐ} {e₀ : ℕ} (hv : 2 * η < task.expertValue (S e₀) (g e₀) θ)
    (hwrong : ∀ e, j e ≠ i → task.expertValue (S e) (g e) θ ≤ 0) :
    ∀ᶠ t in atTop, ∀ y : ℕ → 𝓨, IsGoodRound S c g (sel S c g) task θ η t y →
      j (sel S c g t y) = i ∧ task.expertValue (S e₀) (g e₀) θ - 2 * η ≤
        task.expertValue (S (sel S c g t y)) (g (sel S c g t y)) θ := by
  filter_upwards [eventually_mem_admittedSet S c e₀] with t he₀ y hgood
  have hle := hgood.expertValue_sub_le_of_estimate_le he₀ (sel_mem_admittedSet ⟨e₀, he₀⟩ y)
    (estimate_le_estimate_sel he₀ y)
  exact ⟨by_contra fun hj ↦ absurd (hwrong _ hj) (by linarith), hle⟩

/-! ### The bounds on the probabilities of the bad rounds -/

/-- The bound `2 (log₂ t + 1) exp (-t² η² / (2 log₂² t)) + exp (-η² 2 ^ t / (2 log₂² t))` on the
probability that round `t` is bad for the tolerance `η`. -/
noncomputable def badRoundBound (η : ℝ) (t : ℕ) : ℝ :=
  2 * (Nat.log 2 t + 1) * Real.exp (-(t ^ 2 * η ^ 2) / (2 * (Nat.log 2 t : ℝ) ^ 2)) +
    Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2))

/-- The defining formula of `badRoundBound`. -/
lemma badRoundBound_def (η : ℝ) (t : ℕ) : badRoundBound η t =
    2 * (Nat.log 2 t + 1) * Real.exp (-(t ^ 2 * η ^ 2) / (2 * (Nat.log 2 t : ℝ) ^ 2)) +
      Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2)) := (rfl)

/-- `badRoundBound` is nonnegative. -/
lemma badRoundBound_nonneg (η : ℝ) (t : ℕ) : 0 ≤ badRoundBound η t := by
  rw [badRoundBound_def]
  positivity

/-- For `η > 0`, the bounds on the probabilities of the bad rounds `t` are summable against the
times `roundStart (M t + M)`, for every `M`. -/
lemma summable_badRoundBound_mul_roundStart {η : ℝ} (hη : 0 < η) (M : ℕ) :
    Summable fun t : ℕ ↦ badRoundBound η t * roundStart (M * t + M) := by
  have h8 : 0 < Real.log (2 ^ (M + 1)) := Real.log_pos (one_lt_pow₀ (by norm_num) (by omega))
  -- the terms are eventually at most a constant times `t ^ 6 * 2 ^ (-t)`
  refine Summable.of_norm_bounded_eventually_nat (g := fun t : ℕ ↦ 5 * (2 * M + 1) ^ 5 * 2 ^ M *
    ((t : ℝ) ^ 6 * (1 / 2) ^ t)) ((summable_pow_mul_geometric_of_norm_lt_one 6
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _) ?_
  filter_upwards [(Nat.isLittleO_pow_log_natCast_atTop 2 2).bound
      (by positivity : 0 < η ^ 2 / (2 * Real.log (2 ^ (M + 1)))),
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 (by norm_num : (1 : ℝ) < 2)).bound one_pos,
    eventually_ge_atTop 2] with t hlog hsq ht
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  rw [badRoundBound_def]
  set L : ℝ := (Nat.log 2 t : ℝ)
  have hL1 : 1 ≤ L := Nat.one_le_cast.2 (Nat.log_pos one_lt_two ht)
  have hLt : L ≤ t := Nat.cast_le.2 (Nat.log_le_self 2 t)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hlog
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hsq
  -- `2 L² log (2 ^ (M + 1)) ≤ η² t`, so both exponentials are at most `2 ^ (-(M + 1) t)`
  have he₁ : Real.exp (-(t ^ 2 * η ^ 2) / (2 * L ^ 2)) ≤ (1 / 2 ^ (M + 1)) ^ t := by
    have hexp : Real.exp (-(t * Real.log (2 ^ (M + 1)))) = (1 / 2 ^ (M + 1)) ^ t := by
      rw [← mul_neg, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by positivity), one_div]
    rw [← hexp, Real.exp_le_exp, div_le_iff₀ (by positivity)]
    nlinarith
  have he₂ : Real.exp (-(η ^ 2 * 2 ^ t) / (2 * L ^ 2)) ≤ (1 / 2 ^ (M + 1)) ^ t := by
    refine le_trans ?_ he₁
    rw [mul_comm (η ^ 2)]
    gcongr
  have hR : (roundStart (M * t + M) : ℝ) ≤ (M * t + M + 1) ^ 5 * (2 ^ M * (2 ^ M) ^ t) := by
    have h := roundStart_le (M * t + M)
    rw [pow_add 2, pow_mul, mul_comm (_ ^ t)] at h
    exact_mod_cast h
  rw [Real.norm_of_nonneg (by positivity)]
  have hM : (M * t + M + 1 : ℝ) ≤ (2 * M + 1) * t := by nlinarith [M.cast_nonneg (α := ℝ)]
  calc (2 * (L + 1) * Real.exp (-(t ^ 2 * η ^ 2) / (2 * L ^ 2)) +
        Real.exp (-(η ^ 2 * 2 ^ t) / (2 * L ^ 2))) * roundStart (M * t + M)
  _ ≤ (2 * (t + 1) * (1 / 2 ^ (M + 1)) ^ t + (1 / 2 ^ (M + 1)) ^ t) *
        ((M * t + M + 1) ^ 5 * (2 ^ M * (2 ^ M) ^ t)) := by
      gcongr
  _ = (2 * t + 3) * (M * t + M + 1) ^ 5 * 2 ^ M * ((1 / 2 ^ (M + 1)) ^ t * (2 ^ M) ^ t) := by ring
  _ ≤ (5 * t) * ((2 * M + 1) * t) ^ 5 * 2 ^ M * ((1 / 2 ^ (M + 1)) ^ t * (2 ^ M) ^ t) := by
      gcongr
      linarith
  _ = 5 * (2 * M + 1) ^ 5 * 2 ^ M * ((t : ℝ) ^ 6 * (1 / 2) ^ t) := by
      rw [← mul_pow, show (1 / 2 ^ (M + 1) * 2 ^ M : ℝ) = 1 / 2 by rw [pow_succ]; field_simp]
      ring

/-- For `η > 0`, the bounds on the probabilities of the bad rounds are summable. -/
lemma summable_badRoundBound {η : ℝ} (hη : 0 < η) : Summable (badRoundBound η) := by
  refine Summable.of_nonneg_of_le (badRoundBound_nonneg η) (fun t ↦ ?_)
    (summable_badRoundBound_mul_roundStart hη 1)
  refine le_mul_of_one_le_right (badRoundBound_nonneg η t) ?_
  have h1 := two_pow_le_roundStart_add_one (1 * t + 1)
  have h2 : 2 ≤ 2 ^ (1 * t + 1) := Nat.le_self_pow (by omega) 2
  exact_mod_cast (by omega : 1 ≤ roundStart (1 * t + 1))

/-- For `η > 0`, the sum of the bounds on the probabilities of the bad rounds from round `T` on is
arbitrarily small for a large enough `T`. -/
lemma eventually_tsum_badRoundBound_le {η : ℝ} (hη : 0 < η) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∑' t, ENNReal.ofReal (badRoundBound η (t + T)) ≤ ε :=
  (ENNReal.tendsto_sum_nat_add _ (summable_badRoundBound hη).tsum_ofReal_ne_top).eventually_le_const
    hε

/-- For `η > 0` and `d ≠ 0`, the bounds on the probabilities of a bad round between
`roundOf n / d` and the round `roundOf n` of the time `n` are summable over `n`. -/
lemma tsum_sum_badRoundBound_ne_top {η : ℝ} (hη : 0 < η) {d : ℕ} (hd : d ≠ 0) :
    ∑' n, ∑ t ∈ Icc (roundOf n / d) (roundOf n), ENNReal.ofReal (badRoundBound η t) ≠ ∞ := by
  refine ne_top_of_le_ne_top (summable_badRoundBound_mul_roundStart hη d).tsum_ofReal_ne_top
    ((tsum_sum_Icc_roundOf_le hd _).trans_eq (tsum_congr fun t ↦ ?_))
  rw [mul_comm, ENNReal.ofReal_mul (badRoundBound_nonneg η t), ENNReal.ofReal_natCast]

end LMLExplore.Identification.DesignLearning

open LMLExplore.Identification.DesignLearning

namespace Learning.IsAlgEnvSeq

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {dec : ℕ → (ℕ → 𝓨) → ℕ}
  {hdec : IsDecisionRule S c dec} {a₀ : α}
  {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-! ### The deviations of a round -/

omit [MeasurableSingletonClass α] [Nonempty 𝓨] in
/-- The mean of the value of an expert `e` with `S e ≠ 0` on one of i.i.d. blocks is its value at
`θ` times the size of the block. -/
private lemma integral_infinitePi_designLaw {e : ℕ} (hge : Measurable (g e)) (hS : S e ≠ 0)
    (l : ℕ) : ∫ z : ℕ → _, g e (z l) ∂Measure.infinitePi
        (fun _ : ℕ ↦ designLaw (fun a ↦ task.ν θ a) (S e)) =
      (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ := by
  rw [task.sum_mul_expertValue hS]
  exact (measurePreserving_eval_infinitePi _ l).hasLaw.integral_comp hge.aestronglyMeasurable

omit [MeasurableSingletonClass α] [Nonempty 𝓨] in
/-- Hoeffding's inequality for an expert `e` with `S e ≠ 0` and `|g e| ≤ C`: the mean of its values
on `m` i.i.d. blocks, per observation, is at least `η ≥ 0` away from its value at `θ` with
probability at most `2 exp (-m η² / (2 C²))`. -/
private lemma infinitePi_designLaw_mul_le_abs_sum_sub_le {e : ℕ} (hge : Measurable (g e))
    (hS : S e ≠ 0) {C : ℝ} (hC : ∀ x, |g e x| ≤ C) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ designLaw (fun a ↦ task.ν θ a) (S e))
        {z | η * (m * (∑ a, S e a : ℕ)) ≤ |∑ b ∈ range m,
          (g e (z b) - (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-(m * η ^ 2) / (2 * C ^ 2))) := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ designLaw (fun a ↦ task.ν θ a) (S e)
  set N := ∑ a, S e a
  have hN : 0 < N := Fintype.sum_pos (pos_iff_ne_zero.2 hS)
  have hdev := LMLExplore.measureReal_le_abs_sum_sub_integral_le (μ := Q)
    (iIndepFun_infinitePi fun _ ↦ hge) (s := range m) (l := fun _ ↦ -C) (u := fun _ ↦ C)
    (fun b _ ↦ (hge.comp (measurable_pi_apply b)).aemeasurable)
    (fun b _ ↦ ae_of_all _ fun z ↦ abs_le.1 (hC (z b))) (by positivity : 0 ≤ η * (m * N))
  simp only [Q, integral_infinitePi_designLaw hge hS] at hdev
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hdev.trans ?_)
  have hexp : 2 * (η * (m * N)) ^ 2 / ∑ _b ∈ range m, (C - -C) ^ 2 =
      m * η ^ 2 * N ^ 2 / (2 * C ^ 2) := by
    rcases eq_or_ne C 0 with rfl | hC0
    · simp
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hexp, neg_div]
  gcongr 2 * Real.exp (-(?_ / _))
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hN))

omit [MeasurableSingletonClass α] [Nonempty 𝓨] in
/-- Hoeffding's maximal inequality for an expert `e` with `S e ≠ 0` and `|g e| ≤ C`: the probability
that for some `k ≤ n` the sum of its values on the first `k` of i.i.d. blocks is below its mean at
`θ` by at least `x ≥ 0` is at most `exp (-x² / (2 n C²))`. -/
private lemma infinitePi_designLaw_exists_le_sum_sub_le {e : ℕ} (hge : Measurable (g e))
    (hS : S e ≠ 0) {C : ℝ} (hC : ∀ x, |g e x| ≤ C) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ designLaw (fun a ↦ task.ν θ a) (S e))
        {z | ∃ k ≤ n, x ≤ ∑ l ∈ range k,
          ((∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - g e (z l))} ≤
      ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * n * C ^ 2))) := by
  set Q := Measure.infinitePi fun _ : ℕ ↦ designLaw (fun a ↦ task.ν θ a) (S e)
  have hmax := LMLExplore.measure_exists_le_sum_integral_sub_le_of_iIndepFun (μ := Q)
    (iIndepFun_infinitePi fun _ ↦ hge) (l := -C) (u := C)
    (fun b ↦ (hge.comp (measurable_pi_apply b)).aemeasurable)
    (fun b ↦ ae_of_all _ fun z ↦ abs_le.1 (hC (z b))) hx n
  simp only [Q, integral_infinitePi_designLaw hge hS] at hmax
  refine hmax.trans_eq ?_
  rw [show n * (C - -C) ^ 2 = 2 * (2 * n * C ^ 2) by ring, mul_div_mul_left _ _ two_ne_zero,
    neg_div]

/-- **Hoeffding's inequality for the records** [DS26, proof of Theorem 6.10]. Along
a run of the sampling rule against the laws of the arms at `θ`, the estimate of an admitted expert
`e` with `|g e| ≤ C` in round `t` is more than `η ≥ 0` away from its value at `θ` with probability
at most `2 exp (-t² η² / (2 C²))`. -/
theorem measure_lt_abs_estimate_sub_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    {t e : ℕ} (hge : Measurable (g e)) (he : e ∈ admittedSet S c t) {C : ℝ}
    (hC : ∀ x, |g e x| ≤ C) {η : ℝ} (hη : 0 ≤ η) :
    P {ω | η < |estimate S g t e (fun k ↦ Y k ω) - task.expertValue (S e) (g e) θ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 * η ^ 2) / (2 * C ^ 2))) := by
  rcases eq_or_ne (S e) 0 with hS | hS
  · -- for an empty shape, the estimate and the value are `0`
    simp [estimate_def, IdentTask.expertValue_def, hS, hη.not_gt]
  set N := ∑ a, S e a with hNdef
  have hN : 0 < N := Fintype.sum_pos (pos_iff_ne_zero.2 hS)
  have ht : 0 < t := Nat.pos_of_ne_zero fun ht ↦ by
    have := (le_log_of_mem_admittedSet he).2.1
    rw [ht, Nat.log_zero_right] at this
    omega
  have hcard : (0 : ℝ) < (t ^ 2 : ℕ) * N := by positivity
  -- Step 1: the event is a deviation of the centered sum of the records
  set B : Set (ℕ → (Σ a, Fin (S e a)) → 𝓨) := {z | η * ((t ^ 2 : ℕ) * N) ≤
    |∑ b ∈ range (t ^ 2), (g e (z b) - N * task.expertValue (S e) (g e) θ)|} with hBdef
  have hB : MeasurableSet[Filtration.piLT (t ^ 2)] B := by
    refine measurableSet_le measurable_const (continuous_abs.measurable.comp ?_)
    exact Finset.measurable_sum _ fun b hb ↦
      (hge.comp (Filtration.measurable_piLT_apply (mem_range.1 hb))).sub_const _
  have hsub : {ω | η < |estimate S g t e (fun k ↦ Y k ω) - task.expertValue (S e) (g e) θ|} ⊆
      {ω | (fun k ↦ Y k ω) ∈ Set.univ ∧ (fun l ↦ readBlock (S e)
        (roundStart t + e * slotLen t + l * N) fun k ↦ Y k ω) ∈ B} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    have heq : ∑ b ∈ range (t ^ 2), (g e (readBlock (S e) (recordStart S t e b) fun k ↦ Y k ω) -
        N * task.expertValue (S e) (g e) θ) = (estimate S g t e (fun k ↦ Y k ω) -
          task.expertValue (S e) (g e) θ) * ((t ^ 2 : ℕ) * N) := by
      rw [estimate_def, ← hNdef, Nat.cast_mul, sub_mul, div_mul_cancel₀ _ hcard.ne',
        sum_sub_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hBdef, hNdef, ← recordStart_def]
    rw [← hNdef, heq, abs_mul, abs_of_pos hcard]
    exact mul_le_mul_of_nonneg_right hω.le hcard.le
  -- Step 2: the records are i.i.d., and Hoeffding's inequality applies
  refine (measure_mono hsub).trans ?_
  rw [h.measure_mem_and_seq_readBlock_mem (m := t ^ 2) _ _ .univ
    (fun l hl q ↦ ?_) hB]
  · refine (mul_le_of_le_one_left' prob_le_one).trans
      ((infinitePi_designLaw_mul_le_abs_sum_sub_le hge hS hC hη (t ^ 2)).trans_eq ?_)
    rw [Nat.cast_pow]
  · filter_upwards [h.action_ae_all_eq_arm] with ω hω _
    rw [hω, ← recordStart_def, arm_recordStart_add a₀ he hl q.isLt, blockArm_of_lt a₀ _ q.isLt]

/-- **Hoeffding's maximal inequality for the exploitation** [DS26, proof of Theorem 6.10]. Along a
run of the sampling rule against the laws of the arms at `θ`, in a round `t` with an admitted
expert, let `e` be an expert with `|g e| ≤ C`. The probability that `e` is selected in round `t` and
that the sum of its values on its first `k` exploitation blocks is below its mean at `θ` by more
than `x ≥ 0` for some `k` is at most the probability that `e` is selected times
`exp (-x² / (2 * 2 ^ t * C²))`. -/
theorem measure_dec_eq_and_exploitSum_lt_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    {t e : ℕ} (hge : Measurable (g e)) (ht : (admittedSet S c t).Nonempty) {C : ℝ}
    (hC : ∀ x, |g e x| ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | dec t (fun k ↦ Y k ω) = e ∧ ∃ k ≤ exploitCount S t e,
        exploitSum S g dec t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - x} ≤
      P {ω | dec t (fun k ↦ Y k ω) = e} *
        ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * 2 ^ t * C ^ 2))) := by
  rcases eq_or_ne (S e) 0 with hS | hS
  · -- an expert with an empty shape reads no exploitation block
    simp [exploitCount_def, hS, hx.not_gt]
  set μe : ℝ := (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ
  -- Step 1: the event is that some sum of the centered values of `e` is at least `x`
  set B : Set (ℕ → (Σ a, Fin (S e a)) → 𝓨) :=
    {z | ∃ k ≤ exploitCount S t e, x ≤ ∑ l ∈ range k, (μe - g e (z l))} with hBdef
  have hB : MeasurableSet[Filtration.piLT (exploitCount S t e)] B := by
    simp only [hBdef, ← exists_prop, Set.ofPred_exists]
    refine .iUnion fun k ↦ .iUnion fun hk ↦ measurableSet_le measurable_const
      (Finset.measurable_sum _ fun l hl ↦ (hge.comp ?_).const_sub _)
    exact Filtration.measurable_piLT_apply ((mem_range.1 hl).trans_le hk)
  have hsub : {ω | dec t (fun k ↦ Y k ω) = e ∧ ∃ k ≤ exploitCount S t e,
        exploitSum S g dec t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - x} ⊆
      {ω | (fun k ↦ Y k ω) ∈ dec t ⁻¹' {e} ∧ (fun l ↦ readBlock (S e)
        (decisionTime t + l * ∑ a, S e a) fun k ↦ Y k ω) ∈ B} := by
    rintro ω ⟨hωe, k, hk, hlt⟩
    rw [exploitSum_of_dec_eq hωe, mul_assoc] at hlt
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hBdef,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    exact ⟨hωe, k, hk, by linarith⟩
  -- Step 2: on the event that `e` is selected, its exploitation blocks are i.i.d., and the maximal
  -- inequality applies to the first `2 ^ t`
  refine (measure_mono hsub).trans ?_
  rw [h.measure_mem_and_seq_readBlock_mem (m := exploitCount S t e) (decisionTime t) (S e)
    (Filtration.measurable_piLT_of_dependsOn (hdec.measurable t) (hdec.dependsOn t)
      (measurableSet_singleton e)) (fun l hl q ↦ ?_) hB]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff]
    gcongr
    refine (measure_mono fun z hz ↦ ?_).trans
      ((infinitePi_designLaw_exists_le_sum_sub_le hge hS hC hx (2 ^ t)).trans_eq ?_)
    · obtain ⟨k, hk, hkx⟩ := hz
      exact ⟨k, hk.trans (exploitCount_le_two_pow t e), hkx⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat]
  · filter_upwards [h.action_ae_all_eq_arm] with ω hω hωe
    rw [hω, arm_decisionTime_add a₀ ht (Set.mem_singleton_iff.1 hωe) hl q.isLt,
      blockArm_of_lt a₀ _ q.isLt]

/-! ### The bad rounds are summable -/

/-- Along a run of the sampling rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for
every expert, the estimate of some admitted expert in round `t` is more than `η ≥ 0` away from its
value at `θ` with probability at most `2 (log₂ t + 1) exp (-t² η² / (2 log₂² t))`. -/
private lemma measure_biUnion_lt_abs_estimate_sub_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 ≤ η) (t : ℕ) :
    P (⋃ e ∈ admittedSet S c t,
        {ω | η < |estimate S g t e (fun k ↦ Y k ω) - task.expertValue (S e) (g e) θ|}) ≤
      ENNReal.ofReal (2 * (Nat.log 2 t + 1) *
        Real.exp (-(t ^ 2 * η ^ 2) / (2 * (Nat.log 2 t : ℝ) ^ 2))) := by
  set b := Real.exp (-(t ^ 2 * η ^ 2) / (2 * (Nat.log 2 t : ℝ) ^ 2))
  have hcard : (#(admittedSet S c t) : ℝ≥0∞) ≤ ENNReal.ofReal (Nat.log 2 t + 1) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast card_admittedSet_le S c t)
  calc P (⋃ e ∈ admittedSet S c t,
        {ω | η < |estimate S g t e (fun k ↦ Y k ω) - task.expertValue (S e) (g e) θ|})
  _ ≤ ∑ e ∈ admittedSet S c t,
        P {ω | η < |estimate S g t e (fun k ↦ Y k ω) - task.expertValue (S e) (g e) θ|} :=
      measure_biUnion_finset_le _ _
  _ ≤ ∑ _e ∈ admittedSet S c t, ENNReal.ofReal (2 * b) := sum_le_sum fun e he ↦
      h.measure_lt_abs_estimate_sub_le (hg e) he (abs_le_log_of_mem_admittedSet (hc e) he) hη
  _ = #(admittedSet S c t) * ENNReal.ofReal (2 * b) := by rw [sum_const, nsmul_eq_mul]
  _ ≤ ENNReal.ofReal (Nat.log 2 t + 1) * ENNReal.ofReal (2 * b) := by gcongr
  _ = ENNReal.ofReal (2 * (Nat.log 2 t + 1) * b) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      ring_nf

/-- Along a run of the sampling rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for
every expert, in a round `t` with an admitted expert, some sum of the values of the selected expert
on its first exploitation blocks is below its mean at `θ` by more than `η 2 ^ t`, for `η ≥ 0`, with
probability at most `exp (-η² 2 ^ t / (2 log₂² t))`. -/
private lemma measure_biUnion_exploitSum_lt_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 ≤ η) {t : ℕ}
    (ht : (admittedSet S c t).Nonempty) :
    P (⋃ e ∈ admittedSet S c t, {ω | dec t (fun k ↦ Y k ω) = e ∧ ∃ k ≤ exploitCount S t e,
        exploitSum S g dec t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - η * 2 ^ t}) ≤
      ENNReal.ofReal (Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2))) := by
  set b := Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2))
  have hdisj : (admittedSet S c t : Set ℕ).PairwiseDisjoint
      fun e ↦ {ω : Ω | dec t (fun k ↦ Y k ω) = e} :=
    fun e _ e' _ hee' ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hee' (h1.symm.trans h2)
  have hY : Measurable fun ω k ↦ Y k ω := Measurable.of_eval fun k ↦ h.measurable_feedback k
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ e ∈ admittedSet S c t, P {ω | dec t (fun k ↦ Y k ω) = e ∧
        ∃ k ≤ exploitCount S t e, exploitSum S g dec t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - η * 2 ^ t}
  _ ≤ ∑ e ∈ admittedSet S c t, P {ω | dec t (fun k ↦ Y k ω) = e} * ENNReal.ofReal b := by
      refine sum_le_sum fun e he ↦ (h.measure_dec_eq_and_exploitSum_lt_le (hg e) ht
        (abs_le_log_of_mem_admittedSet (hc e) he) (by positivity)).trans_eq ?_
      congr 3
      field_simp
  _ = P (⋃ e ∈ admittedSet S c t, {ω | dec t (fun k ↦ Y k ω) = e}) * ENNReal.ofReal b := by
      rw [← sum_mul, measure_biUnion_finset hdisj fun e _ ↦
        (hdec.measurable t).comp hY (measurableSet_singleton e)]
  _ ≤ ENNReal.ofReal b := mul_le_of_le_one_left' prob_le_one

/-- **The probability of a bad round** [DS26, proof of Theorem 6.10]. Along a run of the sampling
rule of a decision rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for every expert,
round `t` is bad for the tolerance `η ≥ 0` with probability at most `badRoundBound η t`, which does
not depend on the decision rule. -/
theorem measure_not_isGoodRound_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 ≤ η) (t : ℕ) :
    P {ω | ¬ IsGoodRound S c g dec task θ η t fun k ↦ Y k ω} ≤
      ENNReal.ofReal (badRoundBound η t) := by
  rcases (admittedSet S c t).eq_empty_or_nonempty with hA | hA
  · -- with no admitted expert, every round is good
    have hgood (y : ℕ → 𝓨) : IsGoodRound S c g dec task θ η t y :=
      ⟨fun e he ↦ by simp [hA] at he, fun h ↦ by simp [hA] at h⟩
    simp [hgood]
  rw [badRoundBound_def, ENNReal.ofReal_add (by positivity) (by positivity)]
  -- a bad round has a bad estimate or a bad exploitation
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans (add_le_add
    (h.measure_biUnion_lt_abs_estimate_sub_le hg hc hη t)
    (h.measure_biUnion_exploitSum_lt_le hg hc hη hA)))
  rw [Set.mem_ofPred_eq] at hω
  by_contra hω'
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_or, not_exists,
    not_and, not_lt] at hω'
  exact hω ⟨hω'.1, fun ht ↦ hω'.2 _ (hdec.mem_admittedSet ht _) rfl⟩

/-- **The probability of a bad round among finitely many.** Along a run of the sampling rule of a
decision rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for every expert, some round
of the finite set `s` is bad for the tolerance `η ≥ 0` with probability at most the sum of
`badRoundBound η t` over `t ∈ s`. -/
theorem measure_exists_not_isGoodRound_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 ≤ η)
    (s : Finset ℕ) :
    P {ω | ∃ t ∈ s, ¬ IsGoodRound S c g dec task θ η t fun k ↦ Y k ω} ≤
      ∑ t ∈ s, ENNReal.ofReal (badRoundBound η t) := by
  simp only [← exists_prop, Set.ofPred_exists]
  exact (measure_biUnion_finset_le _ _).trans
    (sum_le_sum fun t _ ↦ h.measure_not_isGoodRound_le hg hc hη t)

/-- **Almost surely, the large rounds are good.** Along a run of the sampling rule of a decision
rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for every expert, almost surely, for
every tolerance `η > 0`, all large enough rounds are good. -/
theorem ae_forall_eventually_isGoodRound
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) :
    ∀ᵐ ω ∂P, ∀ η > 0, ∀ᶠ t in atTop, IsGoodRound S c g dec task θ η t fun k ↦ Y k ω := by
  -- Borel–Cantelli for the tolerances `1 / (m + 1)`
  have hm (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ t in atTop,
      IsGoodRound S c g dec task θ (1 / (m + 1)) t fun k ↦ Y k ω := by
    have hη : (0 : ℝ) < 1 / (m + 1) := by positivity
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top
      (summable_badRoundBound hη).tsum_ofReal_ne_top
      (tsum_le_tsum fun t ↦ h.measure_not_isGoodRound_le hg hc hη.le t))] with ω hω
    simpa only [Set.mem_ofPred_eq, not_not] using hω
  filter_upwards [ae_all_iff.2 hm] with ω hω η hη
  obtain ⟨m, hmη⟩ := exists_nat_one_div_lt hη
  exact (hω m).mono fun t ht ↦ ht.mono hmη.le

/-- **Almost surely, the rounds from some round on are good, for tolerances that decrease with this
round.** Along a run of the sampling rule of a decision rule against the laws of the arms at `θ`,
with `|g e| ≤ c e` for every expert, let the tolerances `η k ≥ 0` and the rounds `T k` be such that
the sums of the bounds `badRoundBound (η k) t` over the rounds `t ≥ T k` are summable over `k`. Then
almost surely, for every large enough `k`, every round `t ≥ T k` is good for the tolerance `η k`. -/
theorem ae_eventually_forall_ge_isGoodRound
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) {η : ℕ → ℝ} (hη : ∀ k, 0 ≤ η k)
    {T : ℕ → ℕ} (hT : ∑' k, ∑' t, ENNReal.ofReal (badRoundBound (η k) (t + T k)) ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ t ≥ T k, IsGoodRound S c g dec task θ (η k) t fun n ↦ Y n ω := by
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hT (tsum_le_tsum fun k ↦
    (measure_iUnion_le _).trans (tsum_le_tsum fun t ↦
      h.measure_not_isGoodRound_le hg hc (hη k) (t + T k))))] with ω hω
  filter_upwards [hω] with k hk t ht
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hk
  simpa only [Nat.sub_add_cancel ht] using hk (t - T k)

end Learning.IsAlgEnvSeq
