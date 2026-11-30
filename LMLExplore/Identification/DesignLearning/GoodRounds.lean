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

/-!
# The algorithm that learns the design: good rounds

Along a run of the sampling rule of the algorithm that learns the design
(`LMLExplore.Identification.DesignLearning.samplingRule`) against the laws of the arms at a model
`θ` of an identification task, round `t` is *good* for the tolerance `η`
(`DesignLearning.IsGoodRound`) if the estimates of all the admitted experts are within `η` of their
values at `θ` (`LMLExplore.Identification.IdentTask.expertValue`), and, if some expert is admitted,
the sums of the values of the selected expert on its first exploitation blocks are never below their
means by more than `η 2 ^ t` [EVR26, Note 49, Theorem 3, proof, Steps 1 and 2]. The bounds on the
probabilities of the bad rounds assume that `|g e| ≤ c e` for every expert and that `η ≥ 0`, with
`η > 0` for their summability.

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
  `(2 t + 3) 8 ^ (-t)` for large `t`, while round `t` starts before time `(t + 1)⁵ 2 ^ t`:
  `∑ t, P(round t is bad) * roundStart (2 t + 2) < ∞`.

## Main definitions

* `DesignLearning.exploitSum S c g t k y`: the sum of the values of the selected expert of round `t`
  on its first `k` exploitation blocks.
* `DesignLearning.IsGoodRound S c g task θ η t y`: round `t` is good.

## Main statements

* `Learning.IsAlgEnvSeq.measure_lt_abs_estimate_sub_le`: Hoeffding's inequality for the records.
* `Learning.IsAlgEnvSeq.measure_sel_eq_and_exploitSum_lt_le`: the maximal inequality for the
  exploitation.
* `Learning.IsAlgEnvSeq.measure_not_isGoodRound_le`: the bound on the probability of a bad round.
* `Learning.IsAlgEnvSeq.tsum_measure_not_isGoodRound_mul_roundStart_ne_top`: the probabilities of
  the bad rounds are summable against the lengths of the windows, for `η > 0`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearningAux4.lean`
(commit `cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore: the deviations come from the i.i.d. law of consecutive blocks
(`Learning.IsAlgEnvSeq.measure_mem_and_seq_readBlock_mem`) and from the Hoeffding and maximal
inequalities for independent variables.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 49, *Learning the design*, Theorem 3.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Filter LMLExplore.Identification
open scoped ENNReal

namespace LMLExplore.Identification.DesignLearning

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] {m𝓨 : MeasurableSpace 𝓨} {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ}

/-! ### Good rounds -/

variable (S c g) in
/-- The sum of the values of the expert selected in round `t` on its first `k` exploitation
blocks. -/
noncomputable def exploitSum (t k : ℕ) (y : ℕ → 𝓨) : ℝ :=
  ∑ l ∈ range k, g (sel S c g t y)
    (readBlock (S (sel S c g t y)) (decisionTime t + l * ∑ a, S (sel S c g t y) a) y)

/-- If the expert `e` is selected in round `t`, the exploitation sum is the sum of the values of
`e` on its first exploitation blocks. -/
lemma exploitSum_of_sel_eq {t e : ℕ} {y : ℕ → 𝓨} (hy : sel S c g t y = e) (k : ℕ) :
    exploitSum S c g t k y =
      ∑ l ∈ range k, g e (readBlock (S e) (decisionTime t + l * ∑ a, S e a) y) := by
  rw [exploitSum, hy]

/-- The exploitation sum over no block is `0`. -/
@[simp]
lemma exploitSum_zero (t : ℕ) (y : ℕ → 𝓨) : exploitSum S c g t 0 y = 0 :=
  sum_range_zero _

/-- The exploitation sum over `k + 1` blocks adds the value of the selected expert on the block
`k`. -/
lemma exploitSum_succ (t k : ℕ) (y : ℕ → 𝓨) : exploitSum S c g t (k + 1) y =
    exploitSum S c g t k y + g (sel S c g t y)
      (readBlock (S (sel S c g t y)) (decisionTime t + k * ∑ a, S (sel S c g t y) a) y) :=
  sum_range_succ _ _

/-- The exploitation sum over `k` blocks is at most `k C` in absolute value, if the function of the
selected expert is bounded by `C`. -/
lemma abs_exploitSum_le {t : ℕ} {y : ℕ → 𝓨} {C : ℝ} (hC : ∀ x, |g (sel S c g t y) x| ≤ C) (k : ℕ) :
    |exploitSum S c g t k y| ≤ k * C :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C fun _ _ ↦ hC _).trans_eq
    (by rw [card_range, nsmul_eq_mul]))

variable (S c g) in
/-- Round `t` is *good* for the tolerance `η` at the sequence of feedbacks `y` under the model `θ`
[EVR26, Note 49, Theorem 3, proof, Steps 1 and 2]. -/
structure IsGoodRound [MeasurableSpace α] (task : IdentTask α Θ ℐ 𝓨) (θ : Θ) (η : ℝ) (t : ℕ)
    (y : ℕ → 𝓨) : Prop where
  /-- The estimates of the admitted experts are within `η` of their values. -/
  abs_estimate_sub_le : ∀ e ∈ admittedSet S c t,
    |estimate S g t e y - task.expertValue (S e) (g e) θ| ≤ η
  /-- If some expert is admitted, no sum of the values of the selected expert on its first
  exploitation blocks is below its mean by more than `η 2 ^ t`. -/
  sub_le_exploitSum : (admittedSet S c t).Nonempty → ∀ k ≤ exploitCount S t (sel S c g t y),
    k * (∑ a, S (sel S c g t y) a : ℕ) *
      task.expertValue (S (sel S c g t y)) (g (sel S c g t y)) θ - η * 2 ^ t ≤
        exploitSum S c g t k y

/-! ### The bounds on the probabilities of the bad rounds -/

/-- For `η > 0`, the bounds on the probabilities of the bad rounds are summable against the lengths
of the windows. -/
private lemma summable_bound_mul_roundStart {η : ℝ} (hη : 0 < η) :
    Summable fun t : ℕ ↦ (2 * (Nat.log 2 t + 1) *
      Real.exp (-(t ^ 2 * η ^ 2) / (2 * (Nat.log 2 t : ℝ) ^ 2)) +
        Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2))) * roundStart (2 * t + 2) := by
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  -- the terms are eventually at most `4 * 5 ^ 6 * (t ^ 6 * 2 ^ (-t))`
  refine Summable.of_norm_bounded_eventually_nat (g := fun t : ℕ ↦ 4 * 5 ^ 6 *
    ((t : ℝ) ^ 6 * (1 / 2) ^ t)) ((summable_pow_mul_geometric_of_norm_lt_one 6
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _) ?_
  filter_upwards [(Nat.isLittleO_pow_log_natCast_atTop 2 2).bound
      (by positivity : 0 < η ^ 2 / (2 * Real.log 8)),
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 (by norm_num : (1 : ℝ) < 2)).bound one_pos,
    eventually_ge_atTop 2] with t hlog hsq ht
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  set L : ℝ := (Nat.log 2 t : ℝ)
  have hL1 : 1 ≤ L := Nat.one_le_cast.2 (Nat.log_pos one_lt_two ht)
  have hLt : L ≤ t := Nat.cast_le.2 (Nat.log_le_self 2 t)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hlog
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hsq
  -- `2 L² log 8 ≤ η² t`, so both exponentials are at most `8 ^ (-t)`
  have he₁ : Real.exp (-(t ^ 2 * η ^ 2) / (2 * L ^ 2)) ≤ (1 / 8) ^ t := by
    have hexp : Real.exp (-(t * Real.log 8)) = (1 / 8) ^ t := by
      rw [← mul_neg, Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    rw [← hexp, Real.exp_le_exp, div_le_iff₀ (by positivity)]
    nlinarith
  have he₂ : Real.exp (-(η ^ 2 * 2 ^ t) / (2 * L ^ 2)) ≤ (1 / 8) ^ t := by
    refine le_trans ?_ he₁
    rw [mul_comm (η ^ 2)]
    gcongr
  have hR : (roundStart (2 * t + 2) : ℝ) ≤ (2 * t + 3) ^ 5 * (4 * 4 ^ t) := by
    have h := roundStart_le (2 * t + 2)
    rw [pow_add, pow_mul, mul_comm (_ ^ t)] at h
    exact_mod_cast h
  rw [Real.norm_of_nonneg (by positivity)]
  calc (2 * (L + 1) * Real.exp (-(t ^ 2 * η ^ 2) / (2 * L ^ 2)) +
        Real.exp (-(η ^ 2 * 2 ^ t) / (2 * L ^ 2))) * roundStart (2 * t + 2)
  _ ≤ (2 * (t + 1) * (1 / 8) ^ t + (1 / 8) ^ t) * ((2 * t + 3) ^ 5 * (4 * 4 ^ t)) := by
      gcongr
  _ = 4 * (2 * t + 3) ^ 6 * ((1 / 8) ^ t * 4 ^ t) := by ring
  _ ≤ 4 * (5 * t) ^ 6 * ((1 / 8) ^ t * 4 ^ t) := by
      gcongr
      linarith
  _ = 4 * 5 ^ 6 * ((t : ℝ) ^ 6 * (1 / 2) ^ t) := by
      rw [← mul_pow]
      norm_num
      ring

end LMLExplore.Identification.DesignLearning

open LMLExplore.Identification.DesignLearning

namespace Learning.IsAlgEnvSeq

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {hg : ∀ e, Measurable (g e)} {a₀ : α}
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

/-- **Hoeffding's inequality for the records** [EVR26, Note 49, Theorem 3, proof, Step 1]. Along
a run of the sampling rule against the laws of the arms at `θ`, the estimate of an admitted expert
`e` with `|g e| ≤ C` in round `t` is more than `η ≥ 0` away from its value at `θ` with probability
at most `2 exp (-t² η² / (2 C²))`. -/
theorem measure_lt_abs_estimate_sub_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ)) P)
    {t e : ℕ} (he : e ∈ admittedSet S c t) {C : ℝ} (hC : ∀ x, |g e x| ≤ C) {η : ℝ} (hη : 0 ≤ η) :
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
  have hB : MeasurableSet B := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun b _ ↦ ((hg e).comp (measurable_pi_apply b)).sub_const _).norm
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
    (fun _ _ _ ↦ by simp only [Set.mem_univ]) (fun l hl q ↦ ?_) hB fun z z' hz ↦ ?_]
  · refine (mul_le_of_le_one_left' prob_le_one).trans
      ((infinitePi_designLaw_mul_le_abs_sum_sub_le (hg e) hS hC hη (t ^ 2)).trans_eq ?_)
    rw [Nat.cast_pow]
  · filter_upwards [h.action_ae_all_eq_arm] with ω hω _
    rw [hω, ← recordStart_def, arm_recordStart_add a₀ he hl q.isLt, blockArm_of_lt a₀ _ q.isLt]
  · simp only [hBdef, Set.mem_ofPred_eq]
    rw [sum_congr rfl fun b hb ↦ by rw [hz b (mem_range.1 hb)]]

/-- **Hoeffding's maximal inequality for the exploitation** [EVR26, Note 49, Theorem 3, proof,
Step 2]. Along a run of the sampling rule against the laws of the arms at `θ`, in a round `t` with
an admitted expert, let `e` be an expert with `|g e| ≤ C`. The probability that `e` is selected in
round `t` and that the sum of its values on its first `k` exploitation blocks is below its mean at
`θ` by more than `x ≥ 0` for some `k` is at most the probability that `e` is selected times
`exp (-x² / (2 * 2 ^ t * C²))`. -/
theorem measure_sel_eq_and_exploitSum_lt_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ)) P)
    {t e : ℕ} (ht : (admittedSet S c t).Nonempty) {C : ℝ} (hC : ∀ x, |g e x| ≤ C) {x : ℝ}
    (hx : 0 ≤ x) :
    P {ω | sel S c g t (fun k ↦ Y k ω) = e ∧ ∃ k ≤ exploitCount S t e,
        exploitSum S c g t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - x} ≤
      P {ω | sel S c g t (fun k ↦ Y k ω) = e} *
        ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * 2 ^ t * C ^ 2))) := by
  rcases eq_or_ne (S e) 0 with hS | hS
  · -- an expert with an empty shape reads no exploitation block
    simp [exploitCount_def, hS, hx.not_gt]
  set μe : ℝ := (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ
  -- Step 1: the event is that some sum of the centered values of `e` is at least `x`
  set B : Set (ℕ → (Σ a, Fin (S e a)) → 𝓨) :=
    {z | ∃ k ≤ exploitCount S t e, x ≤ ∑ l ∈ range k, (μe - g e (z l))} with hBdef
  have hB : MeasurableSet B := by
    simp only [hBdef, Set.ofPred_exists, Set.ofPred_and]
    exact .iUnion fun k ↦ (MeasurableSet.const _).inter (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun l _ ↦ ((hg e).comp (measurable_pi_apply l)).const_sub _))
  have hsub : {ω | sel S c g t (fun k ↦ Y k ω) = e ∧ ∃ k ≤ exploitCount S t e,
        exploitSum S c g t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - x} ⊆
      {ω | (fun k ↦ Y k ω) ∈ sel S c g t ⁻¹' {e} ∧ (fun l ↦ readBlock (S e)
        (decisionTime t + l * ∑ a, S e a) fun k ↦ Y k ω) ∈ B} := by
    rintro ω ⟨hωe, k, hk, hlt⟩
    rw [exploitSum_of_sel_eq hωe, mul_assoc] at hlt
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hBdef,
      sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    exact ⟨hωe, k, hk, by linarith⟩
  -- Step 2: on the event that `e` is selected, its exploitation blocks are i.i.d., and the maximal
  -- inequality applies to the first `2 ^ t`
  refine (measure_mono hsub).trans ?_
  rw [h.measure_mem_and_seq_readBlock_mem (m := exploitCount S t e) (decisionTime t) (S e)
    (measurable_sel hg t (measurableSet_singleton e)) (fun y y' hyy' ↦ ?_) (fun l hl q ↦ ?_) hB
    fun z z' hz ↦ ?_]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff]
    gcongr
    refine (measure_mono fun z hz ↦ ?_).trans
      ((infinitePi_designLaw_exists_le_sum_sub_le (hg e) hS hC hx (2 ^ t)).trans_eq ?_)
    · obtain ⟨k, hk, hkx⟩ := hz
      exact ⟨k, hk.trans (exploitCount_le_two_pow t e), hkx⟩
    · rw [Nat.cast_pow, Nat.cast_ofNat]
  · simp only [Set.mem_preimage, dependsOn_sel t hyy']
  · filter_upwards [h.action_ae_all_eq_arm] with ω hω hωe
    rw [hω, arm_decisionTime_add a₀ ht (Set.mem_singleton_iff.1 hωe) hl q.isLt,
      blockArm_of_lt a₀ _ q.isLt]
  · simp only [hBdef, Set.mem_ofPred_eq]
    refine propext (exists_congr fun k ↦ and_congr_right fun hk ↦ ?_)
    rw [sum_congr rfl fun l hl ↦ by rw [hz l ((mem_range.1 hl).trans_le hk)]]

/-! ### The bad rounds are summable -/

/-- Along a run of the sampling rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for
every expert, the estimate of some admitted expert in round `t` is more than `η ≥ 0` away from its
value at `θ` with probability at most `2 (log₂ t + 1) exp (-t² η² / (2 log₂² t))`. -/
private lemma measure_biUnion_lt_abs_estimate_sub_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 ≤ η) (t : ℕ) :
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
      h.measure_lt_abs_estimate_sub_le he (abs_le_log_of_mem_admittedSet (hc e) he) hη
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
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 ≤ η) {t : ℕ} (ht : (admittedSet S c t).Nonempty) :
    P (⋃ e ∈ admittedSet S c t, {ω | sel S c g t (fun k ↦ Y k ω) = e ∧ ∃ k ≤ exploitCount S t e,
        exploitSum S c g t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - η * 2 ^ t}) ≤
      ENNReal.ofReal (Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2))) := by
  set b := Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2))
  have hdisj : (admittedSet S c t : Set ℕ).PairwiseDisjoint
      fun e ↦ {ω : Ω | sel S c g t (fun k ↦ Y k ω) = e} :=
    fun e _ e' _ hee' ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hee' (h1.symm.trans h2)
  have hY : Measurable fun ω k ↦ Y k ω := Measurable.of_eval fun k ↦ h.measurable_feedback k
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc ∑ e ∈ admittedSet S c t, P {ω | sel S c g t (fun k ↦ Y k ω) = e ∧
        ∃ k ≤ exploitCount S t e, exploitSum S c g t k (fun k ↦ Y k ω) <
          k * (∑ a, S e a : ℕ) * task.expertValue (S e) (g e) θ - η * 2 ^ t}
  _ ≤ ∑ e ∈ admittedSet S c t, P {ω | sel S c g t (fun k ↦ Y k ω) = e} * ENNReal.ofReal b := by
      refine sum_le_sum fun e he ↦ (h.measure_sel_eq_and_exploitSum_lt_le ht
        (abs_le_log_of_mem_admittedSet (hc e) he) (by positivity)).trans_eq ?_
      congr 3
      field_simp
  _ = P (⋃ e ∈ admittedSet S c t, {ω | sel S c g t (fun k ↦ Y k ω) = e}) * ENNReal.ofReal b := by
      rw [← sum_mul, measure_biUnion_finset hdisj fun e _ ↦
        (measurable_sel hg t).comp hY (measurableSet_singleton e)]
  _ ≤ ENNReal.ofReal b := mul_le_of_le_one_left' prob_le_one

/-- **The probability of a bad round** [EVR26, Note 49, Theorem 3, proof, Steps 1 and 2]. Along a
run of the sampling rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for every expert,
round `t` is bad for the tolerance `η ≥ 0` with probability at most
`2 (log₂ t + 1) exp (-t² η² / (2 log₂² t)) + exp (-η² 2 ^ t / (2 log₂² t))`. -/
theorem measure_not_isGoodRound_le
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 ≤ η) (t : ℕ) :
    P {ω | ¬ IsGoodRound S c g task θ η t fun k ↦ Y k ω} ≤ ENNReal.ofReal
      (2 * (Nat.log 2 t + 1) * Real.exp (-(t ^ 2 * η ^ 2) / (2 * (Nat.log 2 t : ℝ) ^ 2)) +
        Real.exp (-(η ^ 2 * 2 ^ t) / (2 * (Nat.log 2 t : ℝ) ^ 2))) := by
  rcases (admittedSet S c t).eq_empty_or_nonempty with hA | hA
  · -- with no admitted expert, every round is good
    have hgood (y : ℕ → 𝓨) : IsGoodRound S c g task θ η t y :=
      ⟨fun e he ↦ by simp [hA] at he, fun h ↦ by simp [hA] at h⟩
    simp [hgood]
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  -- a bad round has a bad estimate or a bad exploitation
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_union_le _ _).trans (add_le_add
    (h.measure_biUnion_lt_abs_estimate_sub_le hc hη t)
    (h.measure_biUnion_exploitSum_lt_le hc hη hA)))
  rw [Set.mem_ofPred_eq] at hω
  by_contra hω'
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_or, not_exists,
    not_and, not_lt] at hω'
  exact hω ⟨hω'.1, fun ht ↦ hω'.2 _ (sel_mem_admittedSet ht _) rfl⟩

/-- **The bad rounds are summable against the lengths of the windows** [EVR26, Note 49, Theorem 3,
proof, Step 4]. Along a run of the sampling rule against the laws of the arms at `θ`, with
`|g e| ≤ c e` for every expert, `∑ t, P(round t is bad) * roundStart (2 t + 2) < ∞` for every
tolerance `η > 0`. -/
theorem tsum_measure_not_isGoodRound_mul_roundStart_ne_top
    (h : IsAlgEnvSeq O X Y (samplingRule S c g hg a₀) (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) {η : ℝ} (hη : 0 < η) :
    ∑' t, P {ω | ¬ IsGoodRound S c g task θ η t fun k ↦ Y k ω} * roundStart (2 * t + 2) ≠ ∞ := by
  refine ne_top_of_le_ne_top (summable_bound_mul_roundStart hη).tsum_ofReal_ne_top
    (tsum_le_tsum fun t ↦ ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  gcongr
  exact h.measure_not_isGoodRound_le hc hη.le t

end Learning.IsAlgEnvSeq
