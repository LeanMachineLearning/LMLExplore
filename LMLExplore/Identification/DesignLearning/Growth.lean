/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.GoodRounds
public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.Analysis.SpecificLimits.Normed
import LMLExplore.Order.Interval.Finset.Nat
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The algorithm that learns the design: growth of the wealth

Along a run of the sampling rule of a decision rule
(`LMLExplore.Identification.DesignLearning.samplingRule`), with `|g e| ≤ c e` for every expert (a
standing assumption below), consider rounds that are good for a tolerance `η > 0`
(`DesignLearning.IsGoodRound`) and whose selected experts have values at least `w > 0` at the model
`θ`. If the selected expert of such a round `t` has the answer `i`, its exploitation adds about
`2 ^ t` times its value to the log-wealth of `i`, and otherwise the log-wealth of `i` does not
change. The rounds before half the round of `n` lose at most a negligible part of it. So for every
large `n`, if the rounds from half the round of `n` to the round of `n` are of this form, and the
experts selected in the last ones, a number that depends on `η` and `w` only, have the answer `i`,
the log-wealth of `i` after `n` rounds is at least `(w - 5 η) n` [DS26, proof of Theorem 6.10]. The
bound on `n` does not depend on the rule. With the summable bounds on the bad rounds,
`∑ n, P(logWealth i n < (w - 5 η) n) < ∞` for every decision rule that, for some `d ≠ 0`, selects in
every large round `t` such an expert of the answer `i` if the rounds from `t / d` to `t` are good.

The algorithm that learns the design is the case of the selection of the largest estimate. Let the
expert `e₀` have a value above `D ≥ 0`, and let the experts of the answers other than `i` have
nonpositive values. In a good round whose admitted experts include `e₀`, the selected expert has a
value at least that of `e₀` minus `2 η`, hence the answer `i` for a small `η`. So
`∑ n, P(logWealth i n < D n) < ∞`.

At an admissible model `θ` with the single correct answer `i` at which the experts determine `D*`,
this holds for every `0 ≤ D < D*`: the values of the experts of the answer `i` approach `D*`, and
the experts of the other answers have nonpositive values at `θ`, an alternative to their answers. So
if `D* > 0`, almost surely `D n ≤ logWealth i n` eventually, for every `D < D*` (Borel–Cantelli).

## Main statements

* `LMLExplore.Identification.DesignLearning.eventually_le_mul_two_pow_roundOf`: `n ≤ C 2 ^ r` for
  the round `r` of every large enough time `n`, for every `C > 2`.
* `LMLExplore.Identification.DesignLearning.eventually_le_logWealth_of_isGoodRound`: the log-wealth
  grows on a window of good rounds, for every decision rule.
* `LMLExplore.Identification.DesignLearning.eventually_le_logWealth_dec_pred_of_isGoodRound`: the
  log-wealth of some answer grows on such a window, even if the rule changes its answers.
* `LMLExplore.Identification.DesignLearning.logWealth_le_of_isGoodRound`: the log-wealth of an
  answer is at most about `V 2 ^ (t + 1)` until the end of round `t`, if the selected experts with
  this answer have values at most `V`.
* `Learning.IsAlgEnvSeq.tsum_measure_logWealth_lt_ne_top_of_isGoodRound`: the probabilities of a
  slow growth are summable, for a decision rule that selects good experts of one answer.
* `Learning.IsAlgEnvSeq.tsum_measure_logWealth_lt_ne_top_of_lt_expertValue`,
  `Learning.IsAlgEnvSeq.tsum_measure_logWealth_lt_ne_top`: the same for the selection of the
  largest estimate.
* `Learning.IsAlgEnvSeq.ae_eventually_le_logWealth`: for this selection, almost sure growth at every
  rate below `D*`, if `D* > 0`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearningAux4.lean` and
`EValuesResearch/Results/DesignLearningAux3.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The nonpositive values of the
experts of the wrong answers come from `IdentTask.IsExpert.expertValue_nonpos`. The case of any
decision rule is adapted from
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/Growth.lean` in the same project at
commit `6db2ef6`, and the upper bounds from
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/UpperGrowth.lean` at the same commit,
where the bound `V` is for the values of all the experts.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Filter LMLExplore.Identification
open scoped ENNReal

namespace LMLExplore.Identification.DesignLearning

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] {m𝓨 : MeasurableSpace 𝓨} {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {dec : ℕ → (ℕ → 𝓨) → ℕ} {j : ℕ → ℐ} {i : ℐ}

/-! ### The log-wealth over a round -/

variable (S) in
/-- The number of exploitation blocks of the expert `e` in round `t` completed by time `n`. -/
private def completedBlocks (t e n : ℕ) : ℕ :=
  min (exploitCount S t e) ((n - decisionTime t) / ∑ a, S e a)

/-- Before the decision of round `t`, no exploitation block of round `t` is completed. -/
private lemma completedBlocks_of_le {t e n : ℕ} (hn : n ≤ decisionTime t) :
    completedBlocks S t e n = 0 := by
  rw [completedBlocks, Nat.sub_eq_zero_of_le hn, Nat.zero_div, Nat.min_zero]

/-- By the end of the exploitation block `k` of the expert `e`, `k + 1` blocks are completed, and
one step before `k` blocks. -/
private lemma completedBlocks_of_eq {t e k n : ℕ} (hk : k < exploitCount S t e)
    (hn : n + 1 = decisionTime t + (k + 1) * ∑ a, S e a) :
    completedBlocks S t e n = k ∧ completedBlocks S t e (n + 1) = k + 1 := by
  have hN := pos_of_lt_exploitCount hk
  have h1 : (n - decisionTime t) / ∑ a, S e a = k := by
    rw [add_one_mul] at hn
    rw [show n - decisionTime t = (∑ a, S e a - 1) + k * ∑ a, S e a by omega,
      Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (n + 1 - decisionTime t) / ∑ a, S e a = k + 1 := by
    rw [hn, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hN]
  rw [completedBlocks, completedBlocks, h1, h2]
  omega

/-- If no exploitation block of the expert `e` ends at time `n + 1`, the number of completed
blocks does not change. -/
private lemma completedBlocks_succ_of_not {t e n : ℕ} (hn : ¬ IsExploitEnd S t e (n + 1)) :
    completedBlocks S t e (n + 1) = completedBlocks S t e n := by
  rcases le_or_gt (n + 1) (decisionTime t) with hD | hD
  · rw [completedBlocks_of_le hD, completedBlocks_of_le (by omega)]
  rw [completedBlocks, completedBlocks, Nat.sub_add_comm (by omega), Nat.succ_div]
  split_ifs with hdvd
  · -- a block ends at time `n + 1`, after the last block of `e`
    have h : exploitCount S t e ≤ (n - decisionTime t) / ∑ a, S e a := by
      by_contra! h
      refine hn (isExploitEnd_iff.2 ⟨_, h, ?_⟩)
      rw [← Nat.succ_div_of_dvd hdvd, Nat.div_mul_cancel hdvd]
      omega
    omega
  · rw [add_zero]

/-- By time `n` in round `t`, the completed exploitation blocks of the expert `e` cover the
exploitation up to a block. -/
private lemma lt_add_completedBlocks_mul_add {t e n : ℕ} (hN : 0 < ∑ a, S e a)
    (hn : n ≤ roundStart (t + 1)) :
    n < decisionTime t + completedBlocks S t e n * ∑ a, S e a + ∑ a, S e a := by
  rw [roundStart_succ_eq_decisionTime_add] at hn
  have h1 := Nat.lt_div_mul_add (a := 2 ^ t) hN
  have h2 := Nat.lt_div_mul_add (a := n - decisionTime t) hN
  rw [completedBlocks, exploitCount_def]
  rcases min_choice (2 ^ t / ∑ a, S e a) ((n - decisionTime t) / ∑ a, S e a) with h | h <;>
    rw [h] <;> omega

/-- **The log-wealth over a round.** In round `t`, the log-wealth of `i` grows by the sum of the
values of the selected expert on its completed exploitation blocks, if some expert is admitted and
the selected expert has answer `i`, and it does not change otherwise. -/
private lemma logWealth_sub_logWealth_roundStart [DecidableEq ℐ] {t n : ℕ} (h1 : roundStart t ≤ n)
    (h2 : n ≤ roundStart (t + 1)) (y : ℕ → 𝓨) :
    logWealth S c g dec j i n y - logWealth S c g dec j i (roundStart t) y =
      if (admittedSet S c t).Nonempty ∧ j (dec t y) = i then
        exploitSum S g dec t (completedBlocks S t (dec t y) n) y else 0 := by
  induction n, h1 using Nat.le_induction with
  | base => simp [completedBlocks_of_le (roundStart_le_decisionTime t)]
  | succ n hn ih =>
    have hround : roundOf n = t := roundOf_eq_of_le_of_lt hn (by omega)
    rw [logWealth_succ, add_sub_right_comm, ih (by omega)]
    by_cases hcond : (admittedSet S c t).Nonempty ∧ j (dec t y) = i
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hend : IsExploitEnd S t (dec t y) (n + 1)
      · obtain ⟨k, hk, hkn⟩ := isExploitEnd_iff.1 hend
        obtain ⟨hk1, hk2⟩ := completedBlocks_of_eq hk hkn
        rw [hk1, hk2, exploitSum_succ, logWealthInc_eq_of_isExploitEnd hcond.1 rfl hcond.2 hk hkn]
      · rw [completedBlocks_succ_of_not hend, logWealthInc_eq_zero (e := dec t y)
          (by rw [hround]) (by rw [hround]; exact fun h ↦ hend h.2), add_zero]
    · rw [ite_eq_right hcond, ite_eq_right hcond, logWealthInc_def, hround,
        ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1⟩, add_zero]

/-- With `|g e| ≤ c e` for every expert, the log-wealth loses at most `log₂ t 2 ^ t` in any
round `t`. -/
lemma neg_le_logWealth_sub (hdec : IsDecisionRule S c dec) (hc : ∀ e y, |g e y| ≤ c e) {t n : ℕ}
    (h1 : roundStart t ≤ n) (h2 : n ≤ roundStart (t + 1)) (y : ℕ → 𝓨) : -(Nat.log 2 t * 2 ^ t : ℝ) ≤
      logWealth S c g dec j i n y - logWealth S c g dec j i (roundStart t) y := by
  classical
  rw [logWealth_sub_logWealth_roundStart h1 h2]
  split_ifs with hcond
  swap
  · exact neg_nonpos.2 (by positivity)
  refine neg_le_of_abs_le ((abs_exploitSum_le (abs_le_log_of_mem_admittedSet (hc _)
    (hdec.mem_admittedSet hcond.1 y)) _).trans ?_)
  have hk : completedBlocks S t (dec t y) n ≤ 2 ^ t :=
    (min_le_left _ _).trans (exploitCount_le_two_pow t _)
  rw [mul_comm]
  gcongr
  exact_mod_cast hk

/-- With `|g e| ≤ c e` for every expert, the rounds before round `t` lose at most `t 2 ^ t` in
total. -/
lemma neg_le_logWealth_roundStart (hdec : IsDecisionRule S c dec) (hc : ∀ e y, |g e y| ≤ c e)
    (t : ℕ) (y : ℕ → 𝓨) :
    -(t * 2 ^ t : ℝ) ≤ logWealth S c g dec j i (roundStart t) y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := neg_le_logWealth_sub (j := j) (i := i) hdec hc
      (strictMono_roundStart.monotone (Nat.le_add_right t 1)) le_rfl y
    have hlog : (Nat.log 2 t : ℝ) * 2 ^ t ≤ t * 2 ^ t := by
      gcongr
      exact Nat.log_le_self 2 t
    have h0 : (0 : ℝ) < 2 ^ t := by positivity
    push_cast [pow_succ]
    linarith

section Good

variable [MeasurableSpace α] {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}

/-- In a good round in which the value of the selected expert is nonnegative, the log-wealth of any
answer loses at most `η 2 ^ t`. -/
private lemma neg_le_logWealth_sub_of_isGoodRound {t n : ℕ} {η : ℝ} (hη : 0 ≤ η) {y : ℕ → 𝓨}
    (hv : 0 ≤ task.expertValue (S (dec t y)) (g (dec t y)) θ)
    (hgood : IsGoodRound S c g dec task θ η t y) (h1 : roundStart t ≤ n)
    (h2 : n ≤ roundStart (t + 1)) :
    -(η * 2 ^ t) ≤ logWealth S c g dec j i n y - logWealth S c g dec j i (roundStart t) y := by
  classical
  rw [logWealth_sub_logWealth_roundStart h1 h2]
  split_ifs with hcond
  · refine le_trans ?_ (hgood.sub_le_exploitSum hcond.1 _ (min_le_left _ _))
    rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (by positivity)
  · exact neg_nonpos.2 (by positivity)

/-- **The gain of a good round** [DS26, proof of Theorem 6.10]. In a good round `t` with an admitted
expert, in which the selected expert has the answer `i` and a value at least `w > 0`, by the time
`n` of round `t` the log-wealth of `i` has gained at least
`(n - decisionTime t - log₂ t) w - η 2 ^ t`. -/
private lemma le_logWealth_sub_of_isGoodRound (hdec : IsDecisionRule S c dec) {t n : ℕ}
    (hA : (admittedSet S c t).Nonempty) {η w : ℝ} (hw0 : 0 < w) {y : ℕ → 𝓨}
    (hv : w ≤ task.expertValue (S (dec t y)) (g (dec t y)) θ) (hje : j (dec t y) = i)
    (hgood : IsGoodRound S c g dec task θ η t y) (h1 : roundStart t ≤ n)
    (h2 : n ≤ roundStart (t + 1)) :
    ((n : ℝ) - decisionTime t - Nat.log 2 t) * w - η * 2 ^ t ≤
      logWealth S c g dec j i n y - logWealth S c g dec j i (roundStart t) y := by
  classical
  set e := dec t y
  have he : e ∈ admittedSet S c t := hdec.mem_admittedSet hA y
  have hN : 0 < ∑ a, S e a := by
    refine Nat.pos_of_ne_zero fun h ↦ ?_
    rw [IdentTask.expertValue_def, h, Nat.cast_zero, div_zero] at hv
    linarith
  rw [logWealth_sub_logWealth_roundStart h1 h2, ite_eq_left ⟨hA, hje⟩]
  refine le_trans ?_ (hgood.sub_le_exploitSum hA _ (min_le_left _ _))
  -- the completed blocks have at least `n - decisionTime t - log₂ t` rounds
  set q := completedBlocks S t e n
  have hq : (n : ℝ) - decisionTime t - Nat.log 2 t ≤ q * (∑ a, S e a : ℕ) := by
    have h : n < decisionTime t + q * ∑ a, S e a + ∑ a, S e a :=
      lt_add_completedBlocks_mul_add hN h2
    have hNL := (le_log_of_mem_admittedSet he).2.1
    have : (n : ℝ) ≤ decisionTime t + q * (∑ a, S e a : ℕ) + Nat.log 2 t := by
      exact_mod_cast h.le.trans (Nat.add_le_add_left hNL _)
    linarith
  gcongr

/-- If `|g e| ≤ c e` for every expert, and the rounds from `p` to `q - 1` are good for the tolerance
`η ≥ 0` and select experts of nonnegative values, the log-wealth of any answer at the start of round
`q ≥ p` is at least `-(η 2 ^ q) - p 2 ^ p`. -/
private lemma neg_le_logWealth_roundStart_of_isGoodRound (hdec : IsDecisionRule S c dec)
    (hc : ∀ e y, |g e y| ≤ c e) {p q : ℕ} (hpq : p ≤ q) {η : ℝ} (hη : 0 ≤ η) {y : ℕ → 𝓨}
    (hv : ∀ u ∈ Ico p q, 0 ≤ task.expertValue (S (dec u y)) (g (dec u y)) θ)
    (hgood : ∀ u ∈ Ico p q, IsGoodRound S c g dec task θ η u y) :
    -(η * 2 ^ q) - p * 2 ^ p ≤ logWealth S c g dec j i (roundStart q) y := by
  induction q, hpq using Nat.le_induction with
  | base =>
    have h := neg_le_logWealth_roundStart (j := j) (i := i) hdec hc p y
    have h0 : 0 ≤ η * 2 ^ p := by positivity
    linarith
  | succ q hpq ih =>
    have hq : q ∈ Ico p (q + 1) := mem_Ico.2 ⟨hpq, q.lt_succ_self⟩
    have hsub : Ico p q ⊆ Ico p (q + 1) := Ico_subset_Ico_right (Nat.le_add_right q 1)
    have h := neg_le_logWealth_sub_of_isGoodRound (j := j) (i := i) hη (hv q hq) (hgood q hq)
      (strictMono_roundStart.monotone (Nat.le_add_right q 1)) le_rfl
    have ih := ih (fun u hu ↦ hv u (hsub hu)) fun u hu ↦ hgood u (hsub hu)
    rw [pow_succ]
    linarith

/-- **The gain of a window of good rounds** [DS26, proof of Theorem 6.10]. If `|g e| ≤ c e` for
every expert, the rounds from `p` to the round `t` of the time `n` are good for the tolerance
`η ≥ 0` and their selected experts have values at least `w > 0`, and the rounds from `q ∈ [p, t]` to
`t` admit an expert and select experts of the answer `i`, then the log-wealth of `i` after `n`
rounds is at least
`(n - roundStart q - ∑ u ≤ t, (explLen u + log₂ u)) w - η 2 ^ (t + 1) - p 2 ^ p`. -/
private lemma le_logWealth_of_isGoodRound_of_Icc (hdec : IsDecisionRule S c dec)
    (hc : ∀ e y, |g e y| ≤ c e) {p q t n : ℕ} (hpq : p ≤ q) (hqt : q ≤ t)
    (hA : ∀ u ∈ Icc q t, (admittedSet S c u).Nonempty) {η w : ℝ} (hη : 0 ≤ η) (hw0 : 0 < w)
    {y : ℕ → 𝓨} (hv : ∀ u ∈ Icc p t, w ≤ task.expertValue (S (dec u y)) (g (dec u y)) θ)
    (hgood : ∀ u ∈ Icc p t, IsGoodRound S c g dec task θ η u y)
    (hi : ∀ u ∈ Icc q t, j (dec u y) = i) (h1 : roundStart t ≤ n) (h2 : n ≤ roundStart (t + 1)) :
    ((n : ℝ) - roundStart q - (∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) : ℕ)) * w -
      η * 2 ^ (t + 1) - p * 2 ^ p ≤ logWealth S c g dec j i n y := by
  have hsub : Ico p q ⊆ Icc p t := fun u hu ↦
    mem_Icc.2 ⟨(mem_Ico.1 hu).1, (mem_Ico.1 hu).2.le.trans hqt⟩
  -- the gain of one round from `q` on, in terms of the start of the round
  have hstep {u m : ℕ} (hu : u ∈ Icc q t) (hm1 : roundStart u ≤ m) (hm2 : m ≤ roundStart (u + 1)) :
      ((m : ℝ) - roundStart u) * w - (explLen u + Nat.log 2 u : ℕ) * w - η * 2 ^ u ≤
        logWealth S c g dec j i m y - logWealth S c g dec j i (roundStart u) y := by
    have hu' : u ∈ Icc p t := mem_Icc.2 ⟨hpq.trans (mem_Icc.1 hu).1, (mem_Icc.1 hu).2⟩
    refine le_trans (le_of_eq ?_) (le_logWealth_sub_of_isGoodRound hdec (hA u hu) hw0 (hv u hu')
      (hi u hu) (hgood u hu') hm1 hm2)
    rw [decisionTime_def]
    push_cast
    ring
  -- the gain at the start of the rounds from `q` on
  have key (u : ℕ) (hqu : q ≤ u) (hut : u ≤ t) :
      ((roundStart u : ℝ) - roundStart q - (∑ v ∈ range u, (explLen v + Nat.log 2 v) : ℕ)) * w -
        η * 2 ^ u - p * 2 ^ p ≤ logWealth S c g dec j i (roundStart u) y := by
    induction u, hqu using Nat.le_induction with
    | base =>
      have h := neg_le_logWealth_roundStart_of_isGoodRound (j := j) (i := i) hdec hc hpq hη
        (fun u hu ↦ hw0.le.trans (hv u (hsub hu))) fun u hu ↦ hgood u (hsub hu)
      have h0 : 0 ≤ (∑ v ∈ range q, (explLen v + Nat.log 2 v) : ℕ) * w := by positivity
      linarith
    | succ u hqu ih =>
      have h := hstep (mem_Icc.2 ⟨hqu, by omega⟩)
        (strictMono_roundStart.monotone (Nat.le_add_right u 1)) le_rfl
      have ih := ih (by omega)
      rw [sum_range_succ, pow_succ]
      push_cast at h ih ⊢
      linarith
  have h := hstep (mem_Icc.2 ⟨hqt, le_rfl⟩) h1 h2
  have ht := key t hqt le_rfl
  rw [sum_range_succ, pow_succ]
  push_cast at h ht ⊢
  linarith

/-! ### Upper bounds on the log-wealth -/

/-- **The gain of a round is at most about `V 2 ^ t`.** In a round `t` that is good for the opposite
functions `-g e` and the tolerance `η ≥ 0`, if the selected expert has a value at most `V ≥ 0` or an
answer other than `i`, the log-wealth of `i` gains at most `(V + η) 2 ^ t` by any time `n` of the
round. -/
lemma logWealth_sub_le_of_isGoodRound {t n : ℕ} {V η : ℝ} (hV : 0 ≤ V) (hη : 0 ≤ η) {y : ℕ → 𝓨}
    (hv : j (dec t y) = i → task.expertValue (S (dec t y)) (g (dec t y)) θ ≤ V)
    (hgood : IsGoodRound S c (-g) dec task θ η t y) (h1 : roundStart t ≤ n)
    (h2 : n ≤ roundStart (t + 1)) :
    logWealth S c g dec j i n y - logWealth S c g dec j i (roundStart t) y ≤ (V + η) * 2 ^ t := by
  classical
  have heq := logWealth_sub_logWealth_roundStart (S := S) (c := c) (g := -g) (dec := dec) (j := j)
    (i := i) h1 h2 y
  rw [logWealth_neg, logWealth_neg] at heq
  split_ifs at heq with hcond
  · set k := completedBlocks S t (dec t y) n
    have hk : k ≤ exploitCount S t (dec t y) := min_le_left _ _
    have h := hgood.sub_le_exploitSum hcond.1 k hk
    rw [Pi.neg_apply, IdentTask.expertValue_neg] at h
    have hkN : (k : ℝ) * (∑ a, S (dec t y) a : ℕ) ≤ 2 ^ t := by
      exact_mod_cast (Nat.mul_le_mul_right _ hk).trans (exploitCount_mul_le t _)
    have h3 : (k : ℝ) * (∑ a, S (dec t y) a : ℕ) * task.expertValue (S (dec t y))
        (g (dec t y)) θ ≤ 2 ^ t * V :=
      (mul_le_mul_of_nonneg_left (hv hcond.2) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hkN hV)
    linarith
  · have : 0 ≤ (V + η) * 2 ^ t := by positivity
    linarith

/-- **The log-wealth at the start of a round is at most about `V 2 ^ t`.** With `|g e| ≤ c e` for
every expert, if the rounds from `p` to `t - 1` are good for the opposite functions `-g e` and the
tolerance `η ≥ 0`, and those of their selected experts that have the answer `i` have values at most
`V ≥ 0`, the log-wealth of `i` at the start of round `t ≥ p` is at most
`(V + η) 2 ^ t + p 2 ^ p`. -/
lemma logWealth_roundStart_le_of_isGoodRound (hdec : IsDecisionRule S c dec)
    (hc : ∀ e y, |g e y| ≤ c e) {V η : ℝ} (hV : 0 ≤ V) (hη : 0 ≤ η) {p t : ℕ} (hpt : p ≤ t)
    {y : ℕ → 𝓨} (hv : ∀ u ∈ Ico p t, j (dec u y) = i →
      task.expertValue (S (dec u y)) (g (dec u y)) θ ≤ V)
    (hgood : ∀ u ∈ Ico p t, IsGoodRound S c (-g) dec task θ η u y) :
    logWealth S c g dec j i (roundStart t) y ≤ (V + η) * 2 ^ t + p * 2 ^ p := by
  induction t, hpt using Nat.le_induction with
  | base =>
    have h := neg_le_logWealth_roundStart (g := -g) (j := j) (i := i) hdec
      (fun e y ↦ by simpa using hc e y) p y
    rw [logWealth_neg] at h
    have h0 : 0 ≤ (V + η) * 2 ^ p := by positivity
    linarith
  | succ t hpt ih =>
    have ht : t ∈ Ico p (t + 1) := mem_Ico.2 ⟨hpt, t.lt_succ_self⟩
    have hsub : Ico p t ⊆ Ico p (t + 1) := Ico_subset_Ico_right (Nat.le_add_right t 1)
    have h := logWealth_sub_le_of_isGoodRound hV hη (hv t ht) (hgood t ht)
      (strictMono_roundStart.monotone (Nat.le_add_right t 1)) le_rfl
    have ih := ih (fun u hu ↦ hv u (hsub hu)) fun u hu ↦ hgood u (hsub hu)
    rw [pow_succ]
    linarith

/-- **The log-wealth is at most about `V 2 ^ (t + 1)` until the end of round `t`.** With
`|g e| ≤ c e` for every expert, if the rounds from `p` to `t` are good for the opposite functions
`-g e` and the tolerance `η ≥ 0`, and those of their selected experts that have the answer `i` have
values at most `V ≥ 0`, the log-wealth of `i` after `n ≤ roundStart (t + 1)` rounds is at most
`(V + η) 2 ^ (t + 1) + p 2 ^ p`. -/
theorem logWealth_le_of_isGoodRound (hdec : IsDecisionRule S c dec) (hc : ∀ e y, |g e y| ≤ c e)
    {V η : ℝ} (hV : 0 ≤ V) (hη : 0 ≤ η) {p t n : ℕ} (hpt : p ≤ t) {y : ℕ → 𝓨}
    (hv : ∀ u ∈ Icc p t, j (dec u y) = i → task.expertValue (S (dec u y)) (g (dec u y)) θ ≤ V)
    (hgood : ∀ u ∈ Icc p t, IsGoodRound S c (-g) dec task θ η u y)
    (hn : n ≤ roundStart (t + 1)) :
    logWealth S c g dec j i n y ≤ (V + η) * 2 ^ (t + 1) + p * 2 ^ p := by
  rcases hn.eq_or_lt with rfl | hn
  · have hsub : Ico p (t + 1) ⊆ Icc p t := fun u hu ↦ by rw [mem_Ico] at hu; rw [mem_Icc]; omega
    exact logWealth_roundStart_le_of_isGoodRound hdec hc hV hη (hpt.trans (Nat.le_add_right t 1))
      (fun u hu ↦ hv u (hsub hu)) fun u hu ↦ hgood u (hsub hu)
  -- the round `s ≤ t` of `n`
  set s := roundOf n
  have hst : s ≤ t := roundOf_le_iff.2 hn
  have hs1 : roundStart s ≤ n := roundStart_roundOf_le n
  have hs2 : n ≤ roundStart (s + 1) := (lt_roundStart_roundOf_succ n).le
  rcases le_or_gt p s with hps | hps
  · have hsub : Ico p s ⊆ Icc p t := fun u hu ↦ by rw [mem_Ico] at hu; rw [mem_Icc]; omega
    have hs : s ∈ Icc p t := mem_Icc.2 ⟨hps, hst⟩
    have h1 := logWealth_roundStart_le_of_isGoodRound hdec hc hV hη hps
      (fun u hu ↦ hv u (hsub hu)) fun u hu ↦ hgood u (hsub hu)
    have h2 := logWealth_sub_le_of_isGoodRound hV hη (hv s hs) (hgood s hs) hs1 hs2
    have h3 : (V + η) * 2 ^ (s + 1) ≤ (V + η) * 2 ^ (t + 1) := by
      gcongr
      exact one_le_two
    rw [pow_succ _ s] at h3
    linarith
  · -- before round `p`, the trivial bound
    have hc' (e : ℕ) (x : (Σ a, Fin (S e a)) → 𝓨) : |(-g) e x| ≤ c e := by simpa using hc e x
    have h1 := neg_le_logWealth_roundStart (j := j) (i := i) hdec hc' s y
    have h2 := neg_le_logWealth_sub (j := j) (i := i) hdec hc' hs1 hs2 y
    rw [logWealth_neg] at h1 h2
    rw [logWealth_neg] at h2
    have hsp : (s : ℝ) * 2 ^ (s + 1) ≤ p * 2 ^ p := by
      gcongr
      exacts [one_le_two, hps]
    have hlog : (Nat.log 2 s : ℝ) * 2 ^ s ≤ s * 2 ^ s := by
      gcongr
      exact Nat.log_le_self 2 s
    have h0 : 0 ≤ (V + η) * 2 ^ (t + 1) := by positivity
    rw [pow_succ] at hsp
    linarith

end Good

/-- The terms lost before and in the window of round `t` are eventually at most `η 2 ^ t`. -/
private lemma eventually_mul_pow_mul_two_pow_half_le {A η : ℝ} (hA : 0 < A) (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, A * (t + 1) ^ 5 * 2 ^ (t / 2) ≤ η * 2 ^ t := by
  filter_upwards [(LMLExplore.isLittleO_pow_mul_pow_div_const_pow one_lt_two 5 le_rfl).bound
    (by positivity : 0 < η / (A * 2 ^ 5)), eventually_ge_atTop 1] with t ht ht1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at ht
  have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  calc A * (t + 1) ^ 5 * 2 ^ (t / 2) ≤ A * (2 * t) ^ 5 * 2 ^ (t / 2) := by
        gcongr
        linarith
  _ = (t : ℝ) ^ 5 * 2 ^ (t / 2) * (A * 2 ^ 5) := by ring
  _ ≤ η * 2 ^ t := ht

/-- The explorations of the first `t + 1` rounds, with `log₂ u` more for every round `u`, have a
total length of at most `2 (t + 1) ^ 5`. -/
private lemma sum_explLen_add_log_le (t : ℕ) :
    ∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) ≤ 2 * (t + 1) ^ 5 := by
  have h (u : ℕ) (hu : u ∈ range (t + 1)) : explLen u + Nat.log 2 u ≤ 2 * (t + 1) ^ 4 := by
    have hu' : u + 1 ≤ t + 1 := Nat.add_one_le_iff.2 (mem_range.1 hu)
    have h1 := (explLen_le u).trans (Nat.pow_le_pow_left hu' 4)
    have h2 := Nat.log_le_self 2 u
    have h3 := Nat.le_self_pow (n := 4) (by norm_num) (t + 1)
    omega
  refine (sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [card_range, smul_eq_mul]
  ring

/-- The terms lost in the window from round `t / 2` to round `t` are eventually at most
`η 2 ^ t`. -/
private lemma eventually_lost_le {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, 2 * ((∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) : ℕ) : ℝ) * w +
      (t / 2 : ℕ) * 2 ^ (t / 2) ≤ η * 2 ^ t := by
  filter_upwards [eventually_mul_pow_mul_two_pow_half_le (by positivity : 0 < 4 * w + 1) hη]
    with t ht
  refine le_trans ?_ ht
  have h2p : (1 : ℝ) ≤ 2 ^ (t / 2) := one_le_pow₀ one_le_two
  have hE : ((∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) : ℕ) : ℝ) ≤
      2 * (t + 1) ^ 5 * 2 ^ (t / 2) := by
    refine (le_mul_of_one_le_right (by positivity) h2p).trans' ?_
    exact_mod_cast sum_explLen_add_log_le t
  have hp : ((t / 2 : ℕ) : ℝ) * 2 ^ (t / 2) ≤ (t + 1) ^ 5 * 2 ^ (t / 2) := by
    gcongr
    exact_mod_cast ((Nat.div_le_self t 2).trans (Nat.le_succ t)).trans
      (Nat.le_self_pow (by norm_num) _)
  linarith [mul_le_mul_of_nonneg_right hE hw.le]

/-- Round `T ≤ t + 1` starts at time at most `2 ^ T` plus the total length of the explorations of
the rounds up to `t`, with `log₂ u` more for every round `u`. -/
private lemma roundStart_le_sum_explLen_add_two_pow {T t : ℕ} (hT : T ≤ t + 1) :
    roundStart T ≤ ∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) + 2 ^ T := by
  have h1 := roundStart_add_one T
  have h2 : ∑ u ∈ range T, explLen u ≤ ∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) :=
    (sum_le_sum_of_subset (range_mono hT)).trans (sum_le_sum fun _ _ ↦ Nat.le_add_right _ _)
  omega

/-- **The round of a time is about `log₂` of the time**: for every `C > 2`, every large enough time
`n` is at most `C * 2 ^ roundOf n`. -/
lemma eventually_le_mul_two_pow_roundOf {C : ℝ} (hC : 2 < C) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ C * 2 ^ roundOf n := by
  filter_upwards [tendsto_roundOf_atTop.eventually (eventually_lost_le one_pos (sub_pos.2 hC))]
    with n hn
  have h : (n : ℝ) ≤ (∑ u ∈ range (roundOf n + 1), (explLen u + Nat.log 2 u) : ℕ) +
      2 ^ (roundOf n + 1) := by
    exact_mod_cast (lt_roundStart_roundOf_succ n).le.trans
      (roundStart_le_sum_explLen_add_two_pow le_rfl)
  have h0 : (0 : ℝ) ≤ (roundOf n / 2 : ℕ) * 2 ^ (roundOf n / 2) := by positivity
  rw [pow_succ] at h
  linarith

/-- **The log-wealth grows on a window of good rounds** [DS26, proof of Theorem 6.10]. With
`|g e| ≤ c e` for every expert, let `η > 0` and `0 < w ≤ η 2 ^ K`. Then for every large enough `n`,
for every decision rule and every answer `i`, if the rounds from half the round of `n` to the round
of `n` are good for the tolerance `η` and their selected experts have values at least `w`, and if
the selected experts of the last `K + 1` rounds have the answer `i`, the log-wealth of `i` after `n`
rounds is at least `(w - 5 η) n`. -/
theorem eventually_le_logWealth_of_isGoodRound [MeasurableSpace α] (task : IdentTask α Θ ℐ 𝓨)
    (θ : Θ) (j : ℕ → ℐ) (hc : ∀ e y, |g e y| ≤ c e) {η w : ℝ} (hη : 0 < η) (hw : 0 < w) {K : ℕ}
    (hK : w ≤ η * 2 ^ K) :
    ∀ᶠ n in atTop, ∀ (dec : ℕ → (ℕ → 𝓨) → ℕ) (i : ℐ) (y : ℕ → 𝓨), IsDecisionRule S c dec →
      (∀ u ∈ Icc (roundOf n / 2) (roundOf n), IsGoodRound S c g dec task θ η u y ∧
        w ≤ task.expertValue (S (dec u y)) (g (dec u y)) θ) →
      (∀ u ∈ Icc (roundOf n - K) (roundOf n), j (dec u y) = i) →
        (w - 5 * η) * n ≤ logWealth S c g dec j i n y := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_mem_admittedSet S c 0)
  filter_upwards [tendsto_roundOf_atTop.eventually (eventually_lost_le hw hη),
    tendsto_roundOf_atTop.eventually_ge_atTop (2 * t₀ + 2 * K), eventually_ge_atTop 4]
    with n hlost hnt hn4 dec i y hdec hgood hi
  set t := roundOf n
  have hW := le_logWealth_of_isGoodRound_of_Icc (j := j) hdec hc (p := t / 2) (q := t - K)
    (by omega) (Nat.sub_le t K)
    (fun u hu ↦ ⟨0, ht₀ u (by have := (mem_Icc.1 hu).1; omega)⟩) hη.le hw
    (fun u hu ↦ (hgood u hu).2) (fun u hu ↦ (hgood u hu).1) hi (roundStart_roundOf_le n)
    (lt_roundStart_roundOf_succ n).le
  -- the rounds before the last `K + 1` ones cost at most `η 2 ^ t` more
  have hR : (roundStart (t - K) : ℝ) * w ≤
      (∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) : ℕ) * w + η * 2 ^ t := by
    have h : (roundStart (t - K) : ℝ) ≤
        (∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) : ℕ) + 2 ^ (t - K) := by
      exact_mod_cast roundStart_le_sum_explLen_add_two_pow (by omega)
    have h2 : (2 : ℝ) ^ (t - K) * w ≤ η * 2 ^ t :=
      calc (2 : ℝ) ^ (t - K) * w ≤ 2 ^ (t - K) * (η * 2 ^ K) := by gcongr
      _ = η * 2 ^ t := by
        rw [← pow_sub_mul_pow (2 : ℝ) (show K ≤ t by omega)]
        ring
    linarith [mul_le_mul_of_nonneg_right h hw.le]
  -- the exploitation of the round of `n` is at most `n + 1`
  have h2t : (2 : ℝ) ^ t ≤ n + 1 := by
    exact_mod_cast two_pow_roundOf_le n
  have hηn := mul_le_mul_of_nonneg_left h2t hη.le
  have hn4' : η * 4 ≤ η * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hn4) hη.le
  rw [pow_succ] at hW
  linarith

/-- **The log-wealth grows on a window of good rounds, whatever the answers.** With `|g e| ≤ c e`
for every expert, let `0 < 6 η ≤ w`. Then for every large enough `n`, for every decision rule, if
the rounds from half the round of `n` to the round of `n` are good for the tolerance `η` and their
selected experts have values at least `w`, the log-wealth after `n` rounds of the answer of the
expert selected in the round before that of `n` is at least `(w - 6 η) / 5 * n`. -/
theorem eventually_le_logWealth_dec_pred_of_isGoodRound [MeasurableSpace α]
    (task : IdentTask α Θ ℐ 𝓨) (θ : Θ) (j : ℕ → ℐ) (hc : ∀ e y, |g e y| ≤ c e) {η w : ℝ}
    (hη : 0 < η) (hηw : 6 * η ≤ w) :
    ∀ᶠ n in atTop, ∀ (dec : ℕ → (ℕ → 𝓨) → ℕ) (y : ℕ → 𝓨), IsDecisionRule S c dec →
      (∀ u ∈ Icc (roundOf n / 2) (roundOf n), IsGoodRound S c g dec task θ η u y ∧
        w ≤ task.expertValue (S (dec u y)) (g (dec u y)) θ) →
      (w - 6 * η) / 5 * n ≤ logWealth S c g dec j (j (dec (roundOf n - 1) y)) n y := by
  have hw : 0 < w := by linarith
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_mem_admittedSet S c 0)
  filter_upwards [tendsto_roundOf_atTop.eventually (eventually_lost_le hw hη),
    eventually_le_mul_two_pow_roundOf (C := 5 / 2) (by norm_num),
    tendsto_roundOf_atTop.eventually_ge_atTop (t₀ + 1)] with n hlost hn5 hnt dec y hdec hgood
  obtain ⟨u, hu⟩ : ∃ u, roundOf n = u + 1 := ⟨roundOf n - 1, by omega⟩
  have hn1 := roundStart_roundOf_le n
  have hn2 := (lt_roundStart_roundOf_succ n).le
  rw [hu] at hlost hn5 hgood hn1 hn2
  rw [hu, Nat.add_sub_cancel]
  have hsub {v : ℕ} (hv : v ∈ Icc ((u + 1) / 2) u) : v ∈ Icc ((u + 1) / 2) (u + 1) :=
    Icc_subset_Icc_right (Nat.le_succ u) hv
  have hlast : u + 1 ∈ Icc ((u + 1) / 2) (u + 1) := mem_Icc.2 ⟨Nat.div_le_self _ _, le_rfl⟩
  -- the gain in round `u`, and the loss in the round `u + 1` of `n`
  have hW := le_logWealth_of_isGoodRound_of_Icc (i := j (dec u y)) (j := j) hdec hc
    (p := (u + 1) / 2) (q := u) (by omega) le_rfl
    (fun v hv ↦ ⟨0, ht₀ v (by have := (mem_Icc.1 hv).1; omega)⟩) hη.le hw
    (fun v hv ↦ (hgood v (hsub hv)).2) (fun v hv ↦ (hgood v (hsub hv)).1)
    (fun v hv ↦ by rw [show v = u by simpa using hv])
    (strictMono_roundStart.monotone (Nat.le_add_right u 1)) le_rfl
  have hL := neg_le_logWealth_sub_of_isGoodRound (j := j) (i := j (dec u y)) hη.le
    (hw.le.trans (hgood _ hlast).2) (hgood _ hlast).1 hn1 hn2
  -- the lengths of the rounds
  set E := ∑ v ∈ range (u + 1 + 1), (explLen v + Nat.log 2 v)
  have hE : ((∑ v ∈ range (u + 1), (explLen v + Nat.log 2 v) : ℕ) : ℝ) ≤ E := by
    exact_mod_cast sum_le_sum_of_subset (range_mono (Nat.le_succ _))
  have hlen : (roundStart u : ℝ) + 2 ^ u ≤ roundStart (u + 1) := by
    exact_mod_cast roundStart_add_two_pow_le u
  have hnw : (w - 6 * η) / 5 * n ≤ (w - 6 * η) / 5 * (5 / 2 * 2 ^ (u + 1)) := by gcongr
  rw [pow_succ] at hlost hW hL hnw
  linarith [mul_le_mul_of_nonneg_right hE hw.le, mul_le_mul_of_nonneg_right hlen hw.le,
    mul_nonneg E.cast_nonneg hw.le]

end LMLExplore.Identification.DesignLearning

open LMLExplore.Identification.DesignLearning

namespace Learning.IsAlgEnvSeq

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {a₀ : α} {j : ℕ → ℐ} {i : ℐ}
  {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- **The probabilities of a slow growth are summable** [DS26, proof of Theorem 6.10]. Along a run
of the sampling rule of a decision rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for
every expert, let `η > 0`, `w > 0` and `d ≠ 0`. Assume that for every large enough `t`, if the
rounds from `t / d` to `t` are good for the tolerance `η`, the expert selected in round `t` has the
answer `i` and a value at least `w` at `θ`. Then `∑ n, P(logWealth i n < (w - 5 η) n) < ∞`. -/
theorem tsum_measure_logWealth_lt_ne_top_of_isGoodRound {dec : ℕ → (ℕ → 𝓨) → ℕ}
    {hdec : IsDecisionRule S c dec}
    (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) (Environment.bandit (task.ν θ)) P)
    (hg : ∀ e, Measurable (g e)) (hc : ∀ e y, |g e y| ≤ c e) {η w : ℝ} (hη : 0 < η) (hw : 0 < w)
    {d : ℕ} (hd : d ≠ 0) (hsel : ∀ᶠ t in atTop, ∀ y : ℕ → 𝓨,
      (∀ u ∈ Icc (t / d) t, IsGoodRound S c g dec task θ η u y) →
        j (dec t y) = i ∧ w ≤ task.expertValue (S (dec t y)) (g (dec t y)) θ) :
    ∑' n, P {ω | logWealth S c g dec j i n (fun k ↦ Y k ω) < (w - 5 * η) * n} ≠ ∞ := by
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (w / η) one_lt_two
  rw [div_lt_iff₀' hη] at hK
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 hsel
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((eventually_le_logWealth_of_isGoodRound (g := g) task θ j
    hc hη hw hK.le).and (tendsto_roundOf_atTop.eventually_ge_atTop (2 * t₁ + 2 * K + 1)))
  set f : ℕ → ℝ≥0∞ := fun n ↦
    ∑ t ∈ Icc (roundOf n / (2 * d)) (roundOf n), ENNReal.ofReal (badRoundBound η t)
  -- Step 1: for `n ≥ n₁`, a slow growth needs a bad round in the window of `n`
  have hle (n : ℕ) (hn : n₁ ≤ n) :
      P {ω | logWealth S c g dec j i n (fun k ↦ Y k ω) < (w - 5 * η) * n} ≤ f n := by
    refine (measure_mono fun ω hω ↦ ?_).trans
      (h.measure_exists_not_isGoodRound_le hg hc hη.le (Icc (roundOf n / (2 * d)) (roundOf n)))
    rw [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hgood
    obtain ⟨hlog, hnt⟩ := hn₁ n hn
    have hwin (u : ℕ) (hu : u ∈ Icc (roundOf n / 2) (roundOf n)) :
        IsGoodRound S c g dec task θ η u (fun k ↦ Y k ω) ∧ j (dec u fun k ↦ Y k ω) = i ∧
          w ≤ task.expertValue (S (dec u fun k ↦ Y k ω)) (g (dec u fun k ↦ Y k ω)) θ := by
      have hsub := Icc_div_subset_Icc_div_mul hu d
      exact ⟨hgood u (hsub (right_mem_Icc.2 (Nat.div_le_self u d))),
        ht₁ u (by have := (mem_Icc.1 hu).1; omega) _ fun v hv ↦ hgood v (hsub hv)⟩
    exact hω.not_ge (hlog dec i _ hdec (fun u hu ↦ ⟨(hwin u hu).1, (hwin u hu).2.2⟩)
      fun u hu ↦ (hwin u (Icc_subset_Icc_left (by omega) hu)).2.1)
  -- Step 2: the first `n₁` terms are finite
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n₁)]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ ↦ measure_ne_top P _,
    ne_top_of_le_ne_top (tsum_sum_badRoundBound_ne_top hη (by positivity : 2 * d ≠ 0))
      ((tsum_le_tsum fun n ↦ hle _ (Nat.le_add_left n₁ n)).trans
        (tsum_comp_le_tsum_of_injective (add_left_injective n₁) f))⟩

/-! ### The selection of the largest estimate -/

variable (hg : ∀ e, Measurable (g e))

/-- **The probabilities of a slow growth are summable**, for the algorithm that learns the design
[DS26, proof of Theorem 6.10]. Along a run of the sampling rule of the selection of the largest
estimate against the laws of the arms at `θ`, with `|g e| ≤ c e` for every expert, let the value of
the expert `e₀` at `θ` be above `D ≥ 0`, and let the experts of the answers other than `i` have
nonpositive values. Then `∑ n, P(logWealth i n < D n) < ∞`. -/
theorem tsum_measure_logWealth_lt_ne_top_of_lt_expertValue
    (h : IsAlgEnvSeq O X Y (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
      (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) {e₀ : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hv : D < task.expertValue (S e₀) (g e₀) θ)
    (hwrong : ∀ e, j e ≠ i → task.expertValue (S e) (g e) θ ≤ 0) :
    ∑' n, P {ω | logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) < D * n} ≠ ∞ := by
  -- the tolerance `η` with `D = v₀ - 7 η`, for the value `v₀` of `e₀`
  obtain ⟨η, hη⟩ : ∃ η, D = task.expertValue (S e₀) (g e₀) θ - 2 * η - 5 * η :=
    ⟨(task.expertValue (S e₀) (g e₀) θ - D) / 7, by ring⟩
  have hw : 0 < task.expertValue (S e₀) (g e₀) θ - 2 * η := by linarith
  rw [hη]
  refine h.tsum_measure_logWealth_lt_ne_top_of_isGoodRound hg hc (by linarith) hw one_ne_zero ?_
  filter_upwards [eventually_sel_of_isGoodRound (by linarith) hwrong] with t ht y hgood
  exact ht y (hgood t (by simp))

/-! ### At a model at which the experts determine `D*` -/

/-- **The log-wealth of the correct answer grows at the rate of the designs**
[DS26, proof of Theorem 6.10]. Along a run of the sampling rule of a sequence
of experts with `|g e| ≤ c e`, against the laws of the arms at an admissible model `θ` with the
single correct answer `i` at which the experts determine `D*`, for every `0 ≤ D < D*`, the
probabilities that the log-wealth of `i` after `n` rounds is below `D n` have a finite sum. -/
theorem tsum_measure_logWealth_lt_ne_top
    (h : IsAlgEnvSeq O X Y (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
      (Environment.bandit (task.ν θ)) P)
    (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) (hc : ∀ e y, |g e y| ≤ c e) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : (D : EReal) < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)) :
    ∑' n, P {ω | logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) < D * n} ≠ ∞ := by
  obtain ⟨e₀, -, hv⟩ := (IdentTask.determinesDesignRate_iff_forall_lt hj).1 hdet D hD
  exact h.tsum_measure_logWealth_lt_ne_top_of_lt_expertValue hg hc hD0 hv
    fun e he ↦ (hj e).expertValue_nonpos_of_ne hθ hi he

/-- **Almost sure growth of the log-wealth of the correct answer** [DS26, proof of Theorem 6.10].
Along a run of the sampling rule of a sequence of experts with `|g e| ≤ c e`, against the laws of
the arms at an admissible model `θ` with the single correct answer `i` at which the experts
determine `D* > 0`, almost surely, for every `D < D*`, eventually `D n ≤ logWealth i n`. -/
theorem ae_eventually_le_logWealth
    (h : IsAlgEnvSeq O X Y (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
      (Environment.bandit (task.ν θ)) P)
    (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) (hc : ∀ e y, |g e y| ≤ c e) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hdet : task.DeterminesDesignRate j S g θ i)
    (hpos : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)) :
    ∀ᵐ ω ∂P, ∀ D : ℝ,
      (D : EReal) < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) →
        ∀ᶠ n in atTop, D * n ≤ logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) := by
  set Dstar := designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
  -- Step 1: Borel–Cantelli at each nonnegative rational below `D*`
  have hq (q : ℚ) : ∀ᵐ ω ∂P, (0 ≤ (q : ℝ) ∧ ((q : ℝ) : EReal) < Dstar) →
      ∀ᶠ n in atTop, (q : ℝ) * n ≤ logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) := by
    by_cases hq : 0 ≤ (q : ℝ) ∧ ((q : ℝ) : EReal) < Dstar
    · filter_upwards [ae_eventually_notMem
        (h.tsum_measure_logWealth_lt_ne_top hg hj hc hθ hi hdet hq.1 hq.2)] with ω hω _
      filter_upwards [hω] with n hn
      simpa only [Set.mem_ofPred_eq, not_lt] using hn
    · exact ae_of_all _ fun ω h' ↦ absurd h' hq
  -- Step 2: every real below `D*` is below such a rational
  filter_upwards [ae_all_iff.2 hq] with ω hω D hD
  obtain ⟨q, hDq, hq⟩ := EReal.exists_rat_btwn_of_lt
    (show ((max D 0 : ℝ) : EReal) < Dstar by rcases max_choice D 0 with h | h <;> simpa [h])
  have hDq' : max D 0 < (q : ℝ) := by exact_mod_cast hDq
  filter_upwards [hω q ⟨(le_max_right D 0).trans hDq'.le, by exact_mod_cast hq⟩] with n hn
  exact le_trans (by gcongr; exact (le_max_left D 0).trans hDq'.le) hn

end Learning.IsAlgEnvSeq
