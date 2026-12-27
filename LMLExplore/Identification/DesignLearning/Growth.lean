/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.GoodRounds
public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The algorithm that learns the design: growth of the wealth of the correct answer

Along a run of the sampling rule of the algorithm that learns the design
(`LMLExplore.Identification.DesignLearning.samplingRule`), with `|g e| ≤ c e` for every expert (a
standing assumption below), let the expert `e₀` have a value above `D + 7 η` at the model `θ`, with
`D ≥ 0` and `η > 0`, and let the experts of the answers other than `i` have nonpositive values. In a
good round `t` (`DesignLearning.IsGoodRound`) whose admitted experts include `e₀`, the selected
expert has the answer `i` and a value at least that of `e₀` minus `2 η`, and its exploitation adds
about `2 ^ t` times this value to the log-wealth of `i`. The rounds before half the round of `n`
lose at most a negligible part of it. So for every large `n`, if the rounds from half the round of
`n` to the round of `n` are good, the log-wealth of `i` after `n` rounds is at least `D n`
[DS26, proof of Theorem 6.10]. With the summable bounds on the bad rounds,
`∑ n, P(logWealth i n < D n) < ∞`.

At an admissible model `θ` with the single correct answer `i` at which the experts determine `D*`,
this holds for every `0 ≤ D < D*`: the values of the experts of the answer `i` approach `D*`, and
the experts of the other answers have nonpositive values at `θ`, an alternative to their answers. So
if `D* > 0`, almost surely `D n ≤ logWealth i n` eventually, for every `D < D*` (Borel–Cantelli).

## Main statements

* `LMLExplore.Identification.DesignLearning.eventually_le_logWealth_of_isGoodRound`: the log-wealth
  grows on a window of good rounds.
* `Learning.IsAlgEnvSeq.tsum_measure_logWealth_lt_ne_top_of_lt_expertValue`,
  `Learning.IsAlgEnvSeq.tsum_measure_logWealth_lt_ne_top`: the probabilities of a slow growth are
  summable.
* `Learning.IsAlgEnvSeq.ae_eventually_le_logWealth`: almost sure growth at every rate below `D*`,
  if `D* > 0`.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearningAux4.lean` and
`EValuesResearch/Results/DesignLearningAux3.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The nonpositive values of the
experts of the wrong answers come from `IdentTask.IsExpert.expertValue_nonpos`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Filter LMLExplore.Identification
open scoped ENNReal

namespace LMLExplore.Identification.DesignLearning

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] {m𝓨 : MeasurableSpace 𝓨} {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} {j : ℕ → ℐ} {i : ℐ}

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
    logWealth S c g (sel S c g) j i n y - logWealth S c g (sel S c g) j i (roundStart t) y =
      if (admittedSet S c t).Nonempty ∧ j (sel S c g t y) = i then
        exploitSum S c g t (completedBlocks S t (sel S c g t y) n) y else 0 := by
  induction n, h1 using Nat.le_induction with
  | base => simp [completedBlocks_of_le (roundStart_le_decisionTime t)]
  | succ n hn ih =>
    have hround : roundOf n = t := roundOf_eq_of_le_of_lt hn (by omega)
    rw [logWealth_succ, add_sub_right_comm, ih (by omega)]
    by_cases hcond : (admittedSet S c t).Nonempty ∧ j (sel S c g t y) = i
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hend : IsExploitEnd S t (sel S c g t y) (n + 1)
      · obtain ⟨k, hk, hkn⟩ := isExploitEnd_iff.1 hend
        obtain ⟨hk1, hk2⟩ := completedBlocks_of_eq hk hkn
        rw [hk1, hk2, exploitSum_succ, logWealthInc_eq_of_isExploitEnd hcond.1 rfl hcond.2 hk hkn]
      · rw [completedBlocks_succ_of_not hend, logWealthInc_eq_zero (e := sel S c g t y)
          (by rw [hround]) (by rw [hround]; exact fun h ↦ hend h.2), add_zero]
    · rw [ite_eq_right hcond, ite_eq_right hcond, logWealthInc_def, hround,
        ite_eq_right fun h ↦ hcond ⟨h.1, h.2.1⟩, add_zero]

/-- With `|g e| ≤ c e` for every expert, the log-wealth loses at most `log₂ t 2 ^ t` in any
round `t`. -/
private lemma neg_le_logWealth_sub (hc : ∀ e y, |g e y| ≤ c e) {t n : ℕ} (h1 : roundStart t ≤ n)
    (h2 : n ≤ roundStart (t + 1)) (y : ℕ → 𝓨) : -(Nat.log 2 t * 2 ^ t : ℝ) ≤
      logWealth S c g (sel S c g) j i n y - logWealth S c g (sel S c g) j i (roundStart t) y := by
  classical
  rw [logWealth_sub_logWealth_roundStart h1 h2]
  split_ifs with hcond
  swap
  · exact neg_nonpos.2 (by positivity)
  refine neg_le_of_abs_le ((abs_exploitSum_le (abs_le_log_of_mem_admittedSet (hc _)
    (sel_mem_admittedSet hcond.1 y)) _).trans ?_)
  have hk : completedBlocks S t (sel S c g t y) n ≤ 2 ^ t :=
    (min_le_left _ _).trans (exploitCount_le_two_pow t _)
  rw [mul_comm]
  gcongr
  exact_mod_cast hk

/-- With `|g e| ≤ c e` for every expert, the rounds before round `t` lose at most `t 2 ^ t` in
total. -/
private lemma neg_le_logWealth_roundStart (hc : ∀ e y, |g e y| ≤ c e) (t : ℕ) (y : ℕ → 𝓨) :
    -(t * 2 ^ t : ℝ) ≤ logWealth S c g (sel S c g) j i (roundStart t) y := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := neg_le_logWealth_sub (j := j) (i := i) hc
      (strictMono_roundStart.monotone (Nat.le_add_right t 1)) le_rfl y
    have hlog : (Nat.log 2 t : ℝ) * 2 ^ t ≤ t * 2 ^ t := by
      gcongr
      exact Nat.log_le_self 2 t
    have h0 : (0 : ℝ) < 2 ^ t := by positivity
    push_cast [pow_succ]
    linarith

section Good

variable [MeasurableSpace α] {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}

/-- **The gain of a good round** [DS26, proof of Theorem 6.10]. If the expert
`e₀` is admitted in round `t`, the round is good, and the experts of the answers other than `i`
have nonpositive values, then by the time `n` of round `t` the log-wealth of `i` has gained at least
`(n - decisionTime t - log₂ t) w - η 2 ^ t`, for `0 < w ≤ v₀ - 2 η` with `v₀` the value of `e₀`. -/
private lemma le_logWealth_sub_of_isGoodRound {e₀ t n : ℕ} (he₀ : e₀ ∈ admittedSet S c t)
    (hwrong : ∀ e, j e ≠ i → task.expertValue (S e) (g e) θ ≤ 0) {η w : ℝ} (hw0 : 0 < w)
    (hw : w ≤ task.expertValue (S e₀) (g e₀) θ - 2 * η) {y : ℕ → 𝓨}
    (hgood : IsGoodRound S c g task θ η t y) (h1 : roundStart t ≤ n) (h2 : n ≤ roundStart (t + 1)) :
    ((n : ℝ) - decisionTime t - Nat.log 2 t) * w - η * 2 ^ t ≤
      logWealth S c g (sel S c g) j i n y - logWealth S c g (sel S c g) j i (roundStart t) y := by
  classical
  have hA : (admittedSet S c t).Nonempty := ⟨e₀, he₀⟩
  set e := sel S c g t y with he_def
  have he : e ∈ admittedSet S c t := sel_mem_admittedSet hA y
  -- the selected expert has a value at least `w`, hence the answer `i`
  have hv : w ≤ task.expertValue (S e) (g e) θ := by
    have := estimate_le_estimate_sel (g := g) he₀ y
    have h₀ := abs_le.1 (hgood.abs_estimate_sub_le e₀ he₀)
    have hₑ := abs_le.1 (hgood.abs_estimate_sub_le e he)
    rw [← he_def] at this
    linarith
  have hje : j e = i := by
    by_contra h
    exact absurd (hwrong e h) (by linarith)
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

/-- **The gain of a window of good rounds** [DS26, proof of Theorem 6.10]. If
`|g e| ≤ c e` for every expert, the rounds from `p ≤ t` to the round `t` of the time `n` are good
for the tolerance `η > 0` and admit the expert `e₀`, and the experts of the answers other than `i`
have nonpositive values, then the log-wealth of `i` after `n` rounds is at least
`(n - roundStart p - ∑ u ≤ t, (explLen u + log₂ u)) w - η 2 ^ (t + 1) - p 2 ^ p`, for
`0 < w ≤ v₀ - 2 η` with `v₀` the value of `e₀`. -/
private lemma le_logWealth_of_isGoodRound_of_Icc (hc : ∀ e y, |g e y| ≤ c e) {e₀ p t n : ℕ}
    (hpt : p ≤ t) (he₀ : ∀ u ∈ Icc p t, e₀ ∈ admittedSet S c u)
    (hwrong : ∀ e, j e ≠ i → task.expertValue (S e) (g e) θ ≤ 0) {η w : ℝ} (hη : 0 < η)
    (hw0 : 0 < w) (hw : w ≤ task.expertValue (S e₀) (g e₀) θ - 2 * η) {y : ℕ → 𝓨}
    (hgood : ∀ u ∈ Icc p t, IsGoodRound S c g task θ η u y)
    (h1 : roundStart t ≤ n) (h2 : n ≤ roundStart (t + 1)) :
    ((n : ℝ) - roundStart p - (∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) : ℕ)) * w -
      η * 2 ^ (t + 1) - p * 2 ^ p ≤ logWealth S c g (sel S c g) j i n y := by
  -- the gain of one round, in terms of the start of the round
  have hstep {u m : ℕ} (hu : u ∈ Icc p t) (hm1 : roundStart u ≤ m) (hm2 : m ≤ roundStart (u + 1)) :
      ((m : ℝ) - roundStart u) * w - (explLen u + Nat.log 2 u : ℕ) * w - η * 2 ^ u ≤
        logWealth S c g (sel S c g) j i m y - logWealth S c g (sel S c g) j i (roundStart u) y := by
    refine le_trans (le_of_eq ?_)
      (le_logWealth_sub_of_isGoodRound (he₀ u hu) hwrong hw0 hw (hgood u hu) hm1 hm2)
    rw [decisionTime_def]
    push_cast
    ring
  -- the gain at the start of the rounds of the window
  have key (u : ℕ) (hpu : p ≤ u) (hut : u ≤ t) :
      ((roundStart u : ℝ) - roundStart p - (∑ v ∈ range u, (explLen v + Nat.log 2 v) : ℕ)) * w -
        η * 2 ^ u - p * 2 ^ p ≤ logWealth S c g (sel S c g) j i (roundStart u) y := by
    induction u, hpu using Nat.le_induction with
    | base =>
      have h := neg_le_logWealth_roundStart (j := j) (i := i) hc p y
      have h0 : 0 ≤ (∑ v ∈ range p, (explLen v + Nat.log 2 v) : ℕ) * w := by positivity
      have h0' : 0 ≤ η * 2 ^ p := by positivity
      linarith
    | succ u hpu ih =>
      have h := hstep (mem_Icc.2 ⟨hpu, by omega⟩)
        (strictMono_roundStart.monotone (Nat.le_add_right u 1)) le_rfl
      have ih := ih (by omega)
      rw [sum_range_succ, pow_succ]
      push_cast at h ih ⊢
      linarith
  have h := hstep (mem_Icc.2 ⟨hpt, le_rfl⟩) h1 h2
  have ht := key t hpt le_rfl
  rw [sum_range_succ, pow_succ]
  push_cast at h ht ⊢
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

/-- **The log-wealth grows on a window of good rounds** [DS26, proof of Theorem 6.10]. With
`|g e| ≤ c e` for every expert, let the expert `e₀` have a value above `D + 7 η` at `θ`, with
`D ≥ 0` and `η > 0`, and let the experts of the answers other than `i` have nonpositive values. Then
for every large enough `n`, if the rounds from half the round of `n` to the round of `n` are good,
the log-wealth of `i` after `n` rounds is at least `D n`. -/ theorem
eventually_le_logWealth_of_isGoodRound [MeasurableSpace α] {task : IdentTask α Θ ℐ 𝓨}
    {θ : Θ} (hc : ∀ e y, |g e y| ≤ c e) {e₀ : ℕ} {D η : ℝ} (hD : 0 ≤ D) (hη : 0 < η)
    (hv : D + 7 * η < task.expertValue (S e₀) (g e₀) θ)
    (hwrong : ∀ e, j e ≠ i → task.expertValue (S e) (g e) θ ≤ 0) :
    ∀ᶠ n in atTop, ∀ y : ℕ → 𝓨,
      (∀ t ∈ Icc (roundOf n / 2) (roundOf n), IsGoodRound S c g task θ η t y) →
        D * n ≤ logWealth S c g (sel S c g) j i n y := by
  set w := task.expertValue (S e₀) (g e₀) θ - 2 * η with hw
  have hw0 : 0 < w := by linarith
  filter_upwards [eventually_ge_atTop 2, tendsto_roundOf_atTop.eventually_ge_atTop
      (2 * 2 ^ (e₀ + ∑ a, S e₀ a + c e₀)), tendsto_roundOf_atTop.eventually
      (eventually_mul_pow_mul_two_pow_half_le (by positivity : 0 < 3 * w + 1) hη)]
    with n hn2 hnt hnη y hgood
  set t := roundOf n
  set p := t / 2
  have hpt : p ≤ t := Nat.div_le_self _ _
  -- the expert `e₀` is admitted in the rounds of the window
  have hadm (u : ℕ) (hu : u ∈ Icc p t) : e₀ ∈ admittedSet S c u :=
    mem_admittedSet.2 (Nat.le_log_of_pow_le one_lt_two (by have := (mem_Icc.1 hu).1; omega))
  have hW := le_logWealth_of_isGoodRound_of_Icc hc hpt hadm hwrong hη hw0 hw.le hgood
    (roundStart_roundOf_le n) (lt_roundStart_roundOf_succ n).le
  -- the lost terms are at most `(3 w + 1) (t + 1) ^ 5 2 ^ p ≤ η 2 ^ t`
  have h2p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ one_le_two
  have hp5 : (p : ℝ) * 2 ^ p ≤ (t + 1) ^ 5 * 2 ^ p := by
    gcongr
    exact_mod_cast (hpt.trans (Nat.le_succ t)).trans (Nat.le_self_pow (by norm_num) _)
  have hRp : (roundStart p : ℝ) ≤ (t + 1) ^ 5 * 2 ^ p := by
    exact_mod_cast (roundStart_le p).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 5))
  have hE : ((∑ u ∈ range (t + 1), (explLen u + Nat.log 2 u) : ℕ) : ℝ) ≤
      2 * (t + 1) ^ 5 * 2 ^ p := by
    refine (le_mul_of_one_le_right (by positivity) h2p).trans' ?_
    exact_mod_cast sum_explLen_add_log_le t
  -- the exploitation of the round of `n` is at most `n + 1`
  have h2t : (2 : ℝ) ^ t ≤ n + 1 := by
    exact_mod_cast (two_pow_le_roundStart_add_one t).trans
      (Nat.add_le_add_right (roundStart_roundOf_le n) 1)
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  -- altogether, `logWealth i n ≥ w n - 3 η 2 ^ t ≥ (D + 5 η) n - 3 η (n + 1) ≥ D n`
  rw [pow_succ] at hW
  have hlost := mul_le_mul_of_nonneg_right (add_le_add hRp hE) hw0.le
  have hηn := mul_le_mul_of_nonneg_left h2t hη.le
  have hwn : (D + 5 * η) * n ≤ w * n := by gcongr; linarith
  have hηn2 := mul_le_mul_of_nonneg_left hn2' hη.le
  linarith

end LMLExplore.Identification.DesignLearning

open LMLExplore.Identification.DesignLearning

namespace Learning.IsAlgEnvSeq

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] {S : ℕ → α → ℕ} {c : ℕ → ℕ}
  {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} (hg : ∀ e, Measurable (g e)) {a₀ : α}
  {j : ℕ → ℐ} {i : ℐ} {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- **The probabilities of a slow growth are summable** [DS26, proof of Theorem 6.10]. Along a run
of the sampling rule against the laws of the arms at `θ`, with `|g e| ≤ c e` for every expert, let
the value of the expert `e₀` at `θ` be above `D ≥ 0`, and let the experts of the answers other than
`i` have nonpositive values. Then `∑ n, P(logWealth i n < D n) < ∞`. -/ theorem
tsum_measure_logWealth_lt_ne_top_of_lt_expertValue
    (h : IsAlgEnvSeq O X Y (samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀)
      (Environment.bandit (task.ν θ)) P)
    (hc : ∀ e y, |g e y| ≤ c e) {e₀ : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hv : D < task.expertValue (S e₀) (g e₀) θ)
    (hwrong : ∀ e, j e ≠ i → task.expertValue (S e) (g e) θ ≤ 0) :
    ∑' n, P {ω | logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) < D * n} ≠ ∞ := by
  set η := (task.expertValue (S e₀) (g e₀) θ - D) / 8
  have hη : 0 < η := by simp only [η]; linarith
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (eventually_le_logWealth_of_isGoodRound (j := j) (i := i)
    (c := c) hc hD hη (e₀ := e₀) (by simp only [η]; linarith) hwrong)
  set p : ℕ → ℝ≥0∞ := fun t ↦ P {ω | ¬ IsGoodRound S c g task θ η t fun k ↦ Y k ω} with hp
  set f : ℕ → ℝ≥0∞ := fun n ↦ ∑' t, if roundOf n ≤ 2 * t + 1 then p t else 0
  -- Step 1: for `n ≥ n₁`, a slow growth needs a bad round in the window of `n`
  have hle (n : ℕ) (hn : n₁ ≤ n) :
      P {ω | logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) < D * n} ≤ f n := by
    have hsub : {ω | logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) < D * n} ⊆
        ⋃ t ∈ Icc (roundOf n / 2) (roundOf n),
          {ω | ¬ IsGoodRound S c g task θ η t fun k ↦ Y k ω} := by
      intro ω hω
      by_contra hgood
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hω hgood
      exact not_lt.2 (hn₁ n hn _ hgood) hω
    calc P {ω | logWealth S c g (sel S c g) j i n (fun k ↦ Y k ω) < D * n}
    _ ≤ ∑ t ∈ Icc (roundOf n / 2) (roundOf n), p t :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = ∑ t ∈ Icc (roundOf n / 2) (roundOf n), (if roundOf n ≤ 2 * t + 1 then p t else 0) :=
        sum_congr rfl fun t ht ↦ by rw [ite_eq_left (by have := (mem_Icc.1 ht).1; omega)]
    _ ≤ f n := sum_le_tsum _
  -- Step 2: a round is in the windows of at most `roundStart (2 t + 2)` times
  have hf : ∑' n, f n ≠ ∞ := by
    refine ne_top_of_le_ne_top
      (h.tsum_measure_not_isGoodRound_mul_roundStart_ne_top hg hc hη) ?_
    rw [tsum_comm]
    refine tsum_le_tsum fun t ↦ ?_
    simp_rw [roundOf_le_iff]
    rw [tsum_eq_sum (s := range (roundStart (2 * t + 2))) fun n hn ↦ ite_eq_right fun h ↦ hn
      (mem_range.2 h), sum_congr rfl fun n hn ↦ ite_eq_left (mem_range.1 hn)]
    rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  -- Step 3: the first `n₁` terms are finite
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n₁)]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun n _ ↦ measure_ne_top P _,
    ne_top_of_le_ne_top hf ((tsum_le_tsum fun n ↦ hle _ (Nat.le_add_left n₁ n)).trans
      (tsum_comp_le_tsum_of_injective (add_left_injective n₁) f))⟩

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
    fun e he ↦ (hj e).expertValue_nonpos (task.mem_alt_iff.2 ⟨hθ, by rw [hi]; exact he⟩)

/-- **Almost sure growth of the log-wealth of the correct answer** [DS26, proof of Theorem 6.10].
Along a run of the sampling rule of a sequence of experts with `|g e| ≤ c e`, against the laws of
the arms at an admissible model `θ` with the single correct answer `i` at which the experts
determine `D* > 0`, almost surely, for every `D < D*`, eventually `D n ≤ logWealth i n`. -/ theorem
ae_eventually_le_logWealth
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
