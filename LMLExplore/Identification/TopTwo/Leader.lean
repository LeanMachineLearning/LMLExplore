/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.SumRewards
public import LMLExplore.Identification.TopTwo.Basic
import LMLExplore.Probability.Kernel.Basic
import LMLExplore.SequentialLearning.FiniteActions

/-!
# Consistent leaders of Top Two sampling rules

The leader of a Top Two sampling rule (`LMLExplore.Identification.TopTwoRule`) is an estimate of the
best arm. The analysis of the rule needs one property of this estimate, *consistency*: an arm is
unlikely to be the leader if its empirical mean is clearly below that of another arm and both arms
have been pulled often. Precisely, for every margin `r > 0` and probability `p > 0` there is `C`
such that, after a large number `n` of rounds, an arm with at least `C log n` pulls whose empirical
mean is below by at least `r` that of another arm with at least `C log n` pulls is the leader with
probability at most `p`, whatever the history.

A number of pulls of order `log n` is what the leaders of [JDBdHK22, Figure 2] need: the UCB leader
has a bonus of order `√(log n / N)` for an arm with `N` pulls, and the samples of the Thompson
sampling leader are within `r` of the empirical means with probability `1 - exp (-c N r²)`.

## Main definitions

* `TopTwoRule.IsConsistentLeader L`: consistency of the leader whose law after `n` rounds with
  history `h` is `L n h`.

## Main statements

* `TopTwoRule.isConsistentLeader_deterministic_argmax`: the arm with the largest index is a
  consistent leader if the indices of the arms with at least `C log n` pulls are close to their
  empirical means.
* `TopTwoRule.isConsistentLeader_deterministic_argmax_empMean'`: the empirical best leader is
  consistent.
* `TopTwoRule.empMean'_le_of_deterministic_argmax_empMean'_ne_zero`: an arm that is the empirical
  best leader with positive probability has the largest empirical mean.
* `TopTwoRule.IsConsistentLeader.eventually_forall_one_sub_le_measureReal`: if all the arms have
  been pulled often and the empirical mean of `a` is clearly the largest, a consistent leader is `a`
  with probability close to `1`.

## References

* [JDBdHK22] M. Jourdan, R. Degenne, D. Baudry, R. de Heide and E. Kaufmann, *Top two algorithms
  revisited*, NeurIPS 2022. Figures in the numbering of arXiv:2206.05979v2.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Real Filter

namespace LMLExplore.Identification.TopTwoRule

variable {α : Type*} [DecidableEq α] {mα : MeasurableSpace α}
  {L : (n : ℕ) → Kernel (Hist Unit α ℝ n) α}

/-- The leader with law `L n h` after `n` rounds with history `h` is *consistent* if for every
`r > 0` and `p > 0` there is `C` such that, for all large `n` and every history of `n` rounds, an
arm `b` is the leader with probability at most `p` as soon as `b` and some arm `j` have at least
`C log n` pulls and the empirical mean of `b` is below that of `j` by at least `r`. -/
def IsConsistentLeader (L : (n : ℕ) → Kernel (Hist Unit α ℝ n) α) : Prop :=
  ∀ r > (0 : ℝ), ∀ p > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (h : Hist Unit α ℝ n) (b j : α),
    C * log n ≤ pullCount' n h b → C * log n ≤ pullCount' n h j →
      empMean' n h b + r ≤ empMean' n h j → (L n h).real {b} ≤ p

lemma isConsistentLeader_iff :
    IsConsistentLeader L ↔ ∀ r > (0 : ℝ), ∀ p > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (h : Hist Unit α ℝ n) (b j : α), C * log n ≤ pullCount' n h b →
        C * log n ≤ pullCount' n h j → empMean' n h b + r ≤ empMean' n h j →
          (L n h).real {b} ≤ p := .rfl

/-- **The leaders of the first `T` rounds.** Let `m T / log T → ∞`. For a consistent leader and for
all large `T`, at every round `t ≤ T`, an arm `b` is the leader with probability at most `p` if `b`
and some arm `j` have at least `m T` pulls and the empirical mean of `b` is below that of `j` by at
least `r`. -/
lemma IsConsistentLeader.eventually_forall_le_measureReal_le (hL : IsConsistentLeader L)
    {m : ℕ → ℕ} (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop) {r p : ℝ} (hr : 0 < r)
    (hp : 0 < p) :
    ∀ᶠ T : ℕ in atTop, ∀ t ≤ T, ∀ (h : Hist Unit α ℝ t) (b j : α), m T ≤ pullCount' t h b →
      m T ≤ pullCount' t h j → empMean' t h b + r ≤ empMean' t h j → (L t h).real {b} ≤ p := by
  obtain ⟨C, hC⟩ := hL r hr p hp
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hC
  have h_log : Tendsto (fun T : ℕ ↦ log T) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hm.eventually_ge_atTop (max |C| n₀), h_log.eventually_ge_atTop 1]
    with T hmT hT t ht h b j hb hj hbj
  have hmT' := (le_div_iff₀ (zero_lt_one.trans_le hT)).1 hmT
  -- `T` is so large that an arm with `m T` pulls has been pulled `n₀` times and `C log T` times
  have hn₀T : (n₀ : ℝ) ≤ m T := by
    nlinarith [le_max_right |C| (n₀ : ℝ), Nat.cast_nonneg (α := ℝ) n₀]
  have hbt : m T ≤ t := hb.trans (pullCount'_le t h b)
  have ht₀ : n₀ ≤ t := (Nat.cast_le.1 hn₀T).trans hbt
  have hCt : C * log t ≤ m T := by
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · simp
    calc C * log t
    _ ≤ |C| * log T := by
      gcongr
      exact le_abs_self C
    _ ≤ max |C| n₀ * log T := by gcongr; exact le_max_left _ _
    _ ≤ m T := hmT'
  exact hn₀ t ht₀ h b j (hCt.trans (Nat.cast_le.2 hb)) (hCt.trans (Nat.cast_le.2 hj)) hbj

/-- **A likely leader.** Let `m T / log T → ∞`. For a consistent leader and for all large `T`, at
every round `t ≤ T`, if every arm has at least `m T` pulls and the empirical mean of the arm `a`
exceeds the others by at least `r`, then `a` is the leader with probability at least `1 - ε`. -/
lemma IsConsistentLeader.eventually_forall_one_sub_le_measureReal [Finite α]
    [MeasurableSingletonClass α] [∀ n, IsMarkovKernel (L n)] (hL : IsConsistentLeader L)
    {m : ℕ → ℕ} (hm : Tendsto (fun T : ℕ ↦ (m T : ℝ) / log T) atTop atTop) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ t ≤ T, ∀ (h : Hist Unit α ℝ t) (a : α), (∀ c, m T ≤ pullCount' t h c) →
      (∀ b ≠ a, empMean' t h b + r ≤ empMean' t h a) → 1 - ε ≤ (L t h).real {a} := by
  have := Fintype.ofFinite α
  rcases isEmpty_or_nonempty α with hα | hα
  · exact .of_forall fun _ _ _ _ a ↦ hα.elim a
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  filter_upwards [hL.eventually_forall_le_measureReal_le hm hr
    (p := ε / Fintype.card α) (by positivity)] with T hT t ht h a h_pull h_mean
  have h_sum := (mem_simplex_iff.1 (mem_simplex_measureReal_singleton (L t h))).2
  rw [← add_sum_erase _ _ (mem_univ a)] at h_sum
  have h_le : ∑ b ∈ univ.erase a, (L t h).real {b} ≤ ε :=
    calc ∑ b ∈ univ.erase a, (L t h).real {b}
    _ ≤ ∑ b ∈ univ.erase a, ε / Fintype.card α := sum_le_sum fun b hb ↦
      hT t ht h b a (h_pull b) (h_pull a) (h_mean b (ne_of_mem_erase hb))
    _ ≤ ∑ _b : α, ε / Fintype.card α :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ by positivity
    _ = ε := by simp [mul_div_cancel₀ _ hK.ne']
  linarith

variable [Fintype α] [Nonempty α] [MeasurableSingletonClass α]

/-- **Consistency of index leaders.** If for every `r > 0` there is `C` such that, for all large `n`
and every history of `n` rounds, the index of every arm with at least `C log n` pulls is within `r`
of its empirical mean, then the arm of largest index is a consistent leader. The UCB leader, with
index `μ̂_b + √(c log n / N_b)`, is an example. -/
lemma isConsistentLeader_deterministic_argmax {idx : (n : ℕ) → Hist Unit α ℝ n → α → ℝ}
    (h_meas : ∀ n, Measurable fun h ↦ argmax (idx n h))
    (hidx : ∀ r > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (h : Hist Unit α ℝ n) (b : α),
      C * log n ≤ pullCount' n h b → |idx n h b - empMean' n h b| ≤ r) :
    IsConsistentLeader fun n ↦ Kernel.deterministic (fun h ↦ argmax (idx n h)) (h_meas n) := by
  intro r hr p hp
  obtain ⟨C, hC⟩ := hidx (r / 3) (by positivity)
  refine ⟨C, hC.mono fun n hn h b j hb hj hbj ↦ ?_⟩
  have h_ne : argmax (idx n h) ≠ b := by
    rintro rfl
    have h_max := isMaxOn_univ_iff.1 (isMaxOn_argmax (idx n h)) j
    linarith [(abs_le.1 (hn h _ hb)).2, (abs_le.1 (hn h j hj)).1]
  rw [Kernel.deterministic_apply, Measure.dirac_real_apply,
    Set.indicator_of_notMem (by simpa using h_ne)]
  exact hp.le

/-- The empirical best leader is consistent. -/
lemma isConsistentLeader_deterministic_argmax_empMean'
    (h_meas : ∀ n, Measurable fun h : Hist Unit α ℝ n ↦ argmax (empMean' n h)) :
    IsConsistentLeader fun n ↦
      Kernel.deterministic (fun h : Hist Unit α ℝ n ↦ argmax (empMean' n h)) (h_meas n) :=
  isConsistentLeader_deterministic_argmax h_meas fun r hr ↦
    ⟨0, .of_forall fun _ _ _ _ ↦ by simpa using hr.le⟩

/-- An arm that is the empirical best leader with positive probability has the largest empirical
mean. -/
lemma empMean'_le_of_deterministic_argmax_empMean'_ne_zero {n : ℕ}
    {h_meas : Measurable fun h : Hist Unit α ℝ n ↦ argmax (empMean' n h)} {h : Hist Unit α ℝ n}
    {b : α} (hb : Kernel.deterministic (fun h ↦ argmax (empMean' n h)) h_meas h {b} ≠ 0) (c : α) :
    empMean' n h c ≤ empMean' n h b := by
  obtain rfl : argmax (empMean' n h) = b := by simpa using hb
  exact isMaxOn_univ_iff.1 (isMaxOn_argmax _) c

end LMLExplore.Identification.TopTwoRule
