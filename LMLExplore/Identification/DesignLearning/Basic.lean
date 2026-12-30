/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.Identification.Basic
public import LeanMachineLearning.SequentialLearning.Deterministic
import LMLExplore.Data.Nat.Find

/-!
# The algorithm that learns the design: construction

For an identification task, a sequence of experts `(j e, S e, g e)`, `e : ℕ`
(`LMLExplore.Identification.IdentTask.IsExpert`), bets with the functions `g e` of the
tables `(Σ a, Fin (S e a)) → 𝓨` of the designs `S e`. The algorithm of
[DS26, Theorem 6.10] runs the experts on fresh blocks, learns which of
them bets best, and stops when the product of the bets on an answer is large. This file
constructs it, for integer bounds `c e` (`|g e| ≤ c e` in the guarantees), weights `w i` of the
answers (`∑' i, w i ≤ 1` in the guarantees) and an arm `a₀`. It is a case of an algorithm that bets
in each round with the expert that a *decision rule* selects, any measurable choice among the
admitted experts, and that has weights `u e` of the experts.

A *block* of shape `s : α → ℕ` is `s a` pulls of each arm `a`, `∑ a, s a` rounds in the order of
the enumeration `ProbabilityTheory.designEntryEquiv s` of `Σ a, Fin (s a)`. Round `t = 0, 1, …` of
the algorithm occupies the window of time `[roundStart t, roundStart (t + 1))`, of length
`explLen t + 2 ^ t`, fixed in advance:

* *exploration*: the expert `e` is admitted in round `t` if `e + ∑ a, S e a + c e ≤ log₂ t`; each
  admitted expert has a slot of length `slotLen t = t² log₂ t`, at `roundStart t + e * slotLen t`,
  in which it reads `t²` fresh blocks of its shape, and the rest of the slot pulls `a₀`;
* *decision*: at `decisionTime t = roundStart t + explLen t`, the rule selects the expert `dec t`,
  an admitted expert if there is one, from the feedbacks before that time (`IsDecisionRule`). The
  algorithm that learns the design selects `sel t`, the admitted expert with the largest
  `estimate`, the mean of `g e` on its `t²` blocks of round `t` divided by `∑ a, S e a`, the
  smallest index among ties;
* *exploitation*: the selected expert reads `⌊2 ^ t / ∑ a, S e a⌋` fresh blocks, each multiplying
  the product of its answer by `exp (g e)`, and the rest of the window (all of it if no expert is
  admitted) pulls `a₀`.

The log-wealth `logWealth j i n y` of the answer `i` after `n` rounds is the sum of the values of
`g e` on the exploitation blocks of the experts of the answer `i` completed by time `n`, and the
wealth `wealth j i n y` is its exponential, the product `W^i` of [EVR26, Note 49, Section 3]. At
level `δ`, the algorithm stops when the wealth of the answer `j e` of some expert `e` reaches the
threshold `1 / (δ u e)` of this expert, and answers the answer of the first expert for which it
does. Everything is a function of the sequence `y : ℕ → 𝓨` of the feedbacks, and each quantity
depends on the feedbacks before its time only (`DependsOn`), so that the sampling rule
`DesignLearning.samplingRule` is a deterministic algorithm. It does not depend on `δ`, nor on the
answers of the experts and the weights.

The thresholds are indexed by the experts. The algorithm that learns the design is the case
`u e = w (j e)`, in which all the experts of an answer `i` have the threshold `1 / (δ w i)`. Weights
such as `u e = 2⁻¹ ^ (e + 1)`, of sum `1`, need no weights of the answers
[EVR26, Note 59, Section 5].

## Main definitions

In the namespace `LMLExplore.Identification.DesignLearning`:

* `blockArm`, `readBlock`: the arm pulled at a position of a block, the block read from a
  time.
* `roundStart`, `decisionTime`, `roundOf`: the schedule.
* `admittedSet`, `estimate`, `sel`: the admitted experts of a round, their estimates and the
  admitted expert with the largest estimate.
* `IsDecisionRule S c dec`: `dec` is a decision rule for experts of shapes `S` and bounds `c`.
* `arm`: the arm pulled at time `n`, as a function of the feedbacks.
* `logWealth`, `wealth`: the log-wealth and the wealth of an answer.
* `samplingRule`: the sampling rule.
* `StopRule`, `recIndex`: the stopping rule and the expert whose answer is recommended, at level
  `δ`.

In the namespace `LMLExplore.Identification`:

* `expertBetting S c g dec hdec hg a₀ j u δ`: the algorithm at level `δ` for the decision rule
  `dec` and the weights `u` of the experts, as an identification algorithm.
* `designLearning S c g hg a₀ j w δ`: the algorithm that learns the design, its case of the rule
  `sel` and the weights `u e = w (j e)`.

## Main statements

* `DesignLearning.two_pow_le_roundStart_add_one`, `DesignLearning.roundStart_le`: round `t` starts
  between the times `2 ^ t - 1` and `(t + 1) ^ 5 * 2 ^ t`.
* `DesignLearning.two_pow_roundOf_le`: `2 ^ roundOf n ≤ n + 1`.
* `DesignLearning.tsum_sum_Icc_roundOf_le`: a bound on the sum over the times `n` of the sums of a
  sequence over the rounds from `roundOf n / d` to `roundOf n`.
* `DesignLearning.isDecisionRule_sel`: the selection of the largest estimate is a decision rule.
* `DesignLearning.arm_recordStart_add`, `DesignLearning.arm_decisionTime_add`: the blocks of the
  exploration and of the exploitation pull the arms of a block of the shape of their expert.
* `DesignLearning.dependsOn_arm`, `DesignLearning.dependsOn_logWealth`: for a decision rule, the arm
  pulled at time `n` and the log-wealth after `n` rounds depend on the feedbacks before `n` only.
* `DesignLearning.logWealth_neg`: the log-wealth for the opposite functions is the opposite.
* `DesignLearning.logWealth_eq_logWealth_roundStart_of_forall_ne`: the log-wealth of an answer does
  not change while the selected experts have other answers.
* `DesignLearning.logWealth_eq_of_mem_block`: inside an exploitation block, the log-wealth is
  that of the start of the block.
* `Learning.IsAlgEnvSeq.action_ae_all_eq_arm`: along every run of the sampling rule, the action
  of round `n` is almost surely `arm n` of the feedbacks.
* `alg_expertBetting`, `mem_stopSet_expertBetting`, `output_expertBetting`,
  `stoppingTime_expertBetting_le`, `stoppingTime_expertBetting_le_of_le_logWealth`: the sampling
  rule, the stopping rule and the output of `expertBetting`, and its stopping time. The same
  statements for `designLearning` have its name in place of `expertBetting`.
* `stoppingTime_expertBetting_le_iff`, `lt_stoppingTime_expertBetting_of_forall_logWealth_lt`:
  `expertBetting` has stopped by the time `n` if and only if the wealth of the answer of some expert
  has reached a threshold by then, and not if the log-wealths are below `log (1/δ)` until then.

## Implementation notes

The rounds are windows of time fixed in advance, as in the Lean proof of [EVR26]; the rounds of
[EVR26, Note 49] have random lengths and estimate from all the records since the admission of the
expert. The feedbacks of a history of `n` rounds are completed into a sequence by an arbitrary
feedback (`Learning.Hist.feedbackSeq`), on which nothing depends. The statements and proofs are
adapted from `EValuesResearch/Results/DesignLearningAux.lean` and
`EValuesResearch/Results/DesignLearningAux2.lean` (commit `ac37ef5`) and, for the bounds on the
schedule, from `EValuesResearch/Results/DesignLearningAux4.lean` (commit `cb8238f`), in the paper
project `RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The decision rules and
the algorithm `expertBetting` are adapted from
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/Basic.lean` in the same project at
commit `6db2ef6`, which has the weights `u e = 2⁻¹ ^ (e + 1)`, and the sum over the rounds near that
of a time from `EValuesResearch/ForLMLExplore/Identification/ExpertBetting/Expectation.lean`. The
log-wealth of the opposite functions and of an answer that is not used, and the lower bound on the
stopping time, are adapted from
`EValuesResearch/ForLMLExplore/Identification/ExpertBetting/UpperGrowth.lean` and
`EValuesResearch/Results/SeveralAnswers/SwitchingExperts.lean` at the same commit.

A decision rule is a function `dec` with a proposition `IsDecisionRule S c dec`, so that the
statements on the arms and on the log-wealth that use no property of the rule hold for every `dec`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 49, *Learning the design*, Section 3, Note 55, *Classes that are
  not dominated: attaining the rate and `D*` with one procedure*, Theorem 5, and Note 59,
  *Identification with several correct answers*, Section 5.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset
open scoped ENNReal

namespace LMLExplore.Identification.DesignLearning

variable {α 𝓨 ℐ : Type*} [Fintype α] {m𝓨 : MeasurableSpace 𝓨}

/-! ### Blocks -/

/-- The arm pulled at position `q` of a block of shape `s`, and `a₀` if `q ≥ ∑ a, s a`. -/
noncomputable def blockArm (a₀ : α) (s : α → ℕ) (q : ℕ) : α :=
  if hq : q < ∑ a, s a then ((designEntryEquiv s).symm ⟨q, hq⟩).1 else a₀

/-- The block of shape `s` read from the sequence `y` from time `T` on: its entry `p` is the
observation at time `T + designEntryEquiv s p`. -/
noncomputable def readBlock (s : α → ℕ) (T : ℕ) (y : ℕ → 𝓨) : (Σ a, Fin (s a)) → 𝓨 :=
  fun p ↦ y (T + designEntryEquiv s p)

/-- The entry `p` of the block read from time `T` is the observation at time
`T + designEntryEquiv s p`. -/
lemma readBlock_apply (s : α → ℕ) (T : ℕ) (y : ℕ → 𝓨) (p : Σ a, Fin (s a)) :
    readBlock s T y p = y (T + designEntryEquiv s p) := (rfl)

/-- The position `q < ∑ a, s a` of a block of shape `s` pulls the arm of the entry read there. -/
lemma blockArm_of_lt (a₀ : α) (s : α → ℕ) {q : ℕ} (hq : q < ∑ a, s a) :
    blockArm a₀ s q = ((designEntryEquiv s).symm ⟨q, hq⟩).1 := by
  rw [blockArm, dite_eq_left hq]

/-- The entry `p` of a block is read at a position that pulls its arm. -/
@[simp]
lemma blockArm_designEntryEquiv (a₀ : α) (s : α → ℕ) (p : Σ a, Fin (s a)) :
    blockArm a₀ s (designEntryEquiv s p) = p.1 := by
  simp [blockArm_of_lt a₀ s (designEntryEquiv s p).isLt]

/-- The block read from a time is a measurable function of the sequence. -/
@[fun_prop]
lemma measurable_readBlock (s : α → ℕ) (T : ℕ) : Measurable (readBlock (𝓨 := 𝓨) s T) :=
  measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _

/-- A block read from time `T` depends on the observations before `T + ∑ a, s a` only. -/
lemma dependsOn_readBlock (s : α → ℕ) (T : ℕ) :
    DependsOn (readBlock (𝓨 := 𝓨) s T) (Set.Iio (T + ∑ a, s a)) := by
  intro y y' h
  funext p
  exact h _ (by simp only [Set.mem_Iio]; have := (designEntryEquiv s p).isLt; omega)

/-! ### The schedule -/

/-- The length `t² log₂ t` of the slot of an expert in the exploration of round `t`. -/
def slotLen (t : ℕ) : ℕ := t ^ 2 * Nat.log 2 t

/-- The length of the exploration of round `t`: `log₂ t + 1` slots. -/
def explLen (t : ℕ) : ℕ := (Nat.log 2 t + 1) * slotLen t

/-- The length of round `t`: its exploration and an exploitation window of length `2 ^ t`. -/
def roundLen (t : ℕ) : ℕ := explLen t + 2 ^ t

/-- The time at which round `t` starts. -/
def roundStart (t : ℕ) : ℕ := ∑ t' ∈ range t, roundLen t'

/-- The time of the decision of round `t`, at the end of its exploration. -/
def decisionTime (t : ℕ) : ℕ := roundStart t + explLen t

/-- The slot of an expert in round `t` has length `t² log₂ t`. -/
lemma slotLen_def (t : ℕ) : slotLen t = t ^ 2 * Nat.log 2 t := (rfl)

/-- The exploration of round `t` consists of `log₂ t + 1` slots. -/
lemma explLen_def (t : ℕ) : explLen t = (Nat.log 2 t + 1) * slotLen t := (rfl)

/-- Round `t` consists of its exploration and an exploitation window of length `2 ^ t`. -/
lemma roundLen_def (t : ℕ) : roundLen t = explLen t + 2 ^ t := (rfl)

/-- Round `t` starts after the rounds before it. -/
lemma roundStart_def (t : ℕ) : roundStart t = ∑ t' ∈ range t, roundLen t' := (rfl)

/-- The decision of round `t` is at the end of its exploration. -/
lemma decisionTime_def (t : ℕ) : decisionTime t = roundStart t + explLen t := (rfl)

/-- Round `0` starts at time `0`. -/
@[simp]
lemma roundStart_zero : roundStart 0 = 0 := sum_range_zero _

/-- Round `t + 1` starts at the end of round `t`. -/
lemma roundStart_succ (t : ℕ) : roundStart (t + 1) = roundStart t + roundLen t :=
  sum_range_succ _ _

/-- Round `t + 1` starts at the end of the exploitation window of round `t`. -/
lemma roundStart_succ_eq_decisionTime_add (t : ℕ) :
    roundStart (t + 1) = decisionTime t + 2 ^ t := by
  rw [roundStart_succ, roundLen_def, decisionTime_def, add_assoc]

/-- The rounds start at strictly increasing times. -/
lemma strictMono_roundStart : StrictMono roundStart :=
  strictMono_nat_of_lt_succ fun t ↦ by
    rw [roundStart_succ_eq_decisionTime_add, decisionTime_def]
    have := Nat.one_le_two_pow (n := t)
    omega

/-- Round `t` starts at time at least `t`. -/
lemma le_roundStart (t : ℕ) : t ≤ roundStart t :=
  strictMono_roundStart.le_apply

/-- The decision of a round is after its start. -/
lemma roundStart_le_decisionTime (t : ℕ) : roundStart t ≤ decisionTime t :=
  le_add_right le_rfl

/-- Round `t + 1` starts at least `2 ^ t` rounds after round `t`. -/
lemma roundStart_add_two_pow_le (t : ℕ) : roundStart t + 2 ^ t ≤ roundStart (t + 1) := by
  rw [roundStart_succ_eq_decisionTime_add]
  exact Nat.add_le_add_right (roundStart_le_decisionTime t) _

/-- The decision of round `t` is before the start of round `t + 1`. -/
lemma decisionTime_lt_roundStart_succ (t : ℕ) : decisionTime t < roundStart (t + 1) := by
  rw [roundStart_succ_eq_decisionTime_add]
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos t)

/-- The round of the time `n`: `roundStart (roundOf n) ≤ n < roundStart (roundOf n + 1)`. -/
def roundOf (n : ℕ) : ℕ := Nat.findGreatest (fun t ↦ roundStart t ≤ n) n

/-- The round of the time `n` is at least `t` iff round `t` starts at time at most `n`. -/
lemma le_roundOf_iff {n t : ℕ} : t ≤ roundOf n ↔ roundStart t ≤ n :=
  strictMono_roundStart.le_findGreatest_iff (by simp)

/-- The round of the time `n` starts at time at most `n`. -/
lemma roundStart_roundOf_le (n : ℕ) : roundStart (roundOf n) ≤ n := le_roundOf_iff.1 le_rfl

/-- The round of the time `n` is at most `t` iff `n` is before the start of round `t + 1`. -/
lemma roundOf_le_iff {n t : ℕ} : roundOf n ≤ t ↔ n < roundStart (t + 1) := by
  rw [← Nat.lt_add_one_iff, ← not_le, le_roundOf_iff, not_le]

/-- The round of the time `n` is `t` iff `n` is in the window of round `t`. -/
lemma roundOf_eq_iff {n t : ℕ} :
    roundOf n = t ↔ roundStart t ≤ n ∧ n < roundStart (t + 1) :=
  strictMono_roundStart.findGreatest_eq_iff (by simp)

/-- Every time `n` is before the start of the round after its round. -/
lemma lt_roundStart_roundOf_succ (n : ℕ) : n < roundStart (roundOf n + 1) :=
  (roundOf_eq_iff.1 rfl).2

/-- The round of the time `n` tends to infinity with `n`. -/
lemma tendsto_roundOf_atTop : Filter.Tendsto roundOf Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.2 fun t ↦
    (Filter.eventually_ge_atTop (roundStart t)).mono fun _ ↦ le_roundOf_iff.2

/-- A time in the window of round `t` is in round `t`. -/
lemma roundOf_eq_of_le_of_lt {n t : ℕ} (h1 : roundStart t ≤ n) (h2 : n < roundStart (t + 1)) :
    roundOf n = t :=
  roundOf_eq_iff.2 ⟨h1, h2⟩

/-- For `d ≠ 0`, the sum over the times `n` of the sums of `p` over the rounds from `roundOf n / d`
to `roundOf n` is at most `∑ t, roundStart (d t + d) p t`. -/
lemma tsum_sum_Icc_roundOf_le {d : ℕ} (hd : d ≠ 0) (p : ℕ → ℝ≥0∞) :
    ∑' n, ∑ t ∈ Icc (roundOf n / d) (roundOf n), p t ≤ ∑' t, roundStart (d * t + d) * p t := by
  -- a time `n` whose window contains `t` is before the start of round `d t + d`
  have hlt {n t : ℕ} (ht : t ∈ Icc (roundOf n / d) (roundOf n)) : n < roundStart (d * t + d) := by
    refine (lt_roundStart_roundOf_succ n).trans_le (strictMono_roundStart.monotone ?_)
    exact (Nat.lt_mul_div_succ _ (Nat.pos_of_ne_zero hd)).trans_le
      (Nat.mul_le_mul_left d (Nat.add_le_add_right (mem_Icc.1 ht).1 1))
  calc ∑' n, ∑ t ∈ Icc (roundOf n / d) (roundOf n), p t
  _ ≤ ∑' n, ∑' t, if n < roundStart (d * t + d) then p t else 0 := by
      refine tsum_le_tsum fun n ↦ ?_
      rw [← sum_congr rfl fun t ht ↦ ite_eq_left (hlt ht)]
      exact sum_le_tsum _
  _ = ∑' t, ∑' n, if n < roundStart (d * t + d) then p t else 0 := tsum_comm
  _ = ∑' t, roundStart (d * t + d) * p t := by
      refine tsum_congr fun t ↦ ?_
      rw [tsum_eq_sum (s := range (roundStart (d * t + d))) fun n hn ↦
        ite_eq_right (mt mem_range.2 hn), sum_congr rfl fun n hn ↦ ite_eq_left (mem_range.1 hn)]
      rw [sum_const, card_range, nsmul_eq_mul]

/-- The exploration of round `t` has length at most `(t + 1) ^ 4`. -/
lemma explLen_le (t : ℕ) : explLen t ≤ (t + 1) ^ 4 := by
  have hL : Nat.log 2 t ≤ t := Nat.log_le_self 2 t
  calc explLen t = (Nat.log 2 t + 1) * (t ^ 2 * Nat.log 2 t) := by rw [explLen_def, slotLen_def]
  _ ≤ (t + 1) * ((t + 1) ^ 2 * (t + 1)) := by gcongr <;> omega
  _ = (t + 1) ^ 4 := by ring

/-- The rounds before round `T` consist of their explorations and of `2 ^ T - 1` rounds of
exploitation. -/
lemma roundStart_add_one (T : ℕ) : roundStart T + 1 = ∑ t ∈ range T, explLen t + 2 ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [roundStart_succ, roundLen_def, sum_range_succ, pow_succ]
    omega

/-- Round `T` starts at time at least `2 ^ T - 1`. -/
lemma two_pow_le_roundStart_add_one (T : ℕ) : 2 ^ T ≤ roundStart T + 1 := by
  rw [roundStart_add_one]
  exact Nat.le_add_left _ _

/-- The round of the time `n` is at most about `log₂ n`. -/
lemma two_pow_roundOf_le (n : ℕ) : 2 ^ roundOf n ≤ n + 1 :=
  (two_pow_le_roundStart_add_one _).trans (Nat.add_le_add_right (roundStart_roundOf_le n) 1)

/-- Round `T` starts at time at most `(T + 1) ^ 5 * 2 ^ T`. -/
lemma roundStart_le (T : ℕ) : roundStart T ≤ (T + 1) ^ 5 * 2 ^ T := by
  have hexpl : ∑ t ∈ range T, explLen t ≤ T * (T + 1) ^ 4 :=
    (sum_le_card_nsmul _ _ ((T + 1) ^ 4) fun t ht ↦ (explLen_le t).trans
      (Nat.pow_le_pow_left (by have := mem_range.1 ht; omega) 4)).trans_eq
        (by rw [card_range, smul_eq_mul])
  calc roundStart T ≤ T * (T + 1) ^ 4 + 2 ^ T := by
        have := roundStart_add_one T
        omega
  _ ≤ T * (T + 1) ^ 4 * 2 ^ T + (T + 1) ^ 4 * 2 ^ T :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos T))
          (Nat.le_mul_of_pos_left _ (by positivity))
  _ = (T + 1) ^ 5 * 2 ^ T := by ring

/-! ### Admitted experts and their estimates -/

variable (S : ℕ → α → ℕ) (c : ℕ → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ)

/-- The experts admitted in round `t`: those `e` with `e + ∑ a, S e a + c e ≤ log₂ t`. -/
def admittedSet (t : ℕ) : Finset ℕ :=
  (range (Nat.log 2 t + 1)).filter fun e ↦ e + ∑ a, S e a + c e ≤ Nat.log 2 t

/-- The start of the block `b` of the expert `e` in the exploration of round `t`. -/
def recordStart (t e b : ℕ) : ℕ := roundStart t + e * slotLen t + b * ∑ a, S e a

/-- The estimate of the value of the expert `e` in round `t`: the mean of `g e` on the `t²`
blocks that it reads in the exploration of round `t`, divided by `∑ a, S e a`. -/
noncomputable def estimate (t e : ℕ) (y : ℕ → 𝓨) : ℝ :=
  (∑ b ∈ range (t ^ 2), g e (readBlock (S e) (recordStart S t e b) y)) /
    ((t ^ 2 * ∑ a, S e a : ℕ) : ℝ)

/-- The block `b` of the expert `e` in round `t` starts in the slot of `e`. -/
lemma recordStart_def (t e b : ℕ) :
    recordStart S t e b = roundStart t + e * slotLen t + b * ∑ a, S e a := (rfl)

/-- The estimate of the expert `e` in round `t` is the mean of `g e` on its `t²` blocks of round
`t`, divided by `∑ a, S e a`. -/
lemma estimate_def (t e : ℕ) (y : ℕ → 𝓨) :
    estimate S g t e y = (∑ b ∈ range (t ^ 2), g e (readBlock (S e) (recordStart S t e b) y)) /
      ((t ^ 2 * ∑ a, S e a : ℕ) : ℝ) := (rfl)

variable {S c} in
/-- The expert `e` is admitted in round `t` iff `e + ∑ a, S e a + c e ≤ log₂ t`. -/
@[simp]
lemma mem_admittedSet {t e : ℕ} :
    e ∈ admittedSet S c t ↔ e + ∑ a, S e a + c e ≤ Nat.log 2 t := by
  simp only [admittedSet, mem_filter, mem_range, and_iff_right_iff_imp]
  omega

/-- Every expert is admitted in all large enough rounds. -/
lemma eventually_mem_admittedSet (e : ℕ) : ∀ᶠ t in Filter.atTop, e ∈ admittedSet S c t := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (e + ∑ a, S e a + c e))] with t ht
  exact mem_admittedSet.2 (Nat.le_log_of_pow_le one_lt_two ht)

variable {S c} in
/-- The index, the size and the bound of an expert admitted in round `t` are at most `log₂ t`. -/
lemma le_log_of_mem_admittedSet {t e : ℕ} (he : e ∈ admittedSet S c t) :
    e ≤ Nat.log 2 t ∧ ∑ a, S e a ≤ Nat.log 2 t ∧ c e ≤ Nat.log 2 t := by
  have := mem_admittedSet.1 he
  omega

variable {S c g} in
/-- The function of an expert admitted in round `t` is bounded by `log₂ t`, if `|g e| ≤ c e`. -/
lemma abs_le_log_of_mem_admittedSet {t e : ℕ} (hc : ∀ x, |g e x| ≤ c e)
    (he : e ∈ admittedSet S c t) (x : (Σ a, Fin (S e a)) → 𝓨) : |g e x| ≤ Nat.log 2 t :=
  (hc x).trans (by exact_mod_cast (le_log_of_mem_admittedSet he).2.2)

/-- At most `log₂ t + 1` experts are admitted in round `t`. -/
lemma card_admittedSet_le (t : ℕ) : #(admittedSet S c t) ≤ Nat.log 2 t + 1 :=
  (card_filter_le _ _).trans_eq (card_range _)

/-- If some expert is admitted in round `t`, some admitted expert has the largest estimate. -/
private lemma exists_sel (t : ℕ) (y : ℕ → 𝓨) : ∃ e, (admittedSet S c t).Nonempty →
    e ∈ admittedSet S c t ∧ ∀ e' ∈ admittedSet S c t, estimate S g t e' y ≤ estimate S g t e y := by
  by_cases ht : (admittedSet S c t).Nonempty
  · obtain ⟨e, he, hmax⟩ := exists_max_image (admittedSet S c t) (fun e ↦ estimate S g t e y) ht
    exact ⟨e, fun _ ↦ ⟨he, hmax⟩⟩
  · exact ⟨0, fun h ↦ absurd h ht⟩

open Classical in
/-- The expert selected in round `t`: the smallest admitted expert with the largest estimate, and
`0` if no expert is admitted. -/
noncomputable def sel (t : ℕ) (y : ℕ → 𝓨) : ℕ := Nat.find (exists_sel S c g t y)

variable {S c g}

/-- The estimates are measurable functions of the feedbacks. -/
lemma measurable_estimate (hg : ∀ e, Measurable (g e)) (t e : ℕ) :
    Measurable (estimate S g t e) :=
  (Finset.measurable_sum _ fun _ _ ↦ (hg e).comp (measurable_readBlock _ _)).div_const _

/-- In a round with an admitted expert, the selected expert is admitted. -/
lemma sel_mem_admittedSet {t : ℕ} (ht : (admittedSet S c t).Nonempty) (y : ℕ → 𝓨) :
    sel S c g t y ∈ admittedSet S c t := by
  classical
  exact (Nat.find_spec (exists_sel S c g t y) ht).1

/-- The selected expert has the largest estimate among the admitted experts. -/
lemma estimate_le_estimate_sel {t e : ℕ} (he : e ∈ admittedSet S c t) (y : ℕ → 𝓨) :
    estimate S g t e y ≤ estimate S g t (sel S c g t y) y := by
  classical
  exact (Nat.find_spec (exists_sel S c g t y) ⟨e, he⟩).2 e he

/-- The selected expert is at most every admitted expert with the largest estimate: ties are
broken by the smallest index. -/
lemma sel_le {t e : ℕ} {y : ℕ → 𝓨} (he : e ∈ admittedSet S c t)
    (hmax : ∀ e' ∈ admittedSet S c t, estimate S g t e' y ≤ estimate S g t e y) :
    sel S c g t y ≤ e := by
  classical
  exact Nat.find_min' _ fun _ ↦ ⟨he, hmax⟩

/-- In a round with no admitted expert, the selected expert is `0`. -/
lemma sel_of_not_nonempty {t : ℕ} (ht : ¬ (admittedSet S c t).Nonempty) (y : ℕ → 𝓨) :
    sel S c g t y = 0 := by
  classical
  exact Nat.find_eq_zero _ |>.2 fun h ↦ absurd h ht

/-- The selected expert is a measurable function of the feedbacks. -/
lemma measurable_sel (hg : ∀ e, Measurable (g e)) (t : ℕ) : Measurable (sel S c g t) := by
  classical
  refine measurable_find _ fun e ↦ ?_
  by_cases ht : (admittedSet S c t).Nonempty
  · by_cases he : e ∈ admittedSet S c t
    · simp only [ht, he, true_and, forall_const, Set.ofPred_forall]
      exact .biInter (Set.to_countable _) fun e' _ ↦
        measurableSet_le (measurable_estimate hg t e') (measurable_estimate hg t e)
    · simp [ht, he]
  · simp [ht]

/-- The position `q` of the block `b < t²` of an admitted expert is inside its slot of
round `t`. -/
private lemma mul_add_lt_slotLen {t e b q : ℕ} (he : e ∈ admittedSet S c t) (hb : b < t ^ 2)
    (hq : q < ∑ a, S e a) : b * ∑ a, S e a + q < slotLen t := by
  have he' := mem_admittedSet.1 he
  rw [slotLen_def, add_comm, mul_comm b]
  exact (Nat.add_mul_lt_mul_of_lt_of_lt hq hb).trans_le (by rw [mul_comm]; gcongr; omega)

/-- The blocks of round `t` of the admitted experts are read before the decision time. -/
lemma recordStart_add_lt_decisionTime {t e b q : ℕ} (he : e ∈ admittedSet S c t)
    (hb : b < t ^ 2) (hq : q < ∑ a, S e a) :
    recordStart S t e b + q < decisionTime t := by
  have he' := mem_admittedSet.1 he
  have h1 := mul_add_lt_slotLen he hb hq
  rw [recordStart_def, decisionTime_def, explLen_def]
  rw [slotLen_def] at h1 ⊢
  have h2 : (e + 1) * (t ^ 2 * Nat.log 2 t) ≤ (Nat.log 2 t + 1) * (t ^ 2 * Nat.log 2 t) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [add_one_mul] at h2
  omega

/-- The estimate of an admitted expert in round `t` depends on the feedbacks before the decision
time of round `t` only. -/
lemma dependsOn_estimate {t e : ℕ} (he : e ∈ admittedSet S c t) :
    DependsOn (estimate S g t e) (Set.Iio (decisionTime t)) := by
  intro y y' h
  simp_rw [estimate_def]
  congr 1
  refine sum_congr rfl fun b hb ↦ congrArg (g e) (funext fun p ↦ ?_)
  exact h _ (recordStart_add_lt_decisionTime he (mem_range.1 hb) (designEntryEquiv _ p).isLt)

/-- The expert selected in round `t` depends on the feedbacks before the decision time of round
`t` only. -/
lemma dependsOn_sel (t : ℕ) : DependsOn (sel S c g t) (Set.Iio (decisionTime t)) := by
  classical
  intro y y' h
  have hP (e : ℕ) : ((admittedSet S c t).Nonempty → e ∈ admittedSet S c t ∧
        ∀ e' ∈ admittedSet S c t, estimate S g t e' y ≤ estimate S g t e y) ↔
      ((admittedSet S c t).Nonempty → e ∈ admittedSet S c t ∧
        ∀ e' ∈ admittedSet S c t, estimate S g t e' y' ≤ estimate S g t e y') :=
    imp_congr_right fun _ ↦ and_congr_right fun he ↦ forall₂_congr fun e' he' ↦ by
      rw [dependsOn_estimate he h, dependsOn_estimate he' h]
  simp only [sel]
  exact Nat.find_congr' fun {e} ↦ hP e

/-! ### Decision rules -/

/-- `dec` is a *decision rule* for experts of shapes `S` and bounds `c`: the index `dec t y` of the
expert selected in round `t` on the sequence of feedbacks `y` is a measurable function of the
feedbacks before the decision time of round `t`, and an admitted expert if there is one. -/
structure IsDecisionRule {α 𝓨 : Type*} [Fintype α] [MeasurableSpace 𝓨] (S : ℕ → α → ℕ)
    (c : ℕ → ℕ) (dec : ℕ → (ℕ → 𝓨) → ℕ) : Prop where
  /-- The selected expert is a measurable function of the feedbacks. -/
  measurable (t : ℕ) : Measurable (dec t)
  /-- The expert selected in round `t` depends on the feedbacks before its decision time only. -/
  dependsOn (t : ℕ) : DependsOn (dec t) (Set.Iio (decisionTime t))
  /-- In a round with an admitted expert, the selected expert is admitted. -/
  mem_admittedSet {t : ℕ} (ht : (admittedSet S c t).Nonempty) (y : ℕ → 𝓨) :
    dec t y ∈ admittedSet S c t

/-- The selection of the admitted expert with the largest estimate is a decision rule. -/
lemma isDecisionRule_sel (hg : ∀ e, Measurable (g e)) : IsDecisionRule S c (sel S c g) where
  measurable := measurable_sel hg
  dependsOn := dependsOn_sel
  mem_admittedSet := sel_mem_admittedSet

variable {dec : ℕ → (ℕ → 𝓨) → ℕ}

/-! ### The arms -/

variable (S c) in
/-- The number of blocks that the expert `e` reads in the exploitation of round `t`. -/
def exploitCount (t e : ℕ) : ℕ := 2 ^ t / ∑ a, S e a

/-- The expert `e` reads `⌊2 ^ t / ∑ a, S e a⌋` blocks in the exploitation of round `t`. -/
lemma exploitCount_def (t e : ℕ) : exploitCount S t e = 2 ^ t / ∑ a, S e a := (rfl)

/-- The exploitation blocks of round `t` fit in its exploitation window. -/
lemma exploitCount_mul_le (t e : ℕ) : exploitCount S t e * ∑ a, S e a ≤ 2 ^ t :=
  Nat.div_mul_le_self _ _

/-- An expert reads at most `2 ^ t` blocks in the exploitation of round `t`. -/
lemma exploitCount_le_two_pow (t e : ℕ) : exploitCount S t e ≤ 2 ^ t := by
  rw [exploitCount_def]
  exact Nat.div_le_self _ _

/-- An expert that reads a block in the exploitation of some round has a nonempty shape. -/
lemma pos_of_lt_exploitCount {t e k : ℕ} (hk : k < exploitCount S t e) : 0 < ∑ a, S e a := by
  by_contra h0
  rw [exploitCount_def, Nat.eq_zero_of_not_pos h0, Nat.div_zero] at hk
  exact Nat.not_lt_zero k hk

/-- The times of the exploitation block `k` of the expert `e` in round `t` are in round `t`. -/
lemma roundOf_eq_of_mem_exploit {t e k n : ℕ} (hk : k < exploitCount S t e)
    (h1 : decisionTime t + k * ∑ a, S e a ≤ n) (h2 : n < decisionTime t + (k + 1) * ∑ a, S e a) :
    roundOf n = t := by
  refine roundOf_eq_of_le_of_lt ((roundStart_le_decisionTime t).trans (le_trans le_self_add h1)) ?_
  rw [roundStart_succ_eq_decisionTime_add]
  have := exploitCount_mul_le (S := S) t e
  have := Nat.mul_le_mul_right (∑ a, S e a) (Nat.add_one_le_iff.2 hk)
  omega

variable (S c) in
/-- The arm pulled at time `n` if the expert selected in the round of `n` is `e`: in the
exploration, the arm of the current position of the current slot (or `a₀` in the padding); in the
exploitation, the arm of the current position of the blocks of `e` (or `a₀` in the padding). -/
private noncomputable def armOf (a₀ : α) (n e : ℕ) : α :=
  if n - roundStart (roundOf n) < explLen (roundOf n) then
    if (n - roundStart (roundOf n)) / slotLen (roundOf n) ∈ admittedSet S c (roundOf n) ∧
        (n - roundStart (roundOf n)) % slotLen (roundOf n) <
          roundOf n ^ 2 * ∑ a, S ((n - roundStart (roundOf n)) / slotLen (roundOf n)) a then
      blockArm a₀ (S ((n - roundStart (roundOf n)) / slotLen (roundOf n)))
        ((n - roundStart (roundOf n)) % slotLen (roundOf n) %
          ∑ a, S ((n - roundStart (roundOf n)) / slotLen (roundOf n)) a)
    else a₀
  else if (admittedSet S c (roundOf n)).Nonempty ∧
      n - roundStart (roundOf n) - explLen (roundOf n) < exploitCount S (roundOf n) e * ∑ a, S e a
    then blockArm a₀ (S e) ((n - roundStart (roundOf n) - explLen (roundOf n)) % ∑ a, S e a)
  else a₀

variable (S c dec) in
/-- The arm pulled at time `n` by the algorithm with the rule `dec`, on the sequence of feedbacks
`y`. -/
noncomputable def arm (a₀ : α) (n : ℕ) (y : ℕ → 𝓨) : α := armOf S c a₀ n (dec (roundOf n) y)

/-- Before the decision of its round, the arm pulled does not depend on the selected expert. -/
private lemma armOf_eq_of_lt_decisionTime (a₀ : α) {n : ℕ} (hn : n < decisionTime (roundOf n))
    (e e' : ℕ) : armOf S c a₀ n e = armOf S c a₀ n e' := by
  have : n - roundStart (roundOf n) < explLen (roundOf n) := by
    have := roundStart_roundOf_le n
    rw [decisionTime_def] at hn
    omega
  rw [armOf, armOf, ite_eq_left this, ite_eq_left this]

/-- The arm pulled at time `n` is a measurable function of the feedbacks. -/
lemma measurable_arm [MeasurableSpace α] (hdec : IsDecisionRule S c dec) (a₀ : α) (n : ℕ) :
    Measurable (arm S c dec a₀ n) :=
  (measurable_from_nat (f := armOf S c a₀ n)).comp (hdec.measurable _)

/-- The arm pulled at time `n` depends on the feedbacks before `n` only. -/
lemma dependsOn_arm (hdec : IsDecisionRule S c dec) (a₀ : α) (n : ℕ) :
    DependsOn (arm S c dec a₀ n) (Set.Iio n) := by
  intro y y' h
  rw [arm, arm]
  by_cases hn : n < decisionTime (roundOf n)
  · exact armOf_eq_of_lt_decisionTime a₀ hn _ _
  · rw [hdec.dependsOn (roundOf n) fun i hi ↦ h i (by simp only [Set.mem_Iio] at hi ⊢; omega)]

/-- In the exploration of round `t`, the position `q` of the block `b` of the admitted expert `e`
pulls the arm of the position `q` of a block of shape `S e`. -/
lemma arm_recordStart_add (a₀ : α) {t e b q : ℕ} (he : e ∈ admittedSet S c t) (hb : b < t ^ 2)
    (hq : q < ∑ a, S e a) (y : ℕ → 𝓨) :
    arm S c dec a₀ (recordStart S t e b + q) y = blockArm a₀ (S e) q := by
  have hlt := recordStart_add_lt_decisionTime he hb hq
  have hround : roundOf (recordStart S t e b + q) = t :=
    roundOf_eq_of_le_of_lt (by rw [recordStart_def]; omega)
      (hlt.trans (decisionTime_lt_roundStart_succ t))
  have hr := mul_add_lt_slotLen he hb hq
  have hL : 0 < slotLen t := by omega
  have hp : recordStart S t e b + q - roundStart t = b * ∑ a, S e a + q + e * slotLen t := by
    rw [recordStart_def]
    omega
  have hdiv : (recordStart S t e b + q - roundStart t) / slotLen t = e := by
    rw [hp, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (recordStart S t e b + q - roundStart t) % slotLen t = b * ∑ a, S e a + q := by
    rw [hp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hexpl : recordStart S t e b + q - roundStart t < explLen t := by
    rw [decisionTime_def] at hlt
    rw [recordStart_def] at hlt ⊢
    omega
  have hlt' : b * ∑ a, S e a + q < t ^ 2 * ∑ a, S e a := by
    rw [add_comm, mul_comm b, mul_comm (t ^ 2)]
    exact Nat.add_mul_lt_mul_of_lt_of_lt hq hb
  rw [arm, armOf, hround, ite_eq_left hexpl, hdiv, hmod, ite_eq_left ⟨he, hlt'⟩, add_comm,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

/-- In the exploitation of round `t`, if the selected expert is `e`, the position `q` of its block
`k` pulls the arm of the position `q` of a block of shape `S e`. -/
lemma arm_decisionTime_add (a₀ : α) {t e k q : ℕ} (ht : (admittedSet S c t).Nonempty)
    {y : ℕ → 𝓨} (hy : dec t y = e) (hk : k < exploitCount S t e)
    (hq : q < ∑ a, S e a) :
    arm S c dec a₀ (decisionTime t + k * ∑ a, S e a + q) y = blockArm a₀ (S e) q := by
  have hkq : k * ∑ a, S e a + q < exploitCount S t e * ∑ a, S e a := by
    rw [add_comm, mul_comm k, mul_comm (exploitCount S t e)]
    exact Nat.add_mul_lt_mul_of_lt_of_lt hq hk
  have hround : roundOf (decisionTime t + k * ∑ a, S e a + q) = t :=
    roundOf_eq_of_mem_exploit hk (by omega) (by rw [add_one_mul]; omega)
  have hp : decisionTime t + k * ∑ a, S e a + q - roundStart t =
      explLen t + (k * ∑ a, S e a + q) := by
    rw [decisionTime_def]
    omega
  rw [arm, armOf, hround, hy, hp, ite_eq_right (by omega), Nat.add_sub_cancel_left,
    ite_eq_left ⟨ht, hkq⟩, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

/-! ### The wealth of the answers -/

variable (S) in
/-- The time `m` is the end of the block `k` of the expert `e` in the exploitation of round `t`,
for some `k < exploitCount S t e`. -/
def IsExploitEnd (t e m : ℕ) : Prop :=
  ∃ k < exploitCount S t e, m = decisionTime t + (k + 1) * ∑ a, S e a

/-- The time `m` is the end of an exploitation block of `e` in round `t` iff
`m = decisionTime t + (k + 1) * ∑ a, S e a` for some `k < exploitCount S t e`. -/
lemma isExploitEnd_iff {t e m : ℕ} :
    IsExploitEnd S t e m ↔ ∃ k < exploitCount S t e, m = decisionTime t + (k + 1) * ∑ a, S e a :=
  Iff.rfl

/-- An exploitation block does not end before the decision time of its round. -/
lemma not_isExploitEnd_of_le {t e m : ℕ} (hm : m ≤ decisionTime t) : ¬ IsExploitEnd S t e m := by
  rintro ⟨k, hk, rfl⟩
  have := Nat.mul_pos (show 0 < k + 1 by omega) (pos_of_lt_exploitCount hk)
  omega

variable (S c g) in
open Classical in
/-- The increment of the log-wealth of the answer `i` at step `n` if the expert selected in the
round of `n` is `e`. -/
private noncomputable def incOf (j : ℕ → ℐ) (i : ℐ) (n e : ℕ) (y : ℕ → 𝓨) : ℝ :=
  if (admittedSet S c (roundOf n)).Nonempty ∧ j e = i ∧ IsExploitEnd S (roundOf n) e (n + 1) then
    g e (readBlock (S e) (n + 1 - ∑ a, S e a) y)
  else 0

variable (S c g dec) in
/-- The increment of the log-wealth of the answer `i` at step `n`, from time `n` to `n + 1`: the
value of `g e` on the block that ends at time `n + 1`, if `n + 1` is the end of an exploitation
block of the expert `e` selected in the round of `n` and the answer of `e` is `i`, and `0`
otherwise. -/
noncomputable def logWealthInc (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) : ℝ :=
  incOf S c g j i n (dec (roundOf n) y) y

variable (S c g dec) in
/-- The log-wealth of the answer `i` after `n` rounds: the sum of the values of the experts of the
answer `i` on their exploitation blocks completed by time `n`, the logarithm of the product `W^i`
of [EVR26, Note 49, Section 3]. -/
noncomputable def logWealth (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) : ℝ :=
  ∑ k ∈ range n, logWealthInc S c g dec j i k y

variable (S c g dec) in
/-- The wealth of the answer `i` after `n` rounds: the product `W^i` of the bets `exp (g e)` of the
experts of the answer `i` on their exploitation blocks completed by time `n`. -/
noncomputable def wealth (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (logWealth S c g dec j i n y))

open Classical in
/-- The increment of the log-wealth at step `n` is the value of `g e` on the block that ends at
time `n + 1` if this is the end of an exploitation block of the expert `e` selected in the round of
`n` and the answer of `e` is `i`, and `0` otherwise. -/
lemma logWealthInc_def (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) :
    logWealthInc S c g dec j i n y =
      if (admittedSet S c (roundOf n)).Nonempty ∧ j (dec (roundOf n) y) = i ∧
        IsExploitEnd S (roundOf n) (dec (roundOf n) y) (n + 1) then
      g (dec (roundOf n) y)
        (readBlock (S (dec (roundOf n) y)) (n + 1 - ∑ a, S (dec (roundOf n) y) a) y)
      else 0 := by
  rw [logWealthInc, incOf]

/-- The log-wealth after `n` rounds is the sum of its increments at the steps before `n`. -/
lemma logWealth_def (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) :
    logWealth S c g dec j i n y = ∑ k ∈ range n, logWealthInc S c g dec j i k y := (rfl)

/-- The wealth is the exponential of the log-wealth. -/
lemma wealth_def (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) :
    wealth S c g dec j i n y = ENNReal.ofReal (Real.exp (logWealth S c g dec j i n y)) := (rfl)

/-- The log-wealth after `0` rounds is `0`. -/
@[simp]
lemma logWealth_zero (j : ℕ → ℐ) (i : ℐ) (y : ℕ → 𝓨) : logWealth S c g dec j i 0 y = 0 :=
  sum_range_zero _

/-- The log-wealth after `n + 1` rounds adds the increment at step `n`. -/
lemma logWealth_succ (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) :
    logWealth S c g dec j i (n + 1) y =
      logWealth S c g dec j i n y + logWealthInc S c g dec j i n y :=
  sum_range_succ _ _

/-- The wealth after `0` rounds is `1`. -/
@[simp]
lemma wealth_zero (j : ℕ → ℐ) (i : ℐ) (y : ℕ → 𝓨) : wealth S c g dec j i 0 y = 1 := by
  simp [wealth_def]

/-- The wealth after `n + 1` rounds is the wealth after `n` rounds times the exponential of the
increment of the log-wealth at step `n`. -/
lemma wealth_succ (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) :
    wealth S c g dec j i (n + 1) y =
      wealth S c g dec j i n y * ENNReal.ofReal (Real.exp (logWealthInc S c g dec j i n y)) := by
  rw [wealth_def, wealth_def, logWealth_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The increment of the log-wealth for the opposite functions `-g e` is the opposite of the
increment. -/
@[simp]
lemma logWealthInc_neg (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) :
    logWealthInc S c (-g) dec j i n y = -logWealthInc S c g dec j i n y := by
  classical
  rw [logWealthInc_def, logWealthInc_def]
  split_ifs <;> simp

/-- The log-wealth for the opposite functions `-g e` is the opposite of the log-wealth. -/
@[simp]
lemma logWealth_neg (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) :
    logWealth S c (-g) dec j i n y = -logWealth S c g dec j i n y := by
  simp only [logWealth_def, logWealthInc_neg, sum_neg_distrib]

/-- The wealth is finite. -/
lemma wealth_ne_top (j : ℕ → ℐ) (i : ℐ) (n : ℕ) (y : ℕ → 𝓨) : wealth S c g dec j i n y ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- If `n + 1` is the end of the exploitation block `k` of the expert `e` selected in round `t`,
whose answer is `i`, the increment of the log-wealth at step `n` is the value of `g e` on that
block. -/
lemma logWealthInc_eq_of_isExploitEnd {j : ℕ → ℐ} {i : ℐ} {t e k n : ℕ} {y : ℕ → 𝓨}
    (ht : (admittedSet S c t).Nonempty) (hsel : dec t y = e) (hje : j e = i)
    (hk : k < exploitCount S t e) (hn : n + 1 = decisionTime t + (k + 1) * ∑ a, S e a) :
    logWealthInc S c g dec j i n y = g e (readBlock (S e) (decisionTime t + k * ∑ a, S e a) y) := by
  have := pos_of_lt_exploitCount hk
  have hround : roundOf n = t :=
    roundOf_eq_of_mem_exploit hk (by rw [add_one_mul] at hn; omega) (by omega)
  rw [logWealthInc, incOf, hround, hsel, ite_eq_left ⟨ht, hje, k, hk, hn⟩]
  congr 2
  rw [hn, add_one_mul]
  omega

/-- If `n + 1` is not the end of an exploitation block of the expert `e` selected in the round of
`n`, or the answer of `e` is not `i`, the increment of the log-wealth of `i` at step `n` is `0`. -/
lemma logWealthInc_eq_zero {j : ℕ → ℐ} {i : ℐ} {e n : ℕ} {y : ℕ → 𝓨}
    (hsel : dec (roundOf n) y = e) (h : ¬ (j e = i ∧ IsExploitEnd S (roundOf n) e (n + 1))) :
    logWealthInc S c g dec j i n y = 0 := by
  rw [logWealthInc, incOf, hsel]
  exact ite_eq_right fun hc ↦ h hc.2

/-- **The log-wealth of an answer that is not used does not change**: if the experts selected in the
rounds from `q` on that start before time `n` have other answers than `i`, the log-wealth of `i`
after `n` rounds is that of the start of round `q`. -/
lemma logWealth_eq_logWealth_roundStart_of_forall_ne {j : ℕ → ℐ} {i : ℐ} {q n : ℕ} {y : ℕ → 𝓨}
    (hn : roundStart q ≤ n) (hj : ∀ t, q ≤ t → roundStart t < n → j (dec t y) ≠ i) :
    logWealth S c g dec j i n y = logWealth S c g dec j i (roundStart q) y := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [logWealth_succ, ih fun t hqt ht ↦ hj t hqt (by omega), logWealthInc_eq_zero rfl fun h ↦ ?_,
      add_zero]
    exact hj _ (le_roundOf_iff.2 hn) (Nat.lt_succ_of_le (roundStart_roundOf_le n)) h.1

/-- Before the decision time of its round, or in a round with no admitted expert, the log-wealth
does not change. -/
lemma logWealthInc_eq_zero_of_not_nonempty_or_le {j : ℕ → ℐ} {i : ℐ} {n : ℕ} (y : ℕ → 𝓨)
    (h : ¬ (admittedSet S c (roundOf n)).Nonempty ∨ n + 1 ≤ decisionTime (roundOf n)) :
    logWealthInc S c g dec j i n y = 0 := by
  rw [logWealthInc, incOf]
  refine ite_eq_right fun hc ↦ h.elim (· hc.1) fun hle ↦ ?_
  exact not_isExploitEnd_of_le hle hc.2.2

/-- The increment of the log-wealth is a measurable function of the feedbacks. -/
lemma measurable_logWealthInc (hdec : IsDecisionRule S c dec) (hg : ∀ e, Measurable (g e))
    (j : ℕ → ℐ) (i : ℐ) (n : ℕ) :
    Measurable (logWealthInc S c g dec j i n) := by
  have hinc (e : ℕ) : Measurable (incOf S c g j i n e) := by
    unfold incOf
    split_ifs
    exacts [(hg e).comp (measurable_readBlock _ _), measurable_const]
  exact (measurable_from_prod_countable_left fun e ↦ hinc e : Measurable fun p : (ℕ → 𝓨) × ℕ ↦
    incOf S c g j i n p.2 p.1).comp (measurable_id.prodMk (hdec.measurable _))

/-- The log-wealth is a measurable function of the feedbacks. -/
lemma measurable_logWealth (hdec : IsDecisionRule S c dec) (hg : ∀ e, Measurable (g e))
    (j : ℕ → ℐ) (i : ℐ) (n : ℕ) :
    Measurable (logWealth S c g dec j i n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_logWealthInc hdec hg j i k

/-- The wealth is a measurable function of the feedbacks. -/
@[fun_prop]
lemma measurable_wealth (hdec : IsDecisionRule S c dec) (hg : ∀ e, Measurable (g e))
    (j : ℕ → ℐ) (i : ℐ) (n : ℕ) :
    Measurable (wealth S c g dec j i n) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_logWealth hdec hg j i n))

/-- The increment of the log-wealth at step `n` depends on the feedbacks before `n + 1` only. -/
lemma dependsOn_logWealthInc (hdec : IsDecisionRule S c dec) (j : ℕ → ℐ) (i : ℐ) (n : ℕ) :
    DependsOn (logWealthInc S c g dec j i n) (Set.Iio (n + 1)) := by
  intro y y' h
  by_cases hn : n + 1 ≤ decisionTime (roundOf n)
  · rw [logWealthInc_eq_zero_of_not_nonempty_or_le y (.inr hn),
      logWealthInc_eq_zero_of_not_nonempty_or_le y' (.inr hn)]
  rw [logWealthInc, logWealthInc,
    hdec.dependsOn (roundOf n) fun k hk ↦ h k (by simp only [Set.mem_Iio] at hk ⊢; omega)]
  set e := dec (roundOf n) y'
  rw [incOf, incOf]
  split_ifs with hc
  · obtain ⟨-, -, k, -, hk⟩ := hc
    have hle : ∑ a, S e a ≤ n + 1 := by
      rw [hk]
      exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans (Nat.le_add_left _ _)
    refine congrArg (g e) (dependsOn_readBlock _ _ fun k hk ↦ h k ?_)
    simp only [Set.mem_Iio] at hk ⊢
    omega
  · rfl

/-- The log-wealth after `n` rounds depends on the feedbacks before `n` only. -/
lemma dependsOn_logWealth (hdec : IsDecisionRule S c dec) (j : ℕ → ℐ) (i : ℐ) (n : ℕ) :
    DependsOn (logWealth S c g dec j i n) (Set.Iio n) := by
  intro y y' h
  refine sum_congr rfl fun k hk ↦ dependsOn_logWealthInc hdec j i k fun l hl ↦ h l ?_
  simp only [mem_range] at hk
  simp only [Set.mem_Iio] at hl ⊢
  omega

/-- The wealth after `n` rounds depends on the feedbacks before `n` only. -/
lemma dependsOn_wealth (hdec : IsDecisionRule S c dec) (j : ℕ → ℐ) (i : ℐ) (n : ℕ) :
    DependsOn (wealth S c g dec j i n) (Set.Iio n) := fun _ _ h ↦ by
  rw [wealth_def, wealth_def, dependsOn_logWealth hdec j i n h]

/-- Strictly inside an exploitation block of the selected expert, the log-wealth does not
change. -/
lemma logWealthInc_eq_zero_of_mem_block {j : ℕ → ℐ} {i : ℐ} {t e k n : ℕ} {y : ℕ → 𝓨}
    (hsel : dec t y = e) (hk : k < exploitCount S t e)
    (h1 : decisionTime t + k * ∑ a, S e a ≤ n)
    (h2 : n + 1 < decisionTime t + (k + 1) * ∑ a, S e a) :
    logWealthInc S c g dec j i n y = 0 := by
  have hround : roundOf n = t := roundOf_eq_of_mem_exploit hk h1 (by omega)
  have hsel' : dec (roundOf n) y = e := by rw [hround]; exact hsel
  refine logWealthInc_eq_zero hsel' fun ⟨_, k', _, hk'⟩ ↦ ?_
  rw [hround] at hk'
  rcases le_or_gt (k' + 1) k with h | h
  · have := Nat.mul_le_mul_right (∑ a, S e a) h
    omega
  · have := Nat.mul_le_mul_right (∑ a, S e a) (show k + 1 ≤ k' + 1 by omega)
    omega

/-- Inside an exploitation block of the selected expert, the log-wealth is that of the start of
the block. -/
lemma logWealth_eq_of_mem_block {j : ℕ → ℐ} {i : ℐ} {t e k n : ℕ} {y : ℕ → 𝓨}
    (hsel : dec t y = e) (hk : k < exploitCount S t e)
    (h1 : decisionTime t + k * ∑ a, S e a ≤ n)
    (h2 : n < decisionTime t + (k + 1) * ∑ a, S e a) :
    logWealth S c g dec j i n y = logWealth S c g dec j i (decisionTime t + k * ∑ a, S e a) y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, logWealth_succ, ih (by omega) (by omega),
      logWealthInc_eq_zero_of_mem_block hsel hk (by omega) (by omega), add_zero]

/-! ### The sampling rule -/

variable (S c dec) in
/-- **The sampling rule** of the algorithm with the rule `dec`: the deterministic algorithm that
pulls `arm n` of the feedbacks at round `n`. -/
noncomputable def samplingRule [MeasurableSpace α] [Nonempty 𝓨] (hdec : IsDecisionRule S c dec)
    (a₀ : α) : Algorithm Unit α 𝓨 :=
  Algorithm.deterministic (fun n p ↦ arm S c dec a₀ n p.1.feedbackSeq)
    fun n ↦ (measurable_arm hdec a₀ n).comp ((measurable_feedbackSeq n).comp measurable_fst)

/-- The sampling rule is the deterministic algorithm that pulls `arm n` of the feedbacks of the
history at round `n`. -/
lemma samplingRule_def [MeasurableSpace α] [Nonempty 𝓨] (hdec : IsDecisionRule S c dec) (a₀ : α) :
    samplingRule S c dec hdec a₀ =
      Algorithm.deterministic (fun n p ↦ arm S c dec a₀ n p.1.feedbackSeq)
        fun n ↦ (measurable_arm hdec a₀ n).comp ((measurable_feedbackSeq n).comp measurable_fst) :=
  (rfl)

/-- The sampling rule is a deterministic algorithm. -/
instance [MeasurableSpace α] [Nonempty 𝓨] (hdec : IsDecisionRule S c dec) (a₀ : α) :
    (samplingRule S c dec hdec a₀).IsDeterministic :=
  inferInstanceAs (Algorithm.deterministic _ _).IsDeterministic

/-! ### The stopping rule and the recommendation -/

variable (S c g dec) in
/-- The stopping rule of the algorithm at level `δ` after the history `h` of `n` rounds: the
wealth of the answer `j e` of some expert `e` has reached the threshold `1 / (δ u e)` of `e`. -/
def StopRule [Nonempty 𝓨] (j : ℕ → ℐ) (u : ℕ → ℝ≥0∞) (δ : ℝ) (n : ℕ) (h : Hist Unit α 𝓨 n) :
    Prop :=
  ∃ e, (ENNReal.ofReal δ * u e)⁻¹ ≤ wealth S c g dec j (j e) n h.feedbackSeq

/-- The stopping rule holds iff the wealth of the answer of some expert has reached the threshold
of this expert. -/
lemma stopRule_iff [Nonempty 𝓨] {j : ℕ → ℐ} {u : ℕ → ℝ≥0∞} {δ : ℝ} {n : ℕ}
    {h : Hist Unit α 𝓨 n} : StopRule S c g dec j u δ n h ↔
      ∃ e, (ENNReal.ofReal δ * u e)⁻¹ ≤ wealth S c g dec j (j e) n h.feedbackSeq := Iff.rfl

/-- The histories at which the stopping rule holds form a measurable set. -/
lemma measurableSet_stopRule [MeasurableSpace α] [Nonempty 𝓨] (hdec : IsDecisionRule S c dec)
    (hg : ∀ e, Measurable (g e)) (j : ℕ → ℐ) (u : ℕ → ℝ≥0∞) (δ : ℝ) (n : ℕ) :
    MeasurableSet {h : Hist Unit α 𝓨 n | StopRule S c g dec j u δ n h} := by
  simp only [stopRule_iff, Set.ofPred_exists]
  exact .iUnion fun e ↦ measurableSet_le measurable_const
    ((measurable_wealth hdec hg j (j e) n).comp (measurable_feedbackSeq n))

/-- If the stopping rule holds, some expert has an answer whose wealth has reached its
threshold. -/
private lemma exists_imp_stopRule [Nonempty 𝓨] (j : ℕ → ℐ) (u : ℕ → ℝ≥0∞) (δ : ℝ) (n : ℕ)
    (h : Hist Unit α 𝓨 n) : ∃ e, StopRule S c g dec j u δ n h →
      (ENNReal.ofReal δ * u e)⁻¹ ≤ wealth S c g dec j (j e) n h.feedbackSeq := by
  by_cases hs : StopRule S c g dec j u δ n h
  · obtain ⟨e, he⟩ := hs
    exact ⟨e, fun _ ↦ he⟩
  · exact ⟨0, fun h' ↦ absurd h' hs⟩

variable (S c g dec) in
open Classical in
/-- The expert whose answer the algorithm at level `δ` recommends after the history `h` of `n`
rounds: the first expert whose answer has a wealth above the threshold of the expert, and `0` if
there is none. -/
noncomputable def recIndex [Nonempty 𝓨] (j : ℕ → ℐ) (u : ℕ → ℝ≥0∞) (δ : ℝ) (n : ℕ)
    (h : Hist Unit α 𝓨 n) : ℕ :=
  Nat.find (exists_imp_stopRule (S := S) (c := c) (g := g) (dec := dec) j u δ n h)

/-- When the stopping rule holds, the answer of the expert `recIndex` has a wealth above the
threshold of this expert. -/
lemma le_wealth_recIndex [Nonempty 𝓨] {j : ℕ → ℐ} {u : ℕ → ℝ≥0∞} {δ : ℝ} {n : ℕ}
    {h : Hist Unit α 𝓨 n} (hstop : StopRule S c g dec j u δ n h) :
    (ENNReal.ofReal δ * u (recIndex S c g dec j u δ n h))⁻¹ ≤
      wealth S c g dec j (j (recIndex S c g dec j u δ n h)) n h.feedbackSeq := by
  classical
  exact Nat.find_spec (exists_imp_stopRule (S := S) (c := c) (g := g) (dec := dec) j u δ n h) hstop

/-- The expert `recIndex` is at most every expert whose answer has a wealth above its threshold. -/
lemma recIndex_le [Nonempty 𝓨] {j : ℕ → ℐ} {u : ℕ → ℝ≥0∞} {δ : ℝ} {n e : ℕ}
    {h : Hist Unit α 𝓨 n}
    (he : (ENNReal.ofReal δ * u e)⁻¹ ≤ wealth S c g dec j (j e) n h.feedbackSeq) :
    recIndex S c g dec j u δ n h ≤ e := by
  classical
  exact Nat.find_min' _ fun _ ↦ he

/-- When the stopping rule fails, the expert `recIndex` is `0`. -/
lemma recIndex_of_not_stopRule [Nonempty 𝓨] {j : ℕ → ℐ} {u : ℕ → ℝ≥0∞} {δ : ℝ} {n : ℕ}
    {h : Hist Unit α 𝓨 n} (hstop : ¬ StopRule S c g dec j u δ n h) :
    recIndex S c g dec j u δ n h = 0 := by
  classical
  exact Nat.find_eq_zero _ |>.2 fun h' ↦ absurd h' hstop

/-- The expert `recIndex` is a measurable function of the history. -/
lemma measurable_recIndex [MeasurableSpace α] [Nonempty 𝓨] (hdec : IsDecisionRule S c dec)
    (hg : ∀ e, Measurable (g e)) (j : ℕ → ℐ) (u : ℕ → ℝ≥0∞) (δ : ℝ) (n : ℕ) :
    Measurable (recIndex (α := α) S c g dec j u δ n) := by
  classical
  refine measurable_find _ fun e ↦ ?_
  exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1
    (measurableSet_stopRule hdec hg j u δ n)).imp (measurableSet_setOfPred.1 (measurableSet_le
      measurable_const ((measurable_wealth hdec hg j (j e) n).comp (measurable_feedbackSeq n)))))

end DesignLearning

open DesignLearning

/-! ### The algorithm for a decision rule -/

section Algorithm

variable {α 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨}
  [MeasurableSpace ℐ] [Nonempty 𝓨]

section ExpertBetting

variable (S : ℕ → α → ℕ) (c : ℕ → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ)
  (dec : ℕ → (ℕ → 𝓨) → ℕ) (hdec : IsDecisionRule S c dec) (hg : ∀ e, Measurable (g e)) (a₀ : α)
  (j : ℕ → ℐ) (u : ℕ → ℝ≥0∞) (δ : ℝ)

/-- **Betting with the experts selected by the decision rule `dec`**, at level `δ`, for the experts
`(j e, S e, g e)` with integer bounds `c e` and weights `u e`, and the arm `a₀`: the sampling rule
`DesignLearning.samplingRule`, which runs the experts on fresh blocks and bets in each round with
the expert that `dec` selects, the stopping rule `DesignLearning.StopRule`, which stops when the
wealth of the answer of some expert `e` reaches `1 / (δ u e)`, and the answer of the first expert
for which it does, `DesignLearning.recIndex`. -/
noncomputable def expertBetting : IdentAlg Unit α 𝓨 ℐ :=
  ofStop (samplingRule S c dec hdec a₀) (StopRule S c g dec j u δ)
    (measurableSet_stopRule hdec hg j u δ) fun n ↦ Kernel.deterministic
      (fun h ↦ j (recIndex S c g dec j u δ n h))
      (measurable_from_nat.comp (measurable_recIndex hdec hg j u δ n))

/-- `expertBetting` is built by `ofStop` from its sampling rule, its stopping rule and its
recommendation. -/
lemma expertBetting_def : expertBetting S c g dec hdec hg a₀ j u δ =
    ofStop (samplingRule S c dec hdec a₀) (StopRule S c g dec j u δ)
      (measurableSet_stopRule hdec hg j u δ) (fun n ↦ Kernel.deterministic
        (fun h ↦ j (recIndex S c g dec j u δ n h))
        (measurable_from_nat.comp (measurable_recIndex hdec hg j u δ n))) :=
  (rfl)

/-- The sampling rule of `expertBetting` does not depend on the level, the functions, the answers
and the weights of the experts. -/
@[simp]
lemma alg_expertBetting :
    (expertBetting S c g dec hdec hg a₀ j u δ).alg = samplingRule S c dec hdec a₀ := by
  rw [expertBetting_def, alg_ofStop]

/-- `expertBetting` stops after a history iff its stopping rule holds. -/
@[simp]
lemma mem_stopSet_expertBetting {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (expertBetting S c g dec hdec hg a₀ j u δ).stopSet ↔
      StopRule S c g dec j u δ h.1 h.2 := by
  rw [expertBetting_def, mem_stopSet_ofStop]

/-- `expertBetting` outputs the answer of the expert `recIndex`. -/
@[simp]
lemma output_expertBetting (h : Σ n, Hist Unit α 𝓨 n) :
    (expertBetting S c g dec hdec hg a₀ j u δ).output h =
      Measure.dirac (j (recIndex S c g dec j u δ h.1 h.2)) := by
  rw [expertBetting_def, output_ofStop, Kernel.sigma_apply, Kernel.deterministic_apply]

variable {S c g dec j u δ} {Ω : Type*} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- `expertBetting` has stopped by every time `n` at which the wealth of the answer of some expert
has reached the threshold of this expert, on the feedbacks before `n`. -/
lemma stoppingTime_expertBetting_le {ω : Ω} {n e : ℕ}
    (h : (ENNReal.ofReal δ * u e)⁻¹ ≤ wealth S c g dec j (j e) n fun k ↦ Y k ω) :
    (expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω ≤ n := by
  refine IdentAlg.stoppingTime_le_of_mem_stopSet ((mem_stopSet_expertBetting ..).2 ⟨e, ?_⟩)
  rwa [dependsOn_wealth hdec j (j e) n fun k hk ↦ feedbackSeq_history_of_lt O X Y hk ω]

/-- `expertBetting` has stopped by the time `n` if and only if, at some time `m ≤ n`, the wealth of
the answer of some expert has reached the threshold of this expert, on the feedbacks before `m`. -/
lemma stoppingTime_expertBetting_le_iff {ω : Ω} {n : ℕ} :
    (expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω ≤ n ↔
      ∃ m ≤ n, ∃ e, (ENNReal.ofReal δ * u e)⁻¹ ≤ wealth S c g dec j (j e) m fun k ↦ Y k ω := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, e, he⟩ ↦
    (stoppingTime_expertBetting_le hdec hg a₀ he).trans (by exact_mod_cast hm)⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  obtain ⟨hstop, -⟩ := IdentAlg.stoppingTime_eq_coe_iff.1 hm.symm
  obtain ⟨e, he⟩ := (mem_stopSet_expertBetting ..).1 hstop
  refine ⟨m, (Nat.cast_le (α := ℕ∞)).1 (hm.trans_le h), e, ?_⟩
  rwa [dependsOn_wealth hdec j (j e) m fun k hk ↦ feedbackSeq_history_of_lt O X Y hk ω] at he

/-- With weights `u e ≤ 1`, `expertBetting` has not stopped by the time `n` if the log-wealths of
all the answers are below `log (1 / δ)` up to the time `n`, for a level `δ > 0`. -/
lemma lt_stoppingTime_expertBetting_of_forall_logWealth_lt (hδ : 0 < δ) (hu : ∀ e, u e ≤ 1)
    {ω : Ω} {n : ℕ}
    (h : ∀ m ≤ n, ∀ e, logWealth S c g dec j (j e) m (fun k ↦ Y k ω) < Real.log (1 / δ)) :
    n < (expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω := by
  rw [← not_le, stoppingTime_expertBetting_le_iff]
  rintro ⟨m, hm, e, he⟩
  refine he.not_gt ?_
  calc wealth S c g dec j (j e) m fun k ↦ Y k ω
  _ < ENNReal.ofReal (1 / δ) := by
    rw [wealth_def, ENNReal.ofReal_lt_ofReal_iff (by positivity),
      ← Real.lt_log_iff_exp_lt (by positivity)]
    exact h m hm e
  _ = (ENNReal.ofReal δ)⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos hδ]
  _ ≤ (ENNReal.ofReal δ * u e)⁻¹ := ENNReal.inv_le_inv.2 (mul_le_of_le_one_right' (hu e))

/-- At level `δ > 0`, `expertBetting` has stopped by every time `n` at which the log-wealth of the
answer of some expert `e` of weight `u e ≠ 0` is at least `log (1 / δ) + log (1 / u e)`. -/
lemma stoppingTime_expertBetting_le_of_le_logWealth (hδ : 0 < δ) {e : ℕ} (hu0 : u e ≠ 0) {ω : Ω}
    {n : ℕ} (h : Real.log (1 / δ) + Real.log (1 / (u e).toReal) ≤
      logWealth S c g dec j (j e) n fun k ↦ Y k ω) :
    (expertBetting S c g dec hdec hg a₀ j u δ).stoppingTime O X Y ω ≤ n := by
  refine stoppingTime_expertBetting_le hdec hg a₀ (e := e) ?_
  rcases eq_or_ne (u e) ∞ with hut | hut
  · -- with an infinite weight, the threshold is `0`
    rw [hut, ENNReal.mul_top (ENNReal.ofReal_pos.2 hδ).ne', ENNReal.inv_top]
    exact zero_le
  have hu : 0 < (u e).toReal := ENNReal.toReal_pos hu0 hut
  rw [wealth_def, ← ENNReal.ofReal_toReal hut, ← ENNReal.ofReal_mul hδ.le,
    ← ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp (by positivity)).1 (le_trans ?_ h))
  rw [mul_inv, Real.log_mul (inv_ne_zero hδ.ne') (inv_ne_zero hu.ne'), one_div, one_div]

end ExpertBetting

/-! ### The algorithm that learns the design -/

variable (S : ℕ → α → ℕ) (c : ℕ → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ)
  (hg : ∀ e, Measurable (g e)) (a₀ : α) (j : ℕ → ℐ) (w : ℐ → ℝ≥0∞) (δ : ℝ)

/-- **The algorithm that learns the design** [DS26, Theorem 6.10],
at level `δ`, for the experts `(j e, S e, g e)` with integer bounds `c e`, the weights `w` of the
answers and the arm `a₀`: the algorithm `expertBetting` with the selection `DesignLearning.sel` of
the expert with the largest estimate, in which the weight of an expert is that of its answer. It
stops when the wealth of an answer `i` of an expert reaches `1 / (δ w i)`, and answers the answer of
the first expert for which it does. -/
noncomputable def designLearning : IdentAlg Unit α 𝓨 ℐ :=
  expertBetting S c g (sel S c g) (isDecisionRule_sel hg) hg a₀ j (fun e ↦ w (j e)) δ

/-- `designLearning` is the algorithm `expertBetting` with the selection of the expert with the
largest estimate, the weight of an expert being that of its answer. -/
lemma designLearning_def : designLearning S c g hg a₀ j w δ =
    expertBetting S c g (sel S c g) (isDecisionRule_sel hg) hg a₀ j (fun e ↦ w (j e)) δ :=
  (rfl)

/-- The sampling rule of `designLearning` does not depend on the level, the answers of the experts
and the weights. -/
@[simp]
lemma alg_designLearning : (designLearning S c g hg a₀ j w δ).alg =
    samplingRule S c (sel S c g) (isDecisionRule_sel hg) a₀ :=
  alg_expertBetting ..

/-- `designLearning` stops after a history iff its stopping rule holds. -/
@[simp]
lemma mem_stopSet_designLearning {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (designLearning S c g hg a₀ j w δ).stopSet ↔
      StopRule S c g (sel S c g) j (fun e ↦ w (j e)) δ h.1 h.2 :=
  mem_stopSet_expertBetting ..

/-- `designLearning` outputs the answer of the expert `DesignLearning.recIndex`. -/
@[simp]
lemma output_designLearning (h : Σ n, Hist Unit α 𝓨 n) :
    (designLearning S c g hg a₀ j w δ).output h =
      Measure.dirac (j (recIndex S c g (sel S c g) j (fun e ↦ w (j e)) δ h.1 h.2)) :=
  output_expertBetting ..

variable {S c g j w δ} {Ω : Type*} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- `designLearning` has stopped by every time `n` at which the wealth of the answer of some
expert has reached its threshold, on the feedbacks before `n`. -/
lemma stoppingTime_designLearning_le {ω : Ω} {n e : ℕ}
    (h : (ENNReal.ofReal δ * w (j e))⁻¹ ≤ wealth S c g (sel S c g) j (j e) n fun k ↦ Y k ω) :
    (designLearning S c g hg a₀ j w δ).stoppingTime O X Y ω ≤ n :=
  stoppingTime_expertBetting_le _ hg a₀ h

/-- At level `δ > 0`, `designLearning` has stopped by every time `n` at which the log-wealth of an
answer `i` of an expert, of weight `w i ≠ 0`, is at least `log (1 / δ) + log (1 / w i)`. -/
lemma stoppingTime_designLearning_le_of_le_logWealth (hδ : 0 < δ) {i : ℐ}
    (hi : i ∈ Set.range j) (hw0 : w i ≠ 0) {ω : Ω} {n : ℕ}
    (h : Real.log (1 / δ) + Real.log (1 / (w i).toReal) ≤
      logWealth S c g (sel S c g) j i n fun k ↦ Y k ω) :
    (designLearning S c g hg a₀ j w δ).stoppingTime O X Y ω ≤ n := by
  obtain ⟨e, rfl⟩ := hi
  exact stoppingTime_expertBetting_le_of_le_logWealth _ hg a₀ hδ hw0 h

end Algorithm

end LMLExplore.Identification

namespace Learning.IsAlgEnvSeq

open LMLExplore.Identification.DesignLearning

variable {α 𝓨 : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Nonempty 𝓨] {S : ℕ → α → ℕ} {c : ℕ → ℕ} {dec : ℕ → (ℕ → 𝓨) → ℕ}
  {hdec : IsDecisionRule S c dec} {a₀ : α} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [SFinite P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨}

/-- Along every run of the sampling rule of a decision rule, the action of every round `n` is almost
surely `arm n` of the feedbacks. -/
lemma action_ae_all_eq_arm (h : IsAlgEnvSeq O X Y (samplingRule S c dec hdec a₀) env P) :
    ∀ᵐ ω ∂P, ∀ n, X n ω = arm S c dec a₀ n fun k ↦ Y k ω := by
  filter_upwards [IsAlgEnvSeq.action_ae_all_eq_deterministic h] with ω hω n
  rw [hω n]
  exact dependsOn_arm hdec a₀ n fun k hk ↦ feedbackSeq_history_of_lt O X Y hk ω

end Learning.IsAlgEnvSeq
