/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.Correctness
public import LMLExplore.Identification.SampleComplexity
import LeanMachineLearning.ForMathlib.Probability.Independence.Basic
import LMLExplore.Analysis.SpecificLimits.Normed
import LMLExplore.Data.Nat.Find

/-!
# Identification by repeated tests

This file builds an identification algorithm that makes attempts until one of them succeeds. An
attempt first explores: it observes a table of a fixed design `expl`. The observations of the
exploration determine a decision `j`, in a countable type `J`. The attempt then observes a table of
the design `shape k j`, where `k` is the index of the attempt, and it succeeds if this table is in
the event `acc k j`. At the first success the algorithm stops, and its answer is drawn from the law
`out k j`. The observations of the exploration can contain seeds, so that the decision can be
random.

In every run of the algorithm against a stochastic bandit, the attempts are independent and, given
the decision `j` of the attempt `k`, the table of its test has the law of the table of the design
`shape k j`. So the probability of a wrong answer is at most a sum over the attempts
(`histOutputMeasure_algorithm_le`). If every attempt fails
with probability at most `p < 1`, the algorithm stops almost surely (`stopsAS_algorithm`), and its
expected stopping time is at most the mean length of the first attempt, plus a term proportional to
`p` when `p ≤ 1 / 2` and the lengths of the attempts grow at most linearly
(`expectedStoppingTime_algorithm_le_add_mul`).

## Main definitions

* `RepeatedTest`: the design of the exploration, the decisions, the tests and the laws of the
  answers.
* `RepeatedTest.algorithm`: the identification algorithm.

## Main statements

* `RepeatedTest.lintegral_mul_test`: the joint law of the decision and of the table of the test of
  an attempt, given the observations before it.
* `RepeatedTest.iIndepFun_decision_success`: the attempts are independent.
* `RepeatedTest.histOutputMeasure_algorithm_le`: the probability of a wrong answer.
* `RepeatedTest.stopsAS_algorithm`: the algorithm stops almost surely.
* `RepeatedTest.expectedStoppingTime_algorithm_le`,
  `RepeatedTest.expectedStoppingTime_algorithm_le_add_mul`: the expected stopping time.

## Implementation notes

The attempt `k` has a window of time fixed in advance, with length `∑ a, expl a + len k` where
`len k` bounds the numbers of observations of its tests. If its test fails before the end of its
window, the algorithm pulls a fixed arm until the next window. The bounds on the expected stopping
time count these rounds for the first attempt only if it fails. They count the whole window of each
later attempt as soon as all the attempts before it fail, even if this attempt succeeds.

The answer after a success is drawn from `out k j` and not from a function of the observations, so
that a deterministic algorithm can have a random answer.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents. The algorithm and its analysis are adapted from
  `EValuesResearch/ForLMLExplore/Identification/RepeatedTest.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset
open LMLExplore.Identification.DesignLearning (blockArm readBlock readBlock_apply blockArm_of_lt
  measurable_readBlock dependsOn_readBlock)
open scoped ENNReal

namespace LMLExplore.Identification

/-- The data of an identification algorithm that repeats attempts until a success. The attempt `k`
observes a table of the design `expl`, takes the decision `j = dec k` of this table, observes a
table of the design `shape k j`, and succeeds if this table is in `acc k j`. After the first
success, the answer has the law `out k j`. -/
structure RepeatedTest (α 𝓨 ℐ J : Type*) [Fintype α] [MeasurableSpace 𝓨] [MeasurableSpace ℐ]
    [MeasurableSpace J] where
  /-- The design of the exploration of an attempt. -/
  expl : α → ℕ
  /-- The exploration is not empty. -/
  expl_ne_zero : expl ≠ 0
  /-- A bound on the number of observations of the test of an attempt. -/
  len : ℕ → ℕ
  /-- The decision of an attempt. -/
  dec : ℕ → ((Σ a, Fin (expl a)) → 𝓨) → J
  /-- The decisions are measurable. -/
  measurable_dec : ∀ k, Measurable (dec k)
  /-- The design of the test of an attempt. -/
  shape : ℕ → J → α → ℕ
  /-- The number of observations of the test. -/
  sum_shape_le : ∀ k j, ∑ a, shape k j a ≤ len k
  /-- The event in which the test of an attempt succeeds. -/
  acc : (k : ℕ) → (j : J) → Set ((Σ a, Fin (shape k j a)) → 𝓨)
  /-- The tests are events. -/
  measurableSet_acc : ∀ k j, MeasurableSet (acc k j)
  /-- The law of the answer after a success. -/
  out : ℕ → J → Measure ℐ
  /-- The laws of the answers are probability measures. -/
  isProbabilityMeasure_out : ∀ k j, IsProbabilityMeasure (out k j)

attribute [instance] RepeatedTest.isProbabilityMeasure_out

namespace RepeatedTest

variable {α 𝓨 ℐ J : Type*} [Fintype α] [MeasurableSpace 𝓨] [MeasurableSpace ℐ]
  [MeasurableSpace J] (R : RepeatedTest α 𝓨 ℐ J)

/-! ### The schedule -/

/-- The number of observations of the exploration of an attempt. -/
def explLen : ℕ := ∑ a, R.expl a

/-- The time at which the attempt `k` starts. -/
def start (k : ℕ) : ℕ := ∑ l ∈ range k, (R.explLen + R.len l)

/-- The time at which the test of the attempt `k` starts. -/
def testStart (k : ℕ) : ℕ := R.start k + R.explLen

/-- The exploration of an attempt has `expl a` observations of each arm `a`. -/
lemma explLen_def : R.explLen = ∑ a, R.expl a := (rfl)

/-- The attempt `k` starts after the windows of the attempts before it. -/
lemma start_def (k : ℕ) : R.start k = ∑ l ∈ range k, (R.explLen + R.len l) := (rfl)

/-- The test of an attempt starts at the end of its exploration. -/
lemma testStart_def (k : ℕ) : R.testStart k = R.start k + R.explLen := (rfl)

lemma explLen_pos : 0 < R.explLen := Fintype.sum_pos (pos_iff_ne_zero.2 R.expl_ne_zero)

@[simp]
lemma start_zero : R.start 0 = 0 := sum_range_zero _

lemma start_succ (k : ℕ) : R.start (k + 1) = R.testStart k + R.len k := by
  rw [start, sum_range_succ, testStart, start, add_assoc]

lemma start_lt_testStart (k : ℕ) : R.start k < R.testStart k :=
  Nat.lt_add_of_pos_right R.explLen_pos

lemma testStart_le_start_succ (k : ℕ) : R.testStart k ≤ R.start (k + 1) := by
  rw [start_succ]
  exact Nat.le_add_right _ _

lemma strictMono_start : StrictMono R.start :=
  strictMono_nat_of_lt_succ fun k ↦ (R.start_lt_testStart k).trans_le (R.testStart_le_start_succ k)

/-- The attempt of the time `n`: `R.start (R.index n) ≤ n < R.start (R.index n + 1)`. -/
def index (n : ℕ) : ℕ := Nat.findGreatest (fun k ↦ R.start k ≤ n) n

/-- The attempt of the time `n` is `k` iff `n` is in the window of the attempt `k`. -/
lemma index_eq_iff {n k : ℕ} : R.index n = k ↔ R.start k ≤ n ∧ n < R.start (k + 1) :=
  R.strictMono_start.findGreatest_eq_iff (by simp)

/-- The attempt of the time `n` starts at time at most `n`. -/
lemma start_index_le (n : ℕ) : R.start (R.index n) ≤ n := (R.index_eq_iff.1 rfl).1

/-- Every time `n` is before the start of the attempt after its attempt. -/
lemma lt_start_index_succ (n : ℕ) : n < R.start (R.index n + 1) := (R.index_eq_iff.1 rfl).2

/-! ### The decisions and the tests along a sequence of observations -/

/-- The decision of the attempt `k`, along a sequence of observations. -/
noncomputable def decision (k : ℕ) (y : ℕ → 𝓨) : J := R.dec k (readBlock R.expl (R.start k) y)

/-- The attempt `k` succeeds. -/
def Success (k : ℕ) (y : ℕ → 𝓨) : Prop :=
  readBlock (R.shape k (R.decision k y)) (R.testStart k) y ∈ R.acc k (R.decision k y)

/-- The time at which the test of the attempt `k` ends. -/
noncomputable def testEnd (k : ℕ) (y : ℕ → 𝓨) : ℕ :=
  R.testStart k + ∑ a, R.shape k (R.decision k y) a

/-- The arm pulled at time `n`, along a sequence of observations. -/
noncomputable def arm (a₀ : α) (n : ℕ) (y : ℕ → 𝓨) : α :=
  if n < R.testStart (R.index n) then blockArm a₀ R.expl (n - R.start (R.index n))
  else blockArm a₀ (R.shape (R.index n) (R.decision (R.index n) y)) (n - R.testStart (R.index n))

/-- The decision of the attempt `k` is taken from the table of its exploration. -/
lemma decision_def (k : ℕ) (y : ℕ → 𝓨) :
    R.decision k y = R.dec k (readBlock R.expl (R.start k) y) := (rfl)

/-- The attempt `k` succeeds iff the table of its test is in the event of its decision. -/
lemma success_iff {k : ℕ} {y : ℕ → 𝓨} :
    R.Success k y ↔
      readBlock (R.shape k (R.decision k y)) (R.testStart k) y ∈ R.acc k (R.decision k y) :=
  (Iff.rfl)

/-- The test of the attempt `k` lasts as many rounds as the design of its decision. -/
lemma testEnd_def (k : ℕ) (y : ℕ → 𝓨) :
    R.testEnd k y = R.testStart k + ∑ a, R.shape k (R.decision k y) a := (rfl)

/-- During the exploration of an attempt, the arm is the one of the design `expl`. -/
lemma arm_of_lt (a₀ : α) {n : ℕ} (hn : n < R.testStart (R.index n)) (y : ℕ → 𝓨) :
    R.arm a₀ n y = blockArm a₀ R.expl (n - R.start (R.index n)) := by
  simp [arm, hn]

/-- After the exploration of an attempt, the arm is the one of the design of its decision, and `a₀`
after the end of its test. -/
lemma arm_of_le (a₀ : α) {n : ℕ} (hn : R.testStart (R.index n) ≤ n) (y : ℕ → 𝓨) :
    R.arm a₀ n y = blockArm a₀ (R.shape (R.index n) (R.decision (R.index n) y))
      (n - R.testStart (R.index n)) := by
  simp [arm, not_lt.2 hn]

/-- The indicator of the event of the test, at the table of the test of the attempt `k`, is the
indicator of the success of this attempt. -/
private lemma indicator_acc_readBlock (k : ℕ) (y : ℕ → 𝓨) :
    (R.acc k (R.decision k y)).indicator
        (1 : ((Σ a, Fin (R.shape k (R.decision k y) a)) → 𝓨) → ℝ≥0∞)
        (readBlock (R.shape k (R.decision k y)) (R.testStart k) y) =
      {y | R.Success k y}.indicator 1 y := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, success_iff, Pi.one_apply]

/-- The indicator of the complement of the event of the test, at the table of the test of the
attempt `k`, is the indicator of the failure of this attempt. -/
private lemma indicator_compl_acc_readBlock (k : ℕ) (y : ℕ → 𝓨) :
    (R.acc k (R.decision k y))ᶜ.indicator
        (1 : ((Σ a, Fin (R.shape k (R.decision k y) a)) → 𝓨) → ℝ≥0∞)
        (readBlock (R.shape k (R.decision k y)) (R.testStart k) y) =
      {y | ¬ R.Success k y}.indicator 1 y := by
  classical
  simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, success_iff, Pi.one_apply]

lemma testStart_le_testEnd (k : ℕ) (y : ℕ → 𝓨) : R.testStart k ≤ R.testEnd k y :=
  Nat.le_add_right _ _

lemma testEnd_le_start_succ (k : ℕ) (y : ℕ → 𝓨) : R.testEnd k y ≤ R.start (k + 1) := by
  rw [start_succ]
  exact Nat.add_le_add_left (R.sum_shape_le _ _) _

/-- The exploration of the attempt `k` pulls the arms of the design `expl`. -/
lemma arm_start_add (a₀ : α) (k : ℕ) (y : ℕ → 𝓨) (q : Fin (∑ a, R.expl a)) :
    R.arm a₀ (R.start k + q) y = ((designEntryEquiv R.expl).symm q).1 := by
  have h1 : R.start k + q < R.testStart k := Nat.add_lt_add_left q.isLt _
  have hk : R.index (R.start k + q) = k :=
    R.index_eq_iff.2 ⟨Nat.le_add_right _ _, h1.trans_le (R.testStart_le_start_succ k)⟩
  rw [R.arm_of_lt a₀ (hk.symm ▸ h1), hk, Nat.add_sub_cancel_left, blockArm_of_lt a₀ _ q.isLt]

/-- The test of the attempt `k` pulls the arms of the design of its decision. -/
lemma arm_testStart_add (a₀ : α) (k : ℕ) {y : ℕ → 𝓨} {j : J} (hj : R.decision k y = j)
    (q : Fin (∑ a, R.shape k j a)) :
    R.arm a₀ (R.testStart k + q) y = ((designEntryEquiv (R.shape k j)).symm q).1 := by
  have h1 : R.testStart k + q < R.start (k + 1) := by
    rw [start_succ]
    exact Nat.add_lt_add_left (q.isLt.trans_le (R.sum_shape_le k j)) _
  have hk : R.index (R.testStart k + q) = k :=
    R.index_eq_iff.2 ⟨(R.start_lt_testStart k).le.trans (Nat.le_add_right _ _), h1⟩
  rw [R.arm_of_le a₀ (hk.symm ▸ Nat.le_add_right _ _), hk, Nat.add_sub_cancel_left, hj,
    blockArm_of_lt a₀ _ q.isLt]

/-- The decision of the attempt `k` depends on the observations before its test only. -/
lemma dependsOn_decision (k : ℕ) : DependsOn (R.decision k) (Set.Iio (R.testStart k)) :=
  fun _ _ h ↦ by rw [decision, decision, dependsOn_readBlock R.expl (R.start k) h]

/-- The success of the attempt `k` depends on the observations before the next attempt only. -/
lemma dependsOn_success (k : ℕ) : DependsOn (R.Success k) (Set.Iio (R.start (k + 1))) := by
  intro y y' h
  have h1 : R.decision k y = R.decision k y' := R.dependsOn_decision k fun i hi ↦
    h i (lt_of_lt_of_le hi (R.testStart_le_start_succ k))
  have h2 : readBlock (R.shape k (R.decision k y')) (R.testStart k) y =
      readBlock (R.shape k (R.decision k y')) (R.testStart k) y' :=
    dependsOn_readBlock _ _ fun i hi ↦ h i (lt_of_lt_of_le hi (R.testEnd_le_start_succ k y'))
  rw [success_iff, success_iff, h1, h2]

/-- The decision of the attempt `k` depends on the observations before the end of its test only. -/
lemma decision_congr {k : ℕ} {y y' : ℕ → 𝓨} (h : ∀ i < R.testEnd k y, y i = y' i) :
    R.decision k y = R.decision k y' :=
  R.dependsOn_decision k fun i hi ↦ h i (lt_of_lt_of_le hi (R.testStart_le_testEnd k y))

/-- The end of the test of the attempt `k` depends on the observations before it only. -/
lemma testEnd_congr {k : ℕ} {y y' : ℕ → 𝓨} (h : ∀ i < R.testEnd k y, y i = y' i) :
    R.testEnd k y = R.testEnd k y' := by
  rw [testEnd_def, testEnd_def, R.decision_congr h]

/-- The success of the attempt `k` depends on the observations before the end of its test only. -/
lemma success_congr {k : ℕ} {y y' : ℕ → 𝓨} (h : ∀ i < R.testEnd k y, y i = y' i) :
    R.Success k y ↔ R.Success k y' := by
  have h2 : readBlock (R.shape k (R.decision k y')) (R.testStart k) y =
      readBlock (R.shape k (R.decision k y')) (R.testStart k) y' :=
    dependsOn_readBlock _ _ fun i hi ↦ h i (by rwa [R.testEnd_congr h])
  rw [success_iff, success_iff, R.decision_congr h, h2]

/-- The arm pulled at time `n` depends on the observations before `n` only. -/
lemma dependsOn_arm (a₀ : α) (n : ℕ) : DependsOn (R.arm a₀ n) (Set.Iio n) := by
  intro y y' h
  by_cases hn : n < R.testStart (R.index n)
  · rw [R.arm_of_lt a₀ hn, R.arm_of_lt a₀ hn]
  · have h1 : R.decision (R.index n) y = R.decision (R.index n) y' :=
      R.dependsOn_decision _ fun i hi ↦ h i (lt_of_lt_of_le hi (not_lt.1 hn))
    rw [R.arm_of_le a₀ (not_lt.1 hn), R.arm_of_le a₀ (not_lt.1 hn), h1]

section Measurability

variable [Countable J] [MeasurableSingletonClass J]

omit [Countable J] [MeasurableSingletonClass J] in
@[fun_prop]
lemma measurable_decision (k : ℕ) : Measurable (R.decision k) :=
  (R.measurable_dec k).comp (measurable_readBlock _ _)

lemma measurableSet_success (k : ℕ) : MeasurableSet {y | R.Success k y} := by
  have h : {y | R.Success k y} = ⋃ j, R.decision k ⁻¹' {j} ∩
      readBlock (R.shape k j) (R.testStart k) ⁻¹' R.acc k j := by
    ext y
    simp [success_iff]
  rw [h]
  exact .iUnion fun j ↦ (R.measurable_decision k (measurableSet_singleton j)).inter
    (measurable_readBlock _ _ (R.measurableSet_acc k j))

omit [Countable J] [MeasurableSingletonClass J] in
/-- The decision of the attempt `k` is known at the start of its test. -/
lemma measurable_piLT_decision (k : ℕ) :
    Measurable[Filtration.piLT (R.testStart k)] (R.decision k) :=
  Filtration.measurable_piLT_of_dependsOn (R.measurable_decision k) (R.dependsOn_decision k)

/-- The success of the attempt `k` is known at the start of the next attempt. -/
lemma measurable_piLT_success (k : ℕ) :
    Measurable[Filtration.piLT (R.start (k + 1))] (R.Success k) :=
  Filtration.measurable_piLT_of_dependsOn (measurableSet_setOfPred.1 (R.measurableSet_success k))
    (R.dependsOn_success k)

lemma measurableSet_forall_not_success (k : ℕ) :
    MeasurableSet {y | ∀ l < k, ¬ R.Success l y} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun l ↦ .iInter fun _ ↦ (R.measurableSet_success l).compl

lemma measurable_testEnd (k : ℕ) : Measurable (R.testEnd k) :=
  (Measurable.of_discrete (f := fun j ↦ R.testStart k + ∑ a, R.shape k j a)).comp
    (R.measurable_decision k)

lemma measurable_arm [MeasurableSpace α] (a₀ : α) (n : ℕ) : Measurable (R.arm a₀ n) := by
  by_cases hn : n < R.testStart (R.index n)
  · rw [funext (R.arm_of_lt a₀ hn)]
    exact measurable_const
  · rw [funext (R.arm_of_le a₀ (not_lt.1 hn))]
    exact (Measurable.of_discrete (f := fun j ↦ blockArm a₀ (R.shape (R.index n) j)
      (n - R.testStart (R.index n)))).comp (R.measurable_decision _)

end Measurability

/-! ### The algorithm -/

section Algorithm

variable [Countable J] [MeasurableSingletonClass J] [MeasurableSpace α] [Nonempty 𝓨]

/-- The sampling rule: the deterministic algorithm that pulls `R.arm a₀ n` at round `n`. -/
noncomputable def samplingRule (a₀ : α) : Algorithm Unit α 𝓨 :=
  Algorithm.deterministic (fun n p ↦ R.arm a₀ n p.1.feedbackSeq)
    fun n ↦ (R.measurable_arm a₀ n).comp ((measurable_feedbackSeq n).comp measurable_fst)

omit [Countable J] [MeasurableSingletonClass J] [MeasurableSpace α] in
/-- The stopping rule: some attempt has just ended with a success. -/
def StopRule (n : ℕ) (h : Hist Unit α 𝓨 n) : Prop :=
  ∃ k, R.testEnd k h.feedbackSeq = n ∧ R.Success k h.feedbackSeq

/-- The sampling rule is the deterministic algorithm of the arms `R.arm a₀ n`. -/
lemma samplingRule_def (a₀ : α) :
    R.samplingRule a₀ = Algorithm.deterministic (fun n p ↦ R.arm a₀ n p.1.feedbackSeq)
      fun n ↦ (R.measurable_arm a₀ n).comp ((measurable_feedbackSeq n).comp measurable_fst) :=
  (rfl)

/-- The sampling rule is a deterministic algorithm. -/
instance (a₀ : α) : (R.samplingRule a₀).IsDeterministic :=
  inferInstanceAs (Algorithm.deterministic _ _).IsDeterministic

omit [Countable J] [MeasurableSingletonClass J] [MeasurableSpace α] in
/-- The stopping rule holds after `n` rounds iff the test of some attempt ends there with a
success. -/
lemma stopRule_iff {n : ℕ} {h : Hist Unit α 𝓨 n} :
    R.StopRule n h ↔ ∃ k, R.testEnd k h.feedbackSeq = n ∧ R.Success k h.feedbackSeq :=
  (Iff.rfl)

lemma measurableSet_stopRule (n : ℕ) :
    MeasurableSet {h : Hist Unit α 𝓨 n | R.StopRule n h} := by
  simp only [stopRule_iff, Set.ofPred_exists]
  exact .iUnion fun k ↦ ((R.measurable_testEnd k).comp (measurable_feedbackSeq n)
    (measurableSet_singleton n)).inter (measurable_feedbackSeq n (R.measurableSet_success k))

/-- The law of the answer after `n` rounds: the one of the attempt of the last round. -/
noncomputable def outputRule (n : ℕ) : Kernel (Hist Unit α 𝓨 n) ℐ where
  toFun h := R.out (R.index (n - 1)) (R.decision (R.index (n - 1)) h.feedbackSeq)
  measurable' := (Measurable.of_discrete (f := R.out (R.index (n - 1)))).comp
    ((R.measurable_decision _).comp (measurable_feedbackSeq n))

lemma outputRule_apply (n : ℕ) (h : Hist Unit α 𝓨 n) :
    R.outputRule n h = R.out (R.index (n - 1)) (R.decision (R.index (n - 1)) h.feedbackSeq) :=
  (rfl)

instance (n : ℕ) : IsMarkovKernel (R.outputRule (α := α) n) :=
  ⟨fun _ ↦ R.isProbabilityMeasure_out _ _⟩

/-- **The algorithm that repeats attempts until a success.** -/
noncomputable def algorithm (a₀ : α) : IdentAlg Unit α 𝓨 ℐ :=
  ofStop (R.samplingRule a₀) R.StopRule R.measurableSet_stopRule R.outputRule

/-- The algorithm samples with `samplingRule`, stops with `StopRule` and answers with
`outputRule`. -/
lemma algorithm_def (a₀ : α) :
    R.algorithm a₀ = ofStop (R.samplingRule a₀) R.StopRule R.measurableSet_stopRule R.outputRule :=
  (rfl)

@[simp]
lemma alg_algorithm (a₀ : α) : (R.algorithm a₀).alg = R.samplingRule a₀ :=
  alg_ofStop ..

/-- A run of the sampling rule is a run of the sampling rule of the algorithm. -/
private lemma isAlgEnvSeq_algorithm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    {env : Environment Unit α 𝓨} {a₀ : α} (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) env P) :
    IsAlgEnvSeq O X Y (R.algorithm a₀).alg env P := by
  rwa [alg_algorithm]

@[simp]
lemma mem_stopSet_algorithm {a₀ : α} {h : Σ n, Hist Unit α 𝓨 n} :
    h ∈ (R.algorithm a₀).stopSet ↔ R.StopRule h.1 h.2 :=
  mem_stopSet_ofStop ..

@[simp]
lemma output_algorithm {a₀ : α} (h : Σ n, Hist Unit α 𝓨 n) :
    (R.algorithm a₀).output h = R.outputRule h.1 h.2 := by
  rw [algorithm, output_ofStop, Kernel.sigma_apply]

variable {Ω : Type*} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- If the attempt `k` succeeds, the algorithm has stopped by the end of its test. -/
lemma stoppingTime_algorithm_le (a₀ : α) {ω : Ω} {k : ℕ} (h : R.Success k fun i ↦ Y i ω) :
    (R.algorithm a₀).stoppingTime O X Y ω ≤ R.testEnd k fun i ↦ Y i ω := by
  have h1 (i : ℕ) (hi : i < R.testEnd k fun i ↦ Y i ω) :
      Y i ω = (history O X Y (R.testEnd k fun i ↦ Y i ω) ω).feedbackSeq i :=
    (feedbackSeq_history_of_lt O X Y hi ω).symm
  exact IdentAlg.stoppingTime_le_of_mem_stopSet (R.mem_stopSet_algorithm.2
    (R.stopRule_iff.2 ⟨k, (R.testEnd_congr h1).symm, (R.success_congr h1).1 h⟩))

/-- If the algorithm stops after `n` rounds, some attempt has ended with a success, and the answer
has the law of this attempt. -/
lemma exists_success_of_mem_stopSet (a₀ : α) {ω : Ω} {n : ℕ}
    (h : (⟨n, history O X Y n ω⟩ : Σ n, Hist Unit α 𝓨 n) ∈ (R.algorithm a₀).stopSet) :
    ∃ k, R.Success k (fun i ↦ Y i ω) ∧ (R.algorithm a₀).output ⟨n, history O X Y n ω⟩ =
      R.out k (R.decision k fun i ↦ Y i ω) := by
  obtain ⟨k, hk, hs⟩ := R.stopRule_iff.1 (R.mem_stopSet_algorithm.1 h)
  have h1 (i : ℕ) (hi : i < R.testEnd k (history O X Y n ω).feedbackSeq) :
      (history O X Y n ω).feedbackSeq i = Y i ω :=
    feedbackSeq_history_of_lt O X Y (hi.trans_eq hk) ω
  refine ⟨k, (R.success_congr h1).1 hs, ?_⟩
  have h2 : R.index (n - 1) = k := by
    have h3 := R.start_lt_testStart k
    have h4 := R.testStart_le_testEnd k (history O X Y n ω).feedbackSeq
    have h5 := R.testEnd_le_start_succ k (history O X Y n ω).feedbackSeq
    simp only at hk
    exact R.index_eq_iff.2 ⟨by omega, by omega⟩
  rw [output_algorithm, outputRule_apply]
  simp only [h2, R.decision_congr h1]

/-- The probability of `s` under the output rule at the stopped history, set to `0` if the algorithm
does not stop, is at most the sum over the attempts that succeed of the probabilities of `s` under
the laws of their answers. -/
private lemma indicator_output_stoppedHist_le_tsum (a₀ : α) (s : Set ℐ) (ω : Ω) :
    (R.algorithm a₀).stopSet.indicator (fun h ↦ (R.algorithm a₀).output h s)
        ((R.algorithm a₀).stoppedHist O X Y ω) ≤
      ∑' k, R.out k (R.decision k fun i ↦ Y i ω) s *
        {y | R.Success k y}.indicator 1 fun i ↦ Y i ω := by
  refine Set.indicator_apply_le' (fun hω ↦ ?_) fun _ ↦ zero_le
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (IdentAlg.stoppedHist_mem_stopSet_iff.1 hω)
  rw [IdentAlg.stoppedHist_eq_of_stoppingTime_eq hn.symm] at hω ⊢
  obtain ⟨k, hk, hout⟩ := R.exists_success_of_mem_stopSet a₀ hω
  refine le_trans (le_of_eq ?_) (le_tsum _ k)
  rw [hout, Set.indicator_of_mem (s := {y | R.Success k y}) hk, Pi.one_apply, mul_one]

end Algorithm

/-! ### The law of the attempts -/

section Law

variable [Countable J] [MeasurableSingletonClass J] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Nonempty 𝓨] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {a₀ : α}
  {ν : Kernel α 𝓨} [IsMarkovKernel ν]

/-- Along a run of the algorithm, the actions are almost surely the arms `R.arm a₀ n`. -/
lemma action_ae_all_eq_arm {env : Environment Unit α 𝓨}
    (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) env P) :
    ∀ᵐ ω ∂P, ∀ n, X n ω = R.arm a₀ n fun k ↦ Y k ω := by
  filter_upwards [IsAlgEnvSeq.action_ae_all_eq_deterministic h] with ω hω n
  rw [hω n]
  exact R.dependsOn_arm a₀ n fun k hk ↦ feedbackSeq_history_of_lt O X Y hk ω

/-- The law of the test of an attempt. Weighted by a function `Z` of the observations before the
attempt `k`, the table of the test of the attempt has the law `ν^(shape k j)` given its decision
`j`. -/
private lemma lintegral_mul_test_eq_lintegral_mul_lintegral
    (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) (Environment.bandit ν) P) (k : ℕ)
    {Z : (ℕ → 𝓨) → ℝ≥0∞} (hZ : Measurable[Filtration.piLT (R.start k)] Z)
    {G : (j : J) → ((Σ a, Fin (R.shape k j a)) → 𝓨) → ℝ≥0∞} (hG : ∀ j, Measurable (G j)) :
    ∫⁻ ω, Z (fun i ↦ Y i ω) * G (R.decision k fun i ↦ Y i ω)
        (readBlock (R.shape k (R.decision k fun i ↦ Y i ω)) (R.testStart k) fun i ↦ Y i ω) ∂P =
      ∫⁻ ω, Z (fun i ↦ Y i ω) * ∫⁻ z, G (R.decision k fun i ↦ Y i ω) z
        ∂designLaw (fun a ↦ ν a) (R.shape k (R.decision k fun i ↦ Y i ω)) ∂P := by
  classical
  have hY : Measurable fun ω i ↦ Y i ω := Measurable.of_eval fun i ↦ h.measurable_feedback i
  have hle : Filtration.piLT (X := fun _ : ℕ ↦ 𝓨) (R.start k) ≤ Filtration.piLT (R.testStart k) :=
    Filtration.mono _ (R.start_lt_testStart k).le
  have hD (j : J) : MeasurableSet[Filtration.piLT (R.testStart k)] (R.decision k ⁻¹' {j}) :=
    R.measurable_piLT_decision k (measurableSet_singleton j)
  -- the sum over the values of the decision
  have hsum (y : ℕ → 𝓨) (F : J → ℝ≥0∞) :
      Z y * F (R.decision k y) = ∑' j, (R.decision k ⁻¹' {j}).indicator Z y * F j := by
    rw [tsum_eq_single (R.decision k y)]
    · simp
    · intro j hj
      rw [Set.indicator_of_notMem (by simpa using hj.symm), zero_mul]
  have hindm (j : J) : Measurable fun ω ↦
      (R.decision k ⁻¹' {j}).indicator Z (fun i ↦ Y i ω) :=
    ((hZ.mono (Filtration.le _ _) le_rfl).indicator
      (R.measurable_decision k (measurableSet_singleton j))).comp hY
  have hGm (j : J) : Measurable fun ω ↦ (R.decision k ⁻¹' {j}).indicator Z (fun i ↦ Y i ω) *
      G j (readBlock (R.shape k j) (R.testStart k) fun i ↦ Y i ω) :=
    (hindm j).mul ((hG j).comp ((measurable_readBlock _ _).comp hY))
  rw [lintegral_congr fun ω ↦ hsum _ fun j ↦
      G j (readBlock (R.shape k j) (R.testStart k) fun i ↦ Y i ω),
    lintegral_congr fun ω ↦ hsum (fun i ↦ Y i ω) fun j ↦
      ∫⁻ z, G j z ∂designLaw (fun a ↦ ν a) (R.shape k j),
    lintegral_tsum fun j ↦ (hGm j).aemeasurable,
    lintegral_tsum fun j ↦ ((hindm j).mul_const _).aemeasurable]
  refine tsum_congr fun j ↦ ?_
  rw [lintegral_mul_const _ (hindm j)]
  -- the test, for a value of the decision
  refine h.lintegral_mul_comp_readBlock (R.testStart k) (R.shape k j)
    ((hZ.mono hle le_rfl).indicator (hD j)) (fun q ↦ ?_) (hG j)
  filter_upwards [R.action_ae_all_eq_arm h] with ω hω hne
  rw [hω]
  exact R.arm_testStart_add a₀ k (Set.mem_of_indicator_ne_zero hne) q

/-- **The law of an attempt.** Along a run of the algorithm against the stochastic bandit `ν`, let
`Z` be a function of the observations before the attempt `k`. Weighted by `Z`, the decision of the
attempt has the law of `dec k` under `ν^(expl)` and, given the decision `j`, the table of its test
has the law `ν^(shape k j)`. In particular, the pair of the decision and of the table of the test of
an attempt is independent of the attempts before it. -/
theorem lintegral_mul_test (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) (Environment.bandit ν) P)
    (k : ℕ) {Z : (ℕ → 𝓨) → ℝ≥0∞} (hZ : Measurable[Filtration.piLT (R.start k)] Z)
    {G : (j : J) → ((Σ a, Fin (R.shape k j a)) → 𝓨) → ℝ≥0∞} (hG : ∀ j, Measurable (G j)) :
    ∫⁻ ω, Z (fun i ↦ Y i ω) * G (R.decision k fun i ↦ Y i ω)
        (readBlock (R.shape k (R.decision k fun i ↦ Y i ω)) (R.testStart k) fun i ↦ Y i ω) ∂P =
      (∫⁻ ω, Z (fun i ↦ Y i ω) ∂P) * ∫⁻ x, (∫⁻ z, G (R.dec k x) z
        ∂designLaw (fun a ↦ ν a) (R.shape k (R.dec k x))) ∂designLaw (fun a ↦ ν a) R.expl := by
  rw [R.lintegral_mul_test_eq_lintegral_mul_lintegral h k hZ hG]
  refine h.lintegral_mul_comp_readBlock (R.start k) R.expl hZ (fun q ↦ ?_)
    (G := fun x ↦ ∫⁻ z, G (R.dec k x) z ∂designLaw (fun a ↦ ν a) (R.shape k (R.dec k x)))
    ((Measurable.of_discrete (f := fun j ↦
      ∫⁻ z, G j z ∂designLaw (fun a ↦ ν a) (R.shape k j))).comp (R.measurable_dec k))
  filter_upwards [R.action_ae_all_eq_arm h] with ω hω _
  rw [hω]
  exact R.arm_start_add a₀ k _ q

/-- **The law of an attempt**, without weight: the decision of the attempt `k` has the law of
`dec k` under `ν^(expl)` and, given the decision `j`, the table of its test has the law
`ν^(shape k j)`. -/
theorem lintegral_test (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) (Environment.bandit ν) P) (k : ℕ)
    {G : (j : J) → ((Σ a, Fin (R.shape k j a)) → 𝓨) → ℝ≥0∞} (hG : ∀ j, Measurable (G j)) :
    ∫⁻ ω, G (R.decision k fun i ↦ Y i ω)
        (readBlock (R.shape k (R.decision k fun i ↦ Y i ω)) (R.testStart k) fun i ↦ Y i ω) ∂P =
      ∫⁻ x, (∫⁻ z, G (R.dec k x) z ∂designLaw (fun a ↦ ν a) (R.shape k (R.dec k x)))
        ∂designLaw (fun a ↦ ν a) R.expl := by
  simpa using R.lintegral_mul_test h k (Z := fun _ ↦ 1) measurable_const hG

/-- **The attempts are independent.** Along a run of the algorithm against a stochastic bandit, the
pairs of the decision of an attempt and of its success are independent. -/
theorem iIndepFun_decision_success
    (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) (Environment.bandit ν) P) :
    iIndepFun (fun k ω ↦ (R.decision k fun i ↦ Y i ω, R.Success k fun i ↦ Y i ω)) P := by
  have hY : Measurable fun ω i ↦ Y i ω := Measurable.of_eval fun i ↦ h.measurable_feedback i
  set V : ℕ → (ℕ → 𝓨) → J × Prop := fun k y ↦ (R.decision k y, R.Success k y)
  have hV (k : ℕ) : Measurable (V k) :=
    (R.measurable_decision k).prodMk (measurableSet_setOfPred.1 (R.measurableSet_success k))
  refine (iIndepFun_nat_iff_forall_indepFun (X := fun k ω ↦ V k fun i ↦ Y i ω)
    fun k ↦ ((hV k).comp hY).aemeasurable).2 fun k ↦
      (indepFun_iff_measure_inter_preimage_eq_mul.2 fun B C hB hC ↦ ?_)
  -- the attempts up to `k` are known at the start of the attempt `k + 1`
  set D : Set (ℕ → 𝓨) := {y | (fun i : Iic k ↦ V i y) ∈ C}
  have hVk (i : Iic k) : Measurable[Filtration.piLT (R.start (k + 1))] (V i) := by
    have hle : R.start (i + 1) ≤ R.start (k + 1) :=
      R.strictMono_start.monotone (Nat.succ_le_succ (mem_Iic.1 i.property))
    exact ((R.measurable_piLT_decision i).mono
      (Filtration.mono _ ((R.testStart_le_start_succ i).trans hle)) le_rfl).prodMk
        ((R.measurable_piLT_success i).mono (Filtration.mono _ hle) le_rfl)
  have hDk : MeasurableSet[Filtration.piLT (R.start (k + 1))] D := by
    let : MeasurableSpace (ℕ → 𝓨) := Filtration.piLT (R.start (k + 1))
    exact Measurable.of_eval hVk hC
  have hD : MeasurableSet D := Filtration.le _ _ _ hDk
  have hZ : Measurable[Filtration.piLT (R.start (k + 1))] (D.indicator (1 : (ℕ → 𝓨) → ℝ≥0∞)) := by
    let : MeasurableSpace (ℕ → 𝓨) := Filtration.piLT (R.start (k + 1))
    exact measurable_one.indicator hDk
  have hG (j : J) : Measurable fun z ↦
      B.indicator (1 : J × Prop → ℝ≥0∞) (j, z ∈ R.acc (k + 1) j) :=
    (measurable_one.indicator hB).comp
      (measurable_const.prodMk (measurableSet_setOfPred.1 (R.measurableSet_acc (k + 1) j)))
  have hB' : MeasurableSet ((fun ω ↦ V (k + 1) fun i ↦ Y i ω) ⁻¹' B) := (hV (k + 1)).comp hY hB
  have h1 := R.lintegral_mul_test h (k + 1) hZ hG
  rw [← R.lintegral_test h (k + 1) hG] at h1
  simp only [← success_iff] at h1
  -- the event of the attempts up to `k` is the event `D` of the observations
  change P (_ ∩ (fun ω i ↦ Y i ω) ⁻¹' D) = P _ * P ((fun ω i ↦ Y i ω) ⁻¹' D)
  rw [mul_comm, Set.inter_comm, ← lintegral_indicator_one (hY hD), ← lintegral_indicator_one hB',
    ← lintegral_indicator_one ((hY hD).inter hB')]
  refine Eq.trans (lintegral_congr fun ω ↦ ?_) h1
  rw [Set.inter_indicator_one, Pi.mul_apply]
  exact congrArg₂ (· * ·) (Set.indicator_comp_right (g := 1) fun ω i ↦ Y i ω)
    (Set.indicator_comp_right (g := 1) fun ω ↦ V (k + 1) fun i ↦ Y i ω)

/-- **The probability of a wrong answer** is at most the sum over the attempts of the probability
that the attempt succeeds and that its answer is in `s`. -/
theorem histOutputMeasure_algorithm_le (a₀ : α) {s : Set ℐ} (hs : MeasurableSet s) :
    histOutputMeasure (R.algorithm a₀) (Environment.bandit ν)
        {p | p.1 ∈ (R.algorithm a₀).stopSet ∧ p.2 ∈ s} ≤
      ∑' k, ∫⁻ x, R.out k (R.dec k x) s * designLaw (fun a ↦ ν a) (R.shape k (R.dec k x))
        (R.acc k (R.dec k x)) ∂designLaw (fun a ↦ ν a) R.expl := by
  have h := IT.isAlgEnvSeq_trajMeasure (R.samplingRule a₀) (Environment.bandit ν)
  set P := trajMeasure (R.samplingRule a₀) (Environment.bandit ν)
  have hY : Measurable fun (ω : ℕ → Round Unit α 𝓨) i ↦ IT.feedback i ω :=
    Measurable.of_eval fun i ↦ h.measurable_feedback i
  have hm (k : ℕ) : Measurable fun ω ↦ R.out k (R.decision k fun i ↦ IT.feedback i ω) s *
      {y | R.Success k y}.indicator 1 fun i ↦ IT.feedback i ω :=
    ((Measurable.of_discrete (f := fun j ↦ R.out k j s)).comp
      ((R.measurable_decision k).comp hY)).mul
        ((measurable_one.indicator (R.measurableSet_success k)).comp hY)
  rw [histOutputMeasure_mem_stopSet_and_mem_eq_lintegral (R.isAlgEnvSeq_algorithm h) hs]
  refine (lintegral_mono fun ω ↦ R.indicator_output_stoppedHist_le_tsum a₀ s ω).trans_eq ?_
  rw [lintegral_tsum fun k ↦ (hm k).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  simp only [← indicator_acc_readBlock]
  rw [R.lintegral_test h k (G := fun j z ↦ R.out k j s * (R.acc k j).indicator 1 z)
    fun j ↦ (measurable_one.indicator (R.measurableSet_acc k j)).const_mul _]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_const_mul _ (measurable_one.indicator (R.measurableSet_acc k _)),
    lintegral_indicator_one (R.measurableSet_acc k _)]

/-- **The probability that an attempt fails** is the mean, over the table of its exploration, of the
probability that the table of the test of its decision is not in the event of this test. -/
lemma measure_not_success (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) (Environment.bandit ν) P)
    (k : ℕ) :
    P {ω | ¬ R.Success k fun i ↦ Y i ω} =
      ∫⁻ x, designLaw (fun a ↦ ν a) (R.shape k (R.dec k x)) (R.acc k (R.dec k x))ᶜ
        ∂designLaw (fun a ↦ ν a) R.expl := by
  have hY : Measurable fun ω i ↦ Y i ω := Measurable.of_eval fun i ↦ h.measurable_feedback i
  have h1 := R.lintegral_test h k (G := fun j ↦ (R.acc k j)ᶜ.indicator 1)
    fun j ↦ measurable_one.indicator (R.measurableSet_acc k j).compl
  simp only [indicator_compl_acc_readBlock,
    lintegral_indicator_one (R.measurableSet_acc k _).compl] at h1
  have hm : MeasurableSet {y | ¬ R.Success k y} := (R.measurableSet_success k).compl
  rw [← h1, ← lintegral_map (measurable_one.indicator hm) hY, lintegral_indicator_one hm,
    Measure.map_apply hY hm, Set.preimage_ofPred_eq]

/-- **The probability that the first attempts fail.** If every attempt fails with probability at
most `p`, the first `k` attempts fail with probability at most `p ^ k`. -/
lemma measure_forall_not_success_le
    (h : IsAlgEnvSeq O X Y (R.samplingRule a₀) (Environment.bandit ν) P) {p : ℝ≥0∞}
    (hp : ∀ k, ∫⁻ x, designLaw (fun a ↦ ν a) (R.shape k (R.dec k x)) (R.acc k (R.dec k x))ᶜ
      ∂designLaw (fun a ↦ ν a) R.expl ≤ p) (k : ℕ) :
    P {ω | ∀ l < k, ¬ R.Success l fun i ↦ Y i ω} ≤ p ^ k := by
  have hset : {ω | ∀ l < k, ¬ R.Success l fun i ↦ Y i ω} =
      ⋂ l ∈ range k, (fun ω ↦ (R.decision l fun i ↦ Y i ω, R.Success l fun i ↦ Y i ω)) ⁻¹'
        {q | ¬ q.2} := by
    ext ω
    simp
  have hm : MeasurableSet {q : J × Prop | ¬ q.2} :=
    (measurableSet_setOfPred.2 measurable_snd).compl
  rw [hset, (R.iIndepFun_decision_success h).measure_inter_preimage_eq_mul (range k)
    fun _ _ ↦ hm]
  calc _ ≤ ∏ _l ∈ range k, p :=
      prod_le_prod fun l _ ↦ (R.measure_not_success h l).trans_le (hp l)
  _ = p ^ k := by simp

/-- **The algorithm stops almost surely** if every attempt fails with probability at most
`p < 1`. -/
theorem stopsAS_algorithm (a₀ : α) {p : ℝ≥0∞} (hp1 : p < 1)
    (hp : ∀ k, ∫⁻ x, designLaw (fun a ↦ ν a) (R.shape k (R.dec k x)) (R.acc k (R.dec k x))ᶜ
      ∂designLaw (fun a ↦ ν a) R.expl ≤ p) :
    StopsAS (R.algorithm a₀) (Environment.bandit ν) := by
  have h := IT.isAlgEnvSeq_trajMeasure (R.samplingRule a₀) (Environment.bandit ν)
  rw [stopsAS_iff_ae_stoppingTime_ne_top (R.isAlgEnvSeq_algorithm h), ae_iff]
  have hsub (k : ℕ) : {ω | ¬ (R.algorithm a₀).stoppingTime IT.obs IT.action IT.feedback ω ≠ ⊤} ⊆
      {ω | ∀ l < k, ¬ R.Success l fun i ↦ IT.feedback i ω} := fun ω hω l _ hs ↦
    hω ((R.stoppingTime_algorithm_le a₀ hs).trans_lt (WithTop.coe_lt_top _)).ne
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp1) fun k ↦
    (measure_mono (hsub k)).trans (R.measure_forall_not_success_le h hp k)) zero_le

omit [MeasurableSingletonClass α] in
/-- Along a sequence of observations, the algorithm stops at most at the end of the first test, plus
the end of the first window if the first attempt fails, plus the lengths of the windows of the next
attempts, each one if all the attempts before it fail. -/
private lemma toENNReal_stoppingTime_algorithm_le (a₀ : α) (ω : Ω) :
    ENat.toENNReal ((R.algorithm a₀).stoppingTime O X Y ω) ≤
      (R.testEnd 0 (fun i ↦ Y i ω) : ℝ≥0∞) +
        ({ω | ∀ l < 1, ¬ R.Success l fun i ↦ Y i ω}.indicator
            (fun _ ↦ ((R.explLen + R.len 0 : ℕ) : ℝ≥0∞)) ω +
          ∑' k, {ω | ∀ l < k + 1, ¬ R.Success l fun i ↦ Y i ω}.indicator
            (fun _ ↦ ((R.explLen + R.len (k + 1) : ℕ) : ℝ≥0∞)) ω) := by
  classical
  by_cases hex : ∃ k, R.Success k fun i ↦ Y i ω
  · obtain ⟨hk, hmin⟩ : R.Success (Nat.find hex) (fun i ↦ Y i ω) ∧
        ∀ l < Nat.find hex, ¬ R.Success l fun i ↦ Y i ω :=
      ⟨Nat.find_spec hex, fun l hl ↦ Nat.find_min hex hl⟩
    refine (ENat.toENNReal_le.2 (R.stoppingTime_algorithm_le a₀ hk)).trans ?_
    rcases hk0 : Nat.find hex with _ | m
    · exact le_self_add
    rw [hk0] at hmin
    refine le_add_left ?_
    calc (R.testEnd (m + 1) (fun i ↦ Y i ω) : ℝ≥0∞)
    _ ≤ (R.start (m + 2) : ℕ) := by exact_mod_cast R.testEnd_le_start_succ (m + 1) _
    _ = ((R.explLen + R.len 0 : ℕ) : ℝ≥0∞) +
        ∑ l ∈ range (m + 1), ((R.explLen + R.len (l + 1) : ℕ) : ℝ≥0∞) := by
      rw [start_def, sum_range_succ', add_comm, Nat.cast_add, Nat.cast_sum]
    _ ≤ _ := by
      refine add_le_add ?_ (le_trans (sum_le_sum fun l hl ↦ ?_) (sum_le_tsum _))
      · rw [Set.indicator_of_mem fun l hl ↦ hmin l (by omega)]
      · rw [Set.indicator_of_mem fun i hi ↦ hmin i (by have := mem_range.1 hl; omega)]
  · push Not at hex
    have htop : ∑' k, {ω | ∀ l < k + 1, ¬ R.Success l fun i ↦ Y i ω}.indicator
        (fun _ ↦ ((R.explLen + R.len (k + 1) : ℕ) : ℝ≥0∞)) ω = ∞ := by
      refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
        one_ne_zero).symm.trans_le (tsum_le_tsum fun k ↦ ?_))
      rw [Set.indicator_of_mem fun l _ ↦ hex l]
      exact_mod_cast (Nat.succ_le_of_lt R.explLen_pos).trans (Nat.le_add_right _ _)
    rw [htop, add_top, add_top]
    exact le_top

/-- **The expected stopping time.** If every attempt fails with probability at most `p`, then the
expected stopping time is at most the mean number of observations of the first attempt, plus the sum
of the lengths of the windows of the attempts, weighted by `p` for the first two attempts and by
`p ^ k` for the attempt `k`. -/
theorem expectedStoppingTime_algorithm_le (a₀ : α) {p : ℝ≥0∞}
    (hp : ∀ k, ∫⁻ x, designLaw (fun a ↦ ν a) (R.shape k (R.dec k x)) (R.acc k (R.dec k x))ᶜ
      ∂designLaw (fun a ↦ ν a) R.expl ≤ p) :
    expectedStoppingTime (R.algorithm a₀) (Environment.bandit ν) ≤
      R.explLen + ∫⁻ x, (∑ a, R.shape 0 (R.dec 0 x) a : ℕ) ∂designLaw (fun a ↦ ν a) R.expl +
        (p * (R.explLen + R.len 0 : ℕ) + ∑' k, p ^ (k + 1) * (R.explLen + R.len (k + 1) : ℕ)) := by
  have h := IT.isAlgEnvSeq_trajMeasure (R.samplingRule a₀) (Environment.bandit ν)
  set P := trajMeasure (R.samplingRule a₀) (Environment.bandit ν)
  have hY : Measurable fun (ω : ℕ → Round Unit α 𝓨) i ↦ IT.feedback i ω :=
    Measurable.of_eval fun i ↦ h.measurable_feedback i
  have hF (k : ℕ) : MeasurableSet
      {ω : ℕ → Round Unit α 𝓨 | ∀ l < k, ¬ R.Success l fun i ↦ IT.feedback i ω} :=
    hY (R.measurableSet_forall_not_success k)
  -- the mean number of observations of the first attempt
  have htest : ∫⁻ ω, (R.testEnd 0 (fun i ↦ IT.feedback i ω) : ℝ≥0∞) ∂P = R.explLen +
      ∫⁻ x, (∑ a, R.shape 0 (R.dec 0 x) a : ℕ) ∂designLaw (fun a ↦ ν a) R.expl := by
    have h1 := R.lintegral_test h 0
      (G := fun j _ ↦ ((∑ a, R.shape 0 j a : ℕ) : ℝ≥0∞)) fun j ↦ measurable_const
    simp only [lintegral_const, measure_univ, mul_one] at h1
    simp only [testEnd_def, testStart_def, start_zero, zero_add, Nat.cast_add]
    rw [lintegral_add_left measurable_const, h1]
    simp
  have hm : Measurable fun ω ↦ (R.testEnd 0 (fun i ↦ IT.feedback i ω) : ℝ≥0∞) :=
    measurable_from_nat.comp ((R.measurable_testEnd 0).comp hY)
  rw [← IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime (R.isAlgEnvSeq_algorithm h)]
  refine (lintegral_mono fun ω ↦ R.toENNReal_stoppingTime_algorithm_le a₀ ω).trans ?_
  rw [lintegral_add_left hm, htest, lintegral_add_left (measurable_const.indicator (hF 1)),
    lintegral_tsum fun k ↦ (measurable_const.indicator (hF (k + 1))).aemeasurable,
    lintegral_indicator_const (hF 1)]
  simp only [lintegral_indicator_const (hF _), mul_comm (Nat.cast _ : ℝ≥0∞)]
  gcongr with k
  · simpa using R.measure_forall_not_success_le h hp 1
  · exact R.measure_forall_not_success_le h hp (k + 1)

/-- **The expected stopping time, for windows of linear length.** If every attempt fails with
probability at most `p ≤ 1 / 2` and the length of the window of the attempt `k` is at most
`w * (k + 1)`, then the expected stopping time is at most the mean number of observations of the
first attempt, plus `7 * p * w`. -/
theorem expectedStoppingTime_algorithm_le_add_mul (a₀ : α) {p w : ℝ≥0∞} (hp2 : p ≤ 2⁻¹)
    (hp : ∀ k, ∫⁻ x, designLaw (fun a ↦ ν a) (R.shape k (R.dec k x)) (R.acc k (R.dec k x))ᶜ
      ∂designLaw (fun a ↦ ν a) R.expl ≤ p)
    (hw : ∀ k, (R.explLen + R.len k : ℕ) ≤ w * (k + 1)) :
    expectedStoppingTime (R.algorithm a₀) (Environment.bandit ν) ≤
      R.explLen + ∫⁻ x, (∑ a, R.shape 0 (R.dec 0 x) a : ℕ) ∂designLaw (fun a ↦ ν a) R.expl +
        7 * p * w := by
  refine (R.expectedStoppingTime_algorithm_le a₀ hp).trans (add_le_add le_rfl ?_)
  have h6 : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * (k + 2) = 6 := by
    have h2 : (2⁻¹ : ℝ≥0∞) / (1 - 2⁻¹) ^ 2 = 2 := by
      rw [ENNReal.one_sub_inv_two, sq, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp),
        inv_inv, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
    simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
      mul_comm (_ ^ _) (Nat.cast _ : ℝ≥0∞), ENNReal.tsum_coe_mul_geometric, h2]
    norm_num
  calc p * (R.explLen + R.len 0 : ℕ) + ∑' k, p ^ (k + 1) * (R.explLen + R.len (k + 1) : ℕ)
  _ ≤ p * w + ∑' k : ℕ, p * w * ((2⁻¹ : ℝ≥0∞) ^ k * (k + 2)) := by
    refine add_le_add (mul_le_mul_right (by simpa using hw 0) _)
      (tsum_le_tsum fun k ↦ ?_)
    calc p ^ (k + 1) * (R.explLen + R.len (k + 1) : ℕ)
    _ ≤ (p * 2⁻¹ ^ k) * (w * ((k + 1 : ℕ) + 1)) := by
      rw [pow_succ']
      gcongr
      exact hw (k + 1)
    _ = _ := by
      push_cast
      ring
  _ = 7 * p * w := by
    rw [ENNReal.tsum_mul_left, h6]
    ring

end Law

end RepeatedTest

end LMLExplore.Identification
