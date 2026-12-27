/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.Deterministic
public import LMLExplore.Bandits.ArrayModel.Basic
public import LMLExplore.Probability.Process.Filtration
public import LMLExplore.SequentialLearning.SumRewards
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FiniteActions

/-!
# Algorithms that test the sample of an informative arm

A bandit with arms `α` and observations in a measurable space `𝓧`, and two arms `a ≠ b`. The
algorithms of this file play `b` when the observations of `a` made so far pass a test, and `a`
otherwise: at round `t`, after `s` pulls of `a`, the algorithm `sampleTestAlgorithm a b x₀ D hD`
plays `b` if the observations of `a`, padded by `x₀` into a sequence, lie in the set `D t s`, and
plays `a` otherwise. The set `D t s` is a measurable set of the first `s` terms of a sequence, that
is, measurable at time `s` of `Filtration.piLT`: it does not read the padding. When the arm `a` is
the worse arm at some bandit `κ` and the better arm at the bandits of some set `Λ`, these algorithms
play `a` as long as the sample of `a` does not show that `a` is the worse arm, and the tests `D t s`
control the two kinds of mistakes: pulling `a` at `κ` and pulling `b` at the bandits of `Λ`.

The algorithms that bet on the observations of `a` until the product of the bets reaches a level
(`LMLExplore.Bandits.blockBetAlgorithm`), and those that force a number of pulls of `a` and then
test the sample of each size against countably many pieces of `Λ`
(`exists_integral_pullCount_le_mul_log_and_integral_sub_pullCount_le_of_iInf_bipolarRate`),
are of this form.

## Main definitions

* `LMLExplore.Bandits.sampleTestAlgorithm a b x₀ D hD`: the deterministic algorithm that plays
  `b` at round `t` if the observations of `a` so far, padded by `x₀`, lie in `D t s`, with `s` the
  number of pulls of `a`, and plays `a` otherwise.
* `LMLExplore.Bandits.forcedTest g T`: the test sets that pass at round `t` the samples of size
  `s ≥ g t` that lie in `T s`, so that the algorithm plays `a` at round `t` whenever `a` has been
  pulled fewer than `g t` times.

## Main statements

* `Learning.IsAlgEnvSeq.action_ae_all_eq_ite_sampleTestAlgorithm`: along a run of
  `sampleTestAlgorithm`, almost surely, every round plays `b` if the padded observations of `a`
  lie in the test set of the round, and `a` otherwise.
* `LMLExplore.Bandits.ArrayModel.ae_action_sampleTestAlgorithm_eq_ite`: in the array model, the
  same with the row of `a` in the table of the observations in place of the padded observations.
* `Learning.IsAlgEnvSeq.measure_action_preimage_compl_sampleTestAlgorithm_le`: along a run on the
  bandit `ν`, round `t` plays an arm other than `a` with probability at most the probability that
  a sequence of i.i.d. observations of `ν a` lies in some test set `D t s`.
* `Learning.IsAlgEnvSeq.lintegral_pullCount_sampleTestAlgorithm_forcedTest_le`: along a run on
  the bandit `κ` of the algorithm with the test sets `forcedTest g T`, for a monotone `g`, the arm
  `a` is pulled before round `n` at most `⌈g n⌉₊ + ∑_{s < n} P(x ∉ T s)` times in expectation, for
  a sequence `x` of i.i.d. observations of `κ a`.

## Implementation notes

The algorithm reads the observations of `a` in a history of `t` rounds with `LMLExplore.armObs`, on
the history extended to a sequence of rounds by the round `((), b, x₀)`. In LML's array model
(`Bandits.ArrayModel`) the observations of `a` are the first entries of the row of `a` in the i.i.d.
table (`LMLExplore.Bandits.SeedRule.armObs_action_feedback`), and the array model is a run of the
algorithm (`LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit`); bounds proved there transfer to
every run through the laws of the actions (`Learning.IsAlgEnvSeq.measure_action_preimage`).
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset
open scoped ENNReal

namespace LMLExplore.Bandits

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [MeasurableSingletonClass α]
  {m𝓧 : MeasurableSpace 𝓧}

open Classical in
/-- The arm played at round `t` by `sampleTestAlgorithm` after the history `h`. -/
private noncomputable def sampleTestAction (a b : α) (x₀ : 𝓧) (D : ℕ → ℕ → Set (ℕ → 𝓧)) (t : ℕ)
    (h : Hist Unit α 𝓧 t) : α :=
  if padSeq x₀ (armObs IT.action IT.feedback a t (padSeq ((), b, x₀) h)) ∈
    D t (pullCount IT.action a t (padSeq ((), b, x₀) h)) then b else a

private lemma measurable_sampleTestAction (a b : α) (x₀ : 𝓧) {D : ℕ → ℕ → Set (ℕ → 𝓧)}
    (hD : ∀ t s, MeasurableSet[Filtration.piLT s] (D t s)) (t : ℕ) :
    Measurable (sampleTestAction a b x₀ D t) := by
  refine Measurable.ite (measurableSet_setOfPred.2 ?_) measurable_const measurable_const
  refine (measurable_comp_pullCount_armObs (g := fun s (y : Fin s → 𝓧) ↦ padSeq x₀ y ∈ D t s)
    IT.measurable_action IT.measurable_feedback (fun s ↦ ?_) a t).comp (measurable_padSeq _ t)
  exact measurableSet_setOfPred.1
    ((Filtration.le _ s _ (hD t s)).preimage (measurable_padSeq x₀ s))

/-- **Testing the sample of an informative arm.** The deterministic algorithm that plays `b` at
round `t` if the observations of the arm `a` made before round `t`, padded by `x₀` into a
sequence, lie in the set `D t s`, with `s` the number of pulls of `a` before round `t`, and plays
`a` otherwise. The set `D t s` is a measurable set of the first `s` terms of a sequence. -/
noncomputable def sampleTestAlgorithm (a b : α) (x₀ : 𝓧) (D : ℕ → ℕ → Set (ℕ → 𝓧))
    (hD : ∀ t s, MeasurableSet[Filtration.piLT s] (D t s)) : Algorithm Unit α 𝓧 :=
  Algorithm.deterministic (fun t p ↦ sampleTestAction a b x₀ D t p.1)
    fun t ↦ (measurable_sampleTestAction a b x₀ hD t).comp measurable_fst

instance (a b : α) (x₀ : 𝓧) (D : ℕ → ℕ → Set (ℕ → 𝓧))
    (hD : ∀ t s, MeasurableSet[Filtration.piLT s] (D t s)) :
    (sampleTestAlgorithm a b x₀ D hD).IsDeterministic := by
  unfold sampleTestAlgorithm
  infer_instance

private lemma nextAction_sampleTestAlgorithm (a b : α) (x₀ : 𝓧) (D : ℕ → ℕ → Set (ℕ → 𝓧))
    (hD : ∀ t s, MeasurableSet[Filtration.piLT s] (D t s)) (t : ℕ) :
    (sampleTestAlgorithm a b x₀ D hD).nextAction t = fun p ↦ sampleTestAction a b x₀ D t p.1 :=
  nextAction_deterministic (nextA := fun t p ↦ sampleTestAction a b x₀ D t p.1) t

/-! ### Forced pulls followed by tests -/

/-- The test sets of the algorithms that play the informative arm at round `t` while it has been
pulled fewer than `g t` times, and then test a sample of size `s` with `T s`: a sample of size `s`
passes at round `t` if `g t ≤ s` and it lies in `T s`. -/
def forcedTest (g : ℕ → ℝ) (T : ℕ → Set (ℕ → 𝓧)) (t s : ℕ) : Set (ℕ → 𝓧) :=
  {x | g t ≤ s ∧ x ∈ T s}

@[simp]
lemma mem_forcedTest_iff {g : ℕ → ℝ} {T : ℕ → Set (ℕ → 𝓧)} {t s : ℕ} {x : ℕ → 𝓧} :
    x ∈ forcedTest g T t s ↔ g t ≤ s ∧ x ∈ T s :=
  Iff.rfl

/-- A test set `forcedTest g T t s` is a measurable set of the first `s` terms of a sequence if
`T s` is. -/
lemma measurableSet_piLT_forcedTest (g : ℕ → ℝ) {T : ℕ → Set (ℕ → 𝓧)} {s : ℕ}
    (hT : MeasurableSet[Filtration.piLT s] (T s)) (t : ℕ) :
    MeasurableSet[Filtration.piLT s] (forcedTest g T t s) := by
  rw [forcedTest, Set.ofPred_and]
  exact (MeasurableSet.const _).inter hT

end LMLExplore.Bandits

namespace Learning.IsAlgEnvSeq

open LMLExplore LMLExplore.Bandits

variable {α 𝓧 Ω : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] {m𝓧 : MeasurableSpace 𝓧} {mΩ : MeasurableSpace Ω} {a b : α}
  {x₀ : 𝓧} {D : ℕ → ℕ → Set (ℕ → 𝓧)} {hD : ∀ t s, MeasurableSet[Filtration.piLT s] (D t s)}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓧} {env : Environment Unit α 𝓧} {P : Measure Ω}

open Classical in
/-- **The run lemma of `sampleTestAlgorithm`.** Almost surely, every round `t` plays `b` if the
observations of `a` before round `t`, padded by `x₀`, lie in `D t s`, with `s` the number of
pulls of `a` before round `t`, and plays `a` otherwise. -/
theorem action_ae_all_eq_ite_sampleTestAlgorithm [SFinite P]
    (h : IsAlgEnvSeq O A Y (sampleTestAlgorithm a b x₀ D hD) env P) :
    ∀ᵐ ω ∂P, ∀ t, A t ω =
      if padSeq x₀ (armObs A Y a t ω) ∈ D t (pullCount A a t ω) then b else a := by
  filter_upwards [h.action_ae_all_eq_nextAction] with ω hω t
  rw [hω t, nextAction_sampleTestAlgorithm]
  -- the history extended by `((), b, x₀)` agrees with the run before round `t`
  have hext (s : ℕ) (hs : s < t) :
      padSeq ((), b, x₀) (history O A Y t ω) s = (O s ω, A s ω, Y s ω) := by
    rw [padSeq_of_lt _ _ hs, history_apply]
  have hcongr := comp_pullCount_armObs_congr (A := A) (A' := IT.action) (Y := Y)
    (Y' := IT.feedback) (ω := ω) (ω' := padSeq ((), b, x₀) (history O A Y t ω))
    (fun s hs ↦ by rw [IT.action, hext s hs, Round.action_mk])
    (fun s hs ↦ by rw [IT.feedback, hext s hs, Round.feedback_mk])
    (fun s (y : Fin s → 𝓧) ↦ padSeq x₀ y ∈ D t s) a
  exact if_congr (iff_of_eq hcongr.symm) rfl rfl

end Learning.IsAlgEnvSeq

namespace LMLExplore.Bandits.ArrayModel

variable {α 𝓧 : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] [StandardBorelSpace α] [Nonempty α] {m𝓧 : MeasurableSpace 𝓧}
  {a b : α} {x₀ : 𝓧} {D : ℕ → ℕ → Set (ℕ → 𝓧)}
  {hD : ∀ t s, MeasurableSet[Filtration.piLT s] (D t s)}

open Classical in
/-- **`sampleTestAlgorithm` in the array model.** In the array model, almost surely, every round
`t` plays `b` if the row of `a` in the table of the observations lies in `D t s`, with `s` the
number of pulls of `a` before round `t`, and plays `a` otherwise. -/
theorem ae_action_sampleTestAlgorithm_eq_ite (ν : Kernel α 𝓧) [IsMarkovKernel ν] :
    ∀ᵐ ω ∂_root_.Bandits.ArrayModel.arrayMeasure ν, ∀ t,
      _root_.Bandits.ArrayModel.action (sampleTestAlgorithm a b x₀ D hD) t ω =
        if (fun i ↦ ω.2 i a) ∈ D t (pullCount
          (_root_.Bandits.ArrayModel.action (sampleTestAlgorithm a b x₀ D hD)) a t ω)
        then b else a := by
  filter_upwards [(isAlgEnvSeq_bandit (sampleTestAlgorithm a b x₀ D hD)
    ν).action_ae_all_eq_ite_sampleTestAlgorithm] with ω hω t
  rw [hω t]
  -- the padded observations of `a` are the first entries of its row
  refine if_congr ((hD t _).dependsOn_of_piLT fun i hi ↦ ?_) rfl rfl
  rw [padSeq_of_lt x₀ _ hi]
  simpa [armObs_def] using (_root_.Bandits.ArrayModel.seedRule (sampleTestAlgorithm a b x₀ D
    hD)).armObs_action_feedback a t ω ⟨i, by simpa using hi⟩

end LMLExplore.Bandits.ArrayModel

namespace Learning.IsAlgEnvSeq

open LMLExplore LMLExplore.Bandits

variable {α 𝓧 Ω : Type*} [MeasurableSpace α] [DecidableEq α] [Countable α]
  [MeasurableSingletonClass α] [StandardBorelSpace α] {m𝓧 : MeasurableSpace 𝓧}
  {mΩ : MeasurableSpace Ω} {a b : α} {x₀ : 𝓧} {D : ℕ → ℕ → Set (ℕ → 𝓧)}
  {hD : ∀ t s, MeasurableSet[Filtration.piLT s] (D t s)} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {Y : ℕ → Ω → 𝓧} {P : Measure Ω}

/-- **The rounds that do not play the informative arm.** Along a run of `sampleTestAlgorithm` on
the bandit `ν`, round `t` plays an arm other than `a` with probability at most the probability that
a sequence of i.i.d. observations of `ν a` lies in `D t s` for some `s`. -/
theorem measure_action_preimage_compl_sampleTestAlgorithm_le [IsProbabilityMeasure P]
    {ν : Kernel α 𝓧} [IsMarkovKernel ν]
    (h : IsAlgEnvSeq O A Y (sampleTestAlgorithm a b x₀ D hD) (Environment.bandit ν) P) (t : ℕ) :
    P (A t ⁻¹' {a}ᶜ) ≤ Measure.infinitePi (fun _ : ℕ ↦ ν a) (⋃ s, D t s) := by
  have : Nonempty α := ⟨a⟩
  have hA := ArrayModel.isAlgEnvSeq_bandit (sampleTestAlgorithm a b x₀ D hD) ν
  have hrow := Bandits.ArrayModel.hasLaw_row_arrayMeasure ν a
  rw [h.measure_action_preimage _ (measurableSet_singleton a).compl,
    ← hA.measure_action_preimage _ (measurableSet_singleton a).compl, ← hrow.map_eq,
    Measure.map_apply_of_aemeasurable hrow.aemeasurable
      (MeasurableSet.iUnion fun s ↦ Filtration.le _ s _ (hD t s))]
  -- playing another arm needs the row of `a` to lie in a test set of the round
  refine measure_mono_ae ?_
  filter_upwards [ArrayModel.ae_action_sampleTestAlgorithm_eq_ite (a := a) (b := b) (x₀ := x₀)
    (hD := hD) ν] with ω hω hne
  rw [Set.mem_preimage, hω t] at hne
  split_ifs at hne with hr
  · exact Set.mem_iUnion.2 ⟨_, hr⟩
  · simp at hne

open Classical in
/-- **Forced pulls followed by tests.** Let `g` be monotone and let each test set `T s` be a
measurable set of the first `s` terms of a sequence. Along a run on the bandit `κ` of the algorithm
with the test sets `forcedTest g T`, which plays `b` at round `t` if `a` has been pulled `s ≥ g t`
times and its observations lie in `T s`, and plays `a` otherwise, the expected number of pulls of
`a` before round `n` is at most `⌈g n⌉₊` plus the sum over `s < n` of the probabilities that a
sequence of i.i.d. observations of `κ a` fails the test `T s`. -/
theorem lintegral_pullCount_sampleTestAlgorithm_forcedTest_le [IsProbabilityMeasure P]
    {κ : Kernel α 𝓧} [IsMarkovKernel κ] {g : ℕ → ℝ} (hg : Monotone g) {T : ℕ → Set (ℕ → 𝓧)}
    (hT : ∀ s, MeasurableSet[Filtration.piLT s] (T s))
    {hD : ∀ t s, MeasurableSet[Filtration.piLT s] (forcedTest g T t s)}
    (h : IsAlgEnvSeq O A Y (sampleTestAlgorithm a b x₀ (forcedTest g T) hD)
      (Environment.bandit κ) P) (hab : a ≠ b) (n : ℕ) :
    ∫⁻ ω, (pullCount A a n ω : ℝ≥0∞) ∂P ≤
      ⌈g n⌉₊ + ∑ s ∈ Finset.range n, Measure.infinitePi (fun _ : ℕ ↦ κ a) (T s)ᶜ := by
  have : Nonempty α := ⟨a⟩
  have hrow := Bandits.ArrayModel.hasLaw_row_arrayMeasure κ a
  have hrm : Measurable fun (ω : Bandits.ArrayModel.ProbSpace α 𝓧) (i : ℕ) ↦ ω.2 i a := by
    fun_prop
  have hTm (s : ℕ) : MeasurableSet (T s)ᶜ := (Filtration.le _ s _ (hT s)).compl
  -- the expected number of pulls depends only on the laws of the actions: pass to the array model
  rw [h.lintegral_pullCount_eq_arrayMeasure]
  have hfail (s : ℕ) : Measure.infinitePi (fun _ : ℕ ↦ κ a) (T s)ᶜ =
      ∫⁻ ω, (T s)ᶜ.indicator 1 (fun i ↦ ω.2 i a) ∂Bandits.ArrayModel.arrayMeasure κ := by
    rw [hrow.lintegral_comp ((measurable_one.indicator (hTm s)).aemeasurable),
      lintegral_indicator_one (hTm s)]
  simp_rw [hfail]
  have hm (s : ℕ) : Measurable fun ω : Bandits.ArrayModel.ProbSpace α 𝓧 ↦
      (T s)ᶜ.indicator (1 : (ℕ → 𝓧) → ℝ≥0∞) (fun i ↦ ω.2 i a) :=
    (measurable_one.indicator (hTm s)).comp hrm
  have hc : (⌈g n⌉₊ : ℝ≥0∞) = ∫⁻ _, (⌈g n⌉₊ : ℝ≥0∞) ∂Bandits.ArrayModel.arrayMeasure κ := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [← lintegral_finsetSum _ fun s _ ↦ hm s, hc, ← lintegral_add_left measurable_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ArrayModel.ae_action_sampleTestAlgorithm_eq_ite (hD := hD) κ] with ω hω
  -- `a` is played only while forced by `g` or after a failed test
  have hle := pullCount_le_ceil_add_card_filter hg (n := n) (ω := ω) (a := a)
    (A := Bandits.ArrayModel.action (sampleTestAlgorithm a b x₀ _ hD))
    (p := fun s ↦ (fun i ↦ ω.2 i a) ∈ T s) fun t _ hta ↦ by
      rw [hω t] at hta
      by_contra! hc
      exact hab (ite_eq_left (mem_forcedTest_iff.2 hc) ▸ hta).symm
  calc (pullCount _ a n ω : ℝ≥0∞)
  _ ≤ ((⌈g n⌉₊ + #{s ∈ Finset.range n | (fun i ↦ ω.2 i a) ∉ T s} : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hle
  _ = ⌈g n⌉₊ + ∑ s ∈ Finset.range n, (T s)ᶜ.indicator 1 (fun i ↦ ω.2 i a) := by
    rw [Finset.card_filter]
    push_cast
    simp [Set.indicator_apply]

end Learning.IsAlgEnvSeq
