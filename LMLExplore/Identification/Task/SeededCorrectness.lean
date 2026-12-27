/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.SeededBandit
public import LMLExplore.Identification.Task.CorrectnessOnStop

/-!
# Identification algorithms with seeds and the sample complexity of a model

An identification algorithm with seeds observes a fresh seed of law `π` at the start of every round
(`Learning.Environment.seededBandit`), so it can randomize its actions, its stopping rule and its
output, and use its earlier randomization. It is *`δ`-correct when it stops* on an identification
task if at every admissible model `θ`, with probability at most `δ`, it stops and outputs an answer
that is not correct for `θ` [EVR26, Note 59, Section 1]. This is the general
`LMLExplore.Identification.IsDeltaCorrectOnStop` for the bandits with seeds of the admissible
models. With seeds in `Unit`, it is `LMLExplore.Identification.IdentTask.IsDeltaCorrectOnStop`.

The sample complexity `C(θ, δ)` of the task at the model `θ` is the infimum of the expected stopping
times `E_θ[τ]` of these algorithms. It is at most the expected stopping time of every algorithm
without seeds that is `δ`-correct when it stops, since such an algorithm can ignore the seeds.

## Main definitions

* `LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop task π A δ`: the algorithm `A`
  with seeds of law `π` is `δ`-correct on the task when it stops.
* `LMLExplore.Identification.IdentTask.sampleComplexity task π θ δ`: the sample complexity
  `C(θ, δ)`, for algorithms with seeds of law `π`.

## Main statements

* `LMLExplore.Identification.IdentTask.isSeededDeltaCorrectOnStop_iff`: the property on the laws of
  the runs, quantified over the admissible models.
* `LMLExplore.Identification.IdentTask.isSeededDeltaCorrectOnStop_unit_iff`: with seeds in `Unit`,
  it is the property of the algorithms without seeds.
* `LMLExplore.Identification.IdentTask.IsDeltaCorrectOnStop.comapObs`: an algorithm without seeds
  that is `δ`-correct when it stops is, when it ignores the seeds, `δ`-correct when it stops.
* `LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop.measureReal_histOutputMeasure_le`:
  at every alternative to `i`, such an algorithm stops and answers `i` with probability at most `δ`.
* `LMLExplore.Identification.IdentTask.sampleComplexity_le_expectedStoppingTime`: the sample
  complexity is at most the expected stopping time of every algorithm without seeds that is
  `δ`-correct when it stops.

## Implementation notes

The law `π` of the seeds is a parameter of the sample complexity. The definitions are adapted from
`EValuesResearch/Results/SeveralAnswers/Basic.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 1.
-/

public section

open MeasureTheory ProbabilityTheory Learning
open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ Θ' ℐ 𝓢 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓢 : MeasurableSpace 𝓢}
  {m𝓨 : MeasurableSpace 𝓨} [MeasurableSpace ℐ] {task : IdentTask α Θ ℐ 𝓨} {π : Measure 𝓢}
  [IsProbabilityMeasure π] {A : IdentAlg 𝓢 α 𝓨 ℐ} {δ δ' : ℝ} {θ : Θ} {i : ℐ}

/-! ### `δ`-correct algorithms with seeds -/

variable (task π) in
/-- An identification algorithm with seeds of law `π` is *`δ`-correct when it stops* on a task
[EVR26, Note 59, Section 1] if at every admissible model `θ`, with probability at most `δ`, it stops
and outputs an answer that is not correct for `θ` (see `isSeededDeltaCorrectOnStop_iff`). Nothing is
asked when it does not stop. -/
def IsSeededDeltaCorrectOnStop (A : IdentAlg 𝓢 α 𝓨 ℐ) (δ : ℝ) : Prop :=
  Identification.IsDeltaCorrectOnStop A
    (fun θ : task.M ↦ Environment.seededBandit π (task.ν θ)) (fun θ i ↦ i ∉ task.correct θ) δ

/-- `δ`-correctness when stopping on a task with seeds is the general `δ`-correctness when stopping
for the family of bandits with seeds indexed by the admissible models and the badness predicate
"the answer is not correct". -/
lemma isSeededDeltaCorrectOnStop_iff_isDeltaCorrectOnStop :
    task.IsSeededDeltaCorrectOnStop π A δ ↔ Identification.IsDeltaCorrectOnStop A
      (fun θ : task.M ↦ Environment.seededBandit π (task.ν θ)) (fun θ i ↦ i ∉ task.correct θ) δ :=
  Iff.rfl

/-- The defining property of an algorithm with seeds `δ`-correct when it stops on a task: at every
admissible model `θ`, the joint law of the stopped history and the output gives mass at most `δ` to
the event "the algorithm stops and its answer is not correct for `θ`". -/
lemma isSeededDeltaCorrectOnStop_iff : task.IsSeededDeltaCorrectOnStop π A δ ↔
    ∀ θ ∈ task.M, (histOutputMeasure A (Environment.seededBandit π (task.ν θ))).real
      {p | p.1 ∈ A.stopSet ∧ p.2 ∉ task.correct θ} ≤ δ :=
  Identification.isDeltaCorrectOnStop_iff.trans
    ⟨fun h θ hθ ↦ h ⟨θ, hθ⟩, fun h θ ↦ h θ θ.property⟩

/-- With seeds in `Unit`, an algorithm is `δ`-correct when it stops if and only if it is as an
algorithm without seeds. -/
lemma isSeededDeltaCorrectOnStop_unit_iff {π : Measure Unit} [IsProbabilityMeasure π]
    {A : IdentAlg Unit α 𝓨 ℐ} :
    task.IsSeededDeltaCorrectOnStop π A δ ↔ task.IsDeltaCorrectOnStop A δ := by
  simp only [isSeededDeltaCorrectOnStop_iff, isDeltaCorrectOnStop_iff,
    Environment.seededBandit_unit]

/-- The `δ`-correctness when stopping with seeds is monotone in the level. -/
lemma IsSeededDeltaCorrectOnStop.mono (h : task.IsSeededDeltaCorrectOnStop π A δ) (hδ : δ ≤ δ') :
    task.IsSeededDeltaCorrectOnStop π A δ' :=
  Identification.IsDeltaCorrectOnStop.mono h hδ

/-- An algorithm with seeds `δ`-correct when it stops on a task is `δ`-correct when it stops on
every restriction of it. -/
lemma IsSeededDeltaCorrectOnStop.restrict (h : task.IsSeededDeltaCorrectOnStop π A δ) (S : Set Θ) :
    (task.restrict S).IsSeededDeltaCorrectOnStop π A δ :=
  isSeededDeltaCorrectOnStop_iff.2 fun θ hθ ↦ by
    rw [M_restrict] at hθ
    simpa only [ν_restrict, correct_restrict] using isSeededDeltaCorrectOnStop_iff.1 h θ hθ.1

/-- An algorithm with seeds `δ`-correct when it stops on a task is `δ`-correct when it stops on its
pullback along every map of models. -/
lemma IsSeededDeltaCorrectOnStop.comap (h : task.IsSeededDeltaCorrectOnStop π A δ) (f : Θ' → Θ) :
    (task.comap f).IsSeededDeltaCorrectOnStop π A δ :=
  isSeededDeltaCorrectOnStop_iff.2 fun θ hθ ↦ by
    rw [M_comap] at hθ
    simpa only [ν_comap, correct_comap] using isSeededDeltaCorrectOnStop_iff.1 h (f θ) hθ

variable (π) in
/-- **Algorithms without seeds.** An algorithm without seeds that is `δ`-correct when it stops is,
as an algorithm with seeds of law `π` that ignores them, `δ`-correct when it stops. -/
theorem IsDeltaCorrectOnStop.comapObs {A : IdentAlg Unit α 𝓨 ℐ}
    (h : task.IsDeltaCorrectOnStop A δ) :
    task.IsSeededDeltaCorrectOnStop π (A.comapObs fun _ ↦ ()) δ :=
  isSeededDeltaCorrectOnStop_iff_isDeltaCorrectOnStop.2 <|
    (isDeltaCorrectOnStop_iff_isDeltaCorrectOnStop.1 h).comap fun θ ↦
      map_histOutputMeasure_comapObs_seededBandit π (task.ν θ) A

/-- At every alternative to the answer `i`, an algorithm with seeds `δ`-correct when it stops stops
and answers `i` with probability at most `δ`. -/
lemma IsSeededDeltaCorrectOnStop.measureReal_histOutputMeasure_le
    (h : task.IsSeededDeltaCorrectOnStop π A δ) (hθ : θ ∈ task.alt i) :
    (histOutputMeasure A (Environment.seededBandit π (task.ν θ))).real
      {p | p.1 ∈ A.stopSet ∧ p.2 = i} ≤ δ :=
  (isSeededDeltaCorrectOnStop_iff.1 h θ (task.mem_alt_iff.1 hθ).1).trans' <|
    measureReal_mono fun p hp ↦ ⟨hp.1, hp.2 ▸ (task.mem_alt_iff.1 hθ).2⟩

/-! ### The sample complexity of a model -/

variable (task π) in
/-- The sample complexity `C(θ, δ)` of the task at the model `θ`: the infimum of the expected
stopping times `E_θ[τ]` of the identification algorithms with seeds of law `π` that are `δ`-correct
on the task when they stop. -/
noncomputable def sampleComplexity (θ : Θ) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (A : IdentAlg 𝓢 α 𝓨 ℐ) (_ : task.IsSeededDeltaCorrectOnStop π A δ),
    expectedStoppingTime A (Environment.seededBandit π (task.ν θ))

variable (task π) in
lemma sampleComplexity_def (θ : Θ) (δ : ℝ) : task.sampleComplexity π θ δ =
    ⨅ (A : IdentAlg 𝓢 α 𝓨 ℐ) (_ : task.IsSeededDeltaCorrectOnStop π A δ),
      expectedStoppingTime A (Environment.seededBandit π (task.ν θ)) := (rfl)

lemma sampleComplexity_le (h : task.IsSeededDeltaCorrectOnStop π A δ) (θ : Θ) :
    task.sampleComplexity π θ δ ≤
      expectedStoppingTime A (Environment.seededBandit π (task.ν θ)) :=
  iInf₂_le A h

lemma le_sampleComplexity_iff {c : ℝ≥0∞} : c ≤ task.sampleComplexity π θ δ ↔
    ∀ A : IdentAlg 𝓢 α 𝓨 ℐ, task.IsSeededDeltaCorrectOnStop π A δ →
      c ≤ expectedStoppingTime A (Environment.seededBandit π (task.ν θ)) :=
  le_iInf₂_iff

lemma sampleComplexity_lt_iff {c : ℝ≥0∞} : task.sampleComplexity π θ δ < c ↔
    ∃ A : IdentAlg 𝓢 α 𝓨 ℐ, task.IsSeededDeltaCorrectOnStop π A δ ∧
      expectedStoppingTime A (Environment.seededBandit π (task.ν θ)) < c := by
  simp only [sampleComplexity_def, iInf_lt_iff, exists_prop]

variable (task π) in
/-- The sample complexity is antitone in the level. -/
lemma antitone_sampleComplexity (θ : Θ) : Antitone (task.sampleComplexity π θ) := fun _ _ hδ ↦
  le_sampleComplexity_iff.2 fun _ hA ↦ sampleComplexity_le (hA.mono hδ) θ

variable (task π) in
/-- Restricting the admissible models can only decrease the sample complexity. -/
lemma sampleComplexity_restrict_le (S : Set Θ) (θ : Θ) (δ : ℝ) :
    (task.restrict S).sampleComplexity π θ δ ≤ task.sampleComplexity π θ δ :=
  le_sampleComplexity_iff.2 fun _ hA ↦ by
    simpa only [ν_restrict] using sampleComplexity_le (hA.restrict S) θ

variable (π) in
/-- **The sample complexity and the algorithms without seeds.** The sample complexity, for seeds of
any law `π`, is at most the expected stopping time of every algorithm without seeds that is
`δ`-correct when it stops. -/
theorem sampleComplexity_le_expectedStoppingTime {A : IdentAlg Unit α 𝓨 ℐ}
    (h : task.IsDeltaCorrectOnStop A δ) (θ : Θ) :
    task.sampleComplexity π θ δ ≤ expectedStoppingTime A (Environment.bandit (task.ν θ)) :=
  (sampleComplexity_le (h.comapObs π) θ).trans_eq
    (expectedStoppingTime_comapObs_seededBandit π (task.ν θ) A)

/-- With seeds in `Unit`, the sample complexity is the infimum of the expected stopping times of the
algorithms without seeds that are `δ`-correct when they stop. -/
lemma sampleComplexity_unit (π : Measure Unit) [IsProbabilityMeasure π] (θ : Θ) (δ : ℝ) :
    task.sampleComplexity π θ δ =
      ⨅ (A : IdentAlg Unit α 𝓨 ℐ) (_ : task.IsDeltaCorrectOnStop A δ),
        expectedStoppingTime A (Environment.bandit (task.ν θ)) := by
  simp only [sampleComplexity_def, isSeededDeltaCorrectOnStop_unit_iff,
    Environment.seededBandit_unit]

end LMLExplore.Identification.IdentTask
