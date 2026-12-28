/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SeededBandit
public import LMLExplore.Identification.Task.Basic

/-!
# Identification algorithms with seeds that are `δ`-correct on a task when they stop

An identification algorithm with seeds observes a fresh seed of law `π` at the start of every round
(`Learning.Environment.seededBandit`), so it can randomize its actions, its stopping rule and its
output, and use its earlier randomization. It is *`δ`-correct when it stops* on an identification
task if at every admissible model `θ`, with probability at most `δ`, it stops and outputs an answer
that is not correct for `θ` [EVR26, Note 59, Section 1]. This is the general
`LMLExplore.Identification.IsDeltaCorrectOnStop` for the bandits with seeds of the admissible
models. The algorithms without seeds are the case of seeds in `Unit`: the file
`LMLExplore.Identification.Task.CorrectnessOnStop` deduces their properties from those of this file.

## Main definitions

* `LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop task π A δ`: the algorithm `A`
  with seeds of law `π` is `δ`-correct on the task when it stops.

## Main statements

* `LMLExplore.Identification.IdentTask.isSeededDeltaCorrectOnStop_iff`: the property on the laws of
  the runs, quantified over the admissible models.
* `LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop.mono`,
  `LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop.restrict`,
  `LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop.comap`,
  `LMLExplore.Identification.IdentTask.isSeededDeltaCorrectOnStop_comap_iff`: monotonicity in the
  level, and the restrictions and pullbacks of a task.
* `LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop.measureReal_histOutputMeasure_le`:
  at every alternative to `i`, such an algorithm stops and answers `i` with probability at most `δ`.

## Implementation notes

The definition is adapted from `EValuesResearch/Results/SeveralAnswers/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 1.
-/

public section

open MeasureTheory ProbabilityTheory Learning

namespace LMLExplore.Identification.IdentTask

variable {α Θ Θ' ℐ 𝓢 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓢 : MeasurableSpace 𝓢}
  {m𝓨 : MeasurableSpace 𝓨} [MeasurableSpace ℐ] {task : IdentTask α Θ ℐ 𝓨} {π : Measure 𝓢}
  [IsProbabilityMeasure π] {A : IdentAlg 𝓢 α 𝓨 ℐ} {δ δ' : ℝ} {θ : Θ} {i : ℐ}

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

/-- If every admissible model of `task` is the image of a model under `f`, an algorithm with seeds
is `δ`-correct when it stops on the pullback along `f` iff it is on `task`. -/
lemma isSeededDeltaCorrectOnStop_comap_iff {f : Θ' → Θ} (hf : task.M ⊆ Set.range f) :
    (task.comap f).IsSeededDeltaCorrectOnStop π A δ ↔ task.IsSeededDeltaCorrectOnStop π A δ := by
  refine ⟨fun h ↦ isSeededDeltaCorrectOnStop_iff.2 fun θ hθ ↦ ?_, fun h ↦ h.comap f⟩
  obtain ⟨θ', rfl⟩ := hf hθ
  simpa only [ν_comap, correct_comap] using
    isSeededDeltaCorrectOnStop_iff.1 h θ' (by rwa [M_comap])

/-- At every alternative to the answer `i`, an algorithm with seeds `δ`-correct when it stops stops
and answers `i` with probability at most `δ`. -/
lemma IsSeededDeltaCorrectOnStop.measureReal_histOutputMeasure_le
    (h : task.IsSeededDeltaCorrectOnStop π A δ) (hθ : θ ∈ task.alt i) :
    (histOutputMeasure A (Environment.seededBandit π (task.ν θ))).real
      {p | p.1 ∈ A.stopSet ∧ p.2 = i} ≤ δ :=
  (isSeededDeltaCorrectOnStop_iff.1 h θ (task.mem_alt_iff.1 hθ).1).trans' <|
    measureReal_mono fun p hp ↦ ⟨hp.1, hp.2 ▸ (task.mem_alt_iff.1 hθ).2⟩

end LMLExplore.Identification.IdentTask
