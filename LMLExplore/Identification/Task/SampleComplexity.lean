/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop

/-!
# The sample complexity of an identification task at a model

The sample complexity `C(θ, δ)` of an identification task at the model `θ` is the infimum of the
expected stopping times `E_θ[τ]` of the identification algorithms with seeds of law `π` that are
`δ`-correct on the task when they stop
(`LMLExplore.Identification.IdentTask.IsSeededDeltaCorrectOnStop`) [EVR26, Note 59, Section 1]. It
is at most the expected stopping time of every algorithm without seeds that is `δ`-correct when it
stops, since such an algorithm can ignore the seeds.

## Main definitions

* `LMLExplore.Identification.IdentTask.sampleComplexity task π θ δ`: the sample complexity
  `C(θ, δ)`, for algorithms with seeds of law `π`.

## Main statements

* `LMLExplore.Identification.IdentTask.antitone_sampleComplexity`: the sample complexity is antitone
  in the level `δ`.
* `LMLExplore.Identification.IdentTask.sampleComplexity_restrict_le`,
  `LMLExplore.Identification.IdentTask.sampleComplexity_comap_le`,
  `LMLExplore.Identification.IdentTask.sampleComplexity_comap_of_subset_range`: the sample
  complexity of a restriction is at most that of the task, and that of a pullback at `θ` is at most
  that of the task at `f θ`, with equality if the range of `f` contains the admissible models.
* `LMLExplore.Identification.IdentTask.sampleComplexity_le_expectedStoppingTime`: the sample
  complexity is at most the expected stopping time of every algorithm without seeds that is
  `δ`-correct when it stops.
* `LMLExplore.Identification.IdentTask.sampleComplexity_unit`: with seeds in `Unit`, it is the
  infimum of the expected stopping times of the algorithms without seeds.

## Implementation notes

The law `π` of the seeds is a parameter of the sample complexity. The definition is adapted from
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
  [IsProbabilityMeasure π] {A : IdentAlg 𝓢 α 𝓨 ℐ} {δ : ℝ} {θ : Θ}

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

variable (task π) in
/-- The sample complexity of a pullback at `θ` is at most that of the task at `f θ`. -/
lemma sampleComplexity_comap_le (f : Θ' → Θ) (θ : Θ') (δ : ℝ) :
    (task.comap f).sampleComplexity π θ δ ≤ task.sampleComplexity π (f θ) δ :=
  le_sampleComplexity_iff.2 fun _ hA ↦ by
    simpa only [ν_comap] using sampleComplexity_le (hA.comap f) θ

variable (π) in
/-- If every admissible model of `task` is the image of a model under `f`, the sample complexity of
the pullback at `θ` is that of the task at `f θ`. -/
lemma sampleComplexity_comap_of_subset_range {f : Θ' → Θ} (hf : task.M ⊆ Set.range f) (θ : Θ')
    (δ : ℝ) : (task.comap f).sampleComplexity π θ δ = task.sampleComplexity π (f θ) δ := by
  simp only [sampleComplexity_def, isSeededDeltaCorrectOnStop_comap_iff hf, ν_comap]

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
