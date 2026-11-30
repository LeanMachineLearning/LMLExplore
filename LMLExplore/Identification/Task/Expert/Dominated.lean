/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Expert.Basic
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable
import LMLExplore.Identification.Task.Expert.Separable

/-!
# Experts that determine `D*` at every dominated model

For an identification task, write `D*(θ, ¬i)` for the rate of the designs of the laws of the arms
at the model `θ` against the laws of the arms at the alternatives to the answer `i`. Let the
observation space `𝓨` be countably generated and `ρ a` an s-finite measure for every arm `a`. One
sequence of experts determines `D*` at every model `θ` whose laws of the arms are dominated,
`task.ν θ a ≪ ρ a` for every arm `a`, for every answer `i`
(`LMLExplore.Identification.IdentTask.DeterminesDesignRate`) [EVR26, Note 55, Lemma 6; Note 49,
Lemma 1]. Run with these experts, the algorithm of [EVR26, Note 49] attains `D*` at every
admissible dominated model with a single correct answer [EVR26, Note 49, Theorem 3]; that algorithm
is not constructed in this file.

The theorem is the case of the dominated models of
`LMLExplore.Identification.IdentTask.exists_isExpert_determinesDesignRate_of_isTVSeparable`: one
sequence of experts determines `D*` at every model of a set `M'`, for every answer, when for every
arm the laws of the arm at the models of `M'` form a set separable in total variation, on any
observation space and with no domination. On a countably generated space, the finite measures
dominated by the s-finite measure `ρ a` form a set separable in total variation
(`MeasureTheory.isTVSeparable_setOf_absolutelyContinuous`), and so do the laws of the arm `a` at the
dominated models, which are among them.

## Main statements

* `IdentTask.isTVSeparable_image_setOf_absolutelyContinuous`, in the namespace
  `LMLExplore.Identification`: for every arm, the laws of the arm at the dominated models form a set
  separable in total variation.
* `IdentTask.exists_isExpert_determinesDesignRate_of_absolutelyContinuous`, in the namespace
  `LMLExplore.Identification`: one sequence of experts determines `D*` at every dominated model,
  for every answer.

## Implementation notes

The statement is adapted from `EValuesResearch/Results/DesignExpertsExist.lean` (commit `cb8238f`)
in the paper project `RemyDegenne/evalues_research`, rewritten on the API of LMLExplore. The
domination and the countably generated space enter the proof only through the separability in
total variation of the laws of each arm at the dominated models.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 49, *An identification algorithm that attains `D*` at every
  instance*, Lemma 1 and Theorem 3, and Note 55, *Classes that are not dominated: attaining the
  rate and `D*` with one procedure*, Lemma 6.
-/

public section

open MeasureTheory

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨)

/-- On a countably generated observation space, with an s-finite measure `ρ b` for every arm `b`,
the laws of each arm `a` at the models `θ` whose laws of the arms are dominated, `task.ν θ b ≪ ρ b`
for every arm `b`, form a set separable in total variation. -/
lemma isTVSeparable_image_setOf_absolutelyContinuous [MeasurableSpace.CountablyGenerated 𝓨]
    (ρ : α → Measure 𝓨) [∀ b, SFinite (ρ b)] (a : α) :
    IsTVSeparable ((fun θ ↦ task.ν θ a) '' {θ | ∀ b, task.ν θ b ≪ ρ b}) := by
  refine (isTVSeparable_setOf_absolutelyContinuous (ρ a)).mono ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact Set.mem_ofPred.2 ⟨inferInstance, Set.mem_ofPred.1 hθ a⟩

/-- **Experts for the dominated models** [EVR26, Note 55, Lemma 6; Note 49, Lemma 1]. Let the
observation space be countably generated and `ρ a` an s-finite measure for every arm `a`. Some
sequence of experts determines `D*` at every model `θ`, admissible or not, whose laws of the arms
are dominated, `task.ν θ a ≪ ρ a` for every arm `a`, for every answer `i`. -/
theorem exists_isExpert_determinesDesignRate_of_absolutelyContinuous [Fintype α] [Nonempty α]
    [Countable ℐ] [Nonempty ℐ] [MeasurableSpace.CountablyGenerated 𝓨] (ρ : α → Measure 𝓨)
    [∀ a, SFinite (ρ a)] :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧
        ∀ θ, (∀ a, task.ν θ a ≪ ρ a) → ∀ i, task.DeterminesDesignRate j S g θ i := by
  obtain ⟨j, S, g, hg, h⟩ := task.exists_isExpert_determinesDesignRate_of_isTVSeparable
    (task.isTVSeparable_image_setOf_absolutelyContinuous ρ)
  exact ⟨j, S, g, hg, fun θ hθ ↦ h θ (Set.mem_ofPred.2 hθ)⟩

end LMLExplore.Identification.IdentTask
