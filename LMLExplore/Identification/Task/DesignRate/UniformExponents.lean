/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Basic
public import LMLExplore.Probability.LargeDeviations.UniformExponents

/-!
# Models of an identification task with uniform exponents

A model `θ` of an identification task has *uniform exponents* if the law of each arm at `θ` has
uniform exponents relative to its laws at the admissible models
(`ProbabilityTheory.HasUniformExponents`): for every `ε > 0`, some events of `n` observations of the
arm `a` have probability tending to `1` at `θ` and at most
`exp (-n ((1 - ε) KL(ν_a(θ), ν_a(θ')) - ε))` at every admissible model `θ'`, for all `n` larger than
an integer that does not depend on `θ'`. This is the condition under which [EVR26, Note 59,
Section 6] expresses the rates of identification with relative entropies. If the observations take
finitely many values, every model has uniform exponents, and the set of the admissible models is
arbitrary.

## Main definitions

* `LMLExplore.Identification.IdentTask.HasUniformExponents task θ`: the model `θ` has uniform
  exponents.

## Main statements

* `LMLExplore.Identification.IdentTask.hasUniformExponents_of_finite`: on a finite alphabet, every
  model has uniform exponents.

## Implementation notes

The definition is adapted from `EValuesResearch/Results/SeveralAnswers/Basic.lean`, and the case of
a finite alphabet from `EValuesResearch/Results/SeveralAnswers/UniformExponents.lean`, in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 6 and Lemma 14.
-/

public section

open MeasureTheory ProbabilityTheory

namespace LMLExplore.Identification.IdentTask

variable {α Θ Θ' ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}

variable (task) in
/-- The model `θ` has *uniform exponents* [EVR26, Note 59, Section 6] if, for every arm `a`, the law
of `a` at `θ` has uniform exponents relative to the laws of `a` at the admissible models: for every
`ε > 0` there are events of `n` observations of `a` whose probability at `θ` tends to `1` and whose
probability at every admissible `θ'` is at most `exp (-n ((1 - ε) KL(ν_a(θ), ν_a(θ')) - ε))`, for
all `n` larger than an integer that does not depend on `θ'`. -/
def HasUniformExponents (θ : Θ) : Prop :=
  ∀ a, ProbabilityTheory.HasUniformExponents (task.ν θ a) ((fun θ' ↦ task.ν θ' a) '' task.M)

lemma hasUniformExponents_iff : task.HasUniformExponents θ ↔
    ∀ a, ProbabilityTheory.HasUniformExponents (task.ν θ a) ((fun θ' ↦ task.ν θ' a) '' task.M) :=
  Iff.rfl

/-- Uniform exponents are kept when the admissible models are restricted. -/
lemma HasUniformExponents.restrict (h : task.HasUniformExponents θ) (S : Set Θ) :
    (task.restrict S).HasUniformExponents θ :=
  hasUniformExponents_iff.2 fun a ↦ by
    simpa only [ν_restrict, M_restrict] using (h a).mono (Set.image_mono Set.inter_subset_left)

/-- If `f θ` has uniform exponents, `θ` has uniform exponents in the pullback of the task along
`f`. -/
lemma HasUniformExponents.comap {f : Θ' → Θ} {θ : Θ'} (h : task.HasUniformExponents (f θ)) :
    (task.comap f).HasUniformExponents θ :=
  hasUniformExponents_iff.2 fun a ↦ by
    simp only [ν_comap, M_comap]
    exact (h a).mono (Set.image_subset_iff.2 fun θ' hθ' ↦ ⟨f θ', hθ', rfl⟩)

variable (task) in
/-- **Uniform exponents on a finite alphabet** [EVR26, Note 59, Lemma 14, item 2]. If the
observations take finitely many values, every model has uniform exponents, whatever the admissible
models are. -/
theorem hasUniformExponents_of_finite [Finite 𝓨] (θ : Θ) : task.HasUniformExponents θ := fun _ ↦
  ProbabilityTheory.hasUniformExponents_of_finite _
    (Set.forall_mem_image.2 fun _ _ ↦ inferInstance)

end LMLExplore.Identification.IdentTask
