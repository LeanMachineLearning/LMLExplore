/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Analysis.Real.Cardinality

/-!
# Two standard Borel spaces inside an uncountable one

Every standard Borel space embeds in the real line (Mathlib's
`MeasureTheory.exists_measurableEmbedding_real`), hence in every uncountable standard Borel space.
Two of them embed in it at once, with disjoint images. An example on a disjoint union of two
standard Borel spaces then gives an example on every uncountable standard Borel space.

## Main statements

* `MeasureTheory.exists_measurableEmbedding_disjoint_range`: two standard Borel spaces embed in
  every uncountable standard Borel space, with disjoint images.

## Implementation notes

The statement is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Constructions/Polish/Sum.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has a measurable equivalence with the
disjoint union of two uncountable spaces.
-/

public section

open Set

namespace MeasureTheory

/-- Two standard Borel spaces embed in every uncountable standard Borel space, with disjoint
images. -/
theorem exists_measurableEmbedding_disjoint_range (X α β : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] [Uncountable X] [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] :
    ∃ (i : α → X) (j : β → X), MeasurableEmbedding i ∧ MeasurableEmbedding j ∧
      Disjoint (range i) (range j) := by
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real α
  obtain ⟨g, hg⟩ := exists_measurableEmbedding_real β
  -- two copies of the real line
  have : Uncountable (ℝ × Bool) := Prod.fst_surjective.uncountable
  have e : ℝ × Bool ≃ᵐ X := PolishSpace.measurableEquivOfNotCountable not_countable not_countable
  refine ⟨fun a ↦ e (f a, false), fun b ↦ e (g b, true),
    e.measurableEmbedding.comp (.prodMk_right hf false),
    e.measurableEmbedding.comp (.prodMk_right hg true), ?_⟩
  rw [disjoint_iff_forall_ne]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  simpa using e.injective h

end MeasureTheory
