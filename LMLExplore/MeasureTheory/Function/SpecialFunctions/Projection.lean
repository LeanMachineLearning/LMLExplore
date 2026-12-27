/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection

/-!
# Measurable projections on orthogonal complements

Tau Ceti's `TauCeti.measurable_starProjection_span` states that the orthogonal projection on the
span of a finite measurable family of vectors is measurable, as an operator. This file gives the
same for the projection on the orthogonal complement of the span.

## Main statements

* `Measurable.starProjection_orthogonal_span_range`: the projection on the orthogonal complement of
  the span of a finite measurable family is measurable.
* `Measurable.starProjection_orthogonal_span_singleton`: the case of one vector.

## Implementation notes

Only the lemma for one vector is tagged `fun_prop`: with both tags, `fun_prop` tries to unify the
range of a family with a singleton, and times out.

Adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

variable {α 𝕜 E : Type*} {mα : MeasurableSpace α} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The orthogonal projection on the orthogonal complement of the span of a finite family of vectors
is measurable in this family, including where the family is linearly dependent. -/
theorem Measurable.starProjection_orthogonal_span_range {κ : Type*} [Finite κ] {f : α → κ → E}
    [∀ a, (Submodule.span 𝕜 (Set.range (f a))).HasOrthogonalProjection] (hf : Measurable f) :
    Measurable fun a ↦ (Submodule.span 𝕜 (Set.range (f a)))ᗮ.starProjection := by
  simp only [Submodule.starProjection_orthogonal]
  exact (TauCeti.measurable_starProjection_span (v := fun i a ↦ f a i) (fun i ↦ hf.eval)
    fun _ ↦ rfl).const_sub _

/-- The orthogonal projection on the orthogonal complement of a vector is measurable in this vector.
-/
@[fun_prop]
theorem Measurable.starProjection_orthogonal_span_singleton {f : α → E} (hf : Measurable f) :
    Measurable fun a ↦ (𝕜 ∙ f a)ᗮ.starProjection := by
  have (a : α) : (Submodule.span 𝕜 (Set.range fun _ : Unit ↦ f a)).HasOrthogonalProjection := by
    rw [Set.range_const]
    infer_instance
  simpa only [Set.range_const] using
    Measurable.starProjection_orthogonal_span_range (𝕜 := 𝕜) (f := fun a (_ : Unit) ↦ f a)
      (by fun_prop)
