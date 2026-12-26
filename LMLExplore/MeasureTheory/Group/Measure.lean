/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure

/-!
# The image of a measure under the inverse

Mathlib's `MeasureTheory.Measure.inv μ` is the image of a measure `μ` under `x ↦ x⁻¹`, and
`MeasureTheory.Measure.neg μ` its image under `x ↦ -x`.

## Main statements

* `MeasureTheory.Measure.inv.instIsFiniteMeasure`, `MeasureTheory.Measure.neg.instIsFiniteMeasure`:
  the images of a finite measure are finite.
* `MeasureTheory.Measure.ae_inv_iff`, `MeasureTheory.Measure.ae_neg_iff`: a property holds almost
  everywhere for the image exactly when it holds at `x⁻¹`, or at `-x`, for almost every `x`.

## Implementation notes

The instances are adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Group/Measure.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace MeasureTheory.Measure

variable {G : Type*} [MeasurableSpace G]

/-- The image of a finite measure under the inverse is finite. -/
@[to_additive /-- The image of a finite measure under the negation is finite. -/]
instance inv.instIsFiniteMeasure [Inv G] (μ : Measure G) [IsFiniteMeasure μ] :
    IsFiniteMeasure μ.inv := by
  rw [inv_def]
  infer_instance

/-- A property holds almost everywhere for the image of `μ` under the inverse exactly when it holds
at `x⁻¹` for `μ`-almost every `x`. -/
@[to_additive /-- A property holds almost everywhere for the image of `μ` under the negation exactly
when it holds at `-x` for `μ`-almost every `x`. -/]
lemma ae_inv_iff [InvolutiveInv G] [MeasurableInv G] {μ : Measure G} {p : G → Prop} :
    (∀ᵐ x ∂μ.inv, p x) ↔ ∀ᵐ x ∂μ, p x⁻¹ := by
  rw [inv_def]
  exact (MeasurableEquiv.inv G).measurableEmbedding.ae_map_iff

end MeasureTheory.Measure
