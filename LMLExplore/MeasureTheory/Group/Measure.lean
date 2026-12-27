/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# The image of a measure under the inverse

Mathlib's `MeasureTheory.Measure.inv μ` is the image of a measure `μ` under `x ↦ x⁻¹`, and
`MeasureTheory.Measure.neg μ` its image under `x ↦ -x`. The measures that are equal to their image
are the instances of `MeasureTheory.Measure.IsInvInvariant` and
`MeasureTheory.Measure.IsNegInvariant`.

## Main statements

* `MeasureTheory.Measure.inv.instIsFiniteMeasure`, `MeasureTheory.Measure.neg.instIsFiniteMeasure`:
  the images of a finite measure are finite.
* `MeasureTheory.Measure.ae_inv_iff`, `MeasureTheory.Measure.ae_neg_iff`: a property holds almost
  everywhere for the image exactly when it holds at `x⁻¹`, or at `-x`, for almost every `x`.
* `MeasureTheory.Measure.isInvInvariant_withDensity`,
  `MeasureTheory.Measure.isNegInvariant_withDensity`: if a measure is invariant under the inverse,
  or under the negation, then so is the measure whose density with respect to it is a function with
  the same invariance.

## Implementation notes

The instances are adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Group/Measure.lean`, and
the invariance of the measures with density from
`EValuesResearch/Results/MixtureMeanEstimator/CubicBias.lean`, in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open scoped ENNReal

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
  exact measurableEmbedding_inv.ae_map_iff

/-- If `μ` is invariant under the inverse and `f x⁻¹ = f x` for every `x`, then the measure of
density `f` with respect to `μ` is invariant under the inverse. -/
@[to_additive /-- If `μ` is invariant under the negation and `f` is an even function, then the
measure of density `f` with respect to `μ` is invariant under the negation. -/]
lemma isInvInvariant_withDensity [InvolutiveInv G] [MeasurableInv G] {μ : Measure G}
    [μ.IsInvInvariant] {f : G → ℝ≥0∞} (hf : ∀ x, f x⁻¹ = f x) :
    (μ.withDensity f).IsInvInvariant := by
  refine ⟨ext fun s hs ↦ ?_⟩
  rw [inv_apply, withDensity_apply _ hs.inv, withDensity_apply _ hs]
  rw [← lintegral_indicator hs.inv, ← lintegral_indicator hs, ← lintegral_inv_eq_self]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx, hf]

end MeasureTheory.Measure
