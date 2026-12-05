/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Invariant measures with an invariant density

A measure that is invariant under an action, given a density that is constant along the orbits,
is again invariant. Orbit averages (`LMLExplore.MeasureTheory.Group.OrbitAverage`) are such
densities, which is how the average over a group of a law with a density with respect to an
invariant reference measure is seen to be an invariant law.

## Main statements

* `MeasureTheory.smulInvariantMeasure_withDensity`: for an invariant measure `μ` and a measurable
  `f` with `f (g • x) = f x`, the measure `μ.withDensity f` is invariant.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {G α : Type*} [SMul G α] {mα : MeasurableSpace α} [MeasurableConstSMul G α]

/-- For a measure `μ` invariant under an action and a measurable density `f` constant on the
orbits, `f (g • x) = f x`, the measure `μ.withDensity f` is invariant. -/
@[to_additive /-- For a measure `μ` invariant under an additive action and a measurable density
`f` constant on the orbits, `f (g +ᵥ x) = f x`, the measure `μ.withDensity f` is invariant. -/]
theorem smulInvariantMeasure_withDensity {μ : Measure α} [SMulInvariantMeasure G α μ]
    {f : α → ℝ≥0∞} (hf : Measurable f) (hf_inv : ∀ (g : G) x, f (g • x) = f x) :
    SMulInvariantMeasure G α (μ.withDensity f) := by
  refine ⟨fun g s hs ↦ ?_⟩
  rw [withDensity_apply _ (measurable_const_smul g hs), withDensity_apply _ hs]
  simpa only [hf_inv] using (measurePreserving_smul g μ).setLIntegral_comp_preimage hs hf

end MeasureTheory
