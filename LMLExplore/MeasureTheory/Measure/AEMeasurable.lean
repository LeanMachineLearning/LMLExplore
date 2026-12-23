/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Images of restricted measures under almost everywhere measurable maps

Mathlib's `MeasureTheory.Measure.restrict_map_of_aemeasurable` restricts the image of a measure.
This file is about the image of a restricted measure.

## Main statements

* `MeasureTheory.Measure.map_restrict_apply_of_aemeasurable`: the image of `μ.restrict s` under `f`
  gives the mass `μ (f ⁻¹' t ∩ s)` to a measurable set `t`, for `f` almost everywhere measurable
  for `μ.restrict s`.
-/

public section

namespace MeasureTheory.Measure

variable {α β : Type*} {mα : MeasurableSpace α} [MeasurableSpace β] {μ : Measure α}

/-- The image of the restriction of `μ` to a set `s` under a map `f` that is almost everywhere
measurable for this restriction gives the mass `μ (f ⁻¹' t ∩ s)` to every measurable set `t`. The
set `s` need not be measurable. -/
theorem map_restrict_apply_of_aemeasurable {s : Set α} {f : α → β}
    (hf : AEMeasurable f (μ.restrict s)) {t : Set β} (ht : MeasurableSet t) :
    (μ.restrict s).map f t = μ (f ⁻¹' t ∩ s) := by
  rw [map_apply_of_aemeasurable hf ht, restrict_apply₀ (hf.nullMeasurableSet_preimage ht)]

end MeasureTheory.Measure
