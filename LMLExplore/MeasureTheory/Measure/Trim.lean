/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Restriction of a measure to a sub-σ-algebra

The restriction `μ.trim hm` of a measure to a sub-σ-algebra `m` has the mass of `μ`, so that it is
finite, or a probability measure, exactly when `μ` is, and the null sets of `μ` in `m`.

## Main statements

* `MeasureTheory.isFiniteMeasure_trim_iff`: `μ.trim hm` is finite exactly when `μ` is.
* `MeasureTheory.isProbabilityMeasure_trim_iff`: `μ.trim hm` is a probability measure exactly when
  `μ` is.
* `MeasureTheory.ae_trim_iff`: a property that defines an `m`-measurable set holds almost
  everywhere for `μ.trim hm` exactly when it does for `μ`.
-/

public section

open Set

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The restriction of a measure to a sub-σ-algebra is finite exactly when the measure is. -/
@[simp]
theorem isFiniteMeasure_trim_iff (hm : m ≤ mΩ) :
    IsFiniteMeasure (μ.trim hm) ↔ IsFiniteMeasure μ := by
  rw [isFiniteMeasure_iff, isFiniteMeasure_iff, trim_measurableSet_eq hm .univ]

/-- The restriction of a measure to a sub-σ-algebra is a probability measure exactly when the
measure is. -/
@[simp]
theorem isProbabilityMeasure_trim_iff (hm : m ≤ mΩ) :
    IsProbabilityMeasure (μ.trim hm) ↔ IsProbabilityMeasure μ := by
  rw [isProbabilityMeasure_iff, isProbabilityMeasure_iff, trim_measurableSet_eq hm .univ]

/-- A property `p` for which `{ω | p ω}` belongs to the sub-σ-algebra `m` holds almost everywhere
for the restriction of a measure to `m` exactly when it does for the measure. -/
theorem ae_trim_iff (hm : m ≤ mΩ) {p : Ω → Prop} (hp : MeasurableSet[m] {ω | p ω}) :
    (∀ᵐ ω ∂μ.trim hm, p ω) ↔ ∀ᵐ ω ∂μ, p ω := by
  rw [ae_iff, ae_iff, ← compl_ofPred, trim_measurableSet_eq hm hp.compl]

end MeasureTheory
