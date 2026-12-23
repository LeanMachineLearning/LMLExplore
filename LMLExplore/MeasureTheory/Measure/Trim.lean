/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Restriction of a measure to a sub-σ-algebra

The restriction `μ.trim hm` of a measure to a sub-σ-algebra `m` has the mass of `μ`, so that it is
finite, or a probability measure, exactly when `μ` is, and the null sets of `μ` in `m`. Two measures
with the same restriction to `m` have the same integrals of `m`-measurable functions.

## Main statements

* `MeasureTheory.isFiniteMeasure_trim_iff`: `μ.trim hm` is finite exactly when `μ` is.
* `MeasureTheory.isProbabilityMeasure_trim_iff`: `μ.trim hm` is a probability measure exactly when
  `μ` is.
* `MeasureTheory.ae_trim_iff`: a property that defines an `m`-measurable set holds almost
  everywhere for `μ.trim hm` exactly when it does for `μ`.
* `MeasureTheory.ae_iff_of_trim_eq`: a property that defines an `m`-measurable set holds almost
  everywhere for `μ` exactly when it does for `ν`, if `μ` and `ν` have the same restriction to `m`.
* `MeasureTheory.lintegral_eq_of_trim_eq`, `MeasureTheory.setLIntegral_eq_of_trim_eq`: under the
  same condition, an `m`-measurable function has the same integral for `μ` and for `ν`, over the
  whole space and over an `m`-measurable set.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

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

/-- If two measures have the same restriction to the sub-σ-algebra `m`, a property `p` for which
`{ω | p ω}` belongs to `m` holds almost everywhere for one exactly when it does for the other. -/
theorem ae_iff_of_trim_eq {hm : m ≤ mΩ} (h : μ.trim hm = ν.trim hm) {p : Ω → Prop}
    (hp : MeasurableSet[m] {ω | p ω}) : (∀ᵐ ω ∂μ, p ω) ↔ ∀ᵐ ω ∂ν, p ω := by
  rw [← ae_trim_iff hm hp, h, ae_trim_iff hm hp]

/-- If two measures have the same restriction to the sub-σ-algebra `m`, an `m`-measurable function
has the same integral for both. -/
theorem lintegral_eq_of_trim_eq {hm : m ≤ mΩ} (h : μ.trim hm = ν.trim hm) {f : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) : ∫⁻ ω, f ω ∂μ = ∫⁻ ω, f ω ∂ν := by
  rw [← lintegral_trim hm hf, h, lintegral_trim hm hf]

/-- If two measures have the same restriction to the sub-σ-algebra `m`, an `m`-measurable function
has the same integral over an `m`-measurable set for both. -/
theorem setLIntegral_eq_of_trim_eq {hm : m ≤ mΩ} (h : μ.trim hm = ν.trim hm) {f : Ω → ℝ≥0∞}
    (hf : Measurable[m] f) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, f ω ∂μ = ∫⁻ ω in s, f ω ∂ν := by
  rw [← setLIntegral_trim hm hf hs, h, setLIntegral_trim hm hf hs]

end MeasureTheory
