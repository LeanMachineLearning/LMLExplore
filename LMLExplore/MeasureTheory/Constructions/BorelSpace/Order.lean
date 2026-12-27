/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Real
import LMLExplore.MeasureTheory.OuterMeasure.Basic

/-!
# Measurability of semicontinuous and monotone functions on a set, and masses of intervals

A function `f` that is upper semicontinuous on a set `s` is measurable along every measurable map
`g` with values in `s`: `f ∘ g` is measurable. This extends `UpperSemicontinuous.measurable` from
the whole space to a set, through the restriction of `f` to `s`.

A function that is monotone, or antitone, on a measurable set, and equal to a measurable function
outside of this set, is measurable. This extends `Monotone.measurable` and `Antitone.measurable`
from the whole space to a set.

The lower tail `x ↦ μ (Iic x)` of a measure on a linear order is monotone, hence measurable. The
mass `x ↦ μ (a, x]`, if it is finite, is a monotone real function, and the points `x > a` with
`μ (a, x] = 0` form a null set.

## Main statements

* `UpperSemicontinuousOn.measurable_comp`: if `f` is upper semicontinuous on `s` and `g` is a
  measurable map with values in `s`, then `f ∘ g` is measurable.
* `MonotoneOn.measurable_of_eqOn_compl`, `AntitoneOn.measurable_of_eqOn_compl`: a function that is
  monotone, or antitone, on a measurable set `s`, and equal to a measurable function on `sᶜ`, is
  measurable.
* `MeasureTheory.measurable_measure_Iic`: `x ↦ μ (Iic x)` is measurable, for every measure `μ` on a
  linear order with an order-closed topology whose open sets are measurable.
* `MeasureTheory.monotone_measureReal_Ioc`: `x ↦ μ.real (Ioc a x)` is monotone, if `μ (Ioc a x)` is
  finite for every `x`.
* `MeasureTheory.ae_restrict_Ioi_measure_Ioc_ne_zero`: `μ (a, x] ≠ 0` for `μ`-almost every `x > a`.

## Implementation notes

The measurability of functions that are monotone on a set is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Constructions/BorelSpace/Order.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open scoped ENNReal

variable {α δ γ : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [LinearOrder δ] [TopologicalSpace δ] [OrderTopology δ] [SecondCountableTopology δ]
  [MeasurableSpace δ] [BorelSpace δ] {mγ : MeasurableSpace γ}

/-- A function upper semicontinuous on a set `s` is measurable along every measurable map with
values in `s`. -/
theorem UpperSemicontinuousOn.measurable_comp {f : α → δ} {s : Set α}
    (hf : UpperSemicontinuousOn f s) {g : γ → α} (hg : Measurable g) (hgs : ∀ x, g x ∈ s) :
    Measurable (f ∘ g) :=
  (upperSemicontinuousOn_iff_restrict.2 hf).measurable.comp (hg.subtype_mk (h := hgs))

section MonotoneOn

variable [LinearOrder α] [OrderClosedTopology α] {f g : α → δ} {s : Set α}

/-- A function that is monotone on a measurable set `s`, and equal to a measurable function outside
of `s`, is measurable. -/
theorem MonotoneOn.measurable_of_eqOn_compl (hf : MonotoneOn f s) (hs : MeasurableSet s)
    (hg : Measurable g) (hfg : Set.EqOn f g sᶜ) : Measurable f := by
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · -- `s.domRestrict f` unfolds to `fun x : s ↦ f x`
    exact (Set.monotoneOn_iff_monotone.1 hf).measurable
  · rw [Set.domRestrict_eq_domRestrict_iff.2 hfg]
    exact hg.comp measurable_subtypeVal

/-- A function that is antitone on a measurable set `s`, and equal to a measurable function outside
of `s`, is measurable. -/
theorem AntitoneOn.measurable_of_eqOn_compl (hf : AntitoneOn f s) (hs : MeasurableSet s)
    (hg : Measurable g) (hfg : Set.EqOn f g sᶜ) : Measurable f :=
  -- `δᵒᵈ` has the measurable sets of `δ`, so this is the statement for `toDual ∘ f`
  MonotoneOn.measurable_of_eqOn_compl (δ := δᵒᵈ) hf.dual_right hs hg hfg

end MonotoneOn

namespace MeasureTheory

/-- The lower tail `x ↦ μ (Iic x)` is measurable, for every measure `μ` on a linear order with an
order-closed topology whose open sets are measurable. -/
theorem measurable_measure_Iic {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] (μ : Measure β) :
    Measurable fun x ↦ μ (Set.Iic x) :=
  Monotone.measurable fun _ _ h ↦ measure_mono (Set.Iic_subset_Iic.2 h)

/-- If the masses `μ (a, x]` are finite, then the real mass `x ↦ μ.real (Ioc a x)` is monotone. -/
theorem monotone_measureReal_Ioc {α : Type*} [Preorder α] [MeasurableSpace α] {μ : Measure α}
    {a : α} (hμ : ∀ x, μ (Set.Ioc a x) ≠ ∞) : Monotone fun x ↦ μ.real (Set.Ioc a x) :=
  fun _ y hxy ↦ measureReal_mono (Set.Ioc_subset_Ioc_right hxy) (hμ y)

/-- For a measure `μ` on a linear order, `μ`-almost every `x > a` satisfies `μ (a, x] ≠ 0`. -/
lemma ae_restrict_Ioi_measure_Ioc_ne_zero {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) (a : α) : ∀ᵐ x ∂(μ.restrict (Set.Ioi a)), μ (Set.Ioc a x) ≠ 0 := by
  rw [ae_iff]
  refine measure_null_of_forall_measure_Iic_eq_zero fun x hx ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
  simpa using hx

end MeasureTheory
