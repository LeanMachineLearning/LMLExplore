/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Measures and cardinals

Some constructions of sets that are not measurable go by transfinite induction along a family of
points which is not null, while the points before any given one form a null set. For Lebesgue
measure, the continuum hypothesis gives such a family indexed by the countable ordinals. This file
proves in ZFC that every set that is not null contains such a family, indexed by some well-order.

## Main statements

* `MeasureTheory.exists_injective_measure_range_ne_zero_forall_measure_image_Iio_eq_zero`: a set
  that is not null contains an injective family of points, indexed by a well-order, whose range is
  not null and whose initial segments are null.

## Implementation notes

The range of the family has the least cardinality among the subsets of the given set that are not
null, and the well-order has the least order type for this cardinality, so that each of its initial
segments has a smaller cardinality.

Adapted from `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/NullSetFamily.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Cardinal Function Set

universe u

namespace MeasureTheory

/-- **A well-ordered family that is not null, with null initial segments.** For a measure `μ` and a
set `s` with `μ s ≠ 0`, measurable or not, there is an injective family `x` of points of `s`,
indexed by a well-order, whose range is not null, while its initial segments `x '' Iio a` are null.

For a nonzero measure, `s` can be the whole space. When `μ s` is finite, so is the measure of the
range. When `μ` has value zero on singletons, the segments `x '' Iic a` are null too
(`MeasureTheory.insert_ae_eq_self`). -/
theorem exists_injective_measure_range_ne_zero_forall_measure_image_Iio_eq_zero {X : Type u}
    {mX : MeasurableSpace X} {μ : Measure X} {s : Set X} (hs : μ s ≠ 0) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (x : A → X), Injective x ∧
      range x ⊆ s ∧ μ (range x) ≠ 0 ∧ ∀ a, μ (x '' Iio a) = 0 := by
  obtain ⟨t, ht⟩ := exists_minimalFor_of_wellFoundedLT (fun t ↦ t ⊆ s ∧ μ t ≠ 0) (fun t ↦ #t)
    ⟨s, subset_rfl, hs⟩
  obtain ⟨_, _, h_ord⟩ := exists_ord_eq_type_lt t
  refine ⟨t, ‹_›, ‹_›, (↑), Subtype.val_injective, by simpa using ht.prop.1,
    by simpa using ht.prop.2, fun a ↦ ?_⟩
  by_contra h
  refine ht.not_prop_of_lt ?_ ⟨(Subtype.coe_image_subset t _).trans ht.prop.1, h⟩
  simpa only [mk_image_eq Subtype.val_injective] using mk_Iio_lt a h_ord

end MeasureTheory
