/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Measures and cardinals

This file contains a result on the points of a set that is not null, and bounds on the number of
measures on a countably generated space.

Some constructions of sets that are not measurable go by transfinite induction along a family of
points which is not null, while the points before any given one form a null set. For Lebesgue
measure, the continuum hypothesis gives such a family indexed by the countable ordinals. This file
proves in ZFC that every set that is not null contains such a family, indexed by some well-order.

A countably generated measurable space, for instance a standard Borel space, has at most continuum
many s-finite measures. A finite measure is determined by its values on countably many sets, and an
s-finite measure is the sum of a sequence of finite measures. In particular the finite measures, the
probability measures and the σ-finite measures are at most continuum many. The space itself can have
more points: with the σ-algebra `⊥`, every type is countably generated.

## Main statements

* `MeasureTheory.exists_injective_measure_range_ne_zero_forall_measure_image_Iio_eq_zero`: a set
  that is not null contains an injective family of points, indexed by a well-order, whose range is
  not null and whose initial segments are null.
* `MeasureTheory.mk_setOf_isFiniteMeasure_le_continuum`: a countably generated space has at most
  continuum many finite measures.
* `MeasureTheory.mk_setOf_sfinite_le_continuum`: a countably generated space has at most continuum
  many s-finite measures.

## Implementation notes

The range of the family of points has the least cardinality among the subsets of the given set that
are not null, and the well-order has the least order type for this cardinality, so that each of its
initial segments has a smaller cardinality.

The statement on families of points is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/NullSetFamily.lean`, and the statement on
finite measures from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/FiniteMeasureCardinality.lean`, both in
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

section CountablyGenerated

variable {α : Type*} {mα : MeasurableSpace α} [MeasurableSpace.CountablyGenerated α]

/-- A countably generated measurable space has at most continuum many finite measures. -/
theorem mk_setOf_isFiniteMeasure_le_continuum : #{μ : Measure α | IsFiniteMeasure μ} ≤ 𝔠 := by
  obtain ⟨A, -, hA⟩ := exists_seq_measurableSet_ext (α := α)
  have hinj : Function.Injective
      fun (μ : {μ : Measure α | IsFiniteMeasure μ}) n ↦ (μ : Measure α).real (A n) := by
    intro ⟨μ, (hμ : IsFiniteMeasure μ)⟩ ⟨ν, (hν : IsFiniteMeasure ν)⟩ h
    exact Subtype.ext (hA μ ν fun n ↦ (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).1 (congrFun h n))
  simpa [mk_real] using lift_mk_le_lift_mk_of_injective hinj

/-- **The number of s-finite measures.** A countably generated measurable space has at most
continuum many s-finite measures. -/
theorem mk_setOf_sfinite_le_continuum : #{μ : Measure α | SFinite μ} ≤ 𝔠 := by
  -- every s-finite measure is the sum of a sequence of finite measures
  have hsub : {μ : Measure α | SFinite μ} ⊆
      range fun m : ℕ → {μ : Measure α | IsFiniteMeasure μ} ↦ Measure.sum fun n ↦ (m n).val :=
    fun μ (hμ : SFinite μ) ↦ ⟨fun n ↦ ⟨sfiniteSeq μ n, isFiniteMeasure_sfiniteSeq n⟩,
      sum_sfiniteSeq μ⟩
  calc #{μ : Measure α | SFinite μ}
  _ ≤ #(ℕ → {μ : Measure α | IsFiniteMeasure μ}) := (mk_le_mk_of_subset hsub).trans mk_range_le
  _ = #{μ : Measure α | IsFiniteMeasure μ} ^ ℵ₀ := by simp
  _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right mk_setOf_isFiniteMeasure_le_continuum
  _ = 𝔠 := continuum_power_aleph0

end CountablyGenerated

end MeasureTheory
