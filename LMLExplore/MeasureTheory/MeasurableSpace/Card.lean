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

/-!
# The number of s-finite measures on a countably generated space

A countably generated measurable space, for instance a standard Borel space, has at most continuum
many s-finite measures. A finite measure is determined by its values on countably many sets, and an
s-finite measure is the sum of a sequence of finite measures.

In particular the finite measures, the probability measures and the σ-finite measures are at most
continuum many. The space itself can have more points: with the σ-algebra `⊥`, every type is
countably generated.

## Main statements

* `MeasureTheory.mk_setOf_isFiniteMeasure_le_continuum`: the bound for the finite measures.
* `MeasureTheory.mk_setOf_sFinite_le_continuum`: the bound for the s-finite measures.

## Implementation notes

The statement on finite measures is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/FiniteMeasureCardinality.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Cardinal Set
open scoped Cardinal

namespace MeasureTheory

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
theorem mk_setOf_sFinite_le_continuum : #{μ : Measure α | SFinite μ} ≤ 𝔠 := by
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

end MeasureTheory
