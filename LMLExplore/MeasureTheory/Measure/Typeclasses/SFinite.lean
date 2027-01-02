/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import LMLExplore.MeasureTheory.MeasurableSpace.EventuallyMeasurable

/-!
# Criteria for a measure to be σ-finite

A measure is σ-finite when it is finite on countably many sets that cover the space up to a null
set.

The image of a σ-finite measure by a measurable map need not be σ-finite: the image of the
counting measure of `ℤ` by a constant map is not. It is when the map generates the σ-algebra up to
null sets, as for the measurable embeddings of Mathlib's `MeasurableEmbedding.sigmaFinite_map`.

## Main statements

* `MeasureTheory.Measure.sigmaFinite_of_measure_compl_iUnion_eq_zero`: a measure that is finite on
  countably many sets, which cover the space up to a null set, is σ-finite.
* `Measurable.sigmaFinite_map_of_le_eventuallyMeasurableSpace`: the image of a σ-finite measure `μ`
  by a measurable map that generates the σ-algebra up to `μ`-null sets is σ-finite.
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}

/-- If a measure is finite on countably many sets, measurable or not, whose union has a null
complement, then it is σ-finite. -/
theorem MeasureTheory.Measure.sigmaFinite_of_measure_compl_iUnion_eq_zero {ι : Type*} [Countable ι]
    {A : ι → Set α} (hA : ∀ n, μ (A n) ≠ ∞) (h : μ (⋃ n, A n)ᶜ = 0) : SigmaFinite μ := by
  -- the sets `A n` and the complement of their union cover the space
  refine sigmaFinite_of_countable ((countable_range A).insert (⋃ n, A n)ᶜ) ?_
    (by rw [sUnion_insert, sUnion_range, compl_union_self])
  rintro _ (rfl | ⟨n, rfl⟩)
  · exact h.trans_lt ENNReal.zero_lt_top
  · exact (hA n).lt_top

/-- If every measurable set is equal, up to a `μ`-null set, to the preimage by the measurable map
`f` of a measurable set, then the image by `f` of the σ-finite measure `μ` is σ-finite. -/
theorem Measurable.sigmaFinite_map_of_le_eventuallyMeasurableSpace [SigmaFinite μ] {f : α → β}
    (hf : Measurable f) (hgen : mα ≤ eventuallyMeasurableSpace (mβ.comap f) (ae μ)) :
    SigmaFinite (μ.map f) := by
  -- the spanning sets of `μ` are the preimages of sets `B n`, up to null sets
  choose B hBm hB using fun n ↦ measurableSet_eventuallyMeasurableSpace_comap_iff.1
    (hgen _ (measurableSet_spanningSets μ n))
  have hU : ⋃ n, f ⁻¹' B n =ᵐ[μ] univ := by
    rw [← iUnion_spanningSets μ]
    exact (Filter.EventuallyEqSet.countable_iUnion hB).symm
  refine Measure.sigmaFinite_of_measure_compl_iUnion_eq_zero (A := B) (fun n ↦ ?_) ?_
  · rw [Measure.map_apply hf (hBm n), ← measure_congr (hB n)]
    exact (measure_spanningSets_lt_top μ n).ne
  · rw [Measure.map_apply hf (MeasurableSet.iUnion hBm).compl, preimage_compl, preimage_iUnion,
      ae_eq_univ.1 hU]
