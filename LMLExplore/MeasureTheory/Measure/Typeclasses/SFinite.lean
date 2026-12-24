/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# σ-finite images

The image of a σ-finite measure by a measurable map need not be σ-finite: the image of the
counting measure of `ℤ` by a constant map is not. It is when the map generates the σ-algebra up to
null sets, as for the measurable embeddings of Mathlib's `MeasurableEmbedding.sigmaFinite_map`.

## Main statements

* `Measurable.sigmaFinite_map_of_le_eventuallyMeasurableSpace`: the image of a σ-finite measure `μ`
  by a measurable map that generates the σ-algebra up to `μ`-null sets is σ-finite.
-/

public section

open MeasureTheory Set

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}

/-- If every measurable set is equal, up to a `μ`-null set, to the preimage by the measurable map
`f` of a measurable set, then the image by `f` of the σ-finite measure `μ` is σ-finite. -/
theorem Measurable.sigmaFinite_map_of_le_eventuallyMeasurableSpace [SigmaFinite μ] {f : α → β}
    (hf : Measurable f) (hgen : mα ≤ eventuallyMeasurableSpace (mβ.comap f) (ae μ)) :
    SigmaFinite (μ.map f) := by
  -- the spanning sets of `μ` are the preimages of sets `B n`, up to null sets
  have hB (n : ℕ) : ∃ B, MeasurableSet B ∧ spanningSets μ n =ᵐ[μ] f ⁻¹' B := by
    obtain ⟨-, ⟨B, hB, rfl⟩, hn⟩ := hgen _ (measurableSet_spanningSets μ n)
    exact ⟨B, hB, hn⟩
  choose B hBm hB using hB
  have hU : ⋃ n, f ⁻¹' B n =ᵐ[μ] univ := by
    rw [← iUnion_spanningSets μ]
    exact (Filter.EventuallyEqSet.countable_iUnion hB).symm
  -- the sets `B n` and the complement of their union cover `β`
  refine Measure.sigmaFinite_of_countable ((countable_range B).insert (⋃ n, B n)ᶜ) ?_
    (by rw [sUnion_insert, sUnion_range, compl_union_self])
  rintro _ (rfl | ⟨n, rfl⟩)
  · rw [Measure.map_apply hf (MeasurableSet.iUnion hBm).compl, preimage_compl, preimage_iUnion,
      ae_eq_univ.1 hU]
    exact ENNReal.zero_lt_top
  · rw [Measure.map_apply hf (hBm n), ← measure_congr (hB n)]
    exact measure_spanningSets_lt_top μ n
