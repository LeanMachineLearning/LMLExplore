/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Borel images and preimages of analytic sets

Mathlib proves that the image of an analytic set (`MeasureTheory.AnalyticSet`) under a continuous
map is analytic, and that its preimage under a continuous map from a Polish space into a Hausdorff
space is analytic. This file gives the versions for Borel maps.

## Main statements

* `MeasureTheory.AnalyticSet.image_of_measurable`: the image of an analytic set under a Borel map
  into a second-countable space is analytic.
* `MeasureTheory.AnalyticSet.preimage_of_measurable`: the preimage of an analytic set under a Borel
  map from a Polish space into a space where equality is a measurable relation (`MeasurableEq`) is
  analytic.

## Implementation notes

This file is adapted from `ForLMLExplore/MeasureTheory/Constructions/Polish/SemiAnalytic.lean` in
the formalization of E. Clerico, *On the optimality of coin-betting for mean estimation*, in the
paper project `RemyDegenne/Clerico2025Optimality`, at commit
`adeeeff5ab6867d52212768a32732f391a2a4992` (Apache 2.0).
-/

public section

open Set

namespace MeasureTheory

variable {α γ : Type*} [TopologicalSpace α] [TopologicalSpace γ]

/-- The image of an analytic set under a Borel map into a second-countable space is analytic. -/
lemma AnalyticSet.image_of_measurable [MeasurableSpace α] [BorelSpace α]
    [MeasurableSpace γ] [OpensMeasurableSpace γ] [SecondCountableTopology γ] {s : Set α}
    (hs : AnalyticSet s) {g : α → γ} (hg : Measurable g) : AnalyticSet (g '' s) := by
  obtain ⟨δ, _, _, h, hh, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  borelize δ
  rw [← range_comp, ← image_univ]
  exact MeasurableSet.univ.analyticSet_image (hg.comp hh.measurable)

/-- The preimage of an analytic set under a Borel map from a Polish space is analytic, when the
equality of points of the codomain is a measurable relation (for instance in a second-countable
Hausdorff space). -/
lemma AnalyticSet.preimage_of_measurable [PolishSpace γ] [MeasurableSpace γ] [BorelSpace γ]
    [MeasurableSpace α] [BorelSpace α] [MeasurableEq α] {s : Set α} (hs : AnalyticSet s)
    {g : γ → α} (hg : Measurable g) : AnalyticSet (g ⁻¹' s) := by
  obtain ⟨δ, _, _, h, hh, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  borelize δ
  have hE : MeasurableSet {p : γ × δ | g p.1 = h p.2} :=
    measurableSet_eq_fun (hg.comp measurable_fst) (hh.measurable.comp measurable_snd)
  convert hE.analyticSet_image measurable_fst using 1
  ext z
  simp [eq_comm]

end MeasureTheory
