/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.MeasureTheory.Constructions.Pi

/-!
# The i.i.d. saturation and the bipolar rate along a measurable embedding

Let `φ : 𝓧 → 𝓨` be a measurable embedding and `S` a null on `𝓨`, any set of measures. A measure on
`𝓧` is seen by the e-variables for the `n`-sample null of `S`, through its image by `φ`, as it is
seen by those for the `n`-sample null of the restrictions `P.comap φ`, `P ∈ S`: an e-variable for
the restrictions, extended by `0` to the samples with an observation outside the range of `φ`, is an
e-variable for `S`. So the i.i.d. saturation of the restrictions is made of the measures `R` whose
image `R.map φ` is in the i.i.d. saturation of `S`, and the growth of `n` observations and the
bipolar rate of `Q.map φ` against `S` are those of `Q` against the restrictions.

The restrictions of the members of the image `mapNull φ S` of a null `S` on `𝓧` are the members of
`S` (`MeasurableEmbedding.image_comap_mapNull`), so the saturation and the rate do not change when
the measures and the null are pushed forward along `φ`.

## Main statements

* `MeasurableEmbedding.map_mem_iidSaturation_iff`: `R.map φ` is in the i.i.d. saturation of `S`
  exactly when `R` is in that of the restrictions of the members of `S`.
* `MeasurableEmbedding.comap_mem_iidSaturation`: the restriction of a member of the i.i.d.
  saturation of `S` is in the i.i.d. saturation of the restrictions.
* `MeasurableEmbedding.map_mem_iidSaturation_mapNull_iff`: `R.map φ` is in the i.i.d. saturation of
  the image of a null `S` exactly when `R` is in that of `S`.
* `MeasurableEmbedding.maxLogGrowth_map_left`, `MeasurableEmbedding.bipolarRate_map_left`: the
  growth of `n` observations and the bipolar rate of `Q.map φ` against `S` are those of `Q` against
  the restrictions.
* `MeasurableEmbedding.bipolarRate_map_eq`: the bipolar rate does not change when the alternative
  and the null are pushed forward along `φ`.

## Implementation notes

There is no hypothesis on the masses of the measures: the product `Measure.pi` commutes with
restrictions and images along measurable embeddings for all measures, σ-finite or not
(`MeasureTheory.Measure.pi_comap_piMap`, `MeasureTheory.Measure.pi_map_piMap`). The statements for
one observation are next to the notions that they are about:
`ProbabilityTheory.IsEVar.comp_measurableEmbedding`, `ProbabilityTheory.IsEVar.extend_zero`,
`MeasurableEmbedding.map_mem_effectiveSet_iff` and `MeasurableEmbedding.maxEPower_map_left`.

The statements and proofs are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/MeasurableEmbedding.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the measures are finite.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasurableEmbedding

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨} {φ : 𝓧 → 𝓨}

/-- **The i.i.d. saturation along a measurable embedding.** For a measurable embedding `φ`, the
image `R.map φ` of a measure `R` is in the i.i.d. saturation of a null `S` exactly when `R` is in
the i.i.d. saturation of the restrictions `P.comap φ` of the members `P` of `S`. -/
theorem map_mem_iidSaturation_iff (hφ : MeasurableEmbedding φ) {R : Measure 𝓧}
    {S : Set (Measure 𝓨)} :
    R.map φ ∈ iidSaturation S ↔ R ∈ iidSaturation (Measure.comap φ '' S) := by
  have h_fin : IsFiniteMeasure (R.map φ) ↔ IsFiniteMeasure R := by
    simp only [isFiniteMeasure_iff, hφ.map_apply, preimage_univ]
  have h_pi (n : ℕ) : (Measure.pi fun _ : Fin n ↦ R.map φ) ∈ effectiveSet (sampleNull S n) ↔
      (Measure.pi fun _ : Fin n ↦ R) ∈ effectiveSet (sampleNull (Measure.comap φ '' S) n) := by
    rw [← Measure.pi_map_piMap _ fun _ ↦ hφ, hφ.sampleNull_image_comap,
      (measurableEmbedding_piMap fun _ ↦ hφ).map_mem_effectiveSet_iff]
  simp_rw [mem_iidSaturation_iff, h_fin, h_pi]

/-- For a measurable embedding `φ`, the restriction `R.comap φ` of a member `R` of the i.i.d.
saturation of a null `S` is in the i.i.d. saturation of the restrictions `P.comap φ` of the members
`P` of `S`. -/
theorem comap_mem_iidSaturation (hφ : MeasurableEmbedding φ) {R : Measure 𝓨} {S : Set (Measure 𝓨)}
    (hR : R ∈ iidSaturation S) : R.comap φ ∈ iidSaturation (Measure.comap φ '' S) :=
  hφ.map_mem_iidSaturation_iff.1
    (mem_iidSaturation_of_le hR ((hφ.map_comap R).trans_le Measure.restrict_le_self))

/-- For a measurable embedding `φ`, the image `R.map φ` of a measure `R` is in the i.i.d. saturation
of the image of a null `S` by `φ` exactly when `R` is in the i.i.d. saturation of `S`. -/
theorem map_mem_iidSaturation_mapNull_iff (hφ : MeasurableEmbedding φ) {R : Measure 𝓧}
    {S : Set (Measure 𝓧)} : R.map φ ∈ iidSaturation (mapNull φ S) ↔ R ∈ iidSaturation S := by
  rw [hφ.map_mem_iidSaturation_iff, hφ.image_comap_mapNull]

/-- For a measurable embedding `φ`, the maximal expected logarithm under the image `Q.map φ` of an
`n`-sample e-variable for a null `S` is that under `Q` of an `n`-sample e-variable for the
restrictions `P.comap φ` of the members `P` of `S`. -/
theorem maxLogGrowth_map_left (hφ : MeasurableEmbedding φ) (Q : Measure 𝓧) (S : Set (Measure 𝓨))
    (n : ℕ) : maxLogGrowth (Q.map φ) S n = maxLogGrowth Q (Measure.comap φ '' S) n := by
  rw [maxLogGrowth_def, maxLogGrowth_def, ← Measure.pi_map_piMap _ fun _ ↦ hφ,
    hφ.sampleNull_image_comap, (measurableEmbedding_piMap fun _ ↦ hφ).maxEPower_map_left]

/-- **The bipolar rate of a measure carried by the range of a measurable embedding** `φ` against a
null `S` is the rate against the restrictions `P.comap φ` of the members `P` of `S` to this
range. -/
theorem bipolarRate_map_left (hφ : MeasurableEmbedding φ) (Q : Measure 𝓧) (S : Set (Measure 𝓨)) :
    bipolarRate (Q.map φ) S = bipolarRate Q (Measure.comap φ '' S) := by
  simp_rw [bipolarRate_def, hφ.maxLogGrowth_map_left]

/-- **The bipolar rate does not change along a measurable embedding** of the observations. -/
theorem bipolarRate_map_eq (hφ : MeasurableEmbedding φ) (Q : Measure 𝓧) (S : Set (Measure 𝓧)) :
    bipolarRate (Q.map φ) (mapNull φ S) = bipolarRate Q S := by
  rw [hφ.bipolarRate_map_left, hφ.image_comap_mapNull]

end MeasurableEmbedding
