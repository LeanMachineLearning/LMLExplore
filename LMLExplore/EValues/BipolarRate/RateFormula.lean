/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
import LMLExplore.EValues.BipolarRate.Design.Growth
import LMLExplore.EValues.BipolarRate.Design.Saturation.Attainment
import LMLExplore.EValues.BipolarRate.MeasurableEmbedding
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# The bipolar rate is a relative entropy to the i.i.d. saturation

Let `Q₁` be a probability measure on an arbitrary measurable space and `S₁` a null of measures of
mass at most one. The bipolar rate `d = bipolarRate Q₁ S₁` is the smallest value of the relative
entropy `klIntegral Q₁ R` over the members `R` of the i.i.d. saturation of `S₁`, and it is attained
[EVR26, Note 58]: `d = klInf Q₁ (iidSaturation S₁)`. For the empty null, the saturation is `{0}` and
both sides are `⊤`.

The relative entropy `klInf Q₁ S₁` to the null itself is at least `d`, and equal to it exactly when
no member of the saturation is closer to `Q₁` than the null.

## Main statements

* `ProbabilityTheory.exists_mem_iidSaturation_klIntegral_eq_bipolarRate`: the bipolar rate is
  attained in the i.i.d. saturation.
* `ProbabilityTheory.bipolarRate_eq_klInf_iidSaturation`: `d = klInf Q₁ (iidSaturation S₁)`.
* `ProbabilityTheory.bipolarRate_eq_klInf_iff_forall_mem_iidSaturation`: `d = klInf Q₁ S₁` exactly
  when `klInf Q₁ S₁ ≤ klIntegral Q₁ R` for every member `R` of the i.i.d. saturation.

## Implementation notes

For a null of probability measures, this is the attainment of the growth of the designs in the
design saturation, for one source and the weight `1`. A null of measures of mass at most one is the
set of the restrictions of a null of probability measures on a space with one more point
(`ProbabilityTheory.exists_isProbabilityMeasure_image_comap_some_eq`).

The statements are adapted from `EValuesResearch/Results/SingleLetterRate/Attainment.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 2.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- For a null of probability measures, some member of the i.i.d. saturation is at relative entropy
at most the bipolar rate. -/
private lemma exists_mem_iidSaturation_klIntegral_le_of_isProbabilityMeasure (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    ∃ R ∈ iidSaturation S₁, klIntegral Q₁ R ≤ bipolarRate Q₁ S₁ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_mem_iidSaturation ∅, by simp [bipolarRate_empty]⟩
  have hΛ : ∀ ν ∈ (fun P (_ : Unit) ↦ P) '' S₁, ∀ a, IsProbabilityMeasure (ν a) :=
    forall_mem_image.2 fun P hP _ ↦ hS₁ P hP
  obtain ⟨S, hS, hSx⟩ := exists_mem_designSaturation_sum_mul_klIntegral_eq_designGrowth
    (fun _ : Unit ↦ Q₁) hΛ (hne.image _) 1
  refine ⟨S (), by simpa [mem_designSaturation_iff_of_unique, image_image] using hS, ?_⟩
  have h := hSx.trans_le (designGrowth_le_designRate_of_sum_eq_one (by simp))
  rw [designRate_unique _ fun ν hν a ↦ (hΛ ν hν a).measure_univ.le] at h
  simpa [image_image] using h

/-- **The bipolar rate is attained in the i.i.d. saturation** [EVR26, Note 58, Theorem 1]. For a
probability measure `Q₁` on an arbitrary measurable space and a null `S₁` of measures of mass at
most one, some member `R` of the i.i.d. saturation of `S₁` satisfies
`klIntegral Q₁ R = bipolarRate Q₁ S₁`. -/
theorem exists_mem_iidSaturation_klIntegral_eq_bipolarRate (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) :
    ∃ R ∈ iidSaturation S₁, klIntegral Q₁ R = bipolarRate Q₁ S₁ := by
  suffices h : ∃ R ∈ iidSaturation S₁, klIntegral Q₁ R ≤ bipolarRate Q₁ S₁ by
    obtain ⟨R, hR, hle⟩ := h
    exact ⟨R, hR, hle.antisymm (bipolarRate_le_klIntegral_of_mem_iidSaturation Q₁ hS₁ hR)⟩
  -- complete the masses of the null with one more point
  obtain ⟨T, hT, rfl⟩ := exists_isProbabilityMeasure_image_comap_some_eq hS₁
  have hsome := Option.measurableEmbedding_some (X := 𝓧)
  have : IsProbabilityMeasure (Q₁.map some) :=
    ⟨by rw [hsome.map_apply, preimage_univ, measure_univ]⟩
  obtain ⟨R, hR, hle⟩ := exists_mem_iidSaturation_klIntegral_le_of_isProbabilityMeasure
    (Q₁.map some) hT
  have := (mem_iidSaturation_iff.1 hR).1
  have := (mem_iidSaturation_iff.1 (hsome.comap_mem_iidSaturation hR)).1
  refine ⟨R.comap some, hsome.comap_mem_iidSaturation hR, ?_⟩
  rw [← hsome.bipolarRate_map_left]
  refine le_of_eq_of_le ?_ hle
  rw [← klIntegral_map_of_le_comap hsome.measurable hsome.comap_eq.ge, hsome.map_comap]
  exact klIntegral_restrict_right (by rw [hsome.map_apply]; simp [preimage_eq_empty])

/-- **A formula for the bipolar rate** [EVR26, Note 58, Theorem 1]. For a probability measure `Q₁`
on an arbitrary measurable space and a null `S₁` of measures of mass at most one, the bipolar rate
is the smallest relative entropy from `Q₁` to the i.i.d. saturation of `S₁`. -/
theorem bipolarRate_eq_klInf_iidSaturation (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) : bipolarRate Q₁ S₁ = klInf Q₁ (iidSaturation S₁) := by
  obtain ⟨R, hR, h⟩ := exists_mem_iidSaturation_klIntegral_eq_bipolarRate Q₁ hS₁
  exact (bipolarRate_le_klInf_iidSaturation Q₁ hS₁).antisymm (h ▸ klInf_le_klIntegral hR)

/-- For a probability measure `Q₁` and a null `S₁` of measures of mass at most one, the bipolar rate
is the smallest relative entropy from `Q₁` to `S₁` exactly when no member of the i.i.d. saturation
of `S₁` is at smaller relative entropy. -/
theorem bipolarRate_eq_klInf_iff_forall_mem_iidSaturation (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) :
    bipolarRate Q₁ S₁ = klInf Q₁ S₁ ↔ ∀ R ∈ iidSaturation S₁, klInf Q₁ S₁ ≤ klIntegral Q₁ R := by
  have hsub : S₁ ⊆ iidSaturation S₁ :=
    subset_iidSaturation fun P hP ↦ ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  rw [bipolarRate_eq_klInf_iidSaturation Q₁ hS₁, ← le_klInf_iff]
  exact ⟨Eq.ge, (klInf_anti hsub).antisymm⟩

end ProbabilityTheory
