/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Saturation
public import LMLExplore.MeasureTheory.Measure.AddContent.Ultrafilter
import LMLExplore.EValues.BipolarRate.Design.Growth
import LMLExplore.EValues.BipolarRate.Design.Saturation.Attainment
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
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

* `ProbabilityTheory.exists_ultrafilter_pi_le_and_klIntegral_le_bipolarRate`: for a nonempty null of
  measures of mass at most one, a measure at relative entropy at most `d` whose powers are all below
  limits of the powers of the members of the null, along one ultrafilter.
* `ProbabilityTheory.exists_mem_iidSaturation_klIntegral_eq_bipolarRate`: the bipolar rate is
  attained in the i.i.d. saturation.
* `ProbabilityTheory.bipolarRate_eq_klInf_iidSaturation`: `d = klInf Q₁ (iidSaturation S₁)`.
* `ProbabilityTheory.bipolarRate_eq_klInf_iff_forall_mem_iidSaturation`: `d = klInf Q₁ S₁` exactly
  when `klInf Q₁ S₁ ≤ klIntegral Q₁ R` for every member `R` of the i.i.d. saturation.

## Implementation notes

For a null of probability measures, the minimizer comes from the growth of the designs with one
source (`ProbabilityTheory.exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le`), which at the
weight `1` is at most the bipolar rate. A null of measures of mass at most one is the set of the
restrictions of a null of probability measures on a space with one more point
(`ProbabilityTheory.exists_isProbabilityMeasure_image_comap_some_eq`).

The statements are adapted from `EValuesResearch/Results/SingleLetterRate/Attainment.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Sections 2 and 5.
-/

public section

open Filter MeasureTheory Set

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- For a null of probability measures, the ultrafilter and the measure of
`ProbabilityTheory.exists_ultrafilter_pi_le_and_klIntegral_le_bipolarRate`. -/
private lemma exists_ultrafilter_pi_le_and_klIntegral_le_of_isProbabilityMeasure (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hne : S₁.Nonempty) :
    ∃ (𝓥 : Ultrafilter (Measure 𝓧)) (R : Measure 𝓧), S₁ ∈ 𝓥 ∧ R univ ≤ 1 ∧
      (∀ n s, MeasurableSet s → Measure.pi (fun _ : Fin n ↦ R) s ≤
        ultrafilterContent 𝓥 (fun P ↦ Measure.pi fun _ : Fin n ↦ P) s) ∧
      klIntegral Q₁ R ≤ bipolarRate Q₁ S₁ := by
  rcases eq_or_ne (bipolarRate Q₁ S₁) ⊤ with hd | hd
  · -- an infinite rate: the limit along the principal ultrafilter of a member of the null
    obtain ⟨P, hP⟩ := hne
    exact ⟨pure P, P, Ultrafilter.mem_pure.2 hP, (hS₁ P hP).measure_univ.le, fun n s _ ↦ by simp,
      hd ▸ le_top⟩
  -- the growth of the designs with one source, of weight `1`, is at most the bipolar rate
  have hΛ : ∀ ν ∈ (fun P (_ : Unit) ↦ P) '' S₁, ∀ a, IsProbabilityMeasure (ν a) :=
    forall_mem_image.2 fun P hP _ ↦ hS₁ P hP
  have hle : designGrowth (fun _ : Unit ↦ Q₁) ((fun P _ ↦ P) '' S₁) 1 ≤ bipolarRate Q₁ S₁ := by
    simpa [image_image] using designGrowth_le_mul_bipolarRate_of_forall_ne
      (μ := fun _ : Unit ↦ Q₁) (a := ()) (fun ν hν ↦ (hΛ ν hν ()).measure_univ.le)
      (hne.image _) (by simp) 1
  obtain ⟨𝓥, S, h𝓥, hS1, hSn, hS⟩ := exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le
    (fun _ : Unit ↦ Q₁) hΛ (ne_top_of_le_ne_top hd hle)
  refine ⟨𝓥.map fun ν ↦ ν (), S (), ?_, hS1 (), fun n s hs ↦ ?_, by simpa using hS.trans hle⟩
  · exact Ultrafilter.mem_map.2 (mem_of_superset h𝓥 (image_subset_iff.2 fun P hP ↦ hP))
  -- the tables of a design with one source are the samples of its observations
  have h (ν : Unit → Measure 𝓧) :=
    (measurePreserving_designLaw_unique ν fun _ ↦ n).measure_preimage hs.nullMeasurableSet
  rw [← h S, ultrafilterContent_map]
  refine (hSn _ _ ((MeasurableEquiv.measurable _) hs)).trans_eq ?_
  simp_rw [ultrafilterContent_apply, h]

/-- **The bipolar rate in the limit of one ultrafilter** [EVR26, Note 58, Section 5]. For a
probability measure `Q₁` and a nonempty null `S₁` of measures of mass at most one, there are an
ultrafilter on the measures that contains `S₁`, and a measure `R` of mass at most one with
`klIntegral Q₁ R ≤ bipolarRate Q₁ S₁`, such that for every `n` the law `R ^ n` is below the limit of
the laws `P ^ n` along the ultrafilter, on the measurable sets. -/
theorem exists_ultrafilter_pi_le_and_klIntegral_le_bipolarRate (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hne : S₁.Nonempty) :
    ∃ (𝓥 : Ultrafilter (Measure 𝓧)) (R : Measure 𝓧), S₁ ∈ 𝓥 ∧ R univ ≤ 1 ∧
      (∀ n s, MeasurableSet s → Measure.pi (fun _ : Fin n ↦ R) s ≤
        ultrafilterContent 𝓥 (fun P ↦ Measure.pi fun _ : Fin n ↦ P) s) ∧
      klIntegral Q₁ R ≤ bipolarRate Q₁ S₁ := by
  -- complete the masses of the null with one more point
  obtain ⟨T, hT, rfl⟩ := exists_isProbabilityMeasure_image_comap_some_eq hS₁
  have hsome := Option.measurableEmbedding_some (X := 𝓧)
  obtain ⟨𝓥, R, h𝓥, hR1, hRn, hR⟩ :=
    exists_ultrafilter_pi_le_and_klIntegral_le_of_isProbabilityMeasure (Q₁.map some) hT hne.of_image
  have hR1' : R.comap some univ ≤ 1 := by
    rw [hsome.comap_apply]
    exact (measure_mono (subset_univ _)).trans hR1
  refine ⟨𝓥.map (Measure.comap some), R.comap some,
    Ultrafilter.mem_map.2 (mem_of_superset h𝓥 (subset_preimage_image _ _)), hR1',
    fun n s hs ↦ ?_, ?_⟩
  · -- a sample of the restrictions is a sample without the additional point
    have hpi : MeasurableEmbedding (Pi.map fun _ : Fin n ↦ (some : 𝓧 → Option 𝓧)) :=
      .piMap (fun _ ↦ hsome) (Set.to_countable _)
    have h (P : Measure (Option 𝓧)) : Measure.pi (fun _ : Fin n ↦ P.comap some) s =
        Measure.pi (fun _ : Fin n ↦ P) (Pi.map (fun _ ↦ some) '' s) := by
      rw [← Measure.pi_comap_piMap _ fun _ ↦ hsome, hpi.comap_apply]
    rw [h, ultrafilterContent_map]
    refine (hRn n _ (hpi.measurableSet_image.2 hs)).trans_eq ?_
    simp_rw [ultrafilterContent_apply, h]
  · have : IsFiniteMeasure R := ⟨hR1.trans_lt ENNReal.one_lt_top⟩
    have : IsFiniteMeasure (R.comap some) := ⟨hR1'.trans_lt ENNReal.one_lt_top⟩
    rw [← hsome.bipolarRate_map_left]
    refine le_of_eq_of_le ?_ hR
    rw [← klIntegral_map_of_le_comap hsome.measurable hsome.comap_eq.ge, hsome.map_comap]
    exact klIntegral_restrict_right (by rw [hsome.map_apply]; simp [preimage_eq_empty])

/-- **The bipolar rate is attained in the i.i.d. saturation** [EVR26, Note 58, Theorem 1]. For a
probability measure `Q₁` on an arbitrary measurable space and a null `S₁` of measures of mass at
most one, some member `R` of the i.i.d. saturation of `S₁` satisfies
`klIntegral Q₁ R = bipolarRate Q₁ S₁`. -/
theorem exists_mem_iidSaturation_klIntegral_eq_bipolarRate (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) :
    ∃ R ∈ iidSaturation S₁, klIntegral Q₁ R = bipolarRate Q₁ S₁ := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_mem_iidSaturation ∅, by simp [bipolarRate_empty]⟩
  obtain ⟨𝓥, R, h𝓥, hR1, hRn, hR⟩ :=
    exists_ultrafilter_pi_le_and_klIntegral_le_bipolarRate Q₁ hS₁ hne
  have hRS : R ∈ iidSaturation S₁ := mem_iidSaturation_iff.2
    ⟨⟨hR1.trans_lt ENNReal.one_lt_top⟩, fun n _ ↦ mem_effectiveSet_of_le_ultrafilterContent
      (mem_of_superset h𝓥 fun P hP ↦ subset_effectiveSet (pi_mem_sampleNull hP)) (hRn n)⟩
  exact ⟨R, hRS, hR.antisymm (bipolarRate_le_klIntegral_of_mem_iidSaturation Q₁ hS₁ hRS)⟩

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
