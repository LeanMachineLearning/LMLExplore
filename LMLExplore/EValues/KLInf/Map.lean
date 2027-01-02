/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Function.StronglyMeasurable.Completion
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.InformationTheory.KullbackLeibler.Projection

/-!
# The smallest relative entropy and the largest e-power along a map

Replacing an observation by a measurable function `φ` of it loses information: the smallest relative
entropy `klInf` from the image of `Q` to the image `mapNull φ S` of a null is at most the one from
`Q` to `S`, for finite measures. So is the largest e-power, for all measures
(`ProbabilityTheory.maxEPower_map_le`). The smallest relative entropy between the images is the
infimum of `klInf R S` over the measures `R` with the same image as `Q`.

Nothing is lost if `φ` generates the σ-algebra, that is, if every measurable set is the preimage by
`φ` of a measurable set. More generally, it is enough that every measurable set is equal to such a
preimage up to a `ρ`-null set, for a measure `ρ` that dominates `Q` and the members of the null.
Then every e-variable for `S` is `ρ`-almost everywhere a function of `φ`, and this function is an
e-variable for the image of the null. Such a map need not be injective nor have a measurable range:
an example is the map to `ℕ → Prop` given by a sequence of sets that generates the σ-algebra.

## Main statements

* `ProbabilityTheory.klInf_map_le`: data processing for the smallest relative entropy, for finite
  measures.
* `ProbabilityTheory.klInf_map_eq_iInf_klInf`: for finite measures and a measurable `φ`,
  `klInf (Q.map φ) (mapNull φ S)` is the infimum of `klInf R S` over the measures `R` with
  `R.map φ = Q.map φ`.
* `ProbabilityTheory.klInf_map_of_le_eventuallyMeasurableSpace`,
  `ProbabilityTheory.maxEPower_map_of_le_eventuallyMeasurableSpace`: a measurable map that generates
  the σ-algebra up to the null sets of a measure that dominates `Q` and the members of the null
  preserves the smallest relative entropy and the largest e-power.
* `ProbabilityTheory.klInf_map_of_le_comap`, `ProbabilityTheory.maxEPower_map_of_le_comap`: the case
  of a measurable map that generates the σ-algebra, with no dominating measure.
* `MeasurableEmbedding.klInf_map_eq`, `MeasurableEmbedding.maxEPower_map_eq`: the case of a
  measurable embedding, and `MeasurableEquiv.maxEPower_map_eq`: the case of a measurable
  equivalence, for the largest e-power.

## Implementation notes

The hypothesis on the map is written with Mathlib's `eventuallyMeasurableSpace`, as in
`ProbabilityTheory.klIntegral_map_of_le_eventuallyMeasurableSpace`. The statements about the largest
e-power hold for all measures. The equalities for the smallest relative entropy are for an s-finite
`Q` and σ-finite members of the null, and the data processing inequality
`ProbabilityTheory.klInf_map_le` is for finite measures.

Adapted from `EValuesResearch/ForLMLExplore/EValues/KLInf/Map.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the map generates the σ-algebra exactly
and the measures are finite in the statements about the smallest relative entropy.
`ProbabilityTheory.klInf_map_eq_iInf_klInf` is adapted from
`EValuesResearch/Results/ExplicitEProcesses/Refining.lean` in the same project at commit `d64e10e`,
where `φ` is a finite partition and the measures are probability measures.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71, *Explicit e-processes at the bipolar rate: finite partitions*, Section 5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {Q ρ : Measure Ω}
  {S : Set (Measure Ω)} {φ : Ω → Ω'}

/-! ### The smallest relative entropy -/

/-- **Data processing for the smallest relative entropy to a null**: for a finite measure `Q` and a
null of finite measures, pushing the measure and the null forward along a measurable map does not
increase the smallest relative entropy. -/
theorem klInf_map_le [IsFiniteMeasure Q] (hS : ∀ P ∈ S, IsFiniteMeasure P) (hφ : Measurable φ) :
    klInf (Q.map φ) (mapNull φ S) ≤ klInf Q S := by
  refine le_klInf_iff.2 fun P hP ↦ ?_
  have := hS P hP
  exact (klInf_le_klIntegral (map_mem_mapNull hP)).trans (klIntegral_map_le hφ)

/-- **The smallest relative entropy between images** is the smallest one over the measures with the
same image [EVR26, Note 71, proof of Theorem 7 (2)]: for a finite measure `Q`, a null `S` of finite
measures and a measurable map `φ`, `klInf (Q.map φ) (mapNull φ S)` is the infimum of `klInf R S`
over the measures `R` with `R.map φ = Q.map φ`. -/
theorem klInf_map_eq_iInf_klInf [IsFiniteMeasure Q] (hS : ∀ P ∈ S, IsFiniteMeasure P)
    (hφ : Measurable φ) :
    klInf (Q.map φ) (mapNull φ S) = ⨅ (R : Measure Ω) (_ : R.map φ = Q.map φ), klInf R S := by
  refine le_antisymm (le_iInf₂ fun R hR ↦ ?_) (le_klInf_iff.2 fun _ hμ ↦ ?_)
  · have : IsFiniteMeasure (R.map φ) := by rw [hR]; infer_instance
    have := Measure.isFiniteMeasure_of_map hφ.aemeasurable (μ := R)
    rw [← hR]
    exact klInf_map_le hS hφ
  obtain ⟨P, hP, rfl⟩ := mem_mapNull.1 hμ
  have := hS P hP
  by_cases hac : Q.map φ ≪ P.map φ
  · -- reweight `P` along `φ` by the density of the image of `Q` with respect to the image of `P`
    have hmap := Measure.map_fitLaw_of_absolutelyContinuous hφ hac
    refine (iInf₂_le (P.fitLaw φ (Q.map φ)) hmap).trans ((klInf_le_klIntegral hP).trans_eq ?_)
    rw [← klIntegral_map_of_eq_withDensity_comp (Measure.measurable_rnDeriv _ _) hφ
      (Measure.fitLaw_def P φ (Q.map φ)), hmap]
  · rw [klIntegral_of_not_ac hac]
    exact le_top

/-- A map that preserves the relative entropy from `Q` to each member of the null preserves the
smallest one. -/
private lemma klInf_map_eq_of_forall
    (h : ∀ P ∈ S, klIntegral (Q.map φ) (P.map φ) = klIntegral Q P) :
    klInf (Q.map φ) (mapNull φ S) = klInf Q S := by
  rw [klInf_def, klInf_def, mapNull_def, ← image, iInf_image]
  exact iInf_congr fun P ↦ iInf_congr fun hP ↦ h P hP

/-- **The smallest relative entropy along a map that generates the σ-algebra up to null sets.** Let
`φ` be a measurable map and `ρ` a measure such that every measurable set is equal, up to a `ρ`-null
set, to the preimage by `φ` of a measurable set. For an s-finite measure `Q ≪ ρ` and a null of
σ-finite measures `P ≪ ρ`, pushing the measure and the null forward along `φ` preserves the smallest
relative entropy. -/
theorem klInf_map_of_le_eventuallyMeasurableSpace [SFinite Q] (hS : ∀ P ∈ S, SigmaFinite P)
    (hφ : Measurable φ) (hgen : mΩ ≤ eventuallyMeasurableSpace (mΩ'.comap φ) (ae ρ)) (hQ : Q ≪ ρ)
    (hSρ : ∀ P ∈ S, P ≪ ρ) : klInf (Q.map φ) (mapNull φ S) = klInf Q S :=
  klInf_map_eq_of_forall fun P hP ↦ have := hS P hP
    klIntegral_map_of_le_eventuallyMeasurableSpace hφ hgen hQ (hSρ P hP)

/-- **The smallest relative entropy along a map that generates the σ-algebra** is preserved, for an
s-finite measure `Q` and a null of σ-finite measures. -/
theorem klInf_map_of_le_comap [SFinite Q] (hS : ∀ P ∈ S, SigmaFinite P) (hφ : Measurable φ)
    (hgen : mΩ ≤ mΩ'.comap φ) : klInf (Q.map φ) (mapNull φ S) = klInf Q S :=
  klInf_map_eq_of_forall fun P hP ↦ have := hS P hP
    klIntegral_map_of_le_comap hφ hgen

/-- Pushing an s-finite measure and a null of σ-finite measures forward along a measurable embedding
preserves the smallest relative entropy. -/
theorem _root_.MeasurableEmbedding.klInf_map_eq [SFinite Q] (hφ : MeasurableEmbedding φ)
    (hS : ∀ P ∈ S, SigmaFinite P) : klInf (Q.map φ) (mapNull φ S) = klInf Q S :=
  klInf_map_of_le_comap hS hφ.measurable hφ.comap_eq.ge

/-! ### The largest e-power -/

/-- **The largest e-power along a map that generates the σ-algebra up to null sets.** Let `φ` be a
measurable map and `ρ` a measure such that every measurable set is equal, up to a `ρ`-null set, to
the preimage by `φ` of a measurable set. For a measure `Q ≪ ρ` and a null of measures `P ≪ ρ`,
pushing the measure and the null forward along `φ` preserves the largest e-power. -/
theorem maxEPower_map_of_le_eventuallyMeasurableSpace (hφ : Measurable φ)
    (hgen : mΩ ≤ eventuallyMeasurableSpace (mΩ'.comap φ) (ae ρ)) (hQ : Q ≪ ρ)
    (hSρ : ∀ P ∈ S, P ≪ ρ) : maxEPower (Q.map φ) (mapNull φ S) = maxEPower Q S := by
  refine le_antisymm (maxEPower_map_le Q hφ) (maxEPower_le_iff.2 fun X hX ↦ ?_)
  -- the e-variable `X` is `ρ`-almost everywhere a function `Y` of `φ`
  obtain ⟨Y, hY, hX_ae⟩ :=
    hX.measurable.aestronglyMeasurable.exists_ae_eq_comp_of_le_eventuallyMeasurableSpace hgen
  -- `Y` is an e-variable for the image of the null, with the same expected logarithm
  have hYe : IsEVar Y (mapNull φ S) := (isEVar_mapNull_iff hφ hY.measurable).2
    ⟨hY.measurable.comp hφ, fun P hP ↦
      (lintegral_congr_ae ((hSρ P hP).ae_eq hX_ae)).symm.trans_le (hX.lintegral_le_one hP)⟩
  refine le_trans (le_of_eq ?_) (hYe.eintegral_log_le_maxEPower (Q.map φ))
  rw [eintegral_map (f := fun ω ↦ ENNReal.log (Y ω)) (by fun_prop) hφ]
  exact eintegral_congr_ae ((hQ.ae_eq hX_ae).fun_comp ENNReal.log)

/-- **The largest e-power along a map that generates the σ-algebra** is preserved, for every measure
and every null. -/
theorem maxEPower_map_of_le_comap (Q : Measure Ω) (S : Set (Measure Ω)) (hφ : Measurable φ)
    (hgen : mΩ ≤ mΩ'.comap φ) : maxEPower (Q.map φ) (mapNull φ S) = maxEPower Q S := by
  -- every measure is absolutely continuous with respect to the counting measure
  have h (P : Measure Ω) : P ≪ Measure.count := fun s hs ↦ by
    rw [Measure.count_eq_zero_iff.1 hs, measure_empty]
  exact maxEPower_map_of_le_eventuallyMeasurableSpace hφ (hgen.trans le_eventuallyMeasurableSpace)
    (h Q) fun P _ ↦ h P

/-- Pushing the measure and the null forward along a measurable embedding preserves the largest
e-power. Statlib's `MeasurableEmbedding.maxUtility_map_eq` is the same statement for any utility, on
a nonempty space. -/
theorem _root_.MeasurableEmbedding.maxEPower_map_eq (hφ : MeasurableEmbedding φ) (Q : Measure Ω)
    (S : Set (Measure Ω)) : maxEPower (Q.map φ) (mapNull φ S) = maxEPower Q S :=
  maxEPower_map_of_le_comap Q S hφ.measurable hφ.comap_eq.ge

/-- Pushing the measure and the null forward along a measurable equivalence preserves the largest
e-power. -/
theorem _root_.MeasurableEquiv.maxEPower_map_eq (e : Ω ≃ᵐ Ω') (Q : Measure Ω)
    (S : Set (Measure Ω)) :
    maxEPower (Q.map e) (mapNull e S) = maxEPower Q S :=
  e.measurableEmbedding.maxEPower_map_eq Q S

end ProbabilityTheory
