/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.LikelihoodRatio
public import Statlib.EValues.RIPr
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral
import LMLExplore.MeasureTheory.Integral.EReal

/-!
# The relative entropy as the mean of the logarithm of the likelihood ratio

The likelihood ratio `MeasureTheory.likelihoodRatio Q P` is `∞` where only `Q` has a density. With
it, the formula `KL(Q, P) = 𝔼_Q[log (q / p)]` holds in the extended reals for all finite measures
`Q` and `P`, without absolute continuity. The integral of a function with values in `EReal` is
defined as the difference of the integrals of its positive and negative parts, and the negative part
of `log (q / p)` has an integral at most `P univ` under `Q`, since
`log⁺ (p / q) ≤ p / q`.

## Main statements

* `ProbabilityTheory.lintegral_toENNReal_neg_log_likelihoodRatio_le`: the bound on the negative
  part.
* `ProbabilityTheory.klIntegral_eq_eintegral_log_likelihoodRatio`: the formula.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/LikelihoodRatio.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for probability measures.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The negative part of the logarithm of the likelihood ratio of `Q` against `P` has an integral at
most `P univ` under `Q`. -/
theorem lintegral_toENNReal_neg_log_likelihoodRatio_le (Q P : Measure Ω) [SigmaFinite Q]
    [SigmaFinite P] : ∫⁻ ω, (-ENNReal.log (likelihoodRatio Q P ω)).toENNReal ∂Q ≤ P univ := by
  calc ∫⁻ ω, (-ENNReal.log (likelihoodRatio Q P ω)).toENNReal ∂Q
  _ ≤ ∫⁻ ω, (likelihoodRatio Q P ω)⁻¹ ∂Q := by
    refine lintegral_mono fun ω ↦ ?_
    rw [← ENNReal.log_inv]
    exact (EReal.toENNReal_le_toENNReal ((ENNReal.log_le_sub_one _).trans
      ((EReal.sub_le_sub le_rfl zero_le_one).trans_eq (sub_zero _)))).trans_eq EReal.toENNReal_coe
  _ = Q.withDensity (fun ω ↦ (likelihoodRatio Q P ω)⁻¹) univ := by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
  _ ≤ P univ := withDensity_likelihoodRatio_inv_le Q P _

/-- **The relative entropy is the mean of the logarithm of the likelihood ratio**, for all finite
measures `Q` and `P`: both sides are `⊤` when `Q` is not absolutely continuous with respect to
`P`. -/
theorem klIntegral_eq_eintegral_log_likelihoodRatio (Q P : Measure Ω) [IsFiniteMeasure Q]
    [IsFiniteMeasure P] :
    klIntegral Q P = ∫ᵉ ω, ENNReal.log (likelihoodRatio Q P ω) ∂Q := by
  have h_top : ∫⁻ ω, (-ENNReal.log (likelihoodRatio Q P ω)).toENNReal ∂Q ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top P univ) (lintegral_toENNReal_neg_log_likelihoodRatio_le Q P)
  by_cases hQP : Q ≪ P
  · rw [klIntegral_eq_eintegral_llr hQP]
    refine eintegral_congr_ae ?_
    filter_upwards [likelihoodRatio_ae_eq_ofReal_exp_llr hQP] with ω hω
    rw [hω, ENNReal.log_ofReal_exp]
  -- otherwise the likelihood ratio is infinite on a set that `Q` charges
  rw [klIntegral_of_not_ac hQP]
  by_contra! hne
  refine hQP (absolutelyContinuous_iff_ae_likelihoodRatio_ne_top.2 ?_)
  filter_upwards [ae_ne_top_of_eintegral_ne_top
    (measurable_likelihoodRatio Q P).ennreal_log.aemeasurable (.inr h_top) hne.symm] with ω hω h
  exact hω (by rw [h, ENNReal.log_top])

end ProbabilityTheory
