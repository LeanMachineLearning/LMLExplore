/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.EIntegral

/-!
# The relative entropy as the expected logarithm of a likelihood ratio

For finite measures `μ ≪ ν` of the same mass, the relative entropy `KL(μ ‖ ν)` is the expected
logarithm under `μ` of the likelihood ratio `μ.rnDeriv ν`, the extended integral `∫ᵉ` of
`ENNReal.log (μ.rnDeriv ν)` (Statlib's `InformationTheory.coe_klDiv_eq_eintegral_llr_of_measure_eq`
gives it for the log-likelihood ratio). If a map `T` has the law `μ` under a measure `Q`, the same
holds for the likelihood ratio `μ.rnDeriv ν ∘ T` of the statistic `T`, under `Q`.

In the theory of e-values, this is the growth of the likelihood ratio of a statistic that has the
same law `ν` under every member of the null and the same law `μ` under every alternative: the
likelihood ratio is then an e-variable for the null (`ProbabilityTheory.isEVar_rnDeriv_comp`),
whose expected logarithm is `KL(μ ‖ ν)` under every alternative. The direction of a scale family
(`LMLExplore.EValues.ScaleFamily`) and of the t-test (`LMLExplore.EValues.TTest`) are such
statistics.

## Main statements

* `InformationTheory.coe_klDiv_eq_eintegral_log_rnDeriv_comp`: if `Q.map T = μ`, with `μ ≪ ν`
  finite measures of the same mass, then `KL(μ ‖ ν) = ∫ᵉ ω, log (μ.rnDeriv ν (T ω)) ∂Q`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace InformationTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {T : α → β}
  {Q : Measure α} {μ ν : Measure β}

/-- **The relative entropy as the expected logarithm of the likelihood ratio of a statistic.** If
an almost everywhere measurable map `T` has the law `μ` under `Q`, and `μ ≪ ν` are finite measures
of the same mass, then `KL(μ ‖ ν)` is the expected logarithm under `Q` of the likelihood ratio
`ω ↦ μ.rnDeriv ν (T ω)`. -/
theorem coe_klDiv_eq_eintegral_log_rnDeriv_comp [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hT : AEMeasurable T Q) (hQ : Q.map T = μ) (hμν : μ ≪ ν) (h_univ : μ univ = ν univ) :
    (klDiv μ ν : EReal) = ∫ᵉ ω, ENNReal.log (μ.rnDeriv ν (T ω)) ∂Q := by
  rw [← eintegral_map' (Measure.measurable_rnDeriv μ ν).ennreal_log.aemeasurable hT, hQ,
    coe_klDiv_eq_eintegral_llr_of_measure_eq hμν h_univ]
  exact eintegral_congr_ae (coe_llr_ae_eq_log_rnDeriv hμν)

end InformationTheory
