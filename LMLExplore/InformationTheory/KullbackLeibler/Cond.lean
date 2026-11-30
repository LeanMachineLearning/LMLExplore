/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.InformationTheory.KullbackLeibler.Mixture

/-!
# The relative entropy from a conditional law

The relative entropy from the law `μ[|A]`, the probability measure `μ` conditioned on the event
`A`, to `μ` is at most `log (1 / μ A)`: `μ` is at least `(μ A) • μ[|A]`, the restriction of `μ` to
`A` (`InformationTheory.coe_klDiv_le_log_inv_of_smul_le`).

## Main statements

* `InformationTheory.klDiv_cond_le`: `klDiv (μ[|A]) μ ≤ log (1 / μ A)`.
* `InformationTheory.ofReal_exp_mul_le_one_of_ofReal_le_klDiv_cond`: Csiszár's conditioning step
  [Csi84], `exp c * μ A ≤ 1` when `μ[|A]` is at relative entropy at least `c` from `μ`.

## References

* [Csi84] I. Csiszár, *Sanov property, generalized I-projection and a conditional limit theorem*,
  Ann. Probab. 12 (1984), 768–793.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- The relative entropy from the law `μ` conditioned on `A` to `μ` is at most `log (1 / μ A)`. -/
lemma klDiv_cond_le {μ : Measure 𝓧} [IsProbabilityMeasure μ] {A : Set 𝓧} (hμA : μ A ≠ 0) :
    ((klDiv (μ[|A]) μ : ℝ≥0∞) : EReal) ≤ ENNReal.log (μ A)⁻¹ := by
  have := cond_isProbabilityMeasure hμA
  refine coe_klDiv_le_log_inv_of_smul_le ?_
  rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hμA (measure_ne_top μ A), one_smul]
  exact Measure.restrict_le_self

/-- **Csiszár's conditioning step** [Csi84]. If the probability measure `μ` conditioned on an event
`A` of positive probability is at relative entropy at least `c` from `μ`, then `exp c * μ A ≤ 1`:
that relative entropy is at most `log (1 / μ A)` (`InformationTheory.klDiv_cond_le`). -/
lemma ofReal_exp_mul_le_one_of_ofReal_le_klDiv_cond {μ : Measure 𝓧} [IsProbabilityMeasure μ]
    {A : Set 𝓧} (hμA : μ A ≠ 0) {c : ℝ} (h : ENNReal.ofReal c ≤ klDiv (μ[|A]) μ) :
    ENNReal.ofReal (Real.exp c) * μ A ≤ 1 := by
  have hc : ((c : ℝ) : EReal) ≤ ENNReal.log (μ A)⁻¹ := by
    calc ((c : ℝ) : EReal)
    _ ≤ ((ENNReal.ofReal c : ℝ≥0∞) : EReal) := by
      rw [EReal.coe_ennreal_ofReal]
      exact EReal.coe_le_coe_iff.2 (le_max_left c 0)
    _ ≤ (klDiv (μ[|A]) μ : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 h
    _ ≤ ENNReal.log (μ A)⁻¹ := klDiv_cond_le hμA
  refine ENNReal.le_inv_iff_mul_le.1 (ENNReal.log_le_log_iff.1 ?_)
  rwa [ENNReal.log_ofReal_exp]

end InformationTheory
