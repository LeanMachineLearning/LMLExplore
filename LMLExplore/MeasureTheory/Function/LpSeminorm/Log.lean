/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# The moments of a difference of logarithms

If the quotients `X / Y` and `Y / X` of two functions with values in `[0, ∞]` have finite integrals,
the difference of their logarithms has finite moments of all orders. So two functions whose
quotients have bounded integrals have logarithms at a bounded distance in every `ℒᵖ` with `p < ∞`.

The logarithms are those of `ENNReal.log`, read in `ℝ`, where the logarithms of `0` and `∞` are `0`.

## Main statements

* `MeasureTheory.eLpNorm_toReal_log_sub_toReal_log_le`: for almost everywhere measurable `X` and `Y`
  and `0 < p < ∞`, the seminorm of `log X - log Y` in `ℒᵖ` is at most
  `p (∫⁻ X / Y + ∫⁻ Y / X) ^ (1 / p)`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderRate/FiniteWalks.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`, where the exponent is `2`.
-/

public section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- **The moments of a difference of logarithms.** For almost everywhere measurable functions `X`
and `Y` with values in `[0, ∞]` and `0 < p < ∞`, the seminorm of `log X - log Y` in `ℒᵖ` is at most
`p (∫⁻ X / Y + ∫⁻ Y / X) ^ (1 / p)`. The measure is arbitrary, and `X` and `Y` may take the values
`0` and `∞`. -/
theorem eLpNorm_toReal_log_sub_toReal_log_le {X Y : α → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) {p : ℝ≥0} (hp : p ≠ 0) :
    eLpNorm (fun x ↦ (ENNReal.log (X x)).toReal - (ENNReal.log (Y x)).toReal) p μ ≤
      p * (∫⁻ x, X x / Y x ∂μ + ∫⁻ x, Y x / X x ∂μ) ^ (1 / (p : ℝ)) := by
  have hp' : (0 : ℝ) < p := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp)
  have hm : AEStronglyMeasurable
      (fun x ↦ (ENNReal.log (X x)).toReal - (ENNReal.log (Y x)).toReal) μ := by fun_prop
  have hXY : AEMeasurable (fun x ↦ X x / Y x) μ := hX.div hY
  rw [eLpNorm_nnreal_eq_lintegral hp hm]
  calc (∫⁻ x, ‖(ENNReal.log (X x)).toReal - (ENNReal.log (Y x)).toReal‖ₑ ^ (p : ℝ) ∂μ) ^
        (1 / (p : ℝ))
  _ ≤ (∫⁻ x, (p : ℝ≥0∞) ^ (p : ℝ) * (X x / Y x + Y x / X x) ∂μ) ^ (1 / (p : ℝ)) := by
    gcongr with x
    simpa using ENNReal.eNorm_toReal_log_sub_toReal_log_rpow_le (X x) (Y x) hp'
  _ = p * (∫⁻ x, X x / Y x ∂μ + ∫⁻ x, Y x / X x ∂μ) ^ (1 / (p : ℝ)) := by
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left' hXY,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
    simp [hp'.ne']

end MeasureTheory
