/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# The logarithm of a characteristic function near zero

If a law on `ℝ` has mean zero and a finite second moment `v`, the logarithm of its characteristic
function `φ` satisfies `t log φ (1 / √t) → -v / 2` as the real number `t` tends to infinity. This
form of the expansion of `φ` at zero gives central limit theorems for sums with a random number of
terms.

## Main statements

* `MeasureTheory.tendsto_mul_log_charFun_inv_sqrt`: this limit.

## Implementation notes

Adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/CharacteristicFunction/TaylorExpansion.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- The logarithm of a characteristic function near zero: if the probability measure `μ` on `ℝ` has
mean zero and a finite second moment `v = ∫ x, x ^ 2 ∂μ`, then
`t log (charFun μ (1 / √t)) → -v / 2` as `t → ∞`. -/
lemma tendsto_mul_log_charFun_inv_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (h0 : ∫ x, x ∂μ = 0) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) * Complex.log (charFun μ (√t)⁻¹)) atTop
      (𝓝 (-((∫ x, x ^ 2 ∂μ) / 2 : ℝ))) := by
  set v := ∫ x, x ^ 2 ∂μ with hv
  have h1 : (fun s : ℝ ↦ charFun μ s - (1 - (v : ℂ) * s ^ 2 / 2)) =o[𝓝 0]
      fun s : ℝ ↦ ((s ^ 2 : ℝ) : ℂ) := by
    rw [Complex.isLittleO_ofReal_right]
    have h3 := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun (μ := μ) (n := 2) h2)
    simp only [sub_zero] at h3
    refine h3.congr_left fun s ↦ ?_
    have h4 := taylorWithinEval_charFun_two_zero (P := μ) (X := id) aemeasurable_id
      (by simpa using h2) s
    rw [Measure.map_id] at h4
    rw [h4]
    simp only [id, h0, Pi.pow_apply, ← hv]
    simp
  have hs : Tendsto (fun t : ℝ ↦ (√t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h5 : Tendsto (fun t : ℝ ↦ (t : ℂ) * (charFun μ (√t)⁻¹ - 1)) atTop (𝓝 (-(v / 2 : ℝ))) := by
    have h6 := (h1.comp_tendsto hs).tendsto_div_nhds_zero
    have h7 := h6.sub_const ((v / 2 : ℝ) : ℂ)
    rw [zero_sub] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e1 : (((√t)⁻¹ ^ 2 : ℝ) : ℂ) = (t : ℂ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt ht.le, Complex.ofReal_inv]
    simp only [Function.comp_apply]
    rw [e1, ← Complex.ofReal_pow, e1]
    field_simp
    push_cast
    ring
  refine (Complex.tendsto_mul_log_one_add_of_tendsto h5).congr fun t ↦ ?_
  rw [add_sub_cancel]

end MeasureTheory
