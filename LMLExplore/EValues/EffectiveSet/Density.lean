/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.RIPr

/-!
# Effective null measures from weighted e-variable budgets

A nonnegative weighting that gives a valid e-variable the largest weighted expectation
among all valid e-variables can be normalized to an effective null measure. This is the
normalization step in the composite Neyman–Pearson lemma of Koning, arXiv:2409.05654v10.

## Main statements

* `ProbabilityTheory.exists_mem_effectiveSet_mul_rnDeriv_ae_eq_of_lintegral_mul_le`: for null
  measures of mass at most one, a σ-finite `Q` and measurable `X` and `slope`, if
  `∫⁻ slope * Y ∂Q` is at most the finite `∫⁻ slope * X ∂Q` for every e-variable `Y`, then
  `slope` is `Q`-almost everywhere `λ dP/dQ` for an effective null measure `P ≪ Q` and a
  multiplier `λ` with `λ = 0` or `∫⁻ X ∂P = 1`.

## Implementation notes

This module is part of the port of item R8 of the `nickwkoning/lean_utility_optimal` paper
project.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measurable nonnegative density with finite maximal weighted expectation over e-variables
is almost everywhere a nonnegative multiple of the Radon–Nikodym derivative of an effective
null measure. A maximizer has unit expectation under that measure if the multiplier is nonzero. -/
theorem exists_mem_effectiveSet_mul_rnDeriv_ae_eq_of_lintegral_mul_le
    {S : Set (Measure Ω)} {Q : Measure Ω} [SigmaFinite Q]
    (hS : ∀ μ ∈ S, μ univ ≤ 1) {X slope : Ω → ℝ≥0∞}
    (hX : Measurable X) (hSlope : Measurable slope)
    (hFin : (∫⁻ ω, slope ω * X ω ∂Q) ≠ ⊤)
    (hBudget : ∀ Y, IsEVar Y S → (∫⁻ ω, slope ω * Y ω ∂Q) ≤ ∫⁻ ω, slope ω * X ω ∂Q) :
    ∃ (P : Measure Ω) (lam : ℝ≥0), P ∈ effectiveSet S ∧ P ≪ Q ∧
      (lam = 0 ∨ (∫⁻ ω, X ω ∂P) = 1) ∧
      (fun ω ↦ (lam : ℝ≥0∞) * P.rnDeriv Q ω) =ᵐ[Q] slope := by
  let c := ∫⁻ ω, slope ω * X ω ∂Q
  by_cases hc : c = 0
  · have hZeroInt : (∫⁻ ω, slope ω ∂Q) = 0 := by
      apply nonpos_iff_eq_zero.mp
      calc
        _ ≤ c := by simpa only [c, Pi.one_apply, mul_one] using hBudget 1 (isEVar_one hS)
        _ = 0 := hc
    have hZero := (lintegral_eq_zero_iff hSlope).mp hZeroInt
    refine ⟨0, 0, ?_, Measure.AbsolutelyContinuous.zero _, Or.inl rfl, ?_⟩
    · intro Y hY
      simp
    · filter_upwards [hZero] with ω hω
      simp only [Pi.zero_apply] at hω
      simp only [ENNReal.coe_zero, zero_mul, hω]
  · let density : Ω → ℝ≥0∞ := fun ω ↦ c⁻¹ * slope ω
    let P := Q.withDensity density
    have hDensity : Measurable density := hSlope.const_mul _
    have hInt (Y : Ω → ℝ≥0∞) (hY : Measurable Y) :
        (∫⁻ ω, Y ω ∂P) = c⁻¹ * ∫⁻ ω, slope ω * Y ω ∂Q := by
      rw [lintegral_withDensity_eq_lintegral_mul Q hDensity hY]
      simp only [density, Pi.mul_apply, mul_assoc]
      exact lintegral_const_mul _ (hSlope.mul hY)
    have hcCancel : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc hFin
    have hP : P ∈ effectiveSet S := by
      intro Y hY
      rw [hInt Y hY.measurable, ← hcCancel]
      gcongr
      exact hBudget Y hY
    have hLam : (c.toNNReal : ℝ≥0∞) = c := ENNReal.coe_toNNReal hFin
    refine ⟨P, c.toNNReal, hP, withDensity_absolutelyContinuous _ _, Or.inr ?_, ?_⟩
    · rw [hInt X hX]
      exact hcCancel
    · filter_upwards [Measure.rnDeriv_withDensity Q hDensity] with ω hω
      simpa only [P, hLam, hω, density] using ENNReal.mul_inv_cancel_left (b := slope ω) hc hFin

end ProbabilityTheory
