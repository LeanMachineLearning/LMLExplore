/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.IntegralCharFun
import LMLExplore.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc

/-!
# Esseen's inequality

A finite measure on the real line gives to an interval of half-length `a > 0` a mass at most
`4 / 3 * a` times the integral over `[-a⁻¹, a⁻¹]` of the norm of its characteristic function
[Ess66]. The bound does not depend on the center of the interval, so it is a bound on the
concentration function of the measure. It is a companion of Mathlib's
`MeasureTheory.measureReal_abs_gt_le_integral_charFun`, which bounds the tail of a probability
measure by an integral of its characteristic function.

## Main statements

* `MeasureTheory.integral_integral_charFun_Icc`: the integral of a characteristic function against
  the triangular weight, written as an integral over `r` of its integrals over `[-r, r]`, is the
  integral of the Fejér kernel.
* `MeasureTheory.integral_sq_mul_sinc_le_mul_integral_norm_charFun`: the integral of the Fejér
  kernel is at most the integral of the norm of the characteristic function, up to a factor.
* `MeasureTheory.measureReal_abs_sub_le_le_mul_integral_norm_charFun`: **Esseen's inequality**,
  `μ.real {y | |y - x| ≤ a} ≤ 4 / 3 * a * ∫ t in -a⁻¹..a⁻¹, ‖charFun μ t‖`.
* `MeasureTheory.measureReal_abs_sub_le_le_of_norm_charFun_le_exp`: the mass of an interval of
  half-length `a` is at most `4 / 3 * a * √(π / c)` if `‖charFun μ t‖ ≤ exp (-c * t ^ 2)` for
  `|t| ≤ a⁻¹`.

## Implementation notes

The bound for a characteristic function with a Gaussian bound near `0` is adapted from
`EValuesResearch/ForLMLExplore/Probability/SmallBall.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`. The general inequality is the integral of the Fejér kernel against the measure,
bounded from below by Markov's inequality and from above by Fubini's theorem.

## References

* [Ess66] C.-G. Esseen, *On the Kolmogorov–Rogozin inequality for the concentration function*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 5 (1966).
-/

public section

open Real

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- For `T ≥ 0`, the integral for `r` between `0` and `T` of the integrals over `[-r, r]` of the
characteristic function of a finite measure `μ` is the integral of the Fejér kernel
`(T * sinc (T * x / 2)) ^ 2` against `μ`. -/
lemma integral_integral_charFun_Icc {T : ℝ} (hT : 0 ≤ T) :
    ∫ r in 0..T, ∫ t in -r..r, charFun μ t = (∫ x, (T * sinc (T * x / 2)) ^ 2 ∂μ : ℝ) := by
  have h_int : Integrable (Function.uncurry fun r x : ℝ ↦ 2 * r * sinc (r * x))
      ((volume.restrict (Set.uIoc 0 T)).prod μ) := by
    rw [Set.uIoc_of_le hT]
    refine .of_bound (by fun_prop) (2 * T) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [Function.uncurry_apply_pair, norm_mul, Real.norm_of_nonneg (by linarith [hp.1])]
    nlinarith [abs_sinc_le_one (p.1 * p.2), hp.1, hp.2, Real.norm_eq_abs (sinc (p.1 * p.2))]
  calc ∫ r in 0..T, ∫ t in -r..r, charFun μ t
      = ∫ r in 0..T, ((∫ x, 2 * r * sinc (r * x) ∂μ : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
        rw [Set.uIoc_of_le hT] at hr
        simp [integral_charFun_Icc hr.1, integral_const_mul]
    _ = (∫ x, (T * sinc (T * x / 2)) ^ 2 ∂μ : ℝ) := by
        rw [intervalIntegral.integral_ofReal, intervalIntegral_integral_swap h_int]
        simp_rw [integral_two_mul_mul_sinc_mul]

/-- For `T ≥ 0`, the integral of the Fejér kernel `(T * sinc (T * x / 2)) ^ 2` against a finite
measure is at most `T` times the integral over `[-T, T]` of the norm of the characteristic function
of the measure. -/
lemma integral_sq_mul_sinc_le_mul_integral_norm_charFun {T : ℝ} (hT : 0 ≤ T) :
    ∫ x, (T * sinc (T * x / 2)) ^ 2 ∂μ ≤ T * ∫ t in -T..T, ‖charFun μ t‖ := by
  rw [← Real.norm_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (T * sinc (T * x / 2))),
    ← Complex.norm_real, ← integral_integral_charFun_Icc hT]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hT, mul_comm])
  rw [Set.uIoc_of_le hT] at hr
  exact (intervalIntegral.norm_integral_le_integral_norm (by linarith [hr.1])).trans
    (intervalIntegral.integral_mono_interval (by linarith [hr.2]) (by linarith [hr.1]) hr.2
      (ae_of_all _ fun t ↦ norm_nonneg _) intervalIntegrable_charFun.norm)

/-- **Esseen's inequality** [Ess66]: a finite measure on `ℝ` gives to an interval of half-length
`a > 0` a mass at most `4 / 3 * a * ∫ t in -a⁻¹..a⁻¹, ‖charFun μ t‖`, whatever its center `x`. -/
theorem measureReal_abs_sub_le_le_mul_integral_norm_charFun {a : ℝ} (ha : 0 < a) (x : ℝ) :
    μ.real {y | |y - x| ≤ a} ≤ 4 / 3 * a * ∫ t in -a⁻¹..a⁻¹, ‖charFun μ t‖ := by
  wlog hx : x = 0 generalizing μ x
  · -- translate the measure by `-x`, which does not change the norm of its characteristic function
    have h_norm (t : ℝ) : ‖charFun (μ.map (· + -x)) t‖ = ‖charFun μ t‖ := by
      rw [charFun_map_add_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have h := this (μ := μ.map (· + -x)) 0 rfl
    rw [map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))] at h
    simpa [h_norm, sub_eq_add_neg] using h
  subst hx
  simp only [sub_zero]
  have hT : 0 < a⁻¹ := inv_pos.2 ha
  -- Step 1: the Fejér kernel of parameter `a⁻¹` is at least `3 / 4 * a⁻¹ ^ 2` on `[-a, a]`
  have h_ker (y : ℝ) (hy : |y| ≤ a) : 3 / 4 * a⁻¹ ^ 2 ≤ (a⁻¹ * sinc (a⁻¹ * y / 2)) ^ 2 := by
    have h1 : |a⁻¹ * y / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hT, Nat.abs_ofNat]
      gcongr
      exact (inv_mul_le_one₀ ha).2 hy
    have h2 : 7 / 8 ≤ sinc (a⁻¹ * y / 2) := by
      have := cos_le_sinc (h1.trans_lt (by linarith [one_le_pi_div_two]))
      nlinarith [one_sub_sq_div_two_le_cos (x := a⁻¹ * y / 2), abs_le.1 h1]
    rw [mul_pow, mul_comm]
    gcongr
    nlinarith
  -- Step 2: Markov's inequality for the Fejér kernel
  have h_markov : 3 / 4 * a⁻¹ ^ 2 * μ.real {y | |y| ≤ a} ≤
      ∫ y, (a⁻¹ * sinc (a⁻¹ * y / 2)) ^ 2 ∂μ := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono (Set.ofPred_subset_ofPred.2 h_ker))
      (by positivity)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ sq_nonneg _) ?_ _)
    refine .of_bound (by fun_prop) (a⁻¹ ^ 2) (ae_of_all _ fun y ↦ ?_)
    rw [norm_pow, norm_mul, Real.norm_of_nonneg hT.le]
    gcongr
    exact mul_le_of_le_one_right hT.le (abs_sinc_le_one _)
  calc μ.real {y | |y| ≤ a} = 4 / 3 * a ^ 2 * (3 / 4 * a⁻¹ ^ 2 * μ.real {y | |y| ≤ a}) := by
        field_simp
    _ ≤ 4 / 3 * a ^ 2 * (a⁻¹ * ∫ t in -a⁻¹..a⁻¹, ‖charFun μ t‖) := by
        grw [h_markov, integral_sq_mul_sinc_le_mul_integral_norm_charFun hT.le]
    _ = 4 / 3 * a * ∫ t in -a⁻¹..a⁻¹, ‖charFun μ t‖ := by field_simp

/-- If the characteristic function of a finite measure on `ℝ` has the Gaussian bound
`‖charFun μ t‖ ≤ exp (-c * t ^ 2)`, `c > 0`, for `|t| ≤ a⁻¹`, then the measure gives to an interval
of half-length `a > 0` a mass at most `4 / 3 * a * √(π / c)`, whatever its center `x`. -/
theorem measureReal_abs_sub_le_le_of_norm_charFun_le_exp {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ t, |t| ≤ a⁻¹ → ‖charFun μ t‖ ≤ exp (-c * t ^ 2)) (x : ℝ) :
    μ.real {y | |y - x| ≤ a} ≤ 4 / 3 * a * √(π / c) := by
  have hle : -a⁻¹ ≤ a⁻¹ := neg_le_self (by positivity)
  have h_gauss : Integrable fun t : ℝ ↦ exp (-c * t ^ 2) := integrable_exp_neg_mul_sq hc
  refine (measureReal_abs_sub_le_le_mul_integral_norm_charFun ha x).trans ?_
  gcongr
  calc ∫ t in -a⁻¹..a⁻¹, ‖charFun μ t‖ ≤ ∫ t in -a⁻¹..a⁻¹, exp (-c * t ^ 2) :=
        intervalIntegral.integral_mono_on hle intervalIntegrable_charFun.norm
          h_gauss.intervalIntegrable fun t ht ↦ h t (abs_le.2 ht)
    _ ≤ ∫ t, exp (-c * t ^ 2) := by
        rw [intervalIntegral.integral_of_le hle]
        exact setIntegral_le_integral h_gauss (ae_of_all _ fun t ↦ (exp_pos _).le)
    _ = √(π / c) := integral_gaussian c

end MeasureTheory
