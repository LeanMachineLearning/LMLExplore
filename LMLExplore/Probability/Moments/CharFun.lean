/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Variance
import LMLExplore.Probability.Moments.Variance

/-!
# The characteristic function of a bounded random variable near zero

For a real random variable `X` with values in an interval of half-length `b`, the norm of the
characteristic function at the points `u` with `|u| * b ≤ π / 2` is at most
`1 - 2 / π ^ 2 * Var[X; P] * u ^ 2`. The bound depends on the law of `X` only by its variance.

## Main statements

* `ProbabilityTheory.norm_integral_cexp_mul_I_le_one_sub_mul_variance`:
  `‖∫ ω, exp (Y ω * I) ∂P‖ ≤ 1 - 2 / π ^ 2 * Var[Y; P]` if `|Y| ≤ π / 2` almost surely.
* `ProbabilityTheory.norm_charFun_map_le_one_sub_mul_variance`:
  `‖charFun (P.map X) u‖ ≤ 1 - 2 / π ^ 2 * Var[X; P] * u ^ 2` if `|X - c| ≤ b` almost surely and
  `|u| * b ≤ π / 2`.

## Implementation notes

The second bound is adapted from `EValuesResearch/ForLMLExplore/Probability/SmallBall.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where it has the form of a Gaussian bound. The
proof is different: that of the paper project bounds the squared norm of the characteristic
function, with an independent copy of `X`.
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- For a real random variable `Y` with `|Y| ≤ π / 2` almost surely, the norm of the mean of
`exp (Y * I)` is at most `1 - 2 / π ^ 2 * Var[Y; P]`. -/
lemma norm_integral_cexp_mul_I_le_one_sub_mul_variance {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hYb : ∀ᵐ ω ∂P, |Y ω| ≤ π / 2) :
    ‖∫ ω, Complex.exp (Y ω * Complex.I) ∂P‖ ≤ 1 - 2 / π ^ 2 * Var[Y; P] := by
  set z := ∫ ω, Complex.exp (Y ω * Complex.I) ∂P with hz
  have h_re (θ : ℝ) : (z * Complex.exp (-(θ * Complex.I))).re = ∫ ω, cos (Y ω - θ) ∂P := by
    have h_int : Integrable
        (fun ω ↦ Complex.exp (Y ω * Complex.I) * Complex.exp (-(θ * Complex.I))) P :=
      .of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ by simp [← Complex.exp_add, Complex.norm_exp])
    rw [hz, ← integral_mul_const, ← RCLike.re_eq_complex_re, ← integral_re h_int]
    congr with ω
    rw [← Complex.exp_add, ← sub_eq_add_neg, ← sub_mul, RCLike.re_eq_complex_re]
    exact_mod_cast Complex.exp_ofReal_mul_I_re (Y ω - θ)
  -- the mean `z` has a nonnegative real part, so its argument is in `[-π / 2, π / 2]` as `Y` is
  have h_arg : |z.arg| ≤ π / 2 := by
    rw [Complex.abs_arg_le_pi_div_two_iff]
    have h0 : z.re = ∫ ω, cos (Y ω) ∂P := by simpa using h_re 0
    rw [h0]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hYb] with ω hω using
      cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 hω).1 (abs_le.1 hω).2
  have h_norm : ‖z‖ = ∫ ω, cos (Y ω - z.arg) ∂P := by
    rw [← h_re]
    nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add]
    simp
  have h_sq : Integrable (fun ω ↦ (Y ω - z.arg) ^ 2) P :=
    ((MemLp.of_bound hY.aestronglyMeasurable (π / 2) hYb).sub (memLp_const _)).integrable_sq
  calc ‖z‖ = ∫ ω, cos (Y ω - z.arg) ∂P := h_norm
    _ ≤ ∫ ω, (1 - 2 / π ^ 2 * (Y ω - z.arg) ^ 2) ∂P := by
        refine integral_mono_ae (.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ abs_cos_le_one _))
          ((integrable_const _).sub (h_sq.const_mul _)) ?_
        filter_upwards [hYb] with ω hω
        exact cos_le_one_sub_mul_cos_sq ((abs_sub _ _).trans (by linarith))
    _ = 1 - 2 / π ^ 2 * ∫ ω, (Y ω - z.arg) ^ 2 ∂P := by
        rw [integral_sub (integrable_const _) (h_sq.const_mul _), integral_const_mul]
        simp
    _ ≤ 1 - 2 / π ^ 2 * Var[Y; P] := by
        gcongr
        exact variance_le_integral_sub_sq hY.aestronglyMeasurable _

/-- For a real random variable `X` with `|X - c| ≤ b` almost surely, the norm of the characteristic
function of `X` at a point `u` with `|u| * b ≤ π / 2` is at most
`1 - 2 / π ^ 2 * Var[X; P] * u ^ 2`. -/
lemma norm_charFun_map_le_one_sub_mul_variance {X : Ω → ℝ} (hX : AEMeasurable X P) {b c u : ℝ}
    (hXb : ∀ᵐ ω ∂P, |X ω - c| ≤ b) (hu : |u| * b ≤ π / 2) :
    ‖charFun (P.map X) u‖ ≤ 1 - 2 / π ^ 2 * Var[X; P] * u ^ 2 := by
  -- the translation by `c` multiplies the characteristic function by a number of norm `1`
  have h_exp (ω : Ω) : Complex.exp (u * X ω * Complex.I) =
      Complex.exp ((u * c : ℝ) * Complex.I) * Complex.exp ((u * (X ω - c) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have h_norm : ‖charFun (P.map X) u‖ =
      ‖∫ ω, Complex.exp ((u * (X ω - c) : ℝ) * Complex.I) ∂P‖ := by
    rw [charFun_apply_real, integral_map hX (by fun_prop)]
    simp_rw [h_exp]
    rw [integral_const_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h_var : Var[fun ω ↦ u * (X ω - c); P] = u ^ 2 * Var[X; P] := by
    rw [variance_const_mul, variance_sub_const hX.aestronglyMeasurable]
  calc ‖charFun (P.map X) u‖ ≤ 1 - 2 / π ^ 2 * Var[fun ω ↦ u * (X ω - c); P] := by
        rw [h_norm]
        refine norm_integral_cexp_mul_I_le_one_sub_mul_variance (by fun_prop) ?_
        filter_upwards [hXb] with ω hω
        rw [abs_mul]
        exact le_trans (by gcongr) hu
    _ = 1 - 2 / π ^ 2 * Var[X; P] * u ^ 2 := by rw [h_var]; ring

end ProbabilityTheory
