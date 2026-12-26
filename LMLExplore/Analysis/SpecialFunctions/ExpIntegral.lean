/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# The exponential integral

The exponential integral is `E₁(x) = ∫ t in (x, ∞), exp (-t) / t`, for `x > 0` [DLMF, §6.2]. It is
the value `Γ(0, x)` of the upper incomplete Gamma function, and it is of the order of `exp (-x) / x`
at infinity.

## Main definitions

* `Real.expIntegralE1`: the exponential integral `E₁`, with the value `0` on `(-∞, 0]`.

## Main statements

* `Complex.upperIncompleteGamma_zero_ofReal`: `E₁(x) = Γ(0, x)` for every real `x`, with Tau Ceti's
  upper incomplete Gamma function.
* `Real.one_div_add_one_le_exp_mul_expIntegralE1`, `Real.exp_mul_expIntegralE1_le_one_div`: the
  bounds `1 / (x + 1) ≤ exp x * E₁(x) ≤ 1 / x` for `x > 0`.
* `Real.expIntegralE1_isEquivalent_exp_neg_div`: `E₁(x)` is asymptotically equivalent to
  `exp (-x) / x` at infinity.
* `Real.hasDerivAt_expIntegralE1`: the derivative of `E₁` at `x > 0` is `-exp (-x) / x`.
* `Real.strictAntiOn_expIntegralE1`: `E₁` is strictly decreasing on `(0, ∞)`.
* `Real.integral_exp_neg_mul_div_add`: for `a > 0`, the integral of `exp (-(a * t)) / (t + b)` over
  `t > 0` is `exp (a * b) * E₁(a * b)`.

## Implementation notes

The integrability, the two bounds and the derivative are adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Horseshoe.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, Chapter 6, <https://dlmf.nist.gov/6>.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Real

variable {a x : ℝ}

/-- The **exponential integral** `E₁(x) = ∫ t in (x, ∞), exp (-t) / t`, for `x > 0`. For `x ≤ 0` the
integral diverges, and the value is `0`. -/
noncomputable def expIntegralE1 (x : ℝ) : ℝ := ∫ t in Ioi x, exp (-t) / t

/-- The exponential integral at `x` is the integral of `exp (-t) / t` over `(x, ∞)`. -/
lemma expIntegralE1_def (x : ℝ) : expIntegralE1 x = ∫ t in Ioi x, exp (-t) / t := (rfl)

/-- The function `t ↦ exp (-t) / t` is integrable on `(x, ∞)` if and only if `x` is positive. -/
lemma integrableOn_exp_neg_div_Ioi_iff :
    IntegrableOn (fun t ↦ exp (-t) / t) (Ioi x) ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · -- otherwise `t⁻¹ = exp t * (exp (-t) / t)` would be integrable on `(0, 1)`
    by_contra! hx
    have h1 : IntervalIntegrable (fun t ↦ exp (-t) / t) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
        (h.mono_set fun t ht ↦ mem_Ioi.2 (hx.trans_lt ht.1))
    have h2 := h1.continuousOn_mul (g := exp) (by fun_prop)
    simp [← mul_div_assoc, ← exp_add] at h2
  · refine ((integrableOn_exp_neg_Ioi x).const_mul x⁻¹).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hx.trans (mem_Ioi.1 ht)
    rw [norm_of_nonneg (by positivity), div_eq_inv_mul]
    gcongr
    exact (mem_Ioi.1 ht).le

/-- The exponential integral is `0` on `(-∞, 0]`, where the integral that defines it diverges. -/
@[simp]
lemma expIntegralE1_of_nonpos (hx : x ≤ 0) : expIntegralE1 x = 0 := by
  rw [expIntegralE1_def, integral_undef (integrableOn_exp_neg_div_Ioi_iff.not.2 hx.not_gt)]

/-- The exponential integral `E₁(x)` is the value `Γ(0, x)` of the upper incomplete Gamma function
[DLMF, (6.11.1)], for every real `x`. -/
lemma _root_.Complex.upperIncompleteGamma_zero_ofReal (x : ℝ) :
    Complex.upperIncompleteGamma 0 x = expIntegralE1 x := by
  rw [Complex.upperIncompleteGamma_ofReal, expIntegralE1_def, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [Complex.cpow_neg_one, div_eq_inv_mul]

/-! ### Bounds -/

/-- The upper bound `exp x * E₁(x) ≤ 1 / x` on the exponential integral, for `x ≥ 0`; at `x = 0`,
both sides are `0`. -/
lemma exp_mul_expIntegralE1_le_one_div (hx : 0 ≤ x) : exp x * expIntegralE1 x ≤ 1 / x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h : ∫ t in Ioi x, exp (-t) / t ≤ ∫ t in Ioi x, x⁻¹ * exp (-t) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_div_Ioi_iff.2 hx)
      ((integrableOn_exp_neg_Ioi x).const_mul x⁻¹) measurableSet_Ioi fun t ht ↦ ?_
    rw [div_eq_inv_mul]
    gcongr
    exact (mem_Ioi.1 ht).le
  rw [integral_const_mul, integral_exp_neg_Ioi, ← expIntegralE1_def] at h
  calc exp x * expIntegralE1 x ≤ exp x * (x⁻¹ * exp (-x)) := by gcongr
    _ = 1 / x := by rw [mul_left_comm, ← exp_add]; simp

/-- The lower bound `1 / (x + 1) ≤ exp x * E₁(x)` on the exponential integral, for `x > 0`: the
first inequality of [DLMF, (6.8.2)], in its non-strict form. -/
lemma one_div_add_one_le_exp_mul_expIntegralE1 (hx : 0 < x) :
    1 / (x + 1) ≤ exp x * expIntegralE1 x := by
  -- `-exp (-t) / (t + 1)` has the derivative `exp (-t) * (t + 2) / (t + 1) ^ 2 ≤ exp (-t) / t`
  have hd (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt (fun t ↦ -(exp (-t) / (t + 1)))
      (exp (-t) * ((t + 2) / (t + 1) ^ 2)) t := by
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ici.1 ht]
    refine (((hasDerivAt_neg t).exp.div ((hasDerivAt_id' t).add_const 1) ht1).neg).congr_deriv ?_
    field_simp
    ring
  have h0 (t : ℝ) (ht : t ∈ Ioi x) : 0 ≤ exp (-t) * ((t + 2) / (t + 1) ^ 2) := by
    have : 0 < t := hx.trans (mem_Ioi.1 ht)
    positivity
  have hlim : Tendsto (fun t ↦ -(exp (-t) / (t + 1))) atTop (𝓝 0) := by
    rw [← neg_zero]
    exact (tendsto_exp_neg_atTop_nhds_zero.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_id)).neg
  have h : ∫ t in Ioi x, exp (-t) * ((t + 2) / (t + 1) ^ 2) ≤ ∫ t in Ioi x, exp (-t) / t := by
    refine setIntegral_mono_on (integrableOn_Ioi_deriv_of_nonneg' hd h0 hlim)
      (integrableOn_exp_neg_div_Ioi_iff.2 hx) measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hx.trans (mem_Ioi.1 ht)
    rw [div_eq_mul_one_div (exp (-t))]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    rw [div_le_div_iff₀ (by positivity) ht0]
    nlinarith
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd h0 hlim, zero_sub, neg_neg,
    ← expIntegralE1_def] at h
  calc 1 / (x + 1) = exp x * (exp (-x) / (x + 1)) := by rw [← mul_div_assoc, ← exp_add]; simp
    _ ≤ _ := by gcongr

/-- The exponential integral is positive exactly on `(0, ∞)`. -/
@[simp]
lemma expIntegralE1_pos_iff : 0 < expIntegralE1 x ↔ 0 < x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · by_contra! hx
    simp [hx] at h
  · exact pos_of_mul_pos_right
      ((by positivity : 0 < 1 / (x + 1)).trans_le (one_div_add_one_le_exp_mul_expIntegralE1 hx))
      (exp_pos x).le

/-- The exponential integral is nonnegative. -/
lemma expIntegralE1_nonneg (x : ℝ) : 0 ≤ expIntegralE1 x := by
  rcases le_or_gt x 0 with hx | hx
  · simp [hx]
  · exact (expIntegralE1_pos_iff.2 hx).le

/-- The exponential integral `E₁(x)` is asymptotically equivalent to `exp (-x) / x` at infinity. -/
lemma expIntegralE1_isEquivalent_exp_neg_div :
    expIntegralE1 ~[atTop] fun x ↦ exp (-x) / x := by
  rw [isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop 0).mono fun x hx ↦ by positivity)]
  have h1 : Tendsto (fun x : ℝ ↦ 1 - 1 / (x + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).const_div_atTop 1
      |>.const_sub 1
  -- the quotient is `x * (exp x * E₁(x))`, between `x / (x + 1)` and `1`
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_gt_atTop 0] with x hx
    have h : (expIntegralE1 / fun x ↦ exp (-x) / x) x = x * (exp x * expIntegralE1 x) := by
      rw [Pi.div_apply, exp_neg]
      field_simp
    rw [h]
  · calc 1 - 1 / (x + 1) = x * (1 / (x + 1)) := by field_simp; ring
      _ ≤ _ := by gcongr; exact one_div_add_one_le_exp_mul_expIntegralE1 hx
  · calc x * (exp x * expIntegralE1 x) ≤ x * (1 / x) := by
          gcongr; exact exp_mul_expIntegralE1_le_one_div hx.le
      _ = 1 := by field_simp

/-! ### Derivative, monotonicity and measurability -/

/-- The derivative of the exponential integral at `x > 0` is `-exp (-x) / x`. -/
lemma hasDerivAt_expIntegralE1 (hx : 0 < x) :
    HasDerivAt expIntegralE1 (-(exp (-x) / x)) x := by
  rw [funext expIntegralE1_def]
  exact (integrableOn_exp_neg_div_Ioi_iff.2 (half_pos hx)).hasDerivAt_integral_Ioi
    (by fun_prop (disch := exact hx.ne')) (half_lt_self hx)

/-- The exponential integral is strictly decreasing on `(0, ∞)`. -/
lemma strictAntiOn_expIntegralE1 : StrictAntiOn expIntegralE1 (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · exact (hasDerivAt_expIntegralE1 (mem_Ioi.1 hx)).continuousAt.continuousWithinAt
  rw [interior_Ioi, mem_Ioi] at hx
  rw [(hasDerivAt_expIntegralE1 hx).deriv, neg_lt_zero]
  positivity

/-- The exponential integral is continuous outside of `0`. -/
lemma continuousAt_expIntegralE1 (hx : x ≠ 0) : ContinuousAt expIntegralE1 x := by
  rcases lt_or_gt_of_ne hx with hx | hx
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact (expIntegralE1_of_nonpos (mem_Iio.1 hy).le).symm
  · exact (hasDerivAt_expIntegralE1 hx).continuousAt

/-- The exponential integral is measurable. -/
@[fun_prop]
lemma measurable_expIntegralE1 : Measurable expIntegralE1 :=
  measurable_of_continuousOn_compl_singleton 0
    fun _ hx ↦ (continuousAt_expIntegralE1 hx).continuousWithinAt

/-! ### Integrals with the value `E₁` -/

/-- For `a > 0`, the integral of `exp (-(a * t)) / (t + b)` over `t > 0` is
`exp (a * b) * E₁(a * b)` [DLMF, (6.7.1)]. For `b ≤ 0` both sides are `0`. -/
lemma integral_exp_neg_mul_div_add (ha : 0 < a) (b : ℝ) :
    ∫ t in Ioi 0, exp (-(a * t)) / (t + b) = exp (a * b) * expIntegralE1 (a * b) := by
  -- the changes of variables `t ↦ t + b` and `t ↦ a * t`
  have h1 := (measurePreserving_add_right volume b).setIntegral_preimage_emb
    (MeasurableEquiv.addRight b).measurableEmbedding (fun t ↦ exp (-(a * t)) / (a * t)) (Ioi b)
  rw [integral_comp_mul_left_Ioi (fun t ↦ exp (-t) / t) b ha, preimage_add_const_Ioi, sub_self,
    ← expIntegralE1_def, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ha.ne'] at h1
  rw [← h1, ← mul_assoc, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have h2 : exp (-(a * t)) = exp (a * b) * exp (-(a * (t + b))) := by
    rw [← exp_add]
    ring_nf
  simp only [h2]
  field_simp

/-- For `x > 0`, the integral of `exp (-(x / t ^ 2)) / (t * (t ^ 2 + 1))` over `t > 0` is
`exp x * E₁(x) / 2`. -/
lemma integral_exp_neg_div_sq_div (hx : 0 < x) :
    ∫ t in Ioi 0, exp (-(x / t ^ 2)) / (t * (t ^ 2 + 1)) = exp x * expIntegralE1 x / 2 := by
  -- the change of variables `t ↦ t ^ (-2)` in `integral_exp_neg_mul_div_add`
  have h := integral_comp_rpow_Ioi (fun t ↦ exp (-(x * t)) / (t + 1)) (p := -2) (by norm_num)
  rw [integral_exp_neg_mul_div_add hx, mul_one] at h
  rw [← h, eq_div_iff two_ne_zero, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.1 ht
  have h2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by rw [rpow_neg ht0.le, rpow_two]
  have h3 : t ^ (-2 - 1 : ℝ) = (t ^ 3)⁻¹ := by
    rw [show (-2 - 1 : ℝ) = -(3 : ℕ) by norm_num, rpow_neg ht0.le, rpow_natCast]
  simp only [h2, h3, smul_eq_mul, abs_neg, Nat.abs_ofNat]
  field_simp
  ring

end Real
