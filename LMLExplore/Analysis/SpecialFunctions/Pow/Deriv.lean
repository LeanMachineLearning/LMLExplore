/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Derivatives of powers in the exponent, and first-order expansions of powers

A complement to `Mathlib/Analysis/SpecialFunctions/Pow/Deriv.lean`.

## Main statements

* `Real.hasDerivAt_const_rpow_sub_one_mul_div`: for `x > 0` with `log x ≠ 0`, the function
  `κ ↦ x ^ (κ - 1) (κ log x - 1) / (log x) ^ 2` is an antiderivative of `κ ↦ κ x ^ (κ - 1)`.
* `Real.exists_forall_abs_abs_add_rpow_sub_sub_le`: for `p ≥ 1` and `ε > 0`, there is `C` with
  `||a + b| ^ p - a ^ p - p a ^ (p - 1) b| ≤ ε a ^ (p - 1) |b| + C |b| ^ p` for all `a ≥ 0` and `b`.
-/

public section

namespace Real

/-- An antiderivative of `κ ↦ κ x ^ (κ - 1)`, for `x > 0` with `log x ≠ 0`. -/
theorem hasDerivAt_const_rpow_sub_one_mul_div {x : ℝ} (hx : 0 < x) (hlog : log x ≠ 0) (κ : ℝ) :
    HasDerivAt (fun κ ↦ x ^ (κ - 1) * (κ * log x - 1) / log x ^ 2) (κ * x ^ (κ - 1)) κ := by
  have h_pow : HasDerivAt (fun κ ↦ x ^ (κ - 1)) (x ^ (κ - 1) * log x) κ :=
    HasDerivAt.comp_sub_const κ 1 (hasStrictDerivAt_const_rpow hx (κ - 1)).hasDerivAt
  refine ((h_pow.mul (((hasDerivAt_id κ).mul_const (log x)).sub_const 1)).div_const
    (log x ^ 2)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- For `p ≥ 1` and `ε > 0`, there is `C` such that the first-order expansion of the power `p` at
`a ≥ 0` has an error of at most `ε a ^ (p - 1) |b| + C |b| ^ p`, for every increment `b`. -/
theorem exists_forall_abs_abs_add_rpow_sub_sub_le {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ a b : ℝ, 0 ≤ a →
      |(|a + b| ^ p - a ^ p - p * a ^ (p - 1) * b)| ≤ ε * a ^ (p - 1) * |b| + C * |b| ^ p := by
  have hp0 : 0 < p := one_pos.trans_le hp
  have hderiv : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := p) (by simp)
  obtain ⟨δ, hδ, hδle⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO_nhds_zero.1 hderiv).def hε |>.and
      (eventually_gt_nhds (neg_one_lt_zero (R := ℝ))))
  simp only [dist_zero_right, norm_eq_abs, zero_add, add_zero, one_rpow, smul_eq_mul] at hδle
  refine ⟨(δ⁻¹ + 1) ^ p + δ⁻¹ ^ p + p * δ⁻¹ ^ (p - 1), fun a b ha ↦ ?_⟩
  have hpow {x : ℝ} (hx : 0 ≤ x) : x ^ (p - 1) * x = x ^ p := by
    rw [← rpow_add_one' hx (by linarith), sub_add_cancel]
  rcases lt_or_ge |b| (δ * a) with hb | hb
  · -- Step 1: a small increment, by the derivative of the power at `1`
    have ha0 : 0 < a := (mul_pos_iff_of_pos_left hδ).1 ((abs_nonneg b).trans_lt hb)
    obtain ⟨h, h1⟩ := @hδle (b / a) (by rwa [abs_div, abs_of_pos ha0, div_lt_iff₀ ha0])
    have h2 : |a + b| ^ p - a ^ p - p * a ^ (p - 1) * b =
        a ^ p * ((1 + b / a) ^ p - 1 - b / a * p) := by
      have h3 : a + b = a * (1 + b / a) := by field_simp
      rw [h3, abs_of_pos (mul_pos ha0 (by linarith)), mul_rpow ha0.le (by linarith), ← hpow ha]
      field_simp
    rw [h2, abs_mul, abs_of_nonneg (rpow_nonneg ha p)]
    calc a ^ p * |(1 + b / a) ^ p - 1 - b / a * p| ≤ a ^ p * (ε * |b / a|) := by gcongr
      _ = ε * a ^ (p - 1) * |b| := by
        rw [abs_div, abs_of_pos ha0, ← hpow ha]
        field_simp
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · -- Step 2: a large increment, where every term is at most a multiple of `|b| ^ p`
    have hab : a ≤ δ⁻¹ * |b| := by rwa [← div_eq_inv_mul, le_div_iff₀' hδ]
    have h1 : |a + b| ^ p ≤ (δ⁻¹ + 1) ^ p * |b| ^ p := by
      rw [← mul_rpow (by positivity) (abs_nonneg b)]
      gcongr
      calc |a + b| ≤ |a| + |b| := abs_add_le a b
        _ ≤ (δ⁻¹ + 1) * |b| := by rw [abs_of_nonneg ha]; linarith
    have h2 : a ^ p ≤ δ⁻¹ ^ p * |b| ^ p := by
      rw [← mul_rpow (by positivity) (abs_nonneg b)]
      gcongr
    have h3 : a ^ (p - 1) * |b| ≤ δ⁻¹ ^ (p - 1) * |b| ^ p := by
      rw [← hpow (abs_nonneg b), ← mul_assoc, ← mul_rpow (by positivity) (abs_nonneg b)]
      gcongr
    calc |(|a + b| ^ p - a ^ p - p * a ^ (p - 1) * b)|
        ≤ |a + b| ^ p + a ^ p + p * (a ^ (p - 1) * |b|) := by
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
          · rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) p), abs_of_nonneg (rpow_nonneg ha p)]
          · rw [abs_mul, abs_mul, abs_of_pos hp0, abs_of_nonneg (by positivity), mul_assoc]
      _ ≤ (δ⁻¹ + 1) ^ p * |b| ^ p + δ⁻¹ ^ p * |b| ^ p + p * (δ⁻¹ ^ (p - 1) * |b| ^ p) := by
        gcongr
      _ = ((δ⁻¹ + 1) ^ p + δ⁻¹ ^ p + p * δ⁻¹ ^ (p - 1)) * |b| ^ p := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end Real
