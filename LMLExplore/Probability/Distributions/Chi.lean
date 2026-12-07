/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.MonotoneLikelihoodRatio
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Chi.Moments
import LMLExplore.Probability.Moments.Basic

/-!
# Total positivity of the chi law

This file proves two order properties of Tau Ceti's chi law `chiMeasure k s`, of degree `k` and
scale `s`. Its densities `chiPDF k s` have a monotone likelihood ratio in the observation as the
scale grows. Its moment generating function `M` is totally positive of order two in the product
of two arguments: `M (δ₂ t₁) M (δ₁ t₂) ≤ M (δ₂ t₂) M (δ₁ t₁)` for `δ₁ ≤ δ₂` and `t₁ ≤ t₂`.

The second property is what makes the laws of the direction `Y / ‖Y‖` of a Gaussian vector
`Y ∼ 𝒩(δ v, I)` a family with a monotone likelihood ratio in `⟪Y / ‖Y‖, v⟫`: the density of that
direction with respect to the uniform law on the sphere is `exp (-δ² ‖v‖² / 2) M (δ ⟪x, v⟫)`, for
`M` the moment generating function of the chi law whose degree is the dimension
(`LMLExplore.Probability.Distributions.Gaussian.Polar`).

## Main statements

* `ProbabilityTheory.hasMonotoneLikelihoodRatio_chiPDF`: for every degree `k`, the chi densities
  `chiPDF k s`, indexed by the scale `s`, have a monotone likelihood ratio in the observation.
* `ProbabilityTheory.lintegral_chiMeasure_eq_lintegral_mul`: at positive degree, the lower
  Lebesgue integral of `g` against the chi law is that of `chiPDF k s * g`.
* `ProbabilityTheory.mgf_chiMeasure_mul_mgf_le_of_le`: at positive degree, the total positivity of
  order two of the moment generating function of the chi law in its scale and its argument.
* `ProbabilityTheory.mgf_chiMeasure_mul_mul_le`: the total positivity of order two of
  `(δ, t) ↦ M (δ t)`, for every degree and scale.

## Implementation notes

For `0 < t`, `M (δ t)` is the moment generating function at `δ` of the chi law of scale `t s`.
For `0 < t₁ ≤ t₂`, the inequality is then the stochastic dominance of
`ProbabilityTheory.lintegral_mul_mul_lintegral_le_of_monovary`, applied to the chi densities of
scales `t₁ s ≤ t₂ s` and to the nondecreasing function `x ↦ exp ((δ₂ - δ₁) x)`. The case
`t₁ ≤ t₂ < 0` reduces to it by `(δ, t) ↦ (-δ, -t)`, and when `t₁ ≤ 0 ≤ t₂` the inequality
compares the factors one by one, since `M` is nondecreasing.

## References

* [Kru54] W. Kruskal, *The monotonicity of the ratio of two noncentral t density functions*, Ann.
  Math. Statist. 25 (1954).
-/

public section

open MeasureTheory Real TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

/-- **The chi densities have a monotone likelihood ratio in the observation.** For every degree
`k`, the densities `chiPDF k s` of the chi laws, indexed by the scale `s`, have a monotone
likelihood ratio in the observation `x`. -/
theorem hasMonotoneLikelihoodRatio_chiPDF (k : ℝ) : HasMonotoneLikelihoodRatio (chiPDF k) id := by
  rw [hasMonotoneLikelihoodRatio_iff]
  intro s₁ s₂ hs y y' hy
  simp only [id_eq] at hy
  -- the densities vanish unless the degree, the scales and the observations are positive
  by_cases h : 0 < k ∧ 0 < s₁ ∧ 0 < y
  swap
  · rcases not_and_or.mp h with hk | h
    · simp [chiPDF_of_not_pos (k := k) (s := s₂) (x := y) (by tauto)]
    rcases not_and_or.mp h with hs₁ | hy0
    · simp [chiPDF_of_not_pos (k := k) (s := s₁) (x := y') (by tauto)]
    · simp [chiPDF_of_nonpos (k := k) (s := s₂) (le_of_not_gt hy0)]
  obtain ⟨hk, hs₁, hy0⟩ := h
  have hs₂ := hs₁.trans hs
  have hy0' := hy0.trans_le hy
  simp only [chiPDF_of_pos hk hs₁ hy0, chiPDF_of_pos hk hs₂ hy0, chiPDF_of_pos hk hs₁ hy0',
    chiPDF_of_pos hk hs₂ hy0']
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- the powers of `x / s` have the same product on both sides; the exponents are compared
  have hpow :
      (y / s₂) ^ (k - 1) * (y' / s₁) ^ (k - 1) = (y' / s₂) ^ (k - 1) * (y / s₁) ^ (k - 1) := by
    rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity)]
    ring_nf
  have hexp : exp (-(y / s₂) ^ 2 / 2) * exp (-(y' / s₁) ^ 2 / 2) ≤
      exp (-(y' / s₂) ^ 2 / 2) * exp (-(y / s₁) ^ 2 / 2) := by
    rw [← exp_add, ← exp_add, exp_le_exp, div_pow, div_pow, div_pow, div_pow]
    have h1 : 1 / s₂ ^ 2 ≤ 1 / s₁ ^ 2 := one_div_le_one_div_of_le (by positivity) (by gcongr)
    have h2 : y ^ 2 ≤ y' ^ 2 := by gcongr
    have key : y ^ 2 * (1 / s₂ ^ 2) + y' ^ 2 * (1 / s₁ ^ 2) ≥
        y' ^ 2 * (1 / s₂ ^ 2) + y ^ 2 * (1 / s₁ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h2)]
    simp only [div_eq_mul_one_div (y ^ 2), div_eq_mul_one_div (y' ^ 2)] at key ⊢
    linarith
  set c := (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2)
  calc c * (y / s₂) ^ (k - 1) * exp (-(y / s₂) ^ 2 / 2) / s₂ *
        (c * (y' / s₁) ^ (k - 1) * exp (-(y' / s₁) ^ 2 / 2) / s₁)
      = c ^ 2 / (s₁ * s₂) * ((y / s₂) ^ (k - 1) * (y' / s₁) ^ (k - 1)) *
          (exp (-(y / s₂) ^ 2 / 2) * exp (-(y' / s₁) ^ 2 / 2)) := by ring
    _ ≤ c ^ 2 / (s₁ * s₂) * ((y' / s₂) ^ (k - 1) * (y / s₁) ^ (k - 1)) *
          (exp (-(y' / s₂) ^ 2 / 2) * exp (-(y / s₁) ^ 2 / 2)) := by
        rw [hpow]
        gcongr
    _ = c * (y' / s₂) ^ (k - 1) * exp (-(y' / s₂) ^ 2 / 2) / s₂ *
          (c * (y / s₁) ^ (k - 1) * exp (-(y / s₁) ^ 2 / 2) / s₁) := by ring

/-- At positive degree `k`, the lower Lebesgue integral of a measurable `g` against the chi law
`chiMeasure k s` is the lower Lebesgue integral of `chiPDF k s * g`. -/
theorem lintegral_chiMeasure_eq_lintegral_mul {k : ℝ} (hk : 0 < k) (s : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g x ∂chiMeasure k s = ∫⁻ x, chiPDF k s x * g x := by
  rw [chiMeasure_eq_withDensity hk,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_chiPDF k s) hg]
  simp only [Pi.mul_apply]

/-- **Total positivity of the moment generating function of the chi law in scale and argument.**
At positive degree `k`, the moment generating functions `M_s` of the chi laws `chiMeasure k s`
satisfy `M_{s₁} (δ₂) M_{s₂} (δ₁) ≤ M_{s₂} (δ₂) M_{s₁} (δ₁)` for `s₁ ≤ s₂` and `δ₁ ≤ δ₂`. -/
theorem mgf_chiMeasure_mul_mgf_le_of_le {k : ℝ} (hk : 0 < k) {s₁ s₂ δ₁ δ₂ : ℝ}
    (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂) :
    mgf id (chiMeasure k s₁) δ₂ * mgf id (chiMeasure k s₂) δ₁ ≤
      mgf id (chiMeasure k s₂) δ₂ * mgf id (chiMeasure k s₁) δ₁ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg mgf_nonneg mgf_nonneg),
    ENNReal.ofReal_mul mgf_nonneg, ENNReal.ofReal_mul mgf_nonneg]
  have hdens (s a : ℝ) : ENNReal.ofReal (mgf id (chiMeasure k s) a) =
      ∫⁻ x, chiPDF k s x * ENNReal.ofReal (exp (a * x)) := by
    rw [ofReal_mgf (X := id) (integrable_exp_mul_id_chiMeasure k s a)]
    exact lintegral_chiMeasure_eq_lintegral_mul hk s (by fun_prop)
  simp only [hdens]
  -- the exponential at `δ₂` is the exponential at `δ₁` times one at `δ₂ - δ₁`, nondecreasing
  have hsplit (s y : ℝ) : chiPDF k s y * ENNReal.ofReal (exp (δ₁ * y)) *
      ENNReal.ofReal (exp ((δ₂ - δ₁) * y)) = chiPDF k s y * ENNReal.ofReal (exp (δ₂ * y)) := by
    rw [mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    ring_nf
  have h := lintegral_mul_mul_lintegral_le_of_monovary (μ := volume) (t := id)
    (p := fun y ↦ chiPDF k s₁ y * ENNReal.ofReal (exp (δ₁ * y)))
    (q := fun y ↦ chiPDF k s₂ y * ENNReal.ofReal (exp (δ₁ * y))) (by fun_prop) (by fun_prop)
    (fun y y' hy ↦ ?_) (f := fun y ↦ ENNReal.ofReal (exp ((δ₂ - δ₁) * y))) (by fun_prop)
    (fun y y' hy ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr hδ))))
  · simpa only [hsplit] using h
  calc chiPDF k s₂ y * ENNReal.ofReal (exp (δ₁ * y)) *
        (chiPDF k s₁ y' * ENNReal.ofReal (exp (δ₁ * y')))
      = chiPDF k s₂ y * chiPDF k s₁ y' *
          (ENNReal.ofReal (exp (δ₁ * y)) * ENNReal.ofReal (exp (δ₁ * y'))) := by ring
    _ ≤ chiPDF k s₂ y' * chiPDF k s₁ y *
          (ENNReal.ofReal (exp (δ₁ * y)) * ENNReal.ofReal (exp (δ₁ * y'))) :=
        mul_le_mul_left ((hasMonotoneLikelihoodRatio_chiPDF k).mul_le_mul hs hy) _
    _ = chiPDF k s₂ y' * ENNReal.ofReal (exp (δ₁ * y')) *
          (chiPDF k s₁ y * ENNReal.ofReal (exp (δ₁ * y))) := by ring

/-- **Total positivity of the moment generating function of the chi law.** For every degree `k`
and scale `s`, the moment generating function `M` of `chiMeasure k s` satisfies
`M (δ₂ t₁) M (δ₁ t₂) ≤ M (δ₂ t₂) M (δ₁ t₁)` for `δ₁ ≤ δ₂` and `t₁ ≤ t₂`: the function
`(δ, t) ↦ M (δ t)` is totally positive of order two. -/
theorem mgf_chiMeasure_mul_mul_le (k s : ℝ) {δ₁ δ₂ t₁ t₂ : ℝ} (hδ : δ₁ ≤ δ₂) (ht : t₁ ≤ t₂) :
    mgf id (chiMeasure k s) (δ₂ * t₁) * mgf id (chiMeasure k s) (δ₁ * t₂) ≤
      mgf id (chiMeasure k s) (δ₂ * t₂) * mgf id (chiMeasure k s) (δ₁ * t₁) := by
  set M := mgf id (chiMeasure k s)
  -- Step 1: in the degenerate cases, the law is `0` or the point mass at `0` and `M` is constant
  by_cases hks : 0 < k ∧ 0 < s
  swap
  · have hconst (a : ℝ) : M a = M 0 := by
      rcases not_and_or.mp hks with hk | hs
      · rcases (le_of_not_gt hk).lt_or_eq with hk | rfl
        · simp [M, chiMeasure_of_neg hk]
        by_cases hs : 0 < s
        · simp [M, chiMeasure_zero hs, mgf]
        · simp [M, chiMeasure_of_scale_nonpos (le_of_not_gt hs)]
      · simp [M, chiMeasure_of_scale_nonpos (le_of_not_gt hs)]
    rw [hconst (δ₂ * t₁), hconst (δ₁ * t₂), hconst (δ₂ * t₂), hconst (δ₁ * t₁)]
  obtain ⟨hk, hs⟩ := hks
  -- Step 2: `M (δ t)` is the moment generating function at `δ` of the chi law of scale `t s`
  have hscale {t : ℝ} (ht : 0 < t) (δ : ℝ) : M (δ * t) = mgf id (chiMeasure k (t * s)) δ := by
    rw [← chiMeasure_map_const_mul ht, mgf_id_map (by fun_prop), mul_comm]
    -- `fun x ↦ t * x` is `fun ω ↦ t * id ω`, up to unfolding `id`
    exact (mgf_const_mul (X := id) t).symm
  have hpos {t₁ t₂ δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) :
      M (δ₂ * t₁) * M (δ₁ * t₂) ≤ M (δ₂ * t₂) * M (δ₁ * t₁) := by
    rw [hscale ht₁, hscale (ht₁.trans_le ht), hscale (ht₁.trans_le ht), hscale ht₁]
    exact mgf_chiMeasure_mul_mgf_le_of_le hk (by gcongr) hδ
  -- Step 3: the sign cases of `t₁` and `t₂`
  rcases lt_or_ge 0 t₁ with ht₁ | ht₁
  · exact hpos hδ ht₁ ht
  rcases lt_or_ge t₂ 0 with ht₂ | ht₂
  · have h := hpos (neg_le_neg hδ) (neg_pos.mpr ht₂) (neg_le_neg ht)
    simp only [neg_mul_neg] at h
    rwa [mul_comm (M (δ₂ * t₂)), mul_comm (M (δ₂ * t₁))]
  -- when `t₁ ≤ 0 ≤ t₂`, compare the factors, `M` being nondecreasing
  have hmono {a b : ℝ} (hab : a ≤ b) : M a ≤ M b :=
    mgf_mono_of_ae_nonneg ((ae_pos_chiMeasure (s := s) hk).mono fun _ hx ↦ hx.le)
      (integrable_exp_mul_id_chiMeasure k s b) hab
  rw [mul_comm (M (δ₂ * t₂))]
  exact mul_le_mul (hmono (mul_le_mul_of_nonpos_right hδ ht₁))
    (hmono (mul_le_mul_of_nonneg_right hδ ht₂)) mgf_nonneg mgf_nonneg

end ProbabilityTheory
