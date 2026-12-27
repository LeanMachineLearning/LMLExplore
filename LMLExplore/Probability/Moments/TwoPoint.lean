/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Moments.Azuma

/-!
# Hoeffding's lemma for two-point laws, in hyperbolic form

Hoeffding's lemma for the centred laws on the two endpoints of an interval of length `2 a`, in the
form of Tau Ceti's `TauCeti.Probability.chord_le_exp`, bounds a chord of the exponential. At the
law for which the bound is the tightest, it reads `r cosh a ≤ 1 + log r + a ^ 2 / 2` with
`r = a / sinh a`. By convexity of the exponential,
`x + r exp (-x) ≤ 1 + log r + a ^ 2 / 2` for `|x| ≤ |a|`. The second inequality bounds the relative
entropy lost along a map on the fibers of which the log-density varies by at most `2 a`
(`LMLExplore.InformationTheory.KullbackLeibler.Partition`).

## Main statements

* `Real.div_sinh_mul_cosh_le`: `a / sinh a * cosh a ≤ 1 + log (a / sinh a) + a ^ 2 / 2` for every
  real `a`.
* `Real.add_div_sinh_mul_exp_neg_le`:
  `x + a / sinh a * exp (-x) ≤ 1 + log (a / sinh a) + a ^ 2 / 2` for `|x| ≤ |a|`.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963), 13–30.
-/

public section

namespace Real

/-- Hoeffding's lemma for the two-point laws on an interval of length `2 a`, at the law for which it
is the tightest: `r cosh a ≤ 1 + log r + a ^ 2 / 2` for `r = a / sinh a`. At `a = 0`, where Lean's
`r` is `0`, this is `0 ≤ 1`. -/
theorem div_sinh_mul_cosh_le (a : ℝ) :
    a / sinh a * cosh a ≤ 1 + log (a / sinh a) + a ^ 2 / 2 := by
  -- Both sides are even in `a`.
  wlog ha : 0 < a generalizing a
  · rcases (not_lt.1 ha).eq_or_lt with rfl | ha
    · simp
    · simpa using this (-a) (neg_pos.2 ha)
  have hs : 0 < sinh a := sinh_pos_iff.2 ha
  have hr : 0 < a / sinh a := div_pos ha hs
  have hrs : a / sinh a * sinh a = a := div_mul_cancel₀ a hs.ne'
  generalize a / sinh a = r at hr hrs ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = r * cosh a - 1 := ⟨_, rfl⟩
  -- The interval `[-a + t, a + t]` contains `0`: this is the inequality `h` at `a` and at `-a`.
  have h (x : ℝ) : x * (cosh x - sinh x) ≤ sinh x := by
    have h' := mul_le_mul_of_nonneg_right (add_one_le_exp (2 * x)) (exp_pos (-x)).le
    rw [← exp_add, show 2 * x + -x = x by ring] at h'
    rw [cosh_sub_sinh, sinh_eq]
    linarith
  have ht₁ := mul_le_mul_of_nonneg_left (h a) hr.le
  have ht₂ := mul_le_mul_of_nonneg_left (h (-a)) hr.le
  rw [cosh_neg, sinh_neg] at ht₂
  have hchord := TauCeti.Probability.chord_le_exp (a := -a + t) (b := a + t) (by nlinarith)
    (by nlinarith) (by linarith) 1
  -- The chord of the exponential over this interval has the value `exp t / r` at `0`.
  have hl : ((a + t) * exp (1 * (-a + t)) - (-a + t) * exp (1 * (a + t))) /
      (a + t - (-a + t)) = exp (t - log r) := by
    rw [exp_sub, exp_log hr, div_eq_div_iff (by linarith) hr.ne']
    simp only [one_mul, exp_add, ← cosh_add_sinh a, ← cosh_sub_sinh a]
    linear_combination -(2 * a * exp t) * ht - 2 * t * exp t * hrs
  have hr' : (‖a + t - (-a + t)‖₊ / 2 : ℝ) ^ 2 * 1 ^ 2 / 2 = a ^ 2 / 2 := by
    rw [coe_nnNorm, norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hl, hr', exp_le_exp] at hchord
  linarith

/-- For `|x| ≤ |a|` and `r = a / sinh a`, `x + r exp (-x) ≤ 1 + log r + a ^ 2 / 2`. At `a = 0`,
where Lean's `r` is `0`, this is `0 ≤ 1`. -/
theorem add_div_sinh_mul_exp_neg_le {a x : ℝ} (hx : |x| ≤ |a|) :
    x + a / sinh a * exp (-x) ≤ 1 + log (a / sinh a) + a ^ 2 / 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [show x = 0 by simpa using hx]
  have hs : sinh a ≠ 0 := sinh_ne_zero.2 ha
  have hr : 0 ≤ a / sinh a := by
    rcases ha.lt_or_gt with h | h
    · exact (div_pos_of_neg_of_neg h (sinh_neg_iff.2 h)).le
    · exact (div_pos h (sinh_pos_iff.2 h)).le
  have h := exp_mul_le_cosh_add_mul_sinh (t := -x / a)
    (by rwa [abs_div, abs_neg, div_le_one (abs_pos.2 ha)]) a
  rw [div_mul_cancel₀ _ ha] at h
  calc x + a / sinh a * exp (-x)
  _ ≤ x + a / sinh a * (cosh a + -x / a * sinh a) := by gcongr
  _ = a / sinh a * cosh a := by field_simp; ring
  _ ≤ _ := div_sinh_mul_cosh_le a

end Real
