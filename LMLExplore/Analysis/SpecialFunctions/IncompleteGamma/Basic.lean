/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# The incomplete gamma function near the origin

Bounds on Tau Ceti's regularized lower incomplete gamma function
`P(s, x) = Γ(s)⁻¹ ∫ t in 0..x, t ^ (s - 1) * exp (-t)`, for `x ≥ 0`, which are sharp as `x → 0`:
`x ^ s * exp (-x) / Γ(s + 1) ≤ P(s, x) ≤ x ^ s / Γ(s + 1)`. As `P(s, l * ·)` is the distribution
function of the gamma law of shape `s` and rate `l`, they give the order of its lower tail.

## Main statements

* `LMLExplore.regularizedGamma_le_rpow_div_Gamma`: the upper bound.
* `LMLExplore.rpow_mul_exp_neg_div_Gamma_le_regularizedGamma`: the lower bound.
-/

public section

open MeasureTheory Real TauCeti

namespace LMLExplore

variable {s x : ℝ}

/-- `P(s, x) ≤ x ^ s / Γ(s + 1)` for `s ≥ 0` and `x ≥ 0`. -/
theorem regularizedGamma_le_rpow_div_Gamma (hs : 0 ≤ s) (hx : 0 ≤ x) :
    regularizedGamma s x ≤ x ^ s / Gamma (s + 1) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hle : lowerIncompleteGamma s x ≤ x ^ s / s := by
    rw [lowerIncompleteGamma_eq_integral hx]
    calc ∫ t in (0 : ℝ)..x, t ^ (s - 1) * exp (-t)
        ≤ ∫ t in (0 : ℝ)..x, t ^ (s - 1) := by
          refine intervalIntegral.integral_mono_on hx
            (intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 x)
            (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦ ?_
          exact mul_le_of_le_one_right (rpow_nonneg ht.1 _) (exp_le_one_iff.2 (neg_nonpos.2 ht.1))
      _ = x ^ s / s := by
          rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, zero_rpow hs.ne', sub_zero]
  have hG := Gamma_pos_of_pos hs
  rw [regularizedGamma_eq_div, Gamma_add_one hs.ne', ← div_div]
  gcongr

/-- `x ^ s * exp (-x) / Γ(s + 1) ≤ P(s, x)` for `s > 0` and `x ≥ 0`. -/
theorem rpow_mul_exp_neg_div_Gamma_le_regularizedGamma (hs : 0 < s) (hx : 0 ≤ x) :
    x ^ s * exp (-x) / Gamma (s + 1) ≤ regularizedGamma s x := by
  linarith [regularizedGamma_add_one hs hx, regularizedGamma_nonneg (s + 1) x]

end LMLExplore
