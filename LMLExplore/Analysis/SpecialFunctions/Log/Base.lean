/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Logarithms in base `b`

## Main statements

* `Real.le_pow_natCeil_logb`, `Real.pow_natCeil_logb_lt_mul`: `x ≤ b ^ ⌈logb b x⌉₊` for `b > 1`,
  and `b ^ ⌈logb b x⌉₊ < b * x` if moreover `x ≥ 1`.
* `Real.inv_pow_natCeil_logb_inv_le`: `b⁻¹ ^ ⌈logb b x⁻¹⌉₊ ≤ x` for `b > 1` and `x > 0`, the number
  of halvings (for `b = 2`) after which a quantity of size `1` is at most `x`.
* `Nat.isLittleO_pow_log_natCast_atTop`: every power of the logarithm `Nat.log b n` is `o(n)`.

## Implementation notes

`Nat.isLittleO_pow_log_natCast_atTop` generalizes a bound on the square of `Nat.log 2` in
`EValuesResearch/Results/DesignLearningAux4.lean` (commit `cb8238f`) of the paper project
`RemyDegenne/evalues_research`.
-/

public section

open Filter Asymptotics

/-- For `b > 1`, the power of `b` with exponent `⌈log_b x⌉` is at least `x`. -/
theorem Real.le_pow_natCeil_logb {b : ℝ} (hb : 1 < b) (x : ℝ) :
    x ≤ b ^ ⌈Real.logb b x⌉₊ := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (pow_nonneg (one_pos.trans hb).le _)
  rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow hb hx]
  exact Nat.le_ceil _

/-- For `b > 1`, the power of `b` with exponent `⌈log_b x⌉` is less than `b * x`, for `x ≥ 1`. -/
theorem Real.pow_natCeil_logb_lt_mul {b x : ℝ} (hb : 1 < b) (hx : 1 ≤ x) :
    b ^ ⌈Real.logb b x⌉₊ < b * x := by
  have hb0 : 0 < b := one_pos.trans hb
  have hx0 : 0 < x := one_pos.trans_le hx
  rw [← Real.rpow_natCast, ← Real.lt_logb_iff_rpow_lt hb (mul_pos hb0 hx0),
    Real.logb_mul hb0.ne' hx0.ne', Real.logb_self_eq_one hb, add_comm]
  exact Nat.ceil_lt_add_one (Real.logb_nonneg hb hx)

/-- After `⌈log_b (1 / x)⌉` divisions by `b > 1`, `1` is at most `x > 0`. -/
theorem Real.inv_pow_natCeil_logb_inv_le {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    b⁻¹ ^ ⌈Real.logb b x⁻¹⌉₊ ≤ x := by
  rw [inv_pow]
  exact inv_le_of_inv_le₀ hx (Real.le_pow_natCeil_logb hb _)

namespace Nat

/-- Every power of the logarithm `Nat.log b n` of a natural number `n` is negligible compared to
`n`. -/
theorem isLittleO_pow_log_natCast_atTop (b k : ℕ) :
    (fun n : ℕ ↦ (Nat.log b n : ℝ) ^ k) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  -- `Nat.log b n ≤ log n / log b`
  have h : (fun n : ℕ ↦ (Nat.log b n : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log n := by
    refine (IsBigO.of_norm_le (g := fun n : ℕ ↦ Real.logb b n) fun n ↦ ?_).trans ?_
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Real.natLog_le_logb n b
    · simp_rw [Real.logb, div_eq_inv_mul]
      exact (isBigO_refl _ _).const_mul_left _
  exact (h.pow k).trans_isLittleO
    (Real.isLittleO_pow_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop)

end Nat
