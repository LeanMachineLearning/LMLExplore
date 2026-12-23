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

/-- After `⌈log_b (1 / x)⌉` divisions by `b > 1`, `1` is at most `x > 0`. -/
theorem Real.inv_pow_natCeil_logb_inv_le {b x : ℝ} (hb : 1 < b) (hx : 0 < x) :
    b⁻¹ ^ ⌈Real.logb b x⁻¹⌉₊ ≤ x := by
  have h := (Real.logb_le_iff_le_rpow hb (inv_pos.2 hx)).1 (Nat.le_ceil (Real.logb b x⁻¹))
  rw [Real.rpow_natCast] at h
  rw [inv_pow]
  exact inv_le_of_inv_le₀ hx h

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
