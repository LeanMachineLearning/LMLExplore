/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The logarithm of a natural number in base `b`

## Main statements

* `Nat.isLittleO_pow_log_natCast_atTop`: every power of the logarithm `Nat.log b n` is `o(n)`.

## Implementation notes

The statement generalizes a bound on the square of `Nat.log 2` in
`EValuesResearch/Results/DesignLearningAux4.lean` (commit `cb8238f`) of the paper project
`RemyDegenne/evalues_research`.
-/

public section

open Filter Asymptotics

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
