/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.EReal.Inv
import Statlib.ForMathlib.EReal

/-!
# Dividing an extended real by a real

## Main statements

* `EReal.sub_div_of_nonneg_right`: `(a - b) / c = a / c - b / c` for `0 ≤ c`, as Mathlib's
  `EReal.add_div_of_nonneg_right` for a sum.
* `EReal.coe_inv_mul`: multiplying an extended real `a` by the inverse `x⁻¹` of a real, taken in
  `ℝ` and cast to `EReal`, is dividing `a` by `x`. This holds also for `x = 0`, where both sides
  vanish. It converts between the forms `ε * log μ` and `log μ / r` of the bounds of a large
  deviation principle with speed `ε = r⁻¹`.
* `EReal.coe_nnreal_inv_natCast_mul`: the case of the speed `1 / n`, written `(n : ℝ≥0)⁻¹` as in
  `TauCeti.Probability.HasLDP`: multiplying `a` by `(n : ℝ≥0)⁻¹` is dividing `a` by `n`.
* `EReal.coe_le_div_natCast_iff`, `EReal.coe_lt_div_natCast_iff`, `EReal.div_natCast_le_coe_iff`,
  `EReal.div_natCast_lt_coe_iff`: for `0 < n`, comparing `y / n` with a real `r` is comparing `y`
  with the real `n * r`. They turn a bound on a normalized exponent into a bound on the exponent.
* `EReal.div_natCast_le_iff`: for `0 < n`, `y / n ≤ c` if and only if `y ≤ n * c`, for any
  extended real `c`.
* `EReal.iSup_div_natCast`: for `0 < n`, dividing by `n` commutes with suprema.
-/

public section

open scoped NNReal

namespace EReal

/-- Dividing by a nonnegative extended real distributes over a difference. -/
lemma sub_div_of_nonneg_right {a b c : EReal} (h : 0 ≤ c) : (a - b) / c = a / c - b / c := by
  rw [sub_eq_add_neg, add_div_of_nonneg_right h, EReal.neg_div, ← sub_eq_add_neg]

/-- Multiplying an extended real `a` by `x⁻¹`, for `x : ℝ`, is dividing `a` by `x`, also for
`x = 0`, where both sides vanish. -/
lemma coe_inv_mul (x : ℝ) (a : EReal) : ((x⁻¹ : ℝ) : EReal) * a = a / (x : EReal) := by
  rw [EReal.coe_inv, EReal.div_eq_inv_mul]

/-- Multiplying an extended real `a` by the speed `(n : ℝ≥0)⁻¹`, for `n : ℕ`, is dividing `a`
by `n`, also for `n = 0`, where both sides vanish. This is the form of the bounds of a large
deviation principle with speed `1 / n`. -/
lemma coe_nnreal_inv_natCast_mul (n : ℕ) (a : EReal) :
    (((n⁻¹ : ℝ≥0) : ℝ) : EReal) * a = a / (n : EReal) := by
  rw [NNReal.coe_inv, coe_inv_mul, NNReal.coe_natCast, EReal.coe_natCast]

variable {n : ℕ} {r : ℝ} {y : EReal}

/-- For `0 < n`, a real `r` is at most `y / n` if and only if the real `n * r` is at most `y`. -/
lemma coe_le_div_natCast_iff (hn : 0 < n) : (r : EReal) ≤ y / n ↔ ((n * r : ℝ) : EReal) ≤ y := by
  rw [le_div_iff_mul_le (by exact_mod_cast hn) (natCast_ne_top n), mul_comm, ← EReal.coe_natCast,
    ← coe_mul]

/-- For `0 < n`, a real `r` is below `y / n` if and only if the real `n * r` is below `y`. -/
lemma coe_lt_div_natCast_iff (hn : 0 < n) : (r : EReal) < y / n ↔ ((n * r : ℝ) : EReal) < y := by
  rw [lt_div_iff (by exact_mod_cast hn) (natCast_ne_top n), mul_comm, ← EReal.coe_natCast,
    ← coe_mul]

/-- For `0 < n`, `y / n` is at most a real `r` if and only if `y` is at most the real `n * r`. -/
lemma div_natCast_le_coe_iff (hn : 0 < n) : y / n ≤ r ↔ y ≤ ((n * r : ℝ) : EReal) := by
  rw [div_le_iff_le_mul (by exact_mod_cast hn) (natCast_ne_top n), ← EReal.coe_natCast, ← coe_mul]

/-- For `0 < n`, `y / n` is below a real `r` if and only if `y` is below the real `n * r`. -/
lemma div_natCast_lt_coe_iff (hn : 0 < n) : y / n < r ↔ y < ((n * r : ℝ) : EReal) := by
  rw [div_lt_iff (by exact_mod_cast hn) (natCast_ne_top n), mul_comm, ← EReal.coe_natCast,
    ← coe_mul]

/-- For `0 < n`, `y / n` is at most `c` if and only if `y` is at most `n * c`. -/
lemma div_natCast_le_iff (hn : 0 < n) {c : EReal} : y / n ≤ c ↔ y ≤ n * c :=
  div_le_iff_le_mul (by exact_mod_cast hn) (natCast_ne_top n)

/-- For `0 < n`, dividing by `n` commutes with suprema: `(⨆ i, f i) / n = ⨆ i, f i / n`. -/
lemma iSup_div_natCast {ι : Sort*} (hn : 0 < n) (f : ι → EReal) :
    (⨆ i, f i) / n = ⨆ i, f i / n :=
  le_antisymm ((div_natCast_le_iff hn).2 (iSup_le fun i ↦ (div_natCast_le_iff hn).1
    (le_iSup (fun i ↦ f i / n) i)))
    (iSup_le fun i ↦ div_le_div_right_of_nonneg (Nat.cast_nonneg' n) (le_iSup f i))

end EReal
