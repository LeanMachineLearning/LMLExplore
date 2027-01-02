/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Data.ENat.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Comparing extended natural numbers with reals in `EReal`

A random time `t` with values in `WithTop ℕ` is compared with a real number `x` in `EReal`. For
`x ≥ 0`, the comparison is the one of `t` with the integer part `⌊x⌋₊`.

## Main statements

* `ENat.coe_toENNReal_le_coe_iff_le_natFloor`: `t ≤ x` in `EReal` if and only if `t ≤ ⌊x⌋₊`.
* `ENat.coe_lt_coe_toENNReal_iff_natFloor_lt`: `x < t` in `EReal` if and only if `⌊x⌋₊ < t`.
-/

public section

open scoped ENNReal

namespace ENat

variable {t : WithTop ℕ} {x : ℝ}

/-- An extended natural number `t` is at most a real `x ≥ 0`, in `EReal`, if and only if it is at
most the integer part of `x`. -/
theorem coe_toENNReal_le_coe_iff_le_natFloor (hx : 0 ≤ x) :
    ((toENNReal t : ℝ≥0∞) : EReal) ≤ (x : EReal) ↔ t ≤ (⌊x⌋₊ : WithTop ℕ) := by
  obtain rfl | ht := eq_or_ne t ⊤
  · have h : toENNReal (⊤ : WithTop ℕ) = ∞ := toENNReal_top
    simp [h]
  obtain ⟨n, rfl⟩ := WithTop.exists_eq_natCast_of_ne_top ht
  rw [toENNReal_withTop_natCast, Nat.cast_le, Nat.le_floor_iff hx, ← EReal.coe_le_coe_iff,
    ← ENNReal.ofReal_natCast, EReal.coe_ennreal_ofReal, max_eq_left n.cast_nonneg]

/-- A real `x ≥ 0` is less than an extended natural number `t`, in `EReal`, if and only if its
integer part is less than `t`. -/
theorem coe_lt_coe_toENNReal_iff_natFloor_lt (hx : 0 ≤ x) :
    (x : EReal) < ((toENNReal t : ℝ≥0∞) : EReal) ↔ (⌊x⌋₊ : WithTop ℕ) < t := by
  rw [← not_le, coe_toENNReal_le_coe_iff_le_natFloor hx, not_le]

end ENat
