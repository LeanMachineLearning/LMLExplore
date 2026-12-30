/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Log

/-!
# Powers and the upper logarithm

Mathlib's `Nat.le_pow_clog` says that `n ≤ b ^ clog b n`. This file adds the matching upper bound:
for `n ≠ 0` and `b ≠ 0`, the power `b ^ clog b n` is at most `b n`, so that the powers of `b`
interpolate every `n ≠ 0` up to a factor `b`. It also compares the ends of the block
`b ^ m ≤ s < min n (b ^ (m + 1))` of the indices `s < n`, for `m < clog b n`.

## Main statements

* `Nat.pow_clog_le_mul`: `b ^ clog b n ≤ b * n` for `b ≠ 0` and `n ≠ 0`.
* `Nat.pow_le_min_pow_succ_of_lt_clog`: `b ^ m ≤ min n (b ^ (m + 1))` for `m < clog b n`.
-/

public section

namespace Nat

/-- For `b ≠ 0` and `n ≠ 0`, the power `b ^ clog b n` is at most `b * n`. -/
theorem pow_clog_le_mul {b n : ℕ} (hb : b ≠ 0) (hn : n ≠ 0) : b ^ clog b n ≤ b * n := by
  rcases Nat.eq_zero_or_pos (clog b n) with h0 | hpos
  · rw [h0, Nat.pow_zero]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hb hn)
  · rw [← Nat.succ_pred_eq_of_pos hpos, Nat.pow_succ']
    exact Nat.mul_le_mul_left b (pow_lt_of_lt_clog (Nat.pred_lt hpos.ne')).le

/-- For `m < clog b n`, the power `b ^ m` is at most `n` and at most the next power
`b ^ (m + 1)`. -/
theorem pow_le_min_pow_succ_of_lt_clog {b m n : ℕ} (h : m < clog b n) :
    b ^ m ≤ min n (b ^ (m + 1)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun hb ↦ by simp [hb] at h
  exact le_min (pow_lt_of_lt_clog h).le (Nat.pow_le_pow_right hb m.le_succ)

end Nat
