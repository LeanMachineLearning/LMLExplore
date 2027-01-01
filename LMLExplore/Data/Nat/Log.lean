/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Log

/-!
# Powers below the upper logarithm

For `m < clog b n`, the power `b ^ m` is less than `n` (Mathlib's `Nat.pow_lt_of_lt_clog`). This
file compares the ends of the block `b ^ m ≤ s < min n (b ^ (m + 1))` of the indices `s < n`.

## Main statements

* `Nat.pow_le_min_pow_succ_of_lt_clog`: `b ^ m ≤ min n (b ^ (m + 1))` for `m < clog b n`.
-/

public section

namespace Nat

/-- For `m < clog b n`, the power `b ^ m` is at most `n` and at most the next power
`b ^ (m + 1)`. -/
theorem pow_le_min_pow_succ_of_lt_clog {b m n : ℕ} (h : m < clog b n) :
    b ^ m ≤ min n (b ^ (m + 1)) := by
  have hb : 0 < b := Nat.pos_of_ne_zero fun hb ↦ by simp [hb] at h
  exact le_min (pow_lt_of_lt_clog h).le (Nat.pow_le_pow_right hb m.le_succ)

end Nat
