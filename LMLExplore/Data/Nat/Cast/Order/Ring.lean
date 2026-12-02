/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# The product of the casts of two consecutive natural numbers

The cast of a natural number `n` into an ordered ring times the cast of `n` minus one is
nonnegative, although `n - 1` is negative for `n = 0`. Twice the number of pairs of `n` elements
(`Nat.cast_choose_two`) and the burn-in costs `K (K - 1)` of the tracking bounds of
`Identification/CumulativeTracking.lean` are of this form.

## Main statements

* `Nat.cast_mul_cast_sub_one_nonneg`: `0 ≤ n * (n - 1)` in an ordered ring.
-/

public section

namespace Nat

/-- In an ordered ring, the product `n * (n - 1)` of the casts of two consecutive natural numbers
is nonnegative. -/
theorem cast_mul_cast_sub_one_nonneg {α : Type*} [Ring α] [PartialOrder α] [IsOrderedRing α]
    (n : ℕ) : 0 ≤ (n : α) * (n - 1) := by
  rcases n with _ | n
  · simp
  · rw [Nat.cast_succ, add_sub_cancel_right]
    exact mul_nonneg (add_nonneg n.cast_nonneg zero_le_one) n.cast_nonneg

end Nat
