/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.SuccessorArray

/-!
# The number of visits of a sequence to a value

Tau Ceti's `TauCeti.visitCount x a n` is the number of the times `t < n` with `x t = a`.

## Main statements

* `TauCeti.visitCount_eq_sum`: this number as a sum of indicators over the times.
-/

public section

namespace TauCeti

/-- The number of visits of `x` to `a` before `n` is the sum over `t < n` of the indicators of
`x t = a`. -/
lemma visitCount_eq_sum {α : Type*} [DecidableEq α] (x : ℕ → α) (a : α) (n : ℕ) :
    visitCount x a n = ∑ t ∈ Finset.range n, if x t = a then 1 else 0 := by
  rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter]

end TauCeti
