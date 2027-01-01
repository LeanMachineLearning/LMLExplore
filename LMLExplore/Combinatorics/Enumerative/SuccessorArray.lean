/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Indicator
public import TauCeti.Combinatorics.Enumerative.SuccessorArray

/-!
# The number of visits of a sequence to a value, as a sum

## Main statements

* `TauCeti.cast_visitCount_eq_sum_indicator`: the number of visits `TauCeti.visitCount x a n` of a
  sequence `x` to a value `a` before the time `n` is the sum over `t < n` of the indicator of `{a}`
  at `x t`.
-/

public section

open Finset (range)

namespace TauCeti

/-- The number of visits of a sequence to the value `a` before the time `n` is the sum over `t < n`
of the indicator of `{a}` at `x t`. -/
lemma cast_visitCount_eq_sum_indicator {α R : Type*} [AddCommMonoidWithOne R] (x : ℕ → α) (a : α)
    (n : ℕ) : (visitCount x a n : R) = ∑ t ∈ range n, ({a} : Set α).indicator 1 (x t) := by
  classical
  simp [visitCount_eq_count, Nat.count_eq_card_filter_range, Set.indicator_apply]

end TauCeti
