/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Bregman.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bregman divergences to a moving comparator

For a function `f`, points `a t` with linear maps `J t` (derivatives of `f` at `a t`, in the
analysis of mirror descent) and comparators `u t`, the differences
`D_f(u t, a t) - D_f(u t, a (t + 1))` of the Bregman divergences `D_f(x, y) = f x - f y - J (x - y)`
telescope when the comparator is fixed. When it moves, the sum by parts leaves the drift
`∑ t < n - 1, (J (t + 1) - J 0) (u t - u (t + 1))`, which the dynamic regret of mirror descent
bounds by the path length of the comparators [Ora, Theorem 14.2].

## Main statements

* `LMLExplore.sum_bregDiv_sub_bregDiv_succ`: the sum by parts
  `∑ t < n, (D_f(u t, a t) - D_f(u t, a (t + 1))) =
    D_f(u (n - 1), a 0) - D_f(u (n - 1), a n) + ∑ t < n - 1, (J (t + 1) - J 0) (u t - u (t + 1))`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset

namespace LMLExplore

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [IsTopologicalAddGroup F]

/-- **Bregman divergences to moving comparators, summed by parts** [Ora, proof of Theorem 14.2].
For a function `f`, points `a t` with linear maps `J t` and comparators `u t`, with
`D_f(x, y, J) = f x - f y - J (x - y)` the Bregman divergence,
`∑ t < n, (D_f(u t, a t, J t) - D_f(u t, a (t + 1), J (t + 1))) =
  D_f(u (n - 1), a 0, J 0) - D_f(u (n - 1), a n, J n)
    + ∑ t < n - 1, (J (t + 1) - J 0) (u t - u (t + 1))`.
For a constant comparator the last sum vanishes and the left side telescopes. -/
theorem sum_bregDiv_sub_bregDiv_succ (f : E → F) (u a : ℕ → E) (J : ℕ → E →L[R] F) (n : ℕ) :
    ∑ t ∈ range n, (bregDiv f (u t) (a t) (J t) - bregDiv f (u t) (a (t + 1)) (J (t + 1))) =
      bregDiv f (u (n - 1)) (a 0) (J 0) - bregDiv f (u (n - 1)) (a n) (J n) +
        ∑ t ∈ range (n - 1), (J (t + 1) - J 0) (u t - u (t + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · simp
    · rw [sum_range_succ, ih]
      simp only [Nat.add_sub_cancel, sum_range_succ, bregDiv, map_sub, sub_apply]
      abel

end LMLExplore
