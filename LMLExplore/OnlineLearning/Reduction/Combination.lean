/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Combining online learners

Several online learners for linear losses on a real vector space `E` can be combined by a
meta-learner that plays probability vectors over them [Ora, Section 6.10]. At each round `t`, each
learner `j` plays `xs j t`, the meta-learner plays weights `p t`, and the combination plays the
average `∑ j, p t j • xs j t`. After the linear loss `y t` is revealed, each learner receives `y t`,
and the meta-learner receives the loss vector `j ↦ y t (xs j t)` of the learners.

The regret of the combination splits, for every learner `i`, into the regret of the meta-learner
against the vertex `i`, for these loss vectors, and the regret of the learner `i`
(`sum_apply_sum_smul_sub`). The identity holds against moving comparators `u t`, so it bounds the
dynamic regret as well, and it needs no hypothesis on the weights: summing to one, they make the
first term the regret of a learner on the simplex. For convex losses, the subgradients at the
plays of the combination give the linear losses `y t`. Grids of learners with different
learning rates, combined in this way, adapt to the unknown best learning rate.

## Main statements

* `LMLExplore.OnlineLearning.sum_apply_sum_smul_sub`: the regret of the combination against
  comparators `u t` is the regret of the meta-learner against any learner `i` plus the regret of
  the learner `i` against `u t`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Section 6.10.
-/

public section

open Finset

namespace LMLExplore.OnlineLearning

variable {E F ι : Type*} [AddCommGroup E] [Module ℝ E] [FunLike F E ℝ] [LinearMapClass F ℝ E ℝ]
  [Fintype ι]

/-- **The regret of a combination of learners** [Ora, Section 6.10]. For linear losses `y t`,
plays `xs j t` of finitely many learners and weights `p t j`, the regret of the combined plays
`∑ j, p t j • xs j t` against comparators `u t` is, for every learner `i`, the regret of the
weights against the vertex `i`, for the losses `j ↦ y t (xs j t)`, plus the regret of the learner
`i` against `u t`:
`∑ t < n, y t (∑ j, p t j • xs j t - u t)
  = ∑ t < n, (∑ j, p t j * y t (xs j t) - y t (xs i t)) + ∑ t < n, y t (xs i t - u t)`. -/
theorem sum_apply_sum_smul_sub (y : ℕ → F) (p : ℕ → ι → ℝ) (xs : ι → ℕ → E) (u : ℕ → E) (i : ι)
    (n : ℕ) :
    ∑ t ∈ range n, y t (∑ j, p t j • xs j t - u t) =
      ∑ t ∈ range n, (∑ j, p t j * y t (xs j t) - y t (xs i t)) +
        ∑ t ∈ range n, y t (xs i t - u t) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  ring

end LMLExplore.OnlineLearning
