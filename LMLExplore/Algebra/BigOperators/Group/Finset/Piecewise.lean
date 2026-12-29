/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Products over a family with one entry replaced

Mathlib's `Finset.prod_update_of_mem` splits off the replaced factor of the product of a family
`Function.update f i b`. This file does the same for the product of the images `f j (g j)` of a
family `g` in which one entry is replaced.

## Main statements

* `Finset.prod_apply_update_of_mem`, `Finset.sum_apply_update_of_mem`: for `i ∈ s`,
  `∏ j ∈ s, f j (Function.update g i a j) = f i a * ∏ j ∈ s.erase i, f j (g j)`, and the same
  for sums.
-/

public section

namespace Finset

/-- The product over `s` of the `f j (g j)`, with the entry `g i` replaced by `a` for an `i ∈ s`, is
`f i a` times the product of the `f j (g j)` over the other `j ∈ s`. -/
@[to_additive /-- The sum over `s` of the `f j (g j)`, with the entry `g i` replaced by `a` for an
`i ∈ s`, is `f i a` plus the sum of the `f j (g j)` over the other `j ∈ s`. -/]
lemma prod_apply_update_of_mem {ι M : Type*} {α : ι → Type*} [DecidableEq ι] [CommMonoid M]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (f : ∀ j, α j → M) (g : ∀ j, α j) (a : α i) :
    ∏ j ∈ s, f j (Function.update g i a j) = f i a * ∏ j ∈ s.erase i, f j (g j) := by
  simp_rw [Function.apply_update f, prod_update_of_mem hi, sdiff_singleton_eq_erase]

end Finset
