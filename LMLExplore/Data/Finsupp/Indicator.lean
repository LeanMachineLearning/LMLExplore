/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Data.Finsupp.Indicator
public import Mathlib.Order.Interval.Set.Defs

/-!
# Indicators of finsets as finitely supported functions

Mathlib's `Finsupp.indicator s f` is the finitely supported function that is `f` on the finset `s`
and `0` elsewhere. For the constant function `1` it is the indicator of `s`, a weighting of the
points by `0` and `1`.

## Main statements

* `Finsupp.indicator_one_mem_Icc`: the values of the indicator of `s` are in `[0, 1]`.
-/

public section

namespace Finsupp

/-- The indicator of a finset `s`, with value `1` on `s` and `0` elsewhere, takes its values in
`[0, 1]`. -/
lemma indicator_one_mem_Icc {ι α : Type*} [Zero α] [One α] [Preorder α] [ZeroLEOneClass α]
    (s : Finset ι) (i : ι) : indicator s (fun _ _ ↦ (1 : α)) i ∈ Set.Icc 0 1 := by
  classical
  rw [indicator_apply]
  split_ifs <;> simp

end Finsupp
