/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.Order.Group.Abs

/-!
# Bounds of the indicators with value `1`

The indicator of a set with value `1` takes its values in `[0, 1]`, so the values of two such
indicators at two points are at distance at most `1`.

## Main statements

* `Set.indicator_one_mem_Icc`: `s.indicator 1 a ∈ Icc 0 1`.
* `Set.abs_indicator_one_sub_indicator_one_le`: `|s.indicator 1 a - t.indicator 1 b| ≤ 1`.
-/

public section

namespace Set

variable {α M : Type*}

/-- The indicator of a set, with value `1`, takes its values in `[0, 1]`. -/
lemma indicator_one_mem_Icc [Preorder M] [Zero M] [One M] [ZeroLEOneClass M] (s : Set α)
    (a : α) : s.indicator (1 : α → M) a ∈ Icc 0 1 :=
  ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) a,
    indicator_apply_le' (fun _ ↦ (Pi.one_apply a).le) fun _ ↦ zero_le_one⟩

/-- The values of the indicators of two sets, with value `1`, at two points are at distance at most
`1`. -/
lemma abs_indicator_one_sub_indicator_one_le [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] [One M] [ZeroLEOneClass M] (s t : Set α) (a b : α) :
    |s.indicator (1 : α → M) a - t.indicator 1 b| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (indicator_one_mem_Icc s a).1 (indicator_one_mem_Icc s a).2
    (indicator_one_mem_Icc t b).1 (indicator_one_mem_Icc t b).2

end Set
