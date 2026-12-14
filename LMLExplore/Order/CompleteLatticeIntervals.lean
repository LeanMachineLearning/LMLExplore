/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Order-connected sets of conditionally complete linear orders

An order-connected set `s` of a conditionally complete linear order contains the interval
`[a, sSup s)` from any of its points `a` to its supremum.

## Main statements

* `Set.OrdConnected.Ico_csSup_subset`: `[a, sSup s) ⊆ s` for `a ∈ s`.
-/

public section

variable {α : Type*} [ConditionallyCompleteLinearOrder α] {s : Set α} {a : α}

/-- An order-connected set of a conditionally complete linear order contains the interval from any
of its points to its supremum, the supremum excluded. -/
theorem Set.OrdConnected.Ico_csSup_subset (hs : s.OrdConnected) (ha : a ∈ s) :
    Set.Ico a (sSup s) ⊆ s := fun _ hu ↦ by
  obtain ⟨b, hb, hub⟩ := exists_lt_of_lt_csSup ⟨a, ha⟩ hu.2
  exact hs.out ha hb ⟨hu.1, hub.le⟩
