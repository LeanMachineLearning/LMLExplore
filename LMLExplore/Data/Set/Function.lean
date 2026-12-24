/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Set.Function

/-!
# Inverse of a function on a set

Mathlib's `Function.invFunOn f s` is an inverse of `f` on the set `s`: it sends a point `b` of
`f '' s` to a chosen `a ∈ s` with `f a = b`. It only depends on the values of `f` on `s`.

## Main statements

* `Set.EqOn.invFunOn_eq`: two functions equal on `s` have the same `Function.invFunOn` on `s`.
-/

public section

namespace Set

/-- `Function.invFunOn f s` only depends on the values of `f` on `s`. -/
theorem EqOn.invFunOn_eq {α β : Type*} [Nonempty α] {f g : α → β} {s : Set α} (h : EqOn f g s) :
    Function.invFunOn f s = Function.invFunOn g s := by
  ext1 b
  have hb : (fun a ↦ a ∈ s ∧ f a = b) = fun a ↦ a ∈ s ∧ g a = b := by
    ext a
    exact and_congr_right fun ha ↦ by rw [h ha]
  -- Both sides are, by definition, the same function of these predicates.
  exact congrArg (fun P : α → Prop ↦
    open scoped Classical in if h : ∃ a, P a then h.choose else Classical.choice ‹_›) hb

end Set
