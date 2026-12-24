/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Data.Nat.Set
import Mathlib.Order.GaloisConnection.Basic

/-!
# Birkhoff sums on invariant sets, and orbits with bounded Birkhoff sums

Two complements to Mathlib's `Mathlib.Dynamics.BirkhoffSum.Basic`, for a self-map `T` of a type
with no other structure.

## Main statements

* `LMLExplore.birkhoffSum_indicator`: the Birkhoff sums of the restriction of `f` to an
  invariant set are the restrictions of the Birkhoff sums of `f`.
* `LMLExplore.bddAbove_range_birkhoffSum_apply_iff`: the Birkhoff sums of `f` are bounded
  above along the orbit of `T x` if and only if they are along the orbit of `x`.

## Implementation notes

Both statements are adapted from
`EValuesResearch/ForLMLExplore/Dynamics/BirkhoffSum/Pointwise.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set

namespace LMLExplore

variable {α M : Type*} {T : α → α}

/-- If the set `s` is invariant under `T`, the Birkhoff sums of the restriction of `f` to `s` are
the restrictions to `s` of the Birkhoff sums of `f`. -/
theorem birkhoffSum_indicator [AddCommMonoid M] {s : Set α} (hs : T ⁻¹' s = s) (f : α → M)
    (n : ℕ) : birkhoffSum T (s.indicator f) n = s.indicator (birkhoffSum T f n) := by
  have hmem (k : ℕ) (x : α) : T^[k] x ∈ s ↔ x ∈ s := by
    rw [← mem_preimage, preimage_iterate_eq, Function.iterate_fixed hs k]
  ext x
  by_cases hx : x ∈ s <;> simp [birkhoffSum, indicator, hmem, hx]

/-- The Birkhoff sums of `f` are bounded above along the orbit of `T x` if and only if they are
bounded above along the orbit of `x`. -/
theorem bddAbove_range_birkhoffSum_apply_iff [AddCommGroup M] [Preorder M] [IsDirectedOrder M]
    [AddLeftMono M] (T : α → α) (f : α → M) (x : α) :
    BddAbove (range fun n ↦ birkhoffSum T f n (T x)) ↔
      BddAbove (range fun n ↦ birkhoffSum T f n x) := by
  have h : range (fun n ↦ birkhoffSum T f (n + 1) x) =
      OrderIso.addLeft (f x) '' range fun n ↦ birkhoffSum T f n (T x) := by
    rw [← range_comp]
    exact congrArg range (funext fun n ↦ birkhoffSum_succ_apply' T f n x)
  rw [← (OrderIso.addLeft (f x)).bddAbove_image, ← h,
    ← Nat.range_of_succ fun n ↦ birkhoffSum T f n x, bddAbove_union]
  simp [Function.comp_def]

end LMLExplore
