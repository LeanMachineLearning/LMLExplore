/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed
import LMLExplore.Order.CompleteLatticeIntervals

/-!
# Maximal indices of continuous functions, and order-connected sets at their supremum

Let `g i` be finitely many functions, continuous at `x`, with values in a linear order with the
order-closed topology. An index that is not maximal at `x` is beaten by another index at `x`, hence
also near `x`. So near `x`, every index at which `g · x'` is maximal is already maximal at `x`: the
set of the maximal indices can only shrink near `x`. This is the upper hemicontinuity of the
correspondence `x ↦ argmax_i g i x`, used for instance for the answers of largest value in a
game. In particular, an index that is the unique maximal index at `x` is the unique maximal index
near `x`.

Let `s` be an order-connected set of a conditionally complete linear order with the order-closed
topology. If `s` has a least element, the only point of its closure outside `s` can be its
supremum, and when `s` is nonempty and bounded above and its supremum is not in `s`, the
neighbourhoods of the supremum within `s` are its neighbourhoods on the left.

## Main statements

* `LMLExplore.eventually_setOf_forall_le_subset`: near `x` within `s`, the indices at which
  finitely many functions continuous within `s` at `x` are maximal are maximal at `x`.
* `LMLExplore.eventually_forall_ne_lt_of_tendsto`: if finitely many functions have limits along a
  filter and the limit of index `i` is larger than all the others, then eventually the function of
  index `i` is larger than all the others.
* `Set.OrdConnected.eq_csSup_of_mem_closure`: a point of the closure of an order-connected set
  with a least element that is not in the set is its supremum.
* `Set.OrdConnected.nhdsWithin_csSup_eq_nhdsLT`: `𝓝[s] (sSup s) = 𝓝[<] (sSup s)` for `s`
  nonempty and bounded above with `sSup s ∉ s`.
-/

public section

open Filter Set Topology

namespace LMLExplore

variable {α ι δ : Type*} [TopologicalSpace α] [Finite ι] [LinearOrder δ] [TopologicalSpace δ]
  [OrderClosedTopology δ] {g : ι → α → δ} {s : Set α} {x : α}

/-- Let `g i` be finitely many functions, continuous within `s` at `x`, with values in a linear
order. Near `x` within `s`, every index `i` at which `g i x'` is maximal is an index at which
`g i x` is maximal. -/
lemma eventually_setOf_forall_le_subset (hg : ∀ i, ContinuousWithinAt (g i) s x) :
    ∀ᶠ x' in 𝓝[s] x, {i | ∀ j, g j x' ≤ g i x'} ⊆ {i | ∀ j, g j x ≤ g i x} := by
  -- An index that is not maximal at `x` is beaten by another one near `x`.
  have h : ∀ i, ∀ᶠ x' in 𝓝[s] x, (∀ j, g j x ≤ g i x) ∨ ∃ j, g i x' < g j x' := by
    intro i
    by_cases hi : ∀ j, g j x ≤ g i x
    · exact .of_forall fun _ ↦ .inl hi
    · obtain ⟨j, hj⟩ := not_forall.1 hi
      filter_upwards [(hg i).tendsto.eventually_lt (hg j).tendsto (not_le.1 hj)] with x' hx'
      exact .inr ⟨j, hx'⟩
  filter_upwards [eventually_all.2 h] with x' hx' i hi
  exact (hx' i).resolve_right fun ⟨j, hj⟩ ↦ (hi j).not_gt hj

/-- Let `f j` be finitely many functions with limits `y j` along a filter, in a linear order with
the order-closed topology. If `y i` is larger than all the other limits, then eventually `f i` is
larger than all the other functions. -/
lemma eventually_forall_ne_lt_of_tendsto {γ : Type*} {l : Filter γ} {f : ι → γ → δ} {y : ι → δ}
    {i : ι} (hf : ∀ j, Tendsto (f j) l (𝓝 (y j))) (hy : ∀ j ≠ i, y j < y i) :
    ∀ᶠ x in l, ∀ j ≠ i, f j x < f i x :=
  eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun hj ↦
    (hf j).eventually_lt (hf i) (hy j hj)

end LMLExplore

section ConditionallyCompleteLinearOrder

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
  [OrderClosedTopology α] {s : Set α} {a l : α}

/-- A point of the closure of an order-connected set with a least element that is not in the set
is the supremum of the set. -/
theorem Set.OrdConnected.eq_csSup_of_mem_closure (hs : s.OrdConnected) (ha : IsLeast s a)
    (hl : l ∈ closure s) (hls : l ∉ s) : l = sSup s := by
  have hal : a ≤ l := closure_minimal (fun _ hx ↦ mem_Ici.2 (ha.2 hx)) isClosed_Ici hl
  -- every point of `s` is below `l`, since otherwise `l ∈ [a, b] ⊆ s`
  have hlt : ∀ b ∈ s, b < l := fun b hb ↦ not_le.1 fun hlb ↦ hls (hs.out ha.1 hb ⟨hal, hlb⟩)
  have hbdd : BddAbove s := ⟨l, fun b hb ↦ (hlt b hb).le⟩
  exact (closure_minimal (fun _ hx ↦ mem_Iic.2 (le_csSup hbdd hx)) isClosed_Iic hl).antisymm
    (csSup_le ha.nonempty fun b hb ↦ (hlt b hb).le)

/-- At the supremum of a nonempty order-connected set bounded above that does not contain it, the
neighbourhoods within the set are the neighbourhoods on the left. -/
theorem Set.OrdConnected.nhdsWithin_csSup_eq_nhdsLT (hs : s.OrdConnected) (hne : s.Nonempty)
    (hb : BddAbove s) (h : sSup s ∉ s) : 𝓝[s] (sSup s) = 𝓝[<] (sSup s) := by
  have hsub : s ⊆ Iio (sSup s) := fun _ hu ↦ (le_csSup hb hu).lt_of_ne (ne_of_mem_of_not_mem hu h)
  obtain ⟨a, ha⟩ := hne
  refine le_antisymm (nhdsWithin_mono _ hsub) ?_
  rw [← nhdsWithin_Ico_eq_nhdsLT (hsub ha)]
  exact nhdsWithin_mono _ (hs.Ico_csSup_subset ha)

end ConditionallyCompleteLinearOrder
