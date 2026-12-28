/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Suprema of right-continuous functions over a dense set

On a densely ordered linear order without a largest element, the supremum of a right-continuous
function is its supremum over a dense family of points, since every point is a limit of larger
points of the family. For a function on `ℝ`, it is the supremum over the rational numbers. Mathlib
has this for continuous functions on any space (`Dense.ciSup'`).

## Main statements

* `DenseRange.ciSup_comp_of_isRightContinuous`: `⨆ i, f (e i) = ⨆ x, f x` for `f` right-continuous,
  with values in a conditionally complete linear order, and `e` with a dense range.
-/

public section

open Set

/-- On a densely ordered linear order without a largest element, the supremum of a right-continuous
function over a family of points with a dense range is its supremum over the whole space. The
function does not need to be bounded above. -/
theorem DenseRange.ciSup_comp_of_isRightContinuous {ι X Y : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X] [NoMaxOrder X]
    [ConditionallyCompleteLinearOrder Y] [TopologicalSpace Y] [ClosedIicTopology Y] {e : ι → X}
    (he : DenseRange e) {f : X → Y} (hf : IsRightContinuous f) : ⨆ i, f (e i) = ⨆ x, f x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have := e.isEmpty
    rw [iSup_of_empty', iSup_of_empty']
  have := he.nonempty_iff.2 hX
  -- a value `f x` is a limit of values `f (e i)` with `x < e i`
  have hclosure : range f ⊆ closure (range fun i ↦ f (e i)) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure (Ioi x ∩ range e) := by
      refine closure_minimal (he.open_subset_closure_inter isOpen_Ioi) isClosed_closure ?_
      rw [closure_Ioi]
      exact self_mem_Ici
    refine closure_mono ?_ (((hf x).mono inter_subset_left).mem_closure_image hx)
    rintro _ ⟨_, ⟨-, i, rfl⟩, rfl⟩
    exact mem_range_self i
  have hsub : (range fun i ↦ f (e i)) ⊆ range f := range_comp_subset_range e f
  by_cases h : BddAbove (range f)
  · exact ((isLUB_iff_of_subset_of_subset_closure hsub hclosure).1
      (isLUB_ciSup (h.mono hsub))).unique (isLUB_ciSup h)
  · have h' : ¬BddAbove (range fun i ↦ f (e i)) := fun h' ↦ h (h'.closure.mono hclosure)
    rw [ciSup_of_not_bddAbove h', ciSup_of_not_bddAbove h]
