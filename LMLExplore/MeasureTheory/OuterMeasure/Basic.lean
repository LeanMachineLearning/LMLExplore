/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Topology.Order.OrderClosed

/-!
# Null sets of outer measures on a linear order

On a linear order with a second-countable topology in which the half-lines `(-∞, a]` are closed,
such as the real line, a set `s` is null for an outer measure as soon as the half-line `[a, ∞)`
from each of its points `a` is null. If the half-lines `[a, ∞)` are closed, the same holds with the
half-lines `(-∞, a]`. No measurability of `s` is needed.

## Main statements

* `MeasureTheory.measure_null_of_forall_measure_Ici_eq_zero`: if `μ (Ici a) = 0` for every
  `a ∈ s`, then `μ s = 0`.
* `MeasureTheory.measure_null_of_forall_measure_Iic_eq_zero`: if `μ (Iic a) = 0` for every
  `a ∈ s`, then `μ s = 0`.
-/

public section

open Set Topology
open scoped ENNReal

namespace MeasureTheory

/-- If the half-line `Ici a` is null for every point `a` of a set `s`, then `s` is null. -/
theorem measure_null_of_forall_measure_Ici_eq_zero {α F : Type*} [FunLike F (Set α) ℝ≥0∞]
    [OuterMeasureClass F α] [LinearOrder α] [TopologicalSpace α] [ClosedIicTopology α]
    [SecondCountableTopology α] {μ : F} {s : Set α} (h : ∀ a ∈ s, μ (Ici a) = 0) : μ s = 0 := by
  refine measure_null_of_locally_null s fun x hx ↦ ?_
  by_cases hmin : ∃ y ∈ s, y < x
  · obtain ⟨y, hy, hyx⟩ := hmin
    exact ⟨Ici y, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hyx), h y hy⟩
  · -- `x` is the least point of `s`
    push Not at hmin
    exact ⟨Ici x, Filter.mem_of_superset self_mem_nhdsWithin hmin, h x hx⟩

/-- If the half-line `Iic a` is null for every point `a` of a set `s`, then `s` is null. -/
theorem measure_null_of_forall_measure_Iic_eq_zero {α F : Type*} [FunLike F (Set α) ℝ≥0∞]
    [OuterMeasureClass F α] [LinearOrder α] [TopologicalSpace α] [ClosedIciTopology α]
    [SecondCountableTopology α] {μ : F} {s : Set α} (h : ∀ a ∈ s, μ (Iic a) = 0) : μ s = 0 :=
  -- `Iic a` in `α` is `Ici a` in `αᵒᵈ`
  measure_null_of_forall_measure_Ici_eq_zero (α := αᵒᵈ) h

end MeasureTheory
