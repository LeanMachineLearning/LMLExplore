/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Topology.Order.OrderClosed

/-!
# Outer measures: null sets on a linear order, and changes of a sequence of functions

On a linear order with a second-countable topology in which the half-lines `(-∞, a]` are closed,
such as the real line, a set `s` is null for an outer measure as soon as the half-line `[a, ∞)`
from each of its points `a` is null. If the half-lines `[a, ∞)` are closed, the same holds with the
half-lines `(-∞, a]`. No measurability of `s` is needed.

For a sequence of functions `f n`, the outer measure of the points at which `f` changes in a window
of indices is at most the sum of those of the points at which it changes at each step.

## Main statements

* `MeasureTheory.measure_null_of_forall_measure_Ici_eq_zero`: if `μ (Ici a) = 0` for every
  `a ∈ s`, then `μ s = 0`.
* `MeasureTheory.measure_null_of_forall_measure_Iic_eq_zero`: if `μ (Iic a) = 0` for every
  `a ∈ s`, then `μ s = 0`.
* `MeasureTheory.measure_exists_ne_le_sum`: the points at which some `f m`, `p ≤ m ≤ n`, differs
  from `f n` have outer measure at most `∑ m ∈ Ico p n, μ {x | f (m + 1) x ≠ f m x}`.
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

/-- **The changes of a sequence of functions in a window**: the set of the points at which some
`f m` with `p ≤ m ≤ n` differs from `f n` has an outer measure at most the sum, over the steps `m`
from `p` to `n - 1`, of those of the sets of the points at which `f (m + 1)` differs from `f m`. -/
theorem measure_exists_ne_le_sum {α β F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α]
    (μ : F) (f : ℕ → α → β) (p n : ℕ) :
    μ {x | ∃ m ∈ Finset.Icc p n, f m x ≠ f n x} ≤
      ∑ m ∈ Finset.Ico p n, μ {x | f (m + 1) x ≠ f m x} := by
  rcases lt_or_ge n p with hnp | hpn
  · simp [Finset.Icc_eq_empty_of_lt hnp]
  induction n, hpn using Nat.le_induction with
  | base => simp
  | succ n hpn ih =>
    rw [Finset.sum_Ico_succ_top hpn]
    refine (measure_mono fun x hx ↦ ?_).trans
      ((measure_union_le {x | ∃ m ∈ Finset.Icc p n, f m x ≠ f n x} _).trans (by gcongr))
    obtain ⟨m, hm, hne⟩ := hx
    by_cases hstep : f (n + 1) x = f n x
    · refine Or.inl ⟨m, ?_, by rwa [← hstep]⟩
      have hmn : m ≠ n + 1 := by
        rintro rfl
        exact hne rfl
      rw [Finset.mem_Icc] at hm ⊢
      omega
    · exact Or.inr hstep

end MeasureTheory
