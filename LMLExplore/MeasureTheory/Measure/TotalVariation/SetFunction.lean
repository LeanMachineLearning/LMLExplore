/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Basic.ENNReal.Operations

/-!
# The total-variation distance between sets of set functions

For two set functions `μ` and `ν` on a measurable space `α`, with values in `[0, ∞]`, the
supremum `⨆ s, ν s - μ s` over the measurable sets `s` measures how much more mass `ν` gives to
some event than `μ`. For two finitely additive measures of mass one, it is the total-variation
distance `⨆ s, |ν s - μ s|`, since `ν sᶜ - μ sᶜ = μ s - ν s`. The distance from a set `A` of set
functions to a set `B` is the infimum of this quantity over `μ ∈ A` and `ν ∈ B`.

The sets of interest are closures of sets of probability measures for the convergence on every
set: their members are finitely additive but in general not countably additive, which is why the
distance is defined on set functions rather than on measures.

## Main definitions

* `MeasureTheory.tvDistSets A B`: the infimum over `μ ∈ A` and `ν ∈ B` of `⨆ s, ν s - μ s`, over
  the measurable sets `s`.

## Main statements

* `MeasureTheory.tvDistSets_singleton_singleton`: for one set function on each side, the distance
  is `⨆ s, ν s - μ s`.
* `MeasureTheory.le_tvDistSets_iff`, `MeasureTheory.tvDistSets_le`: the distance is at least `c`
  exactly when it is for every pair of members, and at most the distance of every pair.
* `MeasureTheory.tvDistSets_empty_left`, `MeasureTheory.tvDistSets_empty_right`: the distance from
  or to the empty set is `∞`.
* `MeasureTheory.tvDistSets_anti`: the distance is antitone in both sets.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {A A' B B' : Set (Set α → ℝ≥0∞)} {μ ν : Set α → ℝ≥0∞}
  {c : ℝ≥0∞}

/-- The total-variation distance from the set functions of `A` to those of `B`: the infimum over
`μ ∈ A` and `ν ∈ B` of `⨆ s, ν s - μ s`, over the measurable sets `s`. -/
noncomputable def tvDistSets (A B : Set (Set α → ℝ≥0∞)) : ℝ≥0∞ :=
  ⨅ μ ∈ A, ⨅ ν ∈ B, ⨆ (s : Set α) (_ : MeasurableSet s), (ν s - μ s)

/-- The definition of the total-variation distance between sets of set functions. -/
theorem tvDistSets_def (A B : Set (Set α → ℝ≥0∞)) :
    tvDistSets A B = ⨅ μ ∈ A, ⨅ ν ∈ B, ⨆ (s : Set α) (_ : MeasurableSet s), (ν s - μ s) :=
  (rfl)

/-- The distance between two single set functions is `⨆ s, ν s - μ s`, over the measurable sets
`s`. -/
@[simp]
theorem tvDistSets_singleton_singleton (μ ν : Set α → ℝ≥0∞) :
    tvDistSets {μ} {ν} = ⨆ (s : Set α) (_ : MeasurableSet s), (ν s - μ s) := by
  simp [tvDistSets_def]

/-- The distance between two sets is at least `c` exactly when the distance between every member
of the first and every member of the second is. -/
theorem le_tvDistSets_iff : c ≤ tvDistSets A B ↔ ∀ μ ∈ A, ∀ ν ∈ B, c ≤ tvDistSets {μ} {ν} := by
  simp only [tvDistSets_def, le_iInf_iff, iInf_singleton]

/-- The distance between two sets is at most the distance between a member of the first and a
member of the second. -/
theorem tvDistSets_le (hμ : μ ∈ A) (hν : ν ∈ B) : tvDistSets A B ≤ tvDistSets {μ} {ν} :=
  le_tvDistSets_iff.1 le_rfl μ hμ ν hν

/-- The distance from the empty set is `∞`. -/
@[simp]
theorem tvDistSets_empty_left (B : Set (Set α → ℝ≥0∞)) : tvDistSets ∅ B = ∞ := by
  simp [tvDistSets_def]

/-- The distance to the empty set is `∞`. -/
@[simp]
theorem tvDistSets_empty_right (A : Set (Set α → ℝ≥0∞)) : tvDistSets A ∅ = ∞ := by
  simp [tvDistSets_def]

/-- The distance is antitone in both sets. -/
theorem tvDistSets_anti (hA : A ⊆ A') (hB : B ⊆ B') : tvDistSets A' B' ≤ tvDistSets A B :=
  le_tvDistSets_iff.2 fun _ hμ _ hν ↦ tvDistSets_le (hA hμ) (hB hν)

end MeasureTheory
