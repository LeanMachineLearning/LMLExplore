/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Diagonal selection along a filter

Let `P 0, P 1, …` be countably many requirements, each of which can be met for all indices `i` far
enough along a filter `l`. One choice meets them all, each of them eventually, if the number of
requirements that it tries to meet at the index `i` grows slowly enough. This needs a function
`u : ι → ℕ` that tends to infinity along `l`: `⌊b⌋₊` for scales `b → ∞`, `⌊log (1 / δ)⌋₊` for
levels `δ → 0`.

There are two forms. In the first one, the choice is the index `t i` of a requirement, with
`t i → ∞`. In the second one, the requirements `P j i y` bear on an element `y`, they are stronger
and stronger, and the choice `y i` also satisfies a constraint `V i` that has to hold at every
index, and not only eventually: for instance, `y i` is a procedure that has to be valid at every
scale `i`, and `P j i` bounds its cost.

## Main statements

* `Filter.Tendsto.exists_tendsto_atTop_of_forall_eventually`: diagonal indices.
* `Filter.Tendsto.exists_forall_and_forall_eventually`: diagonal selection, with a constraint at
  every index.

## Implementation notes

The function `u` cannot be omitted. For the requirements `P j i y ↔ j ≤ y` on natural numbers `y`,
which can be met at every index, a choice that meets them all eventually is a function that tends to
infinity along `l`, and there is none if, for instance, `l` is a principal filter.

This file is adapted from `EValuesResearch/ForLMLExplore/Order/DiagonalSelection.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

namespace Filter.Tendsto

variable {ι β : Type*} {l : Filter ι} {u : ι → ℕ}

/-- **Diagonal indices.** If some function `u : ι → ℕ` tends to infinity along `l`, and if every
property `P n` holds eventually along `l`, then there are indices `t i` that tend to infinity along
`l` such that `P (t i) i` holds eventually. For `l = atTop` on `ℕ` and `u = id`, this is
`TauCeti.exists_tendsto_atTop_of_forall_eventually`. -/
theorem exists_tendsto_atTop_of_forall_eventually (hu : Tendsto u l atTop) {P : ℕ → ι → Prop}
    (hP : ∀ n, ∀ᶠ i in l, P n i) :
    ∃ t : ι → ℕ, Tendsto t l atTop ∧ ∀ᶠ i in l, P (t i) i := by
  classical
  -- `t i` is the largest `n ≤ u i` with `P n i`
  refine ⟨fun i ↦ Nat.findGreatest (fun n ↦ P n i) (u i), tendsto_atTop.2 fun m ↦ ?_, ?_⟩
  · filter_upwards [hP m, hu.eventually_ge_atTop m] with i h1 h2
    exact Nat.le_findGreatest h2 h1
  · filter_upwards [hP 0] with i hi
    exact Nat.findGreatest_spec (P := fun n ↦ P n i) (Nat.zero_le _) hi

/-- **Diagonal selection.** Suppose that some function `u : ι → ℕ` tends to infinity along `l`, that
some `y` satisfies `V i` for every `i`, and that for every `j`, for `i` eventually along `l`, some
`y` satisfies both `V i` and `P j i`, where `P j i y` is antitone in `j`. Then there is a choice
`y i` that satisfies `V i` for every `i`, and `P j i` eventually along `l`, for every `j`. -/
theorem exists_forall_and_forall_eventually (hu : Tendsto u l atTop) {V : ι → β → Prop}
    {P : ℕ → ι → β → Prop} (hV : ∀ i, ∃ y, V i y) (hP : ∀ j, ∀ᶠ i in l, ∃ y, V i y ∧ P j i y)
    (hanti : ∀ i y, Antitone fun j ↦ P j i y) :
    ∃ y : ι → β, (∀ i, V i (y i)) ∧ ∀ j, ∀ᶠ i in l, P j i (y i) := by
  obtain ⟨t, ht, htP⟩ := hu.exists_tendsto_atTop_of_forall_eventually hP
  have h (i : ι) : ∃ y, V i y ∧ ((∃ y', V i y' ∧ P (t i) i y') → P (t i) i y) := by
    by_cases hi : ∃ y, V i y ∧ P (t i) i y
    · exact hi.imp fun y hy ↦ ⟨hy.1, fun _ ↦ hy.2⟩
    · exact (hV i).imp fun y hy ↦ ⟨hy, fun hi' ↦ absurd hi' hi⟩
  choose y hyV hyP using h
  refine ⟨y, hyV, fun j ↦ ?_⟩
  filter_upwards [htP, ht.eventually_ge_atTop j] with i hi hj
  exact hanti i (y i) hj (hyP i hi)

end Filter.Tendsto
