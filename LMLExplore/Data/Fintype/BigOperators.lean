/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting functions with a coordinatewise condition

The functions `f : ∀ i, α i` with `Q i (f i)` for every `i` form the box
`Fintype.piFinset fun i ↦ {a | Q i a}`, so there are `∏ i, #{a | Q i a}` of them. The lower
bound for e-BH on running maxima
(`LMLExplore.EValues.Examples.MultipleTesting.RunningMaxima.LowerBound`) counts the height vectors
in a fiber of its information this way.

There are finitely many functions from a finite type to `ℕ` whose sum is at most a given bound.

## Main statements

* `Fintype.card_filter_forall`: the number of functions satisfying a coordinatewise condition is
  the product of the numbers of values satisfying it at each coordinate.
* `Fintype.finite_setOf_sum_le`: the set of the functions whose sum is at most `k` is finite, for
  values in `ℕ` or in another canonically ordered monoid with finite initial segments.

## Implementation notes

The statement of `Fintype.card_filter_forall` and its proof are adapted from the helper
`card_filter_forall` of `EValuesResearch/Results/RunningMaxima.lean` (commit `ffba78a`) in the paper
project `RemyDegenne/evalues_research`, stated there for functions `Fin (n + 1) → Fin (n + 1)`.
-/

public section

namespace Fintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- The number of functions `f : ∀ i, α i` with `Q i (f i)` for every `i` is the product over `i`
of the number of values `a : α i` with `Q i a`. -/
theorem card_filter_forall (Q : ∀ i, α i → Prop)
    [∀ i, DecidablePred (Q i)] [DecidablePred fun f : ∀ i, α i ↦ ∀ i, Q i (f i)] :
    (Finset.univ.filter fun f : ∀ i, α i ↦ ∀ i, Q i (f i)).card =
      ∏ i, (Finset.univ.filter (Q i)).card := by
  rw [← card_piFinset]
  congr 1
  ext f
  simp [mem_piFinset]

omit [DecidableEq ι] in
/-- The functions from a finite type to `ℕ` whose sum is at most `k` are finitely many. The values
can also be in a canonically ordered additive monoid in which the elements below each element are
finitely many. -/
theorem finite_setOf_sum_le {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [CanonicallyOrderedAdd M] [LocallyFiniteOrderBot M] (k : M) :
    {f : ι → M | ∑ i, f i ≤ k}.Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_Iic k).subset fun _ hf i ↦
    (Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ i)).trans hf

end Fintype
