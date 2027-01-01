/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.Nat.Init
public import Mathlib.Logic.Function.Basic

/-!
# Sequences of functions that factor through each other

Mathlib's `g.FactorsThrough f` means that `g` is constant on the fibers of `f`. For a sequence of
functions `f k` on the same type, each of which factors through the next one, every `f m` factors
through `f n` for `m ≤ n`. An example is a sequence of partitions that refine each other, written as
maps to their sets of cells.

## Main statements

* `Function.factorsThrough_of_forall_succ`: if `f k` factors through `f (k + 1)` for every `k`, then
  `f m` factors through `f n` for `m ≤ n`.

## Implementation notes

Adapted from `EValuesResearch/Results/ExplicitEProcesses/Refining.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`.
-/

public section

/-- For a sequence of functions `f k` such that `f k` factors through `f (k + 1)` for every `k`, the
function `f m` factors through `f n` for `m ≤ n`. -/
theorem Function.factorsThrough_of_forall_succ {α : Type*} {β : ℕ → Type*} {f : ∀ k, α → β k}
    (h : ∀ k, (f k).FactorsThrough (f (k + 1))) {m n : ℕ} (hmn : m ≤ n) :
    (f m).FactorsThrough (f n) :=
  Nat.le_induction (fun _ _ ↦ id) (fun k _ ih _ _ hxy ↦ ih (h k hxy)) n hmn
