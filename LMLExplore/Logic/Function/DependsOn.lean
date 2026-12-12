/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Order.Interval.Set.Defs

/-!
# Functions that depend on a set of coordinates

## Main statements

* `DependsOn.apply_update_eq`: if `f` depends on the coordinates before `n + 1` and two sequences
  agree before `n`, then `f` takes the same value at both once their `n`-th coordinates are set to
  the same value.
* `dependsOn_indicator_of_eqOn`: if membership in `A` and, on `A`, the function `f` are
  determined by the coordinates in `s`, then so is the indicator `A.indicator f`.
-/

public section

variable {ι : Type*} {α : ι → Type*} {β : Type*}

/-- If membership in `A` is determined by the coordinates in `s`, and so is `f` on `A`, then the
indicator `A.indicator f` only depends on the coordinates in `s`. -/
lemma dependsOn_indicator_of_eqOn [Zero β] {A : Set (Π i, α i)} {f : (Π i, α i) → β}
    {s : Set ι} (hA : ∀ ⦃x y : Π i, α i⦄, (∀ i ∈ s, x i = y i) → (y ∈ A ↔ x ∈ A))
    (hf : ∀ ⦃x y : Π i, α i⦄, (∀ i ∈ s, x i = y i) → x ∈ A → f y = f x) :
    DependsOn (A.indicator f) s := by
  intro x y h
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hA h).2 hx), hf h hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hA h).1 hx)]

/-- If `f` only depends on the coordinates before `n + 1` and the sequences `x` and `y` agree before
`n`, then `f` takes the same value at `x` and `y` once their `n`-th coordinates are set to `a`. -/
lemma DependsOn.apply_update_eq {α : ℕ → Type*} {f : (Π i, α i) → β} {n : ℕ}
    (hf : DependsOn f (Set.Iio (n + 1))) {x y : Π i, α i} (h : ∀ i < n, x i = y i) (a : α n) :
    f (Function.update x n a) = f (Function.update y n a) := by
  refine hf fun i hi ↦ ?_
  rcases eq_or_ne i n with rfl | hin
  · simp
  · rw [Function.update_of_ne hin, Function.update_of_ne hin,
      h i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (Set.mem_Iio.1 hi)) hin)]
