/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Finset.Update

/-!
# Functions that depend on a set of coordinates

## Main statements

* `DependsOn.apply_update_eq`: if `f` only depends on the coordinates in `s` and two points agree on
  the coordinates in `s` other than `i`, then `f` takes the same value at both once their `i`-th
  coordinates are set to the same value.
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

/-- If `f` only depends on the coordinates in `s` and the points `x` and `y` agree on the
coordinates in `s` other than `i`, then `f` takes the same value at `x` and `y` once their `i`-th
coordinates are set to `a`. This is `DependsOn.update` for a set `s` that need not be finite. -/
lemma DependsOn.apply_update_eq [DecidableEq ι] {f : (Π i, α i) → β} {s : Set ι}
    (hf : DependsOn f s) {i : ι} {x y : Π i, α i} (h : ∀ j ∈ s, j ≠ i → x j = y j) (a : α i) :
    f (Function.update x i a) = f (Function.update y i a) := by
  simp_rw [Function.update_eq_updateFinset]
  exact hf.updateFinset _ fun j hj ↦ h j hj.1 (by simpa using hj.2)
