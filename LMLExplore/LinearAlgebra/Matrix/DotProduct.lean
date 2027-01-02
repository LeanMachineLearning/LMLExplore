/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Matrix.Mul

/-!
# Dot products: bounds, and the indicators of the points

A vector indexed by a finite type is the linear combination of the indicators of the points with its
coordinates: this writes a function on a finite type as a dot product.

A dot product `u ⬝ᵥ x` over a linearly ordered ring is at most `(∑ a, |u a|) ρ` in absolute value
when every coordinate of `x` is at most `ρ` in absolute value: the `ℓ¹`–`ℓ^∞` Hölder bound.

## Main statements

* `LMLExplore.abs_dotProduct_le_sum_abs_mul`: `|u ⬝ᵥ x| ≤ (∑ a, |u a|) ρ` when `|x a| ≤ ρ` for
  every `a`.
* `LMLExplore.dotProduct_indicator_singleton`: `v ⬝ᵥ fun j ↦ ({j} : Set α).indicator 1 i = v i`.
-/

public section

namespace LMLExplore

variable {α R : Type*} [Fintype α] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- A vector `x` with coordinates at most `ρ` in absolute value has
`|u ⬝ᵥ x| ≤ (∑ a, |u a|) ρ`. -/
theorem abs_dotProduct_le_sum_abs_mul (u : α → R) {x : α → R} {ρ : R} (hx : ∀ a, |x a| ≤ ρ) :
    |u ⬝ᵥ x| ≤ (∑ a, |u a|) * ρ :=
  calc |u ⬝ᵥ x| ≤ ∑ a, |u a * x a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, |u a| * ρ := Finset.sum_le_sum fun a _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx a) (abs_nonneg _)
    _ = (∑ a, |u a|) * ρ := by rw [Finset.sum_mul]

/-- The linear combination of the indicators of the points, with the coordinates of a vector `v`
indexed by a finite type as coefficients, is the function `v`. -/
@[simp]
lemma dotProduct_indicator_singleton {α R : Type*} [Fintype α] [NonAssocSemiring R] (v : α → R)
    (i : α) : (v ⬝ᵥ fun j ↦ ({j} : Set α).indicator 1 i) = v i := by
  classical
  simp [dotProduct, Set.indicator_apply]

end LMLExplore
