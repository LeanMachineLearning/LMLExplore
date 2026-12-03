/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Spreading the arguments of a convex function on the real line

A convex function `f` on an interval of the real line grows when its arguments are spread apart
with their sum kept fixed: if `x ≤ a ≤ y` and `a + b = x + y`, then `f a + f b ≤ f x + f y`.
Applied repeatedly with `x = 0`, this shows that the sum `∑ i ∈ s, f (a i)` over nonnegative
arguments of fixed sum is largest when all the mass sits on one argument:
`∑ i ∈ s, f (a i) ≤ f (∑ i ∈ s, a i) + (#s - 1) f 0`. This is how the maximum of a convex function
of separable form `∑ i, f (a i)` over a scaled simplex `{a ≥ 0, ∑ i, a i = T}` is found at a vertex.

## Main statements

* `ConvexOn.map_add_map_le_map_add_map`: `f a + f b ≤ f x + f y` for `x ≤ a ≤ y` and
  `a + b = x + y`.
* `ConvexOn.sum_map_le_map_sum_add_mul_map_zero`:
  `∑ i ∈ s, f (a i) ≤ f (∑ i ∈ s, a i) + (#s - 1) f 0` for a convex function on `[0, ∞)` and
  nonnegative `a i`.
-/

public section

open Finset Set

namespace ConvexOn

variable {s : Set ℝ} {f : ℝ → ℝ}

/-- **Spreading the arguments of a convex function**: for `f` convex on a set containing `x` and
`y`, if `x ≤ a ≤ y` and `a + b = x + y`, then `f a + f b ≤ f x + f y`. -/
theorem map_add_map_le_map_add_map (hf : ConvexOn ℝ s f) {x y a b : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hxa : x ≤ a) (hay : a ≤ y) (hab : a + b = x + y) : f a + f b ≤ f x + f y := by
  rcases hxa.eq_or_lt with rfl | hxa
  · obtain rfl : b = y := by linarith
    exact le_rfl
  -- `a` and `b` are the combinations of `x` and `y` with weights `(1 - t, t)` and `(t, 1 - t)`
  have hxy : 0 < y - x := by linarith
  set t := (a - x) / (y - x) with ht
  have ht₀ : 0 ≤ t := div_nonneg (by linarith) hxy.le
  have ht₁ : 0 ≤ 1 - t := by rw [sub_nonneg, ht, div_le_one hxy]; linarith
  have h₁ := hf.2 hx hy ht₁ ht₀ (sub_add_cancel 1 t)
  have h₂ := hf.2 hx hy ht₀ ht₁ (add_sub_cancel t 1)
  have ea : (1 - t) • x + t • y = a := by
    rw [smul_eq_mul, smul_eq_mul, ht]
    field_simp
    ring
  have eb : t • x + (1 - t) • y = b := by
    rw [smul_eq_mul, smul_eq_mul, ht, show b = x + y - a by linarith]
    field_simp
    ring
  rw [ea] at h₁
  rw [eb] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith

/-- **The maximum of a separable convex function on a scaled simplex is at a vertex**: for `f`
convex on `[0, ∞)` and nonnegative `a i`, `∑ i ∈ s, f (a i) ≤ f (∑ i ∈ s, a i) + (#s - 1) f 0`,
the value of the sum when all the mass `∑ i ∈ s, a i` sits on one index. -/
theorem sum_map_le_map_sum_add_mul_map_zero (hf : ConvexOn ℝ (Ici 0) f) {ι : Type*}
    (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, f (a i) ≤ f (∑ i ∈ s, a i) + ((#s : ℝ) - 1) * f 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j hj ↦ ha j (mem_insert_of_mem hj)
    have hai := ha i (mem_insert_self i s)
    have h := hf.map_add_map_le_map_add_map (x := 0) (y := a i + ∑ j ∈ s, a j)
      (b := ∑ j ∈ s, a j) le_rfl
      (mem_Ici.2 (add_nonneg hai hs)) hai (le_add_of_nonneg_right hs) (by ring)
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith [ih fun j hj ↦ ha j (mem_insert_of_mem hj)]

end ConvexOn
