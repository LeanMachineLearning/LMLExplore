/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding to the multiples of a number

A real number `w` is between two consecutive multiples of `s > 0`. If `w` is replaced by one of
them, a function that is differentiable at `w` changes by a term of order `s`, but its sign can be
chosen: for one of the two multiples the linear term is not positive. So a weighted sum of squares
`∑ i, A i * (x i - w) ^ 2` increases by at most `s ^ 2 * ∑ i, A i` for a well-chosen multiple. This
holds in any linearly ordered field with a floor function.

## Main statements

* `LMLExplore.exists_int_abs_mul_sub_le`: for `s > 0`, there is a multiple of `s` at distance at
  most `s` of `w`, on the side of `w` given by the sign of a number `g`.
* `LMLExplore.exists_int_sum_mul_sq_sub_le`: rounding all the values `w k` of a function to
  multiples of `s > 0`, with an increase of `∑ i, A i * (x i - w (f i)) ^ 2` of at most
  `s ^ 2 * ∑ i, A i`, for nonnegative weights `A i`.
-/

public section

namespace LMLExplore

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] {s : K}

/-- For `s > 0` and any `w` and `g`, there is a multiple `s * u` of `s`, for an integer `u`, at
distance at most `s` of `w` and such that `s * u - w` does not have the sign opposite to that
of `g`. -/
lemma exists_int_abs_mul_sub_le (hs : 0 < s) (w g : K) :
    ∃ u : ℤ, |s * u - w| ≤ s ∧ 0 ≤ (s * u - w) * g := by
  have h1 : s * ⌊w / s⌋ ≤ w := (le_div_iff₀' hs).1 (Int.floor_le _)
  have h2 : w < s * (⌊w / s⌋ + 1) := (div_lt_iff₀' hs).1 (Int.lt_floor_add_one _)
  rcases le_total g 0 with hg | hg
  · refine ⟨⌊w / s⌋, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hg
  · refine ⟨⌊w / s⌋ + 1, abs_le.2 ⟨?_, ?_⟩, mul_nonneg ?_ hg⟩ <;> push_cast <;> linarith

/-- **Rounding without a linear term.** Let `A i ≥ 0` for all `i`, `s > 0`, and let the function `w`
take the value `w (f i)` at the index `i`. All the values of `w` can be rounded to multiples of `s`,
at distance at most `s`, in such a way that the sum `∑ i, A i * (x i - w (f i)) ^ 2` increases by at
most `s ^ 2 * ∑ i, A i`. -/
lemma exists_int_sum_mul_sq_sub_le {ι κ : Type*} [Fintype ι] {A : ι → K} (hA : ∀ i, 0 ≤ A i)
    (hs : 0 < s) (x : ι → K) (f : ι → κ) (w : κ → K) :
    ∃ u : κ → ℤ, (∀ k, |s * u k - w k| ≤ s) ∧
      ∑ i, A i * (x i - s * u (f i)) ^ 2 ≤
        ∑ i, A i * (x i - w (f i)) ^ 2 + s ^ 2 * ∑ i, A i := by
  classical
  -- the side of `w k` is the sign of the derivative of the sum in the value `w k`
  choose u hu hu0 using fun k ↦
    exists_int_abs_mul_sub_le hs (w k) (∑ i with f i = k, A i * (x i - w k))
  refine ⟨u, hu, ?_⟩
  have h_linear : 0 ≤ ∑ i, (s * u (f i) - w (f i)) * (A i * (x i - w (f i))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f)
      fun i hi ↦ Finset.mem_image_of_mem f hi]
    refine Finset.sum_nonneg fun k _ ↦ (hu0 k).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]
  have h_sq (i : ι) : A i * (s * u (f i) - w (f i)) ^ 2 ≤ A i * s ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hu _)).1 (abs_le.1 (hu _)).2) (hA i)
  calc ∑ i, A i * (x i - s * u (f i)) ^ 2
  _ = ∑ i, A i * (x i - w (f i)) ^ 2 + ∑ i, A i * (s * u (f i) - w (f i)) ^ 2 -
        2 * ∑ i, (s * u (f i) - w (f i)) * (A i * (x i - w (f i))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  _ ≤ ∑ i, A i * (x i - w (f i)) ^ 2 + ∑ i, A i * s ^ 2 := by
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h_sq i]
  _ = _ := by rw [← Finset.sum_mul, mul_comm (s ^ 2)]

end LMLExplore
