/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The sum of the entries of a product of nonnegative matrices

The sum of the entries of a matrix with nonnegative entries is submultiplicative. The entries are in
a canonically ordered semiring, such as `ℝ≥0`, `ℝ≥0∞` or `ℕ`, in which every element is nonnegative.

## Main statements

* `Matrix.sum_sum_mul_apply_le`: the sum of the entries of `P * Q` is at most the product of the
  sums of the entries of `P` and of `Q`.
-/

public section

namespace Matrix

/-- **The sum of the entries of nonnegative matrices is submultiplicative.** For matrices `P` and
`Q` with finitely many rows and columns and entries in a canonically ordered semiring, the sum of
the entries of `P * Q` is at most the product of the sums of the entries of `P` and of `Q`. -/
theorem sum_sum_mul_apply_le {l m n R : Type*} [Fintype l] [Fintype m] [Fintype n]
    [NonUnitalNonAssocSemiring R] [PartialOrder R] [CanonicallyOrderedAdd R]
    (P : Matrix l m R) (Q : Matrix m n R) :
    ∑ i, ∑ k, (P * Q) i k ≤ (∑ i, ∑ j, P i j) * ∑ j, ∑ k, Q j k := by
  have := CanonicallyOrderedAdd.toIsOrderedAddMonoid (α := R)
  calc ∑ i, ∑ k, (P * Q) i k = ∑ i, ∑ j, P i j * ∑ k, Q j k := by
        simp only [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ ≤ ∑ i, ∑ j, P i j * ∑ j, ∑ k, Q j k :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_right
          (Finset.single_le_sum (f := fun j ↦ ∑ k, Q j k) (fun _ _ ↦ zero_le) (Finset.mem_univ j)) _
    _ = _ := by simp only [Finset.sum_mul]

end Matrix
