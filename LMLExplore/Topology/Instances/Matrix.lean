/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.OrderClosed

/-!
# Topological properties of matrices

The space of the matrices with countably many rows and columns is second-countable if the space of
the entries is.

Near a finite family `M` of matrices of finite size, the entries are at most those of `M` plus a
given `δ > 0`. They are at least those of `M` times a given `r < 1` if they are in a linearly
ordered, canonically ordered semiring in which multiplication by a positive element is strictly
monotone, such as `ℝ≥0` (but not `ℝ≥0∞`).

The row-stochastic matrices, with nonnegative entries and row sums `1`, form a closed set of
matrices. A limit of stochastic matrices, such as the limit of the Cesàro means of the powers of a
stochastic matrix, is therefore stochastic.

## Main statements

* `Matrix.instSecondCountableTopology`: the space of matrices with entries in a second-countable
  space is second-countable.
* `Matrix.eventually_forall_apply_le_add`, `Matrix.eventually_forall_mul_apply_le`: the bounds on
  the entries near a finite family of matrices.
* `Matrix.isClosed_rowStochastic`: the row-stochastic matrices form a closed set.
-/

public section

open Filter
open scoped Topology

namespace Matrix

/-- The matrices with countably many rows and columns and with entries in a second-countable space
are a second-countable space. -/
instance instSecondCountableTopology {m n R : Type*} [Countable m] [Countable n]
    [TopologicalSpace R] [SecondCountableTopology R] : SecondCountableTopology (Matrix m n R) :=
  inferInstanceAs (SecondCountableTopology (m → n → R))

section Eventually

variable {A m n R : Type*} [Finite A] [Finite m] [Finite n] [TopologicalSpace R] [LinearOrder R]

/-- Near a finite family of matrices of finite size, the entries are at most those of the family
plus a given `δ > 0`. -/
lemma eventually_forall_apply_le_add [ClosedIciTopology R] [AddZeroClass R] [AddLeftStrictMono R]
    (M : A → Matrix m n R) {δ : R} (hδ : 0 < δ) : ∀ᶠ N in 𝓝 M, ∀ a i j, N a i j ≤ M a i j + δ :=
  eventually_all.2 fun a ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
    (((continuous_apply a).matrix_elem i j).tendsto M).eventually_le_const
      (lt_add_of_pos_right _ hδ)

/-- Near a finite family of matrices of finite size, the entries are at least those of the family
times a given `r < 1`, for entries in a linearly ordered, canonically ordered semiring in which
multiplication by a positive element is strictly monotone, such as `ℝ≥0` (but not `ℝ≥0∞`). -/
lemma eventually_forall_mul_apply_le [ClosedIicTopology R] [Semiring R] [CanonicallyOrderedAdd R]
    [MulPosStrictMono R] (M : A → Matrix m n R) {r : R} (hr : r < 1) :
    ∀ᶠ N in 𝓝 M, ∀ a i j, r * M a i j ≤ N a i j := by
  refine eventually_all.2 fun a ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  rcases eq_or_ne (M a i j) 0 with h0 | h0
  · simp [h0]
  · exact (((continuous_apply a).matrix_elem i j).tendsto M).eventually_const_le
      (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hr)

end Eventually

variable {R n : Type*} [Fintype n] [DecidableEq n] [Semiring R] [PartialOrder R]
  [IsOrderedRing R] [TopologicalSpace R] [IsTopologicalSemiring R] [OrderClosedTopology R]

/-- The row-stochastic matrices form a closed set. -/
theorem isClosed_rowStochastic : IsClosed (rowStochastic R n : Set (Matrix n n R)) := by
  have h₁ : IsClosed {M : Matrix n n R | ∀ i j, 0 ≤ M i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.matrix_elem i j)
  have : (rowStochastic R n : Set (Matrix n n R)) =
      {M | ∀ i j, 0 ≤ M i j} ∩ {M | M *ᵥ 1 = 1} :=
    Set.ext fun _ ↦ mem_rowStochastic
  rw [this]
  exact h₁.inter (isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const)

end Matrix
