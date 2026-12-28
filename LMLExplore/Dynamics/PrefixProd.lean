/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Topology.Algebra.Monoid.Defs
public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Products along the first letters of a sequence

Let `M` be a function from an alphabet `A` to a monoid, for example a monoid of matrices. This file
defines the products `M (ω 0) * M (ω 1) * ⋯ * M (ω (n - 1))` along the first `n` letters of a
sequence `ω : ℕ → A`, in this order. The product along the first `m + n` letters is the product
along the first `m` letters times the product along the first `n` letters of the sequence shifted by
`m`: these products are the noncommutative and multiplicative analogue of the Birkhoff sums of the
shift, for a function of the first letter.

## Main definitions

* `LMLExplore.prefixProd M n ω`: the product of the `M (ω i)` for `i < n`, in this order.

## Main statements

* `LMLExplore.prefixProd_succ`, `LMLExplore.prefixProd_succ'`: the product along `n + 1` letters,
  with the last or the first factor apart.
* `LMLExplore.prefixProd_add`: the product along `m + n` letters, as above.
* `LMLExplore.dependsOn_prefixProd`: the product along the first `n` letters only depends on them.
* `LMLExplore.continuous_prefixProd`: in a topological monoid, the product is a continuous function
  of the factors, that is, of `M`.
* `LMLExplore.prefixProd_apply_le_prefixProd_apply`: for matrices with entries in a canonically
  ordered semiring, such as `ℝ≥0`, the entries of the products are monotone in the entries of the
  factors.
-/

public section

open TauCeti.Probability

namespace LMLExplore

variable {A R : Type*}

section Monoid

variable [Monoid R]

/-- The product `M (ω 0) * M (ω 1) * ⋯ * M (ω (n - 1))` along the first `n` letters of the sequence
`ω`, in this order, for a function `M` from the letters to a monoid. -/
def prefixProd (M : A → R) (n : ℕ) (ω : ℕ → A) : R :=
  (List.ofFn fun i : Fin n ↦ M (ω i)).prod

/-- Unfolding lemma for `prefixProd`. -/
lemma prefixProd_def (M : A → R) (n : ℕ) (ω : ℕ → A) :
    prefixProd M n ω = (List.ofFn fun i : Fin n ↦ M (ω i)).prod := (rfl)

/-- The product along no letter is `1`. -/
@[simp]
lemma prefixProd_zero (M : A → R) (ω : ℕ → A) : prefixProd M 0 ω = 1 := by
  simp [prefixProd_def]

/-- One more letter multiplies the product on the right. -/
lemma prefixProd_succ (M : A → R) (n : ℕ) (ω : ℕ → A) :
    prefixProd M (n + 1) ω = prefixProd M n ω * M (ω n) := by
  rw [prefixProd_def, List.ofFn_succ', List.prod_concat, prefixProd_def]
  simp

/-- The product along the first `m + n` letters is the product along the first `m` letters times
the product along the first `n` letters of the sequence shifted by `m`. -/
lemma prefixProd_add (M : A → R) (m n : ℕ) (ω : ℕ → A) :
    prefixProd M (m + n) ω = prefixProd M m ω * prefixProd M n ((shift A)^[m] ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, prefixProd_succ, ih, prefixProd_succ]
    rw [mul_assoc, shift_iterate_apply, Nat.add_comm n m]

/-- The product along the first `n + 1` letters is the factor of the first letter times the product
along the first `n` letters of the shifted sequence. -/
lemma prefixProd_succ' (M : A → R) (n : ℕ) (ω : ℕ → A) :
    prefixProd M (n + 1) ω = M (ω 0) * prefixProd M n (shift A ω) := by
  simp [Nat.add_comm n 1, prefixProd_add, prefixProd_succ]

/-- The product along the first `n` letters only depends on these letters. -/
lemma dependsOn_prefixProd (M : A → R) (n : ℕ) : DependsOn (prefixProd M n) (Set.Iio n) := by
  intro ω ω' h
  simp only [prefixProd_def]
  congr 2 with i
  rw [h i i.isLt]

/-- The product of `n` equal factors is a power. -/
@[simp]
lemma prefixProd_const (c : R) (n : ℕ) (ω : ℕ → A) : prefixProd (fun _ ↦ c) n ω = c ^ n := by
  simp [prefixProd_def]

/-- A scalar that multiplies every factor comes out of the product to the power `n`. -/
lemma prefixProd_smul {α : Type*} [Monoid α] [MulAction α R] [IsScalarTower α R R]
    [SMulCommClass α R R] (c : α) (M : A → R) (n : ℕ) (ω : ℕ → A) :
    prefixProd (c • M) n ω = c ^ n • prefixProd M n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [prefixProd_succ, ih, Pi.smul_apply, smul_mul_smul_comm, pow_succ]

/-- In a topological monoid, the product along the first `n` letters is a continuous function of
the factors. -/
@[fun_prop]
lemma continuous_prefixProd [TopologicalSpace R] [ContinuousMul R] (n : ℕ) (ω : ℕ → A) :
    Continuous fun M : A → R ↦ prefixProd M n ω := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp only [prefixProd_succ]
    fun_prop

end Monoid

/-- For matrices with entries in a canonically ordered semiring, the entries of the products are
monotone in the entries of the factors. -/
lemma prefixProd_apply_le_prefixProd_apply {S : Type*} [Fintype S] [DecidableEq S] [Semiring R]
    [PartialOrder R] [CanonicallyOrderedAdd R] {M N : A → Matrix S S R}
    (h : ∀ a i j, M a i j ≤ N a i j) (n : ℕ) (ω : ℕ → A) (i j : S) :
    prefixProd M n ω i j ≤ prefixProd N n ω i j := by
  have := CanonicallyOrderedAdd.toIsOrderedAddMonoid (α := R)
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    simp only [prefixProd_succ, Matrix.mul_apply]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul' (ih k) (h _ _ _)

end LMLExplore
