/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Partial products of the first terms of a sequence

Mathlib's `Fin.partialProd x` is the tuple of the partial products of a tuple `x : Fin n → M`. When
`x` consists of the first `n` terms of a sequence `a : ℕ → M`, these are the products of `a` over
the ranges `Finset.range i`, `i ≤ n`.

## Main statements

* `Fin.partialProd_eq_prod_range`, `Fin.partialSum_eq_sum_range`: the `i`-th partial product, or
  sum, of `a 0, …, a (n - 1)` is the product, or the sum, of `a` over `Finset.range i`.
-/

public section

namespace Fin

/-- The `i`-th partial product of the first `n` terms of a sequence is the product of its first `i`
terms. -/
@[to_additive /-- The `i`-th partial sum of the first `n` terms of a sequence is the sum of its
first `i` terms. -/]
theorem partialProd_eq_prod_range {M : Type*} [CommMonoid M] (a : ℕ → M) {n : ℕ}
    (i : Fin (n + 1)) : partialProd (fun j : Fin n ↦ a j) i = ∏ j ∈ Finset.range i, a j := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => simp [partialProd_succ, ih, Finset.prod_range_succ]

end Fin
