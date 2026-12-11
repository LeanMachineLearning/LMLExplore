/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Products over `range n` that are not `1`

The product over `range 0` is `1`, so a product over `range n` that is not `1` has `n ≠ 0`, and a
sum over `range n` that is not `0` has `n ≠ 0`. For instance, a walk `∑ i ∈ range k, f i` started
at `0` has taken at least one step once it reaches a positive level.

## Main statements

* `Finset.ne_zero_of_prod_range_ne_one`, `Finset.ne_zero_of_sum_range_ne_zero`: a product over
  `range n` that is not `1`, or a sum over `range n` that is not `0`, has `n ≠ 0`.
-/

public section

namespace Finset

/-- A product over `range n` that is not `1` has `n ≠ 0`. -/
@[to_additive /-- A sum over `range n` that is not `0` has `n ≠ 0`. -/]
theorem ne_zero_of_prod_range_ne_one {M : Type*} [CommMonoid M] {f : ℕ → M} {n : ℕ}
    (h : ∏ i ∈ range n, f i ≠ 1) : n ≠ 0 :=
  nonempty_range_iff.1 (nonempty_of_prod_ne_one h)

end Finset
