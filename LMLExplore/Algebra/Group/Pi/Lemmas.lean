/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Products with a family supported at one index

## Main statements

* `Pi.mul_mulSingle_eq_update`, `Pi.add_single_eq_update`: multiplying a family `x` by
  `Pi.mulSingle i y` replaces its entry `x i` by `x i * y`, and the same for sums and `Pi.single`.
-/

public section

namespace Pi

/-- Multiplying a family `x` by the family with entry `y` at `i` and `1` elsewhere replaces the
entry `x i` by `x i * y`. -/
@[to_additive /-- Adding to a family `x` the family with entry `y` at `i` and `0` elsewhere replaces
the entry `x i` by `x i + y`. -/]
lemma mul_mulSingle_eq_update {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, MulOneClass (M i)]
    (x : ∀ i, M i) (i : ι) (y : M i) :
    x * mulSingle i y = Function.update x i (x i * y) := by
  ext j
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

end Pi
