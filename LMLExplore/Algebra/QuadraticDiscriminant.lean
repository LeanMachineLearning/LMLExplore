/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnegative quadratics

A quadratic `a x ^ 2 + b x + c` over a linearly ordered field with `a ≥ 0`, `c ≥ 0` and a
nonpositive discriminant `discrim a b c = b ^ 2 - 4 a c` is nonnegative everywhere. This is a
converse of Mathlib's `discrim_le_zero`, by which the discriminant of a quadratic that is
nonnegative everywhere is nonpositive.

## Main statements

* `LMLExplore.quadratic_nonneg_of_discrim_le_zero`: a quadratic with `a ≥ 0`, `c ≥ 0` and a
  nonpositive discriminant is nonnegative.
-/

public section

namespace LMLExplore

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b c : K}

/-- A quadratic `a x ^ 2 + b x + c` with `a ≥ 0`, `c ≥ 0` and a nonpositive discriminant is
nonnegative at every point. -/
theorem quadratic_nonneg_of_discrim_le_zero (ha : 0 ≤ a) (hc : 0 ≤ c) (h : discrim a b c ≤ 0)
    (x : K) : 0 ≤ a * (x * x) + b * x + c := by
  rw [discrim] at h
  rcases ha.eq_or_lt with rfl | ha
  · -- the discriminant is `b ^ 2`, so `b = 0`
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg b))
    simpa [hb] using hc
  -- `4 a (a x ^ 2 + b x + c) = (2 a x + b) ^ 2 - discrim a b c`
  have h4 : 4 * a * (a * (x * x) + b * x + c) = (2 * a * x + b) ^ 2 + (4 * a * c - b ^ 2) := by
    ring
  refine (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * a)).1 ?_
  rw [h4]
  exact add_nonneg (sq_nonneg _) (by linarith)

end LMLExplore
