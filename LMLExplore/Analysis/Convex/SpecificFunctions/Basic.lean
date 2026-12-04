/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Bernoulli's inequality for the positive part

Mathlib's `one_add_mul_self_le_rpow_one_add` is Bernoulli's inequality `1 + p s ≤ (1 + s) ^ p` for
a real exponent `p ≥ 1` and `s ≥ -1`. With the positive part `(1 + s)⁺` in place of `1 + s`, the
inequality holds for every real `s`: for `s < -1` its left side is negative. With `s = -m`, it
bounds the `p`-th power `(1 - m)⁺ ^ p` of the hinge loss of a margin `m` below by the affine
function `1 - p m` of the margin, as the mistake bounds of online linear classification use it.

## Main statements

* `Real.one_add_mul_self_le_rpow_posPart_one_add`: `1 + p s ≤ (1 + s)⁺ ^ p` for `p ≥ 1` and every
  real `s`.
-/

public section

namespace Real

/-- **Bernoulli's inequality for the positive part**: for a real exponent `p ≥ 1` and every real
`s`, `1 + p s ≤ (1 + s)⁺ ^ p`. -/
theorem one_add_mul_self_le_rpow_posPart_one_add (s : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    1 + p * s ≤ (1 + s)⁺ ^ p := by
  rcases le_or_gt (-1) s with hs | hs
  · rw [posPart_of_nonneg (by linarith)]
    exact one_add_mul_self_le_rpow_one_add hs hp
  · -- for `s < -1`, the left side is at most `1 + s < 0`
    have h := rpow_nonneg (posPart_nonneg (1 + s)) p
    nlinarith

end Real
