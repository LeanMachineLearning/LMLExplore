/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Bernoulli's inequality and tangent bounds for the positive part

Mathlib's `one_add_mul_self_le_rpow_one_add` is Bernoulli's inequality `1 + p s ≤ (1 + s) ^ p` for
a real exponent `p ≥ 1` and `s ≥ -1`. With the positive part `(1 + s)⁺` in place of `1 + s`, the
inequality holds for every real `s`: for `s < -1` its left side is negative. With `s = -m`, it
bounds the `p`-th power `(1 - m)⁺ ^ p` of the hinge loss of a margin `m` below by the affine
function `1 - p m` of the margin, as the mistake bounds of online linear classification use it.

The square `v ↦ v⁺ ^ 2` of the positive part is convex with derivative `2 v⁺`, and its derivative
is `2`-Lipschitz. Its first-order expansion at `a` is therefore exact up to a quadratic term: the
function lies above its tangent line at `a` and below the parabola with the same tangent and
curvature `2`. These two bounds, with no differentiability involved, give the subgradients and
the self-boundedness of the squared hinge losses of classification.

## Main statements

* `Real.one_add_mul_self_le_rpow_posPart_one_add`: `1 + p s ≤ (1 + s)⁺ ^ p` for `p ≥ 1` and every
  real `s`.
* `Real.posPart_sq_le_posPart_sq_add`: `b⁺ ^ 2 ≤ a⁺ ^ 2 + 2 a⁺ (b - a) + (b - a) ^ 2`.
* `Real.posPart_sq_add_le_posPart_sq`: `a⁺ ^ 2 + 2 a⁺ (b - a) ≤ b⁺ ^ 2`.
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

/-- **The square of the positive part lies below its tangent parabolas**: for all real `a` and
`b`, `b⁺ ^ 2 ≤ a⁺ ^ 2 + 2 a⁺ (b - a) + (b - a) ^ 2`. -/
theorem posPart_sq_le_posPart_sq_add (a b : ℝ) :
    b⁺ ^ 2 ≤ a⁺ ^ 2 + 2 * a⁺ * (b - a) + (b - a) ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [posPart_eq_self.mpr, posPart_eq_zero.mpr, ha, hb] <;> nlinarith [sq_nonneg (b - a)]

/-- **The square of the positive part lies above its tangent lines**: for all real `a` and `b`,
`a⁺ ^ 2 + 2 a⁺ (b - a) ≤ b⁺ ^ 2`. -/
theorem posPart_sq_add_le_posPart_sq (a b : ℝ) : a⁺ ^ 2 + 2 * a⁺ * (b - a) ≤ b⁺ ^ 2 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [posPart_eq_self.mpr, posPart_eq_zero.mpr, ha, hb] <;> nlinarith [sq_nonneg (b - a)]

end Real
