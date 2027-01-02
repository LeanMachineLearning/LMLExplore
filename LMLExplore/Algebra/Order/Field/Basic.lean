/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds in linearly ordered fields

For nonnegative `x` and `y` in a linearly ordered semifield, `x y / (x + y)` (half the harmonic
mean of `x` and `y`) is at most `x` and at most `y`. In a linearly ordered field,
`g / L ∈ [-1, 1]` when `|g| ≤ L`, `u / c ∈ [-1/2, 1/2]` when `2 |u| ≤ c`, and
`(x - y)² / (2 c)` is positive when `x ≠ y` and `0 < c`. Moreover, `min (|u|, u²)` controls `|u|`
up to any additive constant `η ∈ (0, 1]`, and the square of a sum of two terms is bounded by a
weighted sum of their squares.

## Main statements

* `mul_div_add_le_left`: `x y / (x + y) ≤ x` for `0 ≤ x` and `0 ≤ y`.
* `mul_div_add_le_right`: `x y / (x + y) ≤ y` for `0 ≤ x` and `0 ≤ y`.
* `LMLExplore.abs_div_le_one_of_abs_le`: `|g / L| ≤ 1` for `|g| ≤ L`.
* `LMLExplore.abs_div_le_half_of_two_mul_abs_le`: `|u / c| ≤ 1 / 2` for `2 |u| ≤ c`.
* `LMLExplore.sub_sq_div_two_mul_pos`: `0 < (x - y)² / (2 c)` for `x ≠ y` and `0 < c`.
* `LMLExplore.abs_le_add_min_abs_sq_div`: `|u| ≤ η + min (|u|, u²) / η` for `0 < η ≤ 1`.
* `LMLExplore.mul_mul_add_sq_div_le`: `M N (x + y)² / (u N + v M) ≤ M x² / u + N y² / v` for
  `0 ≤ M`, `0 ≤ N`, `0 < u` and `0 < v`.

## Implementation notes

`LMLExplore.abs_le_add_min_abs_sq_div` is adapted from `Real.abs_le_add_min_abs_sq_div` in
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` of the paper project
`RemyDegenne/Larsson2025Numeraire` (commit `d4a60a9b6c32`), stated there over `ℝ`.
`LMLExplore.mul_mul_add_sq_div_le` is adapted from `mul_mul_sq_div_le` in
`EValuesResearch/Results/SecondOrderIdentification/ExplicitEvidence.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, stated there over `ℝ` with `u = v = 1`.
-/

public section

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K] {x y : K}

/-- `x y / (x + y) ≤ x` for `0 ≤ x` and `0 ≤ y`. -/
theorem mul_div_add_le_left (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y / (x + y) ≤ x :=
  div_le_of_le_mul₀ (add_nonneg hx hy) hx
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) hx)

/-- `x y / (x + y) ≤ y` for `0 ≤ x` and `0 ≤ y`. -/
theorem mul_div_add_le_right (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y / (x + y) ≤ y := by
  rw [mul_comm, add_comm]
  exact mul_div_add_le_left hy hx

namespace LMLExplore

/-- If `|g| ≤ L`, then `g / L` lies in `[-1, 1]`. No sign condition on `L` is needed: the
hypothesis forces `0 ≤ L`, and `g / 0 = 0`. -/
theorem abs_div_le_one_of_abs_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g L : K} (hg : |g| ≤ L) : |g / L| ≤ 1 := by
  rw [abs_div]
  exact div_le_one_of_le₀ (hg.trans (le_abs_self L)) (abs_nonneg L)

/-- If `2 |u| ≤ c`, then `u / c` lies in `[-1/2, 1/2]`. No sign condition on `c` is needed: the
hypothesis forces `0 ≤ c`, and `u / 0 = 0`. -/
theorem abs_div_le_half_of_two_mul_abs_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {u c : K} (h : 2 * |u| ≤ c) : |u / c| ≤ 1 / 2 := by
  have hc : 0 ≤ c := (mul_nonneg zero_le_two (abs_nonneg u)).trans h
  rw [abs_div, abs_of_nonneg hc]
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rw [div_le_iff₀ hc]
  linarith

/-- For `x ≠ y` and `0 < c`, `(x - y)² / (2 c)` is positive. For `c = σ²`, this is the relative
entropy between the Gaussian laws `𝒩(x, σ²)` and `𝒩(y, σ²)`. -/
theorem sub_sq_div_two_mul_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y c : K} (hxy : x ≠ y) (hc : 0 < c) : 0 < (x - y) ^ 2 / (2 * c) :=
  div_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hxy)) (mul_pos two_pos hc)

/-- For `0 < η ≤ 1`, `|u| ≤ η + min (|u|, u²) / η`: up to an arbitrarily small additive
constant, `|u|` is controlled by `min (|u|, u²)`. -/
theorem abs_le_add_min_abs_sq_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {η : K} (hη : 0 < η) (hη1 : η ≤ 1) (u : K) : |u| ≤ η + min |u| (u ^ 2) / η := by
  have hu := abs_nonneg u
  rcases le_or_gt |u| η with h | h
  · have : 0 ≤ min |u| (u ^ 2) / η := div_nonneg (le_min hu (sq_nonneg u)) hη.le
    linarith
  -- for `|u| > η`, `|u| ≤ min (|u|, u²) / η` already
  refine le_add_of_nonneg_of_le hη.le ((le_div_iff₀ hη).2 (le_min ?_ ?_))
  · exact mul_le_of_le_one_right hu hη1
  · rw [← sq_abs]
    nlinarith

/-- The **weighted Cauchy–Schwarz inequality** for two terms, without quotients of the weights: for
weights `0 ≤ M`, `0 ≤ N` and scales `0 < u`, `0 < v`,
`M N (x + y)² / (u N + v M) ≤ M x² / u + N y² / v`. For positive weights, the left-hand side is
`(x + y)² / (u / M + v / N)`. -/
theorem mul_mul_add_sq_div_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M N u v : K} (hM : 0 ≤ M) (hN : 0 ≤ N) (hu : 0 < u) (hv : 0 < v) (x y : K) :
    M * N * (x + y) ^ 2 / (u * N + v * M) ≤ M * x ^ 2 / u + N * y ^ 2 / v := by
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  -- the difference of the two sides is `(M v x - N u y)² / (u v)`
  have h : (M * x ^ 2 / u + N * y ^ 2 / v) * (u * N + v * M) =
      M * N * (x + y) ^ 2 + (M * v * x - N * u * y) ^ 2 / (u * v) := by
    field_simp
    ring
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

end LMLExplore
