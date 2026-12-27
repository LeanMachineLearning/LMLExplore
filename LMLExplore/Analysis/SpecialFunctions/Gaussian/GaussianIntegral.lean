/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import LMLExplore.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polynomial bounds of the integral of a Gaussian function

For `a ≥ 0` and `x ≥ 0`, the partial sums of the series
`∑_k (-a) ^ k x ^ (2 k + 1) / (k! (2 k + 1))` of `∫_0^x exp (-a u²) du` are alternately below and
above the integral. Two consecutive partial sums thus enclose the integral, by rational numbers when
`a` and `x` are rational.

For `a = 1` the integral is `√π / 2` times the error function at `x` (`TauCeti.Real.erf_def`), and
Tau Ceti's `TauCeti.Probability.cdf_gaussianReal_eq` writes the distribution function of a Gaussian
law with the error function: the partial sums give certified numerical values of this distribution
function, up to the factor `1 / √π`.

## Main statements

* `Real.neg_one_pow_mul_integral_exp_neg_mul_sq_sub_sum_range_nonneg`: for `a ≥ 0` and `x ≥ 0`, the
  sum of the first `n` terms of the series of `∫_0^x exp (-a u²) du` is at most the integral if `n`
  is even, and at least the integral if `n` is odd.

## Implementation notes

The two signs are one statement, with the factor `(-1) ^ n`, as in
`Real.neg_one_pow_mul_exp_neg_sub_sum_range_nonneg`, the same bounds for the exponential.

Adapted from `EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/TaylorBounds.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Finset
open scoped Nat

namespace Real

/-- The integral over `[0, x]` of the sum of the first `n` terms of the series of
`exp (-(a * u ^ 2))`. -/
private lemma integral_sum_range_neg_mul_sq_pow_div (n : ℕ) (a x : ℝ) :
    ∫ u in 0..x, ∑ k ∈ range n, (-(a * u ^ 2)) ^ k / k ! =
      ∑ k ∈ range n, (-a) ^ k * x ^ (2 * k + 1) / (k ! * (2 * k + 1)) := by
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine sum_congr rfl fun k _ ↦ ?_
  have h (u : ℝ) : (-(a * u ^ 2)) ^ k / k ! = (-a) ^ k / k ! * u ^ (2 * k) := by
    rw [← neg_mul, mul_pow, ← pow_mul]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  field_simp
  simp

/-- **The partial sums of the series of `∫_0^x exp (-a u²) du` are alternately below and above the
integral**: for `a ≥ 0` and `x ≥ 0`, the sum of the first `n` terms is at most the integral if `n`
is even, and at least the integral if `n` is odd. The integral and the partial sums are odd
functions of `x`, so that the inequalities are reversed for `x ≤ 0`. For `a < 0` and `x > 0` all the
terms are positive, and every partial sum is below the integral. -/
theorem neg_one_pow_mul_integral_exp_neg_mul_sq_sub_sum_range_nonneg (n : ℕ) {a x : ℝ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ (-1) ^ n * ((∫ u in 0..x, exp (-(a * u ^ 2))) -
      ∑ k ∈ range n, (-a) ^ k * x ^ (2 * k + 1) / (k ! * (2 * k + 1))) := by
  rw [← integral_sum_range_neg_mul_sq_pow_div,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_nonneg hx fun u _ ↦
    neg_one_pow_mul_exp_neg_sub_sum_range_nonneg n (by positivity)

end Real
