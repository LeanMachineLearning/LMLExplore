/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LMLExplore.MeasureTheory.Measure.IntegralCharFun
import LMLExplore.Probability.Moments.CharFun
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# A small-ball inequality for sums of bounded independent variables

A sum of independent real random variables, each with values in an interval of half-length `b`, is
not concentrated: if `V > 0` is the sum of their variances, then the sum is in any given interval of
half-length `a` with probability at most `6 * (a + b) / √V`. The constant is absolute, and the
variables need not be centered nor identically distributed. For `a = 0`, this is a bound on the
atoms of the law of the sum.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_sub_le_le`: the small-ball inequality,
  `P.real {ω | |∑ i ∈ s, X i ω - x| ≤ a} ≤ 6 * (a + b) / √(∑ i ∈ s, Var[X i; P])`.

## Implementation notes

The proof applies Esseen's inequality [Ess66] to the law of the sum
(`MeasureTheory.measureReal_abs_sub_le_le_of_norm_charFun_le_exp`): the characteristic function of a
bounded variable has a Gaussian bound near `0`
(`ProbabilityTheory.norm_charFun_map_le_one_sub_mul_variance`), hence that of the sum too.

The theorem is adapted from `EValuesResearch/ForLMLExplore/Probability/SmallBall.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [Ess66] C.-G. Esseen, *On the Kolmogorov–Rogozin inequality for the concentration function*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 5 (1966).
-/

public section

open MeasureTheory Real

namespace ProbabilityTheory

/-- **A small-ball inequality** for sums of bounded independent variables. Let the real random
variables `X i`, `i ∈ s`, be independent, with `|X i - c i| ≤ b` almost surely (`c = 0` for
variables bounded by `b`, `c i = P[X i]` for a bound on the centered variables), and let the sum of
their variances, which is the variance of their sum, be positive. Then for every `x` and `a ≥ 0`,
`P (|∑ i ∈ s, X i - x| ≤ a) ≤ 6 * (a + b) / √(∑ i ∈ s, Var[X i])`. -/
theorem iIndepFun.measureReal_abs_sum_sub_le_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι} (hX : iIndepFun (s.restrict X) P)
    (hXm : ∀ i ∈ s, AEMeasurable (X i) P) {b : ℝ} {c : ι → ℝ}
    (hXb : ∀ i ∈ s, ∀ᵐ ω ∂P, |X i ω - c i| ≤ b) (hV : 0 < ∑ i ∈ s, Var[X i; P])
    {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    P.real {ω | |∑ i ∈ s, X i ω - x| ≤ a} ≤ 6 * (a + b) / √(∑ i ∈ s, Var[X i; P]) := by
  have := hX.isProbabilityMeasure
  set V := ∑ i ∈ s, Var[X i; P]
  have hsm : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := Finset.aemeasurable_fun_sum s hXm
  -- some variable is not constant, so `b > 0`
  have hb : 0 < b := by
    by_contra! hb
    refine hV.ne' (Finset.sum_eq_zero fun i hi ↦ ?_)
    have h : (fun ω ↦ X i ω - c i) =ᵐ[P] 0 := by
      filter_upwards [hXb i hi] with ω hω using abs_nonpos_iff.1 (hω.trans hb)
    rw [← variance_sub_const (hXm i hi).aestronglyMeasurable (c i), variance_congr h, variance_zero]
  have hab : 0 < a + b := by positivity
  -- the characteristic function of the sum has a Gaussian bound on `[-(a + b)⁻¹, (a + b)⁻¹]`
  have h_char (u : ℝ) (hu : |u| ≤ (a + b)⁻¹) :
      ‖charFun (P.map fun ω ↦ ∑ i ∈ s, X i ω) u‖ ≤ exp (-(2 / π ^ 2 * V) * u ^ 2) := by
    have hub : |u| * b ≤ π / 2 := by
      calc |u| * b ≤ (a + b)⁻¹ * (a + b) := by gcongr; linarith
        _ = 1 := inv_mul_cancel₀ hab.ne'
        _ ≤ π / 2 := one_le_pi_div_two
    rw [hX.charFun_map_fun_finsetSum_eq_prod hXm, Finset.prod_apply, norm_prod]
    calc ∏ i ∈ s, ‖charFun (P.map (X i)) u‖
        ≤ ∏ i ∈ s, exp (-(2 / π ^ 2 * Var[X i; P] * u ^ 2)) := by
          gcongr with i hi
          exact (norm_charFun_map_le_one_sub_mul_variance (hXm i hi) (hXb i hi) hub).trans
            (one_sub_le_exp_neg _)
      _ = exp (-(2 / π ^ 2 * V) * u ^ 2) := by
          rw [← exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, neg_mul]
  have h_sqrt : √(π / (2 / π ^ 2 * V)) ≤ 9 / 2 / √V := by
    rw [Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt hV.le]
    have : π ^ 3 ≤ 3.15 ^ 3 := by gcongr; exact pi_lt_d2.le
    field_simp
    nlinarith
  calc P.real {ω | |∑ i ∈ s, X i ω - x| ≤ a}
      ≤ (P.map fun ω ↦ ∑ i ∈ s, X i ω).real {y | |y - x| ≤ a + b} := by
        rw [map_measureReal_apply_of_aemeasurable hsm
          (measurableSet_le (by fun_prop) (by fun_prop))]
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
        linarith
    _ ≤ 4 / 3 * (a + b) * (9 / 2 / √V) := by
        grw [measureReal_abs_sub_le_le_of_norm_charFun_le_exp hab (by positivity) h_char x, h_sqrt]
    _ = 6 * (a + b) / √V := by ring

end ProbabilityTheory
