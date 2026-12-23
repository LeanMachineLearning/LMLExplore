/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Lp.PiLp
import LMLExplore.Analysis.Convex.Strong
import LMLExplore.Analysis.MeanInequalities
import LMLExplore.Analysis.Normed.Lp.PiLp
import LMLExplore.Analysis.SpecialFunctions.Pow.TwoPoint
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Strong convexity of half the squared `p`-norm

For `p ∈ [1, 2]`, the function `x ↦ ‖x‖ ^ 2 / 2` on `PiLp p (fun _ : ι ↦ ℝ)` is `(p - 1)`-strongly
convex for the `p`-norm [Ora, Lemma 6.35]. With this potential, mirror descent and follow the
regularized leader are the `p`-norm algorithms, which interpolate between the Euclidean geometry
(`p = 2`) and, for `p` close to `1`, that of the `ℓ¹` ball with its logarithmic dependence on the
dimension. At `p = 1` the statement is the convexity of the potential.

## Main statements

* `PiLp.norm_sq_add_mul_norm_sq_le`: the `2`-uniform convexity inequality of `ℓᵖ` [BCL94],
  `‖x‖ ^ 2 + (p - 1) * ‖y‖ ^ 2 ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2` for `p ∈ [1, 2]`.
* `PiLp.strongConvexOn_norm_sq_div_two`: `‖·‖ ^ 2 / 2` is `(p - 1)`-strongly convex on every convex
  set, for `p ∈ [1, 2]`.

## Implementation notes

[Ora] bounds from below the second derivative of the smooth approximations
`(∑ i, (x i ^ 2 + c) ^ (p / 2)) ^ (2 / p) / 2`. The proof here follows [BCL94] instead: the
two-point inequality in each coordinate and the reverse Minkowski inequality for the exponent
`p / 2 ≤ 1` give the inequality at midpoints, which is enough since the norm is continuous.

## References

* [BCL94] K. Ball, E. A. Carlen and E. H. Lieb, *Sharp uniform convexity and smoothness
  inequalities for trace norms*, Inventiones Mathematicae 115 (1994).
* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset
open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The `2`-uniform convexity inequality of `ℓᵖ`** [BCL94]: for `p ∈ [1, 2]`,
`‖x‖ ^ 2 + (p - 1) * ‖y‖ ^ 2 ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2`. -/
theorem norm_sq_add_mul_norm_sq_le (hp : p ≤ 2) (x y : PiLp p fun _ : ι ↦ ℝ) :
    ‖x‖ ^ 2 + (p.toReal - 1) * ‖y‖ ^ 2 ≤ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
  obtain ⟨P, hP⟩ : ∃ P, P = p.toReal := ⟨_, rfl⟩
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
  have hP₁ : 1 ≤ P := by
    rw [hP, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp_top Fact.out
  have hP₂ : P ≤ 2 := by simpa [hP] using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp
  have hP₀ : 0 < P := zero_lt_one.trans_le hP₁
  -- the squared norm is the `ℓ^(p / 2)` functional of the squared coordinates
  have h_sum (z : PiLp p fun _ : ι ↦ ℝ) : ‖z‖ ^ P = ∑ i, |z i| ^ P := by
    simpa only [Real.norm_eq_abs, hP] using norm_rpow_eq_sum (hP ▸ hP₀) z
  have h_sq (z : PiLp p fun _ : ι ↦ ℝ) : ‖z‖ ^ 2 = (∑ i, |z i| ^ P) ^ (1 / (P / 2)) := by
    simpa only [Real.norm_eq_abs, hP, one_div_div] using norm_sq_eq_sum_rpow (hP ▸ hP₀) z
  have h_pow (a : ℝ) : (a ^ 2) ^ (P / 2) = |a| ^ P := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg a), mul_div_cancel₀ _ two_ne_zero]
  have h_smul : (p.toReal - 1) * ‖y‖ ^ 2 =
      (∑ i, ((P - 1) * y i ^ 2) ^ (P / 2)) ^ (1 / (P / 2)) := by
    have h_nonneg : 0 ≤ P - 1 := sub_nonneg.2 hP₁
    simp only [Real.mul_rpow h_nonneg (sq_nonneg _), h_pow, ← mul_sum]
    rw [Real.mul_rpow (by positivity) (by positivity), ← h_sq, ← Real.rpow_mul h_nonneg,
      mul_one_div_cancel (by positivity), Real.rpow_one, hP]
  calc ‖x‖ ^ 2 + (p.toReal - 1) * ‖y‖ ^ 2
      = (∑ i, (x i ^ 2) ^ (P / 2)) ^ (1 / (P / 2)) +
          (∑ i, ((P - 1) * y i ^ 2) ^ (P / 2)) ^ (1 / (P / 2)) := by
        simp only [h_smul, h_sq x, h_pow]
    _ ≤ (∑ i, (x i ^ 2 + (P - 1) * y i ^ 2) ^ (P / 2)) ^ (1 / (P / 2)) :=
        Real.Lp_add_Lp_le_of_le_one univ (by positivity) (by linarith)
          (fun i _ ↦ sq_nonneg _) fun i _ ↦ mul_nonneg (sub_nonneg.2 hP₁) (sq_nonneg _)
    _ ≤ (∑ i, (|x i + y i| ^ P + |x i - y i| ^ P) / 2) ^ (1 / (P / 2)) := by
        have h_nonneg (i : ι) : 0 ≤ x i ^ 2 + (P - 1) * y i ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hP₁) (sq_nonneg _))
        gcongr with i
        exact Real.sq_add_mul_sq_rpow_le hP₁ hP₂ _ _
    _ = (1 / 2 * ‖x + y‖ ^ P + 1 / 2 * ‖x - y‖ ^ P) ^ (1 / (P / 2)) := by
        simp only [h_sum, ← sum_div, sum_add_distrib, add_apply, sub_apply]
        ring_nf
    _ ≤ 1 / 2 * (‖x + y‖ ^ P) ^ (1 / (P / 2)) + 1 / 2 * (‖x - y‖ ^ P) ^ (1 / (P / 2)) := by
        simpa only [smul_eq_mul] using
          (convexOn_rpow ((one_le_div (by positivity)).2 (by linarith))).2
            (Set.mem_Ici.2 (by positivity : 0 ≤ ‖x + y‖ ^ P))
            (Set.mem_Ici.2 (by positivity : 0 ≤ ‖x - y‖ ^ P))
            one_half_pos.le one_half_pos.le (add_halves 1)
    _ = (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) / 2 := by
        rw [h_sum, h_sum, ← h_sq, ← h_sq]
        ring

/-- **The `p`-norm potential is strongly convex** [Ora, Lemma 6.35]: for `p ∈ [1, 2]`,
`‖·‖ ^ 2 / 2` is `(p - 1)`-strongly convex for the `p`-norm on every convex set of
`PiLp p (fun _ : ι ↦ ℝ)`. -/
theorem strongConvexOn_norm_sq_div_two (hp : p ≤ 2) {s : Set (PiLp p fun _ : ι ↦ ℝ)}
    (hs : Convex ℝ s) : StrongConvexOn s (p.toReal - 1) fun x ↦ ‖x‖ ^ 2 / 2 := by
  refine hs.strongConvexOn_of_midpoint
    (Continuous.continuousOn (by fun_prop)).upperSemicontinuousOn fun x _ y _ ↦ ?_
  have h := norm_sq_add_mul_norm_sq_le hp (midpoint ℝ x y) ((1 / 2 : ℝ) • (x - y))
  have h_add : midpoint ℝ x y + (1 / 2 : ℝ) • (x - y) = x := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have h_sub : midpoint ℝ x y - (1 / 2 : ℝ) • (x - y) = y := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [h_add, h_sub, norm_smul, mul_pow, Real.norm_of_nonneg one_half_pos.le] at h
  linarith

end PiLp
