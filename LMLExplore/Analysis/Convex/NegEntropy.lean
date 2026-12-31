/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Simplex
public import LMLExplore.Analysis.Normed.Lp.PiLp
public import LMLExplore.InformationTheory.KullbackLeibler.Finite
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Bregman.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
import LMLExplore.InformationTheory.KullbackLeibler.KLFun

/-!
# The negative entropy on the probability simplex

The **unnormalized negative entropy** of a vector `x : α → ℝ` over a finite set `α` is
`negEntropy x = ∑ a, (x a * log (x a) - x a)` [LS, Example 26.5]. It is the potential of the
exponential weights algorithm seen as follow the regularized leader on the probability simplex
[LS, Example 28.3 and Proposition 28.7]. On the simplex it equals `∑ a, x a * log (x a) - 1`, so
it takes values in `[-log k - 1, -1]`, with `k` the cardinality of `α`.

Pinsker's inequality for probability vectors `x` and `z` with `x a = 0` whenever `z a = 0`
(`LMLExplore.sq_sum_abs_sub_le_two_mul_sum_mul_log_div`) reads
`(∑ a, |x a - z a|) ^ 2 ≤ 2 ∑ a, x a * log (x a / z a)`. The right-hand side is twice the relative
entropy of `x` with respect to `z`, which is also the Bregman divergence of `negEntropy` between
`x` and `z` on the simplex. As a consequence, the negative entropy is `1`-strongly convex on the
simplex for the `ℓ¹` norm, the norm of `PiLp 1 (fun _ : α ↦ ℝ)`. This is the strong convexity
that the regret bound of follow the regularized leader with a strongly convex potential uses, the
dual norm of the `ℓ¹` norm being the sup norm.

The **weighted negative entropy** `weightedNegEntropy c x = ∑ a, c a * (x a * log (x a) - x a)`
gives each coordinate its own scale `c a`. It is the potential of the multi-scale experts algorithm
[Ora, Section 6.9]. With weights `1` it is the negative entropy, whose derivative and Bregman
divergence on `α → ℝ` are obtained as this special case.

## Main definitions

* `LMLExplore.negEntropy x`: the unnormalized negative entropy `∑ a, (x a * log (x a) - x a)`.
* `LMLExplore.weightedNegEntropy c x`: its version with weights `c`,
  `∑ a, c a * (x a * log (x a) - x a)`.
* `LMLExplore.weightedNegEntropyDeriv c x`: its derivative `h ↦ ∑ a, c a * log (x a) * h a` at a
  vector `x` with nonzero coordinates.

## Main statements

* `LMLExplore.neg_log_card_sub_one_le_negEntropy`, `LMLExplore.negEntropy_le_neg_one`: on the
  simplex, `-log k - 1 ≤ negEntropy x ≤ -1`.
* `LMLExplore.negEntropy_sub_negEntropy_le_log_card`: on the simplex, the negative entropy varies
  by at most `log k`.
* `LMLExplore.strongConvexOn_negEntropy`: the negative entropy is `1`-strongly convex on the
  simplex for the `ℓ¹` norm.
* `LMLExplore.convexOn_weightedNegEntropy`: with nonnegative weights, the weighted negative entropy
  is convex on the nonnegative orthant.
* `LMLExplore.hasFDerivAt_weightedNegEntropy`: at a vector `x` with nonzero coordinates, the
  derivative of the weighted negative entropy on `α → ℝ` is `weightedNegEntropyDeriv c x`.
* `LMLExplore.weightedNegEntropyDeriv_mul_exp`: for nonzero weights and a vector `x` with nonzero
  coordinates, multiplying each `x a` by `exp (-(v a / c a))` subtracts the linear form of
  coefficients `v` from the derivative.
* `LMLExplore.bregDiv_weightedNegEntropy`: the Bregman divergence of the weighted negative entropy
  is `∑ a, c a * (x a * log (x a / y a) - x a + y a)`, when `x a = 0` whenever `y a = 0`.
* `LMLExplore.bregDiv_weightedNegEntropy_nonneg`,
  `LMLExplore.bregDiv_weightedNegEntropy_eq_zero_iff`: with positive weights, the divergence of a
  vector `x` with nonnegative coordinates from a vector `y` with positive coordinates is
  nonnegative, and vanishes if and only if `x = y`.
* `LMLExplore.hasFDerivAt_negEntropy_pi`: at a vector with nonzero coordinates, the derivative of
  the negative entropy on `α → ℝ` is `h ↦ ∑ a, log (x a) * h a`; `hasFDerivAt_negEntropy` is the
  same derivative on `PiLp p (fun _ : α ↦ ℝ)`.
* `LMLExplore.bregDiv_negEntropy_pi_eq`: the Bregman divergence of the negative entropy on
  `α → ℝ` for that derivative is the generalized relative entropy
  `∑ a, (x a * log (x a / y a) - x a + y a)`.
* `LMLExplore.bregDiv_negEntropy_pi`: on the simplex, it is the relative entropy
  `∑ a, x a * log (x a / y a)`.
* `LMLExplore.bregDiv_negEntropy_ofLp`: the Bregman divergence on `PiLp p (fun _ : α ↦ ℝ)` is the
  one on `α → ℝ`, whatever `p`; `bregDiv_negEntropy` is the relative entropy form on
  `PiLp p (fun _ : α ↦ ℝ)`.
* `LMLExplore.bregDiv_negEntropy_uniform_le_log_card`: the Bregman divergence of the negative
  entropy from the uniform distribution to a point of the simplex is at most `log k`.
* `LMLExplore.norm_sum_log_smul_proj_sub_sum_log_smul_proj_le`: on the truncated simplex of level
  `c > 0`, the derivatives of the negative entropy differ by at most `log c⁻¹` in dual norm.

## Implementation notes

The lemmas on `α → ℝ`, `hasFDerivAt_negEntropy_pi`, `bregDiv_negEntropy_pi_eq` and
`bregDiv_negEntropy_pi`, are adapted from the lemmas of the same names in
`Schlisselberg2026Hidden/ForLMLExplore/Analysis/Convex/NegEntropy.lean` (commit `a7e3b85`) in the
formalization of [SSKM26] in the paper project `RemyDegenne/Schlisselberg2026Hidden` (same
author). The `PiLp p` forms `hasFDerivAt_negEntropy` and `bregDiv_negEntropy` are derived from
them, through `PiLp.hasFDerivAt_ofLp` and `bregDiv_negEntropy_ofLp`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* [SSKM26] O. Schlisselberg, U. Sherman, T. Koren and Y. Mansour, *The hidden cost of
  approximation in online mirror descent*, arXiv:2511.22283v2, 2026.
-/

public section

open Finset InformationTheory Real WithLp
open scoped ENNReal

namespace LMLExplore

variable {α : Type*} [Fintype α]

/-- The **unnormalized negative entropy** `∑ a, (x a * log (x a) - x a)` of a vector `x : α → ℝ`
[LS, Example 26.5], with the convention `0 * log 0 = 0`. -/
noncomputable def negEntropy (x : α → ℝ) : ℝ := ∑ a, (x a * log (x a) - x a)

lemma negEntropy_def (x : α → ℝ) : negEntropy x = ∑ a, (x a * log (x a) - x a) := (rfl)

/-- On the simplex, the negative entropy is `∑ a, x a * log (x a) - 1`. -/
lemma negEntropy_of_mem_simplex {x : α → ℝ} (hx : x ∈ simplex α) :
    negEntropy x = ∑ a, x a * log (x a) - 1 := by
  rw [negEntropy_def, sum_sub_distrib, (mem_simplex_iff.1 hx).2]

/-- On the simplex, the negative entropy is at least `-log k - 1`, with `k` the cardinality of
`α`; the uniform vector attains this value. -/
theorem neg_log_card_sub_one_le_negEntropy {x : α → ℝ} (hx : x ∈ simplex α) :
    -log (Fintype.card α) - 1 ≤ negEntropy x := by
  have := nonempty_of_mem_simplex hx
  have hk : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  -- the relative entropy of `x` with respect to the uniform vector is nonnegative
  obtain ⟨hx0, hx1⟩ := mem_simplex_iff.1 hx
  obtain ⟨hu0, hu1⟩ := mem_simplex_iff.1 (uniform_mem_simplex α)
  have h := sum_mul_log_div_nonneg hx0 hu0 (fun a h ↦ absurd h (inv_pos.2 hk).ne')
    (hu1.trans hx1.symm).le
  have h_eq (a : α) : x a * log (x a / (Fintype.card α : ℝ)⁻¹) =
      x a * log (x a) + x a * log (Fintype.card α) := by
    rcases eq_or_ne (x a) 0 with h0 | h0
    · simp [h0]
    · rw [log_div h0 (inv_pos.2 hk).ne', log_inv]
      ring
  simp_rw [h_eq, sum_add_distrib, ← sum_mul, hx1, one_mul] at h
  rw [negEntropy_of_mem_simplex hx]
  linarith

/-- On the simplex, the negative entropy is at most `-1`, the value at the vertices. -/
theorem negEntropy_le_neg_one {x : α → ℝ} (hx : x ∈ simplex α) : negEntropy x ≤ -1 := by
  rw [negEntropy_of_mem_simplex hx, sub_le_iff_le_add, neg_add_cancel]
  exact sum_nonpos fun a _ ↦
    mul_log_nonpos ((mem_simplex_iff.1 hx).1 a) ((simplex_subset_Icc hx).2 a)

/-- On the simplex, the negative entropy varies by at most `log k`, with `k` the cardinality of
`α`: `negEntropy x - negEntropy z ≤ log k` for `x, z` in the simplex. -/
theorem negEntropy_sub_negEntropy_le_log_card {x z : α → ℝ} (hx : x ∈ simplex α)
    (hz : z ∈ simplex α) : negEntropy x - negEntropy z ≤ log (Fintype.card α) := by
  linarith [negEntropy_le_neg_one hx, neg_log_card_sub_one_le_negEntropy hz]

/-- For `a, b > 0` and `x, y ≥ 0`, with `z = a x + b y`, the convexity defect of `t ↦ t log t - t`
is the weighted sum of the relative entropy terms of `x` and `y` with respect to `z`. -/
private lemma mul_log_sub_convexity_defect {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) :
    a * (x * log x - x) + b * (y * log y - y) -
        ((a * x + b * y) * log (a * x + b * y) - (a * x + b * y)) =
      a * (x * log (x / (a * x + b * y))) + b * (y * log (y / (a * x + b * y))) := by
  rcases hx.eq_or_lt with rfl | hx
  · rcases hy.eq_or_lt with rfl | hy
    · simp
    rw [log_div hy.ne' (by positivity)]
    simp only [mul_zero, zero_mul, zero_add, zero_sub]
    ring
  have hz : a * x + b * y ≠ 0 := by positivity
  rcases hy.eq_or_lt with rfl | hy
  · rw [log_div hx.ne' hz]
    simp only [mul_zero, add_zero, sub_zero, log_zero, zero_div]
    ring
  rw [log_div hx.ne' hz, log_div hy.ne' hz]
  ring

/-- The unnormalized negative entropy is `1`-strongly convex on the simplex for the `ℓ¹` norm:
for `x`, `y` in the simplex and `a, b ≥ 0` with `a + b = 1`,
`negEntropy (a x + b y) ≤ a negEntropy x + b negEntropy y - a b ‖x - y‖₁ ^ 2 / 2`.
This is a consequence of Pinsker's inequality. -/
theorem strongConvexOn_negEntropy :
    StrongConvexOn (ofLp ⁻¹' simplex α : Set (PiLp 1 fun _ : α ↦ ℝ)) 1
      fun x ↦ negEntropy (ofLp x) := by
  refine ⟨(convex_simplex α).linear_preimage (WithLp.linearEquiv 1 ℝ (α → ℝ)).toLinearMap,
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_preimage] at hx hy
  rw [PiLp.norm_eq_of_L1]
  simp only [ofLp_add, ofLp_smul, PiLp.sub_apply, Real.norm_eq_abs, smul_eq_mul]
  set D := ∑ i, |x i - y i|
  have hx0 := (mem_simplex_iff.1 hx).1
  have hy0 := (mem_simplex_iff.1 hy).1
  rcases ha.eq_or_lt with rfl | ha
  · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb
  · simp [show a = 1 by linarith]
  set z : α → ℝ := a • ofLp x + b • ofLp y
  have hz (i : α) : z i = a * x i + b * y i := by simp [z]
  have hz_mem : z ∈ simplex α := convex_simplex α hx hy ha.le hb.le hab
  have hxz (i : α) : z i = 0 → x i = 0 := fun h ↦ by
    rw [hz] at h
    nlinarith [hx0 i, hy0 i, mul_nonneg ha.le (hx0 i), mul_nonneg hb.le (hy0 i)]
  have hyz (i : α) : z i = 0 → y i = 0 := fun h ↦ by
    rw [hz] at h
    nlinarith [hx0 i, hy0 i, mul_nonneg ha.le (hx0 i), mul_nonneg hb.le (hy0 i)]
  -- Pinsker's inequality for `x` and `y` against their mixture `z`
  have h_px := sq_sum_abs_sub_le_two_mul_sum_mul_log_div hx hz_mem hxz
  have h_py := sq_sum_abs_sub_le_two_mul_sum_mul_log_div hy hz_mem hyz
  have h_dx : ∑ i, |x i - z i| = b * D := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hz, show x i - (a * x i + b * y i) = b * (x i - y i) by
      linear_combination -x i * hab, abs_mul, abs_of_pos hb]
  have h_dy : ∑ i, |y i - z i| = a * D := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hz, show y i - (a * x i + b * y i) = a * (y i - x i) by
      linear_combination -y i * hab, abs_mul, abs_of_pos ha, abs_sub_comm]
  -- the convexity defect is `a KL(x, z) + b KL(y, z)`
  have h_defect : a * negEntropy (ofLp x) + b * negEntropy (ofLp y) - negEntropy z =
      a * ∑ i, x i * log (x i / z i) + b * ∑ i, y i * log (y i / z i) := by
    simp only [negEntropy_def, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hz]
    exact mul_log_sub_convexity_defect ha hb (hx0 i) (hy0 i)
  rw [h_dx] at h_px
  rw [h_dy] at h_py
  have h_sum : a * b * (1 / 2 * D ^ 2) =
      a * ((b * D) ^ 2 / 2) + b * ((a * D) ^ 2 / 2) := by
    linear_combination -(a * b * D ^ 2 / 2) * hab
  rw [h_sum]
  nlinarith [mul_le_mul_of_nonneg_left h_px ha.le, mul_le_mul_of_nonneg_left h_py hb.le]

/-! ### The weighted negative entropy -/

section Weighted

variable {c x y : α → ℝ}

/-- The **weighted negative entropy** `∑ a, c a * (x a * log (x a) - x a)` of a vector `x : α → ℝ`,
with weights `c`. It differs from `∑ a, c a * x a * log (x a)` [Ora, Section 6.9] by a linear
function of `x`, so both have the same Bregman divergences. -/
noncomputable def weightedNegEntropy (c x : α → ℝ) : ℝ := ∑ a, c a * (x a * log (x a) - x a)

lemma weightedNegEntropy_def (c x : α → ℝ) :
    weightedNegEntropy c x = ∑ a, c a * (x a * log (x a) - x a) := (rfl)

/-- With weights `1`, the weighted negative entropy is the negative entropy. -/
@[simp]
lemma weightedNegEntropy_one : weightedNegEntropy (1 : α → ℝ) = negEntropy := by
  ext x
  simp [weightedNegEntropy_def, negEntropy_def]

/-- The derivative `h ↦ ∑ a, c a * log (x a) * h a` of the weighted negative entropy at a vector
`x` with nonzero coordinates (`hasFDerivAt_weightedNegEntropy`). -/
noncomputable def weightedNegEntropyDeriv (c x : α → ℝ) : (α → ℝ) →L[ℝ] ℝ :=
  ∑ a, (c a * log (x a)) • ContinuousLinearMap.proj a

lemma weightedNegEntropyDeriv_def (c x : α → ℝ) :
    weightedNegEntropyDeriv c x = ∑ a, (c a * log (x a)) • ContinuousLinearMap.proj a := (rfl)

@[simp]
lemma weightedNegEntropyDeriv_apply (c x h : α → ℝ) :
    weightedNegEntropyDeriv c x h = ∑ a, c a * log (x a) * h a := by
  simp [weightedNegEntropyDeriv_def]

/-- With weights `1`, the derivative is that of the negative entropy. -/
@[simp]
lemma weightedNegEntropyDeriv_one (x : α → ℝ) :
    weightedNegEntropyDeriv 1 x = ∑ a, log (x a) • ContinuousLinearMap.proj a := by
  simp [weightedNegEntropyDeriv_def]

/-- With nonnegative weights, the weighted negative entropy is convex on the nonnegative
orthant. -/
theorem convexOn_weightedNegEntropy (hc : ∀ a, 0 ≤ c a) :
    ConvexOn ℝ (Set.Ici 0) (weightedNegEntropy c) := by
  have h : ConvexOn ℝ (Set.Ici 0) fun t : ℝ ↦ t * log t - t :=
    convexOn_mul_log.sub (concaveOn_id (convex_Ici 0))
  refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst ↦ ?_⟩
  simp only [weightedNegEntropy_def, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  have h_a := mul_le_mul_of_nonneg_left (h.2 (hx a) (hy a) hs ht hst) (hc a)
  simp only [smul_eq_mul] at h_a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- At a vector `x` with nonzero coordinates, the weighted negative entropy on `α → ℝ` has
derivative `weightedNegEntropyDeriv c x`. -/
theorem hasFDerivAt_weightedNegEntropy (c : α → ℝ) (hx : ∀ a, x a ≠ 0) :
    HasFDerivAt (weightedNegEntropy c) (weightedNegEntropyDeriv c x) x := by
  rw [funext (weightedNegEntropy_def c), weightedNegEntropyDeriv_def]
  refine HasFDerivAt.fun_sum fun a _ ↦ ?_
  have h : HasDerivAt (fun t ↦ c a * (t * log t - t)) (c a * log (x a)) (x a) := by
    simpa using ((hasDerivAt_mul_log (hx a)).fun_sub (hasDerivAt_id' (x a))).const_mul (c a)
  exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t ↦ c a * (t * log t - t)) x h
    (hasFDerivAt_apply (𝕜 := ℝ) a x)

/-- The derivative of the weighted negative entropy at `a ↦ x a * exp (-(v a / c a))`, for nonzero
weights `c a` and a vector `x` with nonzero coordinates, is its derivative at `x` minus the linear
form of coefficients `v`. -/
lemma weightedNegEntropyDeriv_mul_exp (hc : ∀ a, c a ≠ 0) (hx : ∀ a, x a ≠ 0) (v : α → ℝ) :
    weightedNegEntropyDeriv c (fun a ↦ x a * exp (-(v a / c a))) =
      weightedNegEntropyDeriv c x - ∑ a, v a • ContinuousLinearMap.proj a := by
  have h_log (a : α) : c a * log (x a * exp (-(v a / c a))) = c a * log (x a) - v a := by
    rw [log_mul (hx a) (exp_pos _).ne', log_exp, mul_add, mul_neg, mul_div_cancel₀ _ (hc a),
      sub_eq_add_neg]
  ext1 z
  simp only [weightedNegEntropyDeriv_apply, h_log, sub_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, sub_mul, sum_sub_distrib]

/-- The **Bregman divergence of the weighted negative entropy**, for its derivative
`weightedNegEntropyDeriv c y`, is `∑ a, c a * (x a * log (x a / y a) - x a + y a)`, when
`x a = 0` whenever `y a = 0`. -/
theorem bregDiv_weightedNegEntropy (c : α → ℝ) (hxy : ∀ a, y a = 0 → x a = 0) :
    bregDiv (weightedNegEntropy c) x y (weightedNegEntropyDeriv c y) =
      ∑ a, c a * (x a * log (x a / y a) - x a + y a) := by
  simp only [bregDiv, weightedNegEntropy_def, weightedNegEntropyDeriv_apply, Pi.sub_apply,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_ne (x a) 0 with h0 | h0
  · simp only [h0, zero_div, log_zero, mul_zero, zero_sub, sub_zero]
    ring
  rw [log_div h0 fun h ↦ h0 (hxy a h)]
  ring

/-- The Bregman divergence of the weighted negative entropy, with nonnegative weights, from a
vector with positive coordinates to a vector with nonnegative coordinates is nonnegative. -/
theorem bregDiv_weightedNegEntropy_nonneg (hc : ∀ a, 0 ≤ c a) (hx : ∀ a, 0 ≤ x a)
    (hy : ∀ a, 0 < y a) :
    0 ≤ bregDiv (weightedNegEntropy c) x y (weightedNegEntropyDeriv c y) := by
  rw [bregDiv_weightedNegEntropy c fun a h ↦ absurd h (hy a).ne']
  refine sum_nonneg fun a _ ↦ mul_nonneg (hc a) ?_
  rw [← mul_klFun_div (hy a).ne']
  exact mul_nonneg (hy a).le (klFun_nonneg (div_nonneg (hx a) (hy a).le))

/-- The Bregman divergence of the weighted negative entropy, with positive weights, from a vector
`y` with positive coordinates to a vector `x` with nonnegative coordinates vanishes if and only if
`x = y`. -/
theorem bregDiv_weightedNegEntropy_eq_zero_iff (hc : ∀ a, 0 < c a) (hx : ∀ a, 0 ≤ x a)
    (hy : ∀ a, 0 < y a) :
    bregDiv (weightedNegEntropy c) x y (weightedNegEntropyDeriv c y) = 0 ↔ x = y := by
  have hxy (a : α) : 0 ≤ x a / y a := div_nonneg (hx a) (hy a).le
  rw [bregDiv_weightedNegEntropy c fun a h ↦ absurd h (hy a).ne', funext_iff]
  simp_rw [← mul_klFun_div (hy _).ne']
  rw [sum_eq_zero_iff_of_nonneg fun a _ ↦
    mul_nonneg (hc a).le (mul_nonneg (hy a).le (klFun_nonneg (hxy a)))]
  simp [(hc _).ne', (hy _).ne', klFun_eq_zero_iff (hxy _), div_eq_one_iff_eq]

end Weighted

/-- At a vector `x` with nonzero coordinates, the negative entropy on `α → ℝ` has derivative
`h ↦ ∑ a, log (x a) * h a`. -/
theorem hasFDerivAt_negEntropy_pi {x : α → ℝ} (hx : ∀ a, x a ≠ 0) :
    HasFDerivAt negEntropy (∑ a, log (x a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) x := by
  simpa using hasFDerivAt_weightedNegEntropy 1 hx

/-- At a vector `x` with nonzero coordinates, the negative entropy on `PiLp p (fun _ : α ↦ ℝ)`
has derivative `h ↦ ∑ a, log (x a) * h a`. This is `hasFDerivAt_negEntropy_pi` composed with
`ofLp`. -/
theorem hasFDerivAt_negEntropy {p : ℝ≥0∞} [Fact (1 ≤ p)] {x : PiLp p fun _ : α ↦ ℝ}
    (hx : ∀ a, x a ≠ 0) :
    HasFDerivAt (fun x : PiLp p (fun _ : α ↦ ℝ) ↦ negEntropy (ofLp x))
      (∑ a, log (x a) • PiLp.proj (𝕜 := ℝ) p (fun _ : α ↦ ℝ) a) x := by
  refine ((hasFDerivAt_negEntropy_pi hx).comp x
    (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) p x)).congr_fderiv ?_
  ext h
  simp

/-- The **Bregman divergence of the negative entropy** on `α → ℝ`, for the derivative
`h ↦ ∑ a, log (y a) * h a` of `hasFDerivAt_negEntropy_pi`, is the generalized relative entropy
`∑ a, (x a * log (x a / y a) - x a + y a)` of `x` with respect to `y`, when `x a = 0` whenever
`y a = 0`. -/
theorem bregDiv_negEntropy_pi_eq {x y : α → ℝ} (hxy : ∀ a, y a = 0 → x a = 0) :
    bregDiv negEntropy x y (∑ a, log (y a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) =
      ∑ a, (x a * log (x a / y a) - x a + y a) := by
  simpa using bregDiv_weightedNegEntropy 1 hxy

/-- On the simplex, the **Bregman divergence of the negative entropy** on `α → ℝ`, for the
derivative `h ↦ ∑ a, log (y a) * h a` of `hasFDerivAt_negEntropy_pi`, is the relative entropy
`D(x, y) = ∑ a, x a * log (x a / y a)` of `x` with respect to `y`, when `x a = 0` whenever
`y a = 0`. -/
theorem bregDiv_negEntropy_pi {x y : α → ℝ} (hx : x ∈ simplex α) (hy : y ∈ simplex α)
    (hxy : ∀ a, y a = 0 → x a = 0) :
    bregDiv negEntropy x y (∑ a, log (y a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) =
      ∑ a, x a * log (x a / y a) := by
  rw [bregDiv_negEntropy_pi_eq hxy, sum_add_distrib, sum_sub_distrib, (mem_simplex_iff.1 hx).2,
    (mem_simplex_iff.1 hy).2, sub_add_cancel]

/-- The Bregman divergence of the negative entropy on `PiLp p (fun _ : α ↦ ℝ)`, for the
derivative of `hasFDerivAt_negEntropy`, is the one on `α → ℝ`: a Bregman divergence only
evaluates the derivative, so it does not depend on the norm. -/
theorem bregDiv_negEntropy_ofLp {p : ℝ≥0∞} (x y : PiLp p fun _ : α ↦ ℝ) :
    bregDiv (fun x : PiLp p (fun _ : α ↦ ℝ) ↦ negEntropy (ofLp x)) x y
        (∑ a, log (y a) • PiLp.proj (𝕜 := ℝ) p (fun _ : α ↦ ℝ) a) =
      bregDiv negEntropy (ofLp x) (ofLp y)
        (∑ a, log (y a) • ContinuousLinearMap.proj a : (α → ℝ) →L[ℝ] ℝ) := by
  simp [bregDiv]

/-- On the simplex, the **Bregman divergence of the negative entropy** on `PiLp p (fun _ : α ↦ ℝ)`,
for the derivative `h ↦ ∑ a, log (y a) * h a` of `hasFDerivAt_negEntropy`, is the relative entropy
`D(x, y) = ∑ a, x a * log (x a / y a)` of `x` with respect to `y`, when `x a = 0` whenever
`y a = 0`. -/
theorem bregDiv_negEntropy {p : ℝ≥0∞} {x y : PiLp p fun _ : α ↦ ℝ}
    (hx : ofLp x ∈ simplex α) (hy : ofLp y ∈ simplex α) (hxy : ∀ a, y a = 0 → x a = 0) :
    bregDiv (fun x : PiLp p (fun _ : α ↦ ℝ) ↦ negEntropy (ofLp x)) x y
        (∑ a, log (y a) • PiLp.proj (𝕜 := ℝ) p (fun _ : α ↦ ℝ) a) =
      ∑ a, x a * log (x a / y a) := by
  rw [bregDiv_negEntropy_ofLp]
  exact bregDiv_negEntropy_pi hx hy hxy

/-- On the simplex, the **Bregman divergence of the negative entropy from the uniform
distribution** on `PiLp p (fun _ : α ↦ ℝ)`, for the derivative `h ↦ ∑ a, log (y a) * h a` of
`hasFDerivAt_negEntropy` at the uniform distribution `y`, is at most `log k`, with `k` the
cardinality of `α`. -/
theorem bregDiv_negEntropy_uniform_le_log_card {p : ℝ≥0∞} {x y : PiLp p fun _ : α ↦ ℝ}
    (hx : ofLp x ∈ simplex α) (hy : ∀ a, y a = (Fintype.card α : ℝ)⁻¹) :
    bregDiv (fun x : PiLp p (fun _ : α ↦ ℝ) ↦ negEntropy (ofLp x)) x y
        (∑ a, log (y a) • PiLp.proj (𝕜 := ℝ) p (fun _ : α ↦ ℝ) a) ≤
      log (Fintype.card α) := by
  have := nonempty_of_mem_simplex hx
  have hy_mem : ofLp y ∈ simplex α := by
    rw [show ofLp y = fun _ ↦ (Fintype.card α : ℝ)⁻¹ from funext hy]
    exact uniform_mem_simplex α
  -- the derivative is constant, so it vanishes on the difference of two points of the simplex
  have h_lin : (∑ a, log (y a) • PiLp.proj (𝕜 := ℝ) p (fun _ : α ↦ ℝ) a) (x - y) = 0 := by
    have h_apply (w : PiLp p fun _ : α ↦ ℝ) :
        (∑ a, log (y a) • PiLp.proj (𝕜 := ℝ) p (fun _ : α ↦ ℝ) a) w =
          log (Fintype.card α : ℝ)⁻¹ * ∑ a, w a := by
      simp [hy, mul_sum]
    rw [h_apply]
    simp only [ofLp_sub, Pi.sub_apply, sum_sub_distrib, (mem_simplex_iff.1 hx).2,
      (mem_simplex_iff.1 hy_mem).2, sub_self, mul_zero]
  rw [bregDiv, h_lin, sub_zero]
  exact negEntropy_sub_negEntropy_le_log_card hx hy_mem

section PiLpOne

/-- **The derivatives of the negative entropy on the truncated simplex are close.** On the
truncated simplex of level `c > 0` of `PiLp 1 (fun _ : α ↦ ℝ)`, the derivatives
`∑ a, log (x a) • proj a` of the negative entropy at two points differ by at most `log c⁻¹` in the
dual norm of the `ℓ¹` norm. -/
theorem norm_sum_log_smul_proj_sub_sum_log_smul_proj_le {c : ℝ} (hc : 0 < c)
    {x z : PiLp 1 fun _ : α ↦ ℝ} (hx : ofLp x ∈ truncatedSimplex α c)
    (hz : ofLp z ∈ truncatedSimplex α c) :
    ‖∑ a, log (x a) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) a -
      ∑ a, log (z a) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) a‖ ≤ log c⁻¹ := by
  -- the entries lie in `[c, 1]`, so their logarithms lie in `[log c, 0]`
  have h_log {w : PiLp 1 fun _ : α ↦ ℝ} (hw : ofLp w ∈ truncatedSimplex α c) (a : α) :
      log c ≤ log (w a) ∧ log (w a) ≤ 0 := by
    obtain ⟨hw1, hw2⟩ := mem_truncatedSimplex_iff.mp hw
    exact ⟨log_le_log hc (hw2 a),
      log_nonpos ((mem_simplex_iff.1 hw1).1 a) ((simplex_subset_Icc hw1).2 a)⟩
  have := nonempty_of_mem_simplex (mem_truncatedSimplex_iff.mp hx).1
  have h_nonneg : 0 ≤ log c⁻¹ := by
    rw [log_inv]
    linarith [h_log hx (Classical.arbitrary α)]
  have h_sub : ∑ a, log (x a) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) a -
      ∑ a, log (z a) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) a =
        ∑ a, (log (x a) - log (z a)) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) a := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun a _ ↦ (sub_smul _ _ _).symm
  rw [h_sub]
  refine PiLp.norm_sum_smul_proj_le h_nonneg fun a ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;>
  · rw [log_inv]
    linarith [h_log hx a, h_log hz a]

end PiLpOne

end LMLExplore
