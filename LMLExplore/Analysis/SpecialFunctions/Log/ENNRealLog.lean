/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Asymptotics.LinearGrowth
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.MeanInequalities
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Data.EReal.Inv
import LMLExplore.Order.Filter.ENNReal
import Statlib.ForMathlib.ENNReal
import Statlib.ForMathlib.EReal

/-!
# Bounds on the logarithm of extended nonnegative reals

## Main statements

* `ENNReal.log_ofReal_exp`: the logarithm of `exp x` is `x`; conversely,
  `ENNReal.ofReal_exp_toReal_log`: a positive finite `x` is `exp (log x)`, with the logarithm in
  `ℝ`.
* `ENNReal.log_ofReal_exp_div`: `log (exp x / y) = x - log y` for a positive finite `y`, with the
  logarithm of `y` in `ℝ`.
* `ENNReal.log_prod`: the logarithm of a finite product is the sum of the logarithms, with no
  hypothesis on the factors.
* `ENNReal.log_add_log_le_log_tsum_mul`: the logarithm of a mixture `∑' j, w j * x j` is at least
  `log (w i) + log (x i)` for every `i`.
* `ENNReal.log_le_log_add_of_div_le`: if `x / y ≤ exp c`, then `log x ≤ log y + c`.
* `ENNReal.log_eq_toENNReal_log_div_add`: `log x = (log (x / y))⁺ + log y` for `x ≥ y` with
  `y ≠ 0`, and `ENNReal.toENNReal_log_div_le_add`: the triangle inequality
  `(log (x / z))⁺ ≤ (log (y / z))⁺ + (log (x / y))⁺`.
* `ENNReal.le_neg_log_div_of_le_ofReal_exp`: for `0 < n`, if `x ≤ exp (-(n r))`, then
  `r ≤ -(log x) / n`.
* `ENNReal.neg_log_div_le_of_ofReal_exp_le`: for `0 < n`, if `exp (-(n r)) ≤ x`, then
  `-(log x) / n ≤ r`.
* `ENNReal.inv_ofReal_exp_neg_le_of_lt_log_div`: for `0 < n`, if `r < log x / n`, then
  `exp (n r) ≤ x`, written `(exp (-(n r)))⁻¹ ≤ x`.
* `ENNReal.toENNReal_log_le_div_add`: for `0 < r < ∞`, `(log a)⁺ ≤ a / r + (log r)⁺`.
* `ENNReal.log_le_sub_one`: `log x ≤ x - 1` in `EReal`, for every `x : ℝ≥0∞`, and
  `ENNReal.log_one_add_le`: `log (1 + x) ≤ x`.
* `ENNReal.toENNReal_log_pow`: the positive part of `log (x ^ n)` is `n` times that of `log x`.
* `ENNReal.mul_log_add_mul_log_le_log`: the concavity of the logarithm on `ℝ≥0∞`,
  `s log x + t log y ≤ log (s x + t y)` for weights `s, t : ℝ≥0` of sum `1`.
* `ENNReal.log_mul_le_two_mul_log`: `log (x y) ≤ 2 log ((x + y) / 2)`.
* `ENNReal.ofReal_min_abs_log_sub_sq_div_nine_le_log_add_log`: the inequality [LRR25, (4.5)] for
  positive finite `a` and `b`, with `m = (a + b) / 2`,
  `min (|log a - log b|, (log a - log b)²) / 9 ≤ log (m / a) + log (m / b)`.
* `ENNReal.eNorm_toReal_log_sub_toReal_log_rpow_le`: `|log x - log y| ^ p ≤ p ^ p * (x / y + y / x)`
  for `p > 0` and all `x` and `y` in `ℝ≥0∞`, with the logarithms in `ℝ`.
* `ENNReal.le_prod_iff_toReal_log_le_sum`: for positive finite `c` and factors `x i`,
  `c ≤ ∏ i ∈ s, x i` if and only if `log c ≤ ∑ i ∈ s, log (x i)`, in `ℝ`. It turns the first time
  a product reaches a level into the first passage time of a random walk.
* `ENNReal.ofReal_add_sum_add_one_le_sum_add_div_prod`: the pathwise form
  `c + ∑ i, (log (x i))⁻ + 1 ≤ ∑ i, (log (x i))⁺ + exp c / ∏ i, x i` of `t + 1 ≤ exp t`, for
  `c ≥ 0`.
* `ENNReal.continuous_toENNReal_log_inv`, `ENNReal.antitone_toENNReal_log_inv`: the positive part
  `(log (1/x))⁺`, in `ℝ≥0∞`, is a continuous and antitone function of `x : ℝ≥0∞`;
  `ENNReal.coe_toENNReal_log_inv`: it is `-log x` for `x ≤ 1`;
  `ENNReal.toENNReal_log_inv_mul`: `log (1/(x y)) = log (1/x) + log (1/y)` for `x, y ≤ 1`, and
  `ENNReal.toENNReal_log_inv_prod`: the same for a finite product of factors at most `1`.
* `ENNReal.log_inv_le_natCast_mul_of_pow_le`: if `c ^ n ≤ x`, then `log (1/x) ≤ n (log (1/c))⁺`.
* `ENNReal.mul_toENNReal_log_inv`: `x (log (1/x))⁺` is the positive part of `negMulLog x`, and
  `ENNReal.continuous_mul_toENNReal_log_inv`: it is a continuous function of `x : ℝ≥0∞`.
* `ENNReal.toENNReal_log_inv_mul_add_mul_le`: `(log (1/x))⁺` is a convex function of `x : ℝ≥0∞`.
* `ENNReal.tendsto_toReal_log_inv_nhdsGT_zero`: the level `log (1/α)` tends to `∞` as `α → 0`.
* `ENNReal.tendsto_toENNReal_log_inv_nhdsGT_zero`: the same for the level in `ℝ≥0∞`.
* `ENNReal.limsup_div_toENNReal_log_inv_le`: a function bounded by `K + log (1/α) * r`, with `K`
  finite, has `limsup_{α → 0} f α / log (1/α) ≤ r`. This is the form of the bounds on the expected
  number of observations of a sequential test of level `α`.
* `ENNReal.le_liminf_div_toENNReal_log_inv`: a function that is at least `log (1/α) * r` for small
  `α` has `r ≤ liminf_{α → 0} f α / log (1/α)`.
* `ENNReal.tendsto_div_ofReal_of_eventually_le_ofReal_add_mul_log`: a function that is eventually
  at most `A + B log x` is `o(x)` as `x → ∞`.
* `ENNReal.tendsto_nhds_top_of_liminf_log_div_pos`: a sequence with
  `0 < liminf (1/n) log (x n)` tends to `∞`, and
  `ENNReal.tendsto_nhds_zero_of_limsup_log_div_neg`: a sequence with
  `limsup (1/n) log (x n) < 0` tends to `0`.

## Implementation notes

`toENNReal_log_le_div_add` is adapted from the lemma of the same name in
`EValuesResearch/Results/TTestGrowAux.lean` (commit `562b62e`) of the paper project
`RemyDegenne/evalues_research`, and `log_prod` from the lemma of the same name in
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Numeraire.lean` of that project.
`ofReal_min_abs_log_sub_sq_div_nine_le_log_add_log` is adapted from
`ENNReal.ofReal_min_abs_log_sub_sq_div_nine_le` in
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` of the paper project
`RemyDegenne/Larsson2025Numeraire` (commit `d4a60a9b6c32`).
`tendsto_div_ofReal_of_eventually_le_ofReal_add_mul_log` is adapted from
`tendsto_div_of_le_add_mul_log` in `Ramdas2026Complete/Ram2026/Theorem4_6.lean` of the paper project
`RemyDegenne/Ramdas2026Complete` (commit `8021b21f454e6fbeca5799b3fe91e6641be177b9`).
`antitone_toENNReal_log_inv` and `toENNReal_log_inv_mul` are adapted from
`toENNReal_log_inv_anti` and `toENNReal_log_inv_mul` in
`EValuesResearch/ForLMLExplore/InformationTheory/ShannonEntropy.lean` (commit `6db2ef6`) of the
paper project `RemyDegenne/evalues_research`, and `toENNReal_log_inv_prod` from the lemma of the
same name in `EValuesResearch/ForLMLExplore/InformationTheory/StepCount.lean` of that project, at
the same commit.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace ENNReal

/-- The logarithm of `exp x`, as an extended nonnegative real, is `x`. It is not a simp lemma:
simp rewrites its left-hand side with `ENNReal.log_ofReal` first. -/
lemma log_ofReal_exp (x : ℝ) : log (ENNReal.ofReal (Real.exp x)) = x := by
  rw [log_ofReal_of_pos (Real.exp_pos x), Real.log_exp]

/-- A positive finite `x` is the exponential of its logarithm, taken in `ℝ`. -/
lemma ofReal_exp_toReal_log {x : ℝ≥0∞} (h0 : x ≠ 0) (htop : x ≠ ∞) :
    ENNReal.ofReal (Real.exp (log x).toReal) = x := by
  rw [← log_eq_iff, log_ofReal_exp, EReal.coe_toReal (by simpa using htop) (by simpa using h0)]

/-- The logarithm of `exp x / y`, for a positive finite `y`, is `x - log y`, with the logarithm of
`y` in `ℝ`. -/
lemma log_ofReal_exp_div (x : ℝ) {y : ℝ≥0∞} (h0 : y ≠ 0) (htop : y ≠ ∞) :
    log (ENNReal.ofReal (Real.exp x) / y) = ((x - Real.log y.toReal : ℝ) : EReal) := by
  rw [log_div, log_ofReal_exp, log_pos_real h0 htop, EReal.coe_sub]

/-- The logarithm of a finite product is the sum of the logarithms. Unlike `Real.log_prod`, this
needs no hypothesis on the factors: a factor `0` makes both sides `⊥`, since `⊥ + ⊤ = ⊥` in
`EReal`. -/
lemma log_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    log (∏ i ∈ s, f i) = ∑ i ∈ s, log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul_add, ih]

/-- **A mixture loses at most the logarithm of a weight.** The logarithm of `∑' j, w j * x j` is at
least `log (w i) + log (x i)`, for every `i`. -/
lemma log_add_log_le_log_tsum_mul {ι : Type*} (w x : ι → ℝ≥0∞) (i : ι) :
    log (w i) + log (x i) ≤ log (∑' j, w j * x j) := by
  rw [← log_mul_add]
  exact log_monotone (le_tsum (fun j ↦ w j * x j) i)

/-- If `x / y ≤ exp c`, then `log x ≤ log y + c`. -/
lemma log_le_log_add_of_div_le {x y : ℝ≥0∞} {c : ℝ}
    (h : x / y ≤ ENNReal.ofReal (Real.exp c)) : log x ≤ log y + c := by
  rcases eq_or_ne y ∞ with rfl | hy
  · simp
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · simp [ENNReal.div_zero hx0] at h
  have hle : x ≤ ENNReal.ofReal (Real.exp c) * y :=
    (ENNReal.div_le_iff hy0 hy).1 h
  calc log x ≤ log (ENNReal.ofReal (Real.exp c) * y) := log_le_log hle
  _ = log y + c := by
    rw [log_mul_add, log_ofReal_exp, add_comm]

/-- For `x ≥ y` with `y ≠ 0`, `log x` is the sum of the positive part of `log (x / y)` and of
`log y`. For `y = ∞`, both sides are `⊤`. -/
lemma log_eq_toENNReal_log_div_add {x y : ℝ≥0∞} (h0 : y ≠ 0) (h : y ≤ x) :
    log x = ((log (x / y)).toENNReal : EReal) + log y := by
  rcases eq_or_ne y ∞ with rfl | htop
  · simp [top_le_iff.1 h]
  rw [EReal.coe_toENNReal (zero_le_log_iff.2 ((ENNReal.le_div_iff_mul_le (.inl h0) (.inl htop)).2
    (by rwa [one_mul]))), ← log_mul_add, ENNReal.div_mul_cancel h0 htop]

/-- The triangle inequality for the positive parts of the logarithms of ratios. -/
lemma toENNReal_log_div_le_add (x y z : ℝ≥0∞) :
    (log (x / z)).toENNReal ≤ (log (y / z)).toENNReal + (log (x / y)).toENNReal := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · simp [ENNReal.div_zero hx0]
  rcases eq_or_ne y ∞ with rfl | hy
  · rcases eq_or_ne z ∞ with rfl | hz
    · simp
    · simp [ENNReal.top_div_of_ne_top hz]
  calc (log (x / z)).toENNReal = (log (y / z) + log (x / y)).toENNReal := by
        rw [← log_mul_add, mul_comm, ENNReal.div_mul_div_cancel hy0 hy]
  _ ≤ _ := EReal.toENNReal_add_le

/-- For `0 < n`, an `x` at most `exp (-(n r))` has `r ≤ -(log x) / n`. -/
lemma le_neg_log_div_of_le_ofReal_exp {x : ℝ≥0∞} {n : ℕ} {r : ℝ} (hn : 0 < n)
    (h : x ≤ ENNReal.ofReal (Real.exp (-(n * r)))) : (r : EReal) ≤ -log x / (n : EReal) := by
  have hlog := log_le_log h
  rw [log_ofReal_exp, EReal.coe_neg] at hlog
  rw [EReal.coe_le_div_natCast_iff hn]
  exact EReal.le_neg_of_le_neg hlog

/-- For `0 < n`, an `x` at least `exp (-(n r))` has `-(log x) / n ≤ r`. -/
lemma neg_log_div_le_of_ofReal_exp_le {x : ℝ≥0∞} {n : ℕ} {r : ℝ} (hn : 0 < n)
    (h : ENNReal.ofReal (Real.exp (-(n * r))) ≤ x) : -log x / (n : EReal) ≤ r := by
  have hlog := log_le_log h
  rw [log_ofReal_exp, EReal.coe_neg] at hlog
  rw [EReal.div_natCast_le_coe_iff hn]
  exact EReal.neg_le_of_neg_le hlog

/-- For `0 < n`, an `x` with `r < log x / n` is at least `exp (n r)`, written
`(exp (-(n r)))⁻¹`. -/
lemma inv_ofReal_exp_neg_le_of_lt_log_div {x : ℝ≥0∞} {n : ℕ} {r : ℝ} (hn : 0 < n)
    (h : (r : EReal) < log x / (n : EReal)) : (ENNReal.ofReal (Real.exp (-(n * r))))⁻¹ ≤ x := by
  rw [EReal.coe_lt_div_natCast_iff hn, ← log_ofReal_exp] at h
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
  exact log_le_log_iff.1 h.le

/-- For `0 < r < ∞`, the positive part of `log a` is at most `a / r + (log r)⁺`: this is
`log (a / r) ≤ a / r - 1`. -/
lemma toENNReal_log_le_div_add {a r : ℝ≥0∞} (hr0 : 0 < r) (hr : r ≠ ∞) :
    (log a).toENNReal ≤ a / r + ENNReal.ofReal (Real.log r.toReal) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  rcases eq_or_ne a ∞ with rfl | hatop
  · simp [ENNReal.top_div_of_ne_top hr]
  have hr' : 0 < r.toReal := ENNReal.toReal_pos hr0.ne' hr
  have ha' : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
  rw [log_pos_real ha0 hatop, EReal.real_coe_toENNReal,
    ← ENNReal.ofReal_toReal (ENNReal.div_ne_top hatop hr0.ne'), ENNReal.toReal_div]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  have h1 : Real.log a.toReal = Real.log (a.toReal / r.toReal) + Real.log r.toReal := by
    rw [Real.log_div ha'.ne' hr'.ne', sub_add_cancel]
  have h2 := Real.log_le_sub_one_of_pos (div_pos ha' hr')
  linarith

/-- `log x ≤ x - 1` in `EReal`, for every `x : ℝ≥0∞`; at `0` the left side is `⊥`, and at `∞`
both sides are `⊤`. -/
lemma log_le_sub_one (x : ℝ≥0∞) : log x ≤ (x : EReal) - 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  by_cases htop : x = ∞
  · simp only [htop, log_top, EReal.coe_ennreal_top]
    exact (EReal.top_sub_coe 1).ge
  rw [log_pos_real h0 htop, ← EReal.coe_ennreal_toReal htop, ← EReal.coe_one, ← EReal.coe_sub,
    EReal.coe_le_coe_iff]
  exact Real.log_le_sub_one_of_pos (ENNReal.toReal_pos h0 htop)

/-- `log (1 + x) ≤ x` in `EReal`, for every `x : ℝ≥0∞`. -/
lemma log_one_add_le (x : ℝ≥0∞) : log (1 + x) ≤ x := by
  refine (log_le_sub_one (1 + x)).trans_eq ?_
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_one, ← EReal.coe_one, EReal.add_sub_cancel_left]

/-- The positive part of `log (x ^ n)` is `n` times the positive part of `log x`. -/
lemma toENNReal_log_pow (x : ℝ≥0∞) (n : ℕ) : (log (x ^ n)).toENNReal = n * (log x).toENNReal := by
  rw [log_pow, EReal.toENNReal_mul (by positivity), ← ENNReal.toEReal_natCast, EReal.toENNReal_coe]

/-- **The concavity of the logarithm** on `ℝ≥0∞`: for weights `s, t : ℝ≥0` of sum `1`,
`s log x + t log y ≤ log (s x + t y)` in `EReal`, for all `x, y : ℝ≥0∞`. A zero weight cancels
an infinite logarithm, as `0 * ⊥ = 0` in `EReal`. -/
lemma mul_log_add_mul_log_le_log {s t : ℝ≥0} (hst : s + t = 1) (x y : ℝ≥0∞) :
    ((s : ℝ) : EReal) * log x + ((t : ℝ) : EReal) * log y ≤ log (s * x + t * y) := by
  rw [← log_rpow, ← log_rpow, ← log_mul_add]
  exact log_monotone (geom_mean_le_arith_mean2_weighted s t x y hst)

/-- The logarithm of a product is at most twice the logarithm of the mean of the factors:
`log (x y) ≤ 2 log ((x + y) / 2)`. -/
lemma log_mul_le_two_mul_log (x y : ℝ≥0∞) :
    log (x * y) ≤ ((2 : ℝ) : EReal) * log (2⁻¹ * x + 2⁻¹ * y) := by
  have h : (x * y) ^ (2⁻¹ : ℝ) ≤ 2⁻¹ * x + 2⁻¹ * y := by
    rw [mul_rpow_of_nonneg _ _ (by norm_num)]
    simpa using geom_mean_le_arith_mean2_weighted 2⁻¹ 2⁻¹ x y (by norm_num)
  calc log (x * y) = ((2 : ℝ) : EReal) * log ((x * y) ^ (2⁻¹ : ℝ)) := by
        rw [← log_rpow, ← rpow_mul]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_monotone h) (by exact_mod_cast zero_le_two)

/-- **The inequality [LRR25, (4.5)]** for positive finite `a` and `b` in `ℝ≥0∞`: with
`m = (a + b) / 2`, `min (|log a - log b|, (log a - log b)²) / 9 ≤ log (m / a) + log (m / b)`, the
logarithms on the left being taken in `ℝ`. -/
lemma ofReal_min_abs_log_sub_sq_div_nine_le_log_add_log {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ∞)
    (hb0 : b ≠ 0) (hb : b ≠ ∞) :
    (ENNReal.ofReal (min |Real.log a.toReal - Real.log b.toReal|
      ((Real.log a.toReal - Real.log b.toReal) ^ 2) / 9) : EReal) ≤
      log ((a + b) / 2 / a) + log ((a + b) / 2 / b) := by
  have ha' := ENNReal.toReal_pos ha0 ha
  have hb' := ENNReal.toReal_pos hb0 hb
  -- `(a + b) / 2 / c` is the image of its real counterpart, for `c = a` and `c = b`
  have h_mid {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
      (a + b) / 2 / c = ENNReal.ofReal ((a.toReal + b.toReal) / 2 / c.toReal) := by
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hc0 hc), ENNReal.ofReal_toReal hc,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_add ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb,
      ENNReal.ofReal_ofNat]
  rw [h_mid ha0 ha, h_mid hb0 hb, log_ofReal_of_pos (by positivity),
    log_ofReal_of_pos (by positivity), EReal.coe_ennreal_ofReal,
    max_eq_left (by positivity)]
  exact_mod_cast Real.min_abs_log_sub_sq_div_nine_le_log_add_log ha' hb'

/-- For `p > 0` and all `x` and `y` in `ℝ≥0∞`,
`|log x - log y| ^ p ≤ p ^ p * (x / y + y / x)`, with the logarithms in `ℝ`, where those of `0` and
`∞` are `0`. -/
lemma eNorm_toReal_log_sub_toReal_log_rpow_le (x y : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ‖(log x).toReal - (log y).toReal‖ₑ ^ p ≤ ENNReal.ofReal p ^ p * (x / y + y / x) := by
  have hp0 : ENNReal.ofReal p ^ p ≠ 0 := by simp [hp]
  by_cases h : x / y + y / x = ∞
  · rw [h, ENNReal.mul_top hp0]
    exact le_top
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 h
  rcases eq_or_ne x y with rfl | hxy
  · simp [hp]
  -- the ratios of two different numbers are both finite only if the numbers are positive and finite
  have hx0 : x ≠ 0 := fun hx ↦ h2 (by rw [hx, ENNReal.div_zero (hx ▸ hxy.symm)])
  have hy0 : y ≠ 0 := fun hy ↦ h1 (by rw [hy, ENNReal.div_zero (hy ▸ hxy)])
  have hxt : x ≠ ∞ := fun hx ↦ h1 (by rw [hx, ENNReal.top_div_of_ne_top (hx ▸ hxy.symm)])
  have hyt : y ≠ ∞ := fun hy ↦ h2 (by rw [hy, ENNReal.top_div_of_ne_top (hy ▸ hxy)])
  set u := (log x).toReal - (log y).toReal
  have hu {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞) (hb0 : b ≠ 0) (hbt : b ≠ ∞) :
      ENNReal.ofReal (Real.exp ((log a).toReal - (log b).toReal)) = a / b := by
    rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _), ofReal_exp_toReal_log ha0 hat,
      ofReal_exp_toReal_log hb0 hbt]
  calc ‖u‖ₑ ^ p
  _ = ENNReal.ofReal (|u| ^ p) := by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg u) hp.le]
  _ ≤ ENNReal.ofReal (p ^ p * (Real.exp u + Real.exp (-u))) := by
    refine ENNReal.ofReal_le_ofReal ?_
    -- `|u| / p ≤ exp (|u| / p)`, to the power `p`
    calc |u| ^ p
    _ ≤ (p * Real.exp (|u| / p)) ^ p := by
      gcongr
      rw [← div_le_iff₀' hp]
      linarith [Real.add_one_le_exp (|u| / p)]
    _ = p ^ p * Real.exp |u| := by
      rw [Real.mul_rpow hp.le (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hp.ne']
    _ ≤ p ^ p * (Real.exp u + Real.exp (-u)) := by
      gcongr
      exact Real.exp_abs_le u
  _ = ENNReal.ofReal p ^ p * (x / y + y / x) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_pos hp]
    rw [hu hx0 hxt hy0 hyt, neg_sub, hu hy0 hyt hx0 hxt]

/-- For a positive finite `c` and positive finite factors `x i`, `c ≤ ∏ i ∈ s, x i` if and only if
`log c ≤ ∑ i ∈ s, log (x i)`, with the logarithms taken in `ℝ`. -/
lemma le_prod_iff_toReal_log_le_sum {ι : Type*} {s : Finset ι} {x : ι → ℝ≥0∞}
    (hx : ∀ i ∈ s, x i ≠ 0 ∧ x i ≠ ∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    c ≤ ∏ i ∈ s, x i ↔ (log c).toReal ≤ ∑ i ∈ s, (log (x i)).toReal := by
  -- a positive finite `y` is `exp (log y)`, with the logarithm in `ℝ`
  conv_lhs => rw [Finset.prod_congr rfl fun i hi ↦
    (ofReal_exp_toReal_log (hx i hi).1 (hx i hi).2).symm, ← ofReal_exp_toReal_log hc0 hc]
  rw [← ofReal_exp_sum, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]

/-- **A pathwise form of `t + 1 ≤ exp t`.** For nonzero factors `x i` and `c ≥ 0`,
`c + ∑ i ∈ s, (log (x i))⁻ + 1 ≤ ∑ i ∈ s, (log (x i))⁺ + exp c / ∏ i ∈ s, x i`, with the positive
and negative parts of the logarithms kept apart so that the inequality lives in `ℝ≥0∞`. -/
lemma ofReal_add_sum_add_one_le_sum_add_div_prod {ι : Type*} {s : Finset ι} {x : ι → ℝ≥0∞}
    (hx0 : ∀ i ∈ s, x i ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal c + ∑ i ∈ s, (-log (x i)).toENNReal + 1 ≤
      ∑ i ∈ s, (log (x i)).toENNReal + ENNReal.ofReal (Real.exp c) / ∏ i ∈ s, x i := by
  by_cases htop : ∃ i ∈ s, x i = ⊤
  · obtain ⟨i, hi, hit⟩ := htop
    have hsum : ∑ i ∈ s, (log (x i)).toENNReal = ⊤ :=
      ENNReal.sum_eq_top.2 ⟨i, hi, by simp [hit]⟩
    simp [hsum]
  simp only [not_exists, not_and] at htop
  set l : ι → ℝ := fun i ↦ Real.log (x i).toReal with hl
  have hlog : ∀ i ∈ s, log (x i) = (l i : EReal) := fun i hi ↦
    log_pos_real (hx0 i hi) (htop i hi)
  have hofmax (r : ℝ) : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
    rcases le_total r 0 with h | h
    · simp [ENNReal.ofReal_of_nonpos h, max_eq_right h]
    · simp [max_eq_left h]
  have h1 : ∑ i ∈ s, (log (x i)).toENNReal = ENNReal.ofReal (∑ i ∈ s, max (l i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_max_right _ _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hlog i hi, EReal.real_coe_toENNReal, hofmax]
  have h2 : ∑ i ∈ s, (-log (x i)).toENNReal = ENNReal.ofReal (∑ i ∈ s, max (-l i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_max_right _ _]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hlog i hi, ← EReal.coe_neg, EReal.real_coe_toENNReal, hofmax]
  have h3 : ∏ i ∈ s, x i = ENNReal.ofReal (Real.exp (∑ i ∈ s, l i)) := by
    rw [ofReal_exp_sum]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hl, Real.exp_log (ENNReal.toReal_pos (hx0 i hi) (htop i hi)),
      ENNReal.ofReal_toReal (htop i hi)]
  have hL : ∑ i ∈ s, l i = ∑ i ∈ s, max (l i) 0 - ∑ i ∈ s, max (-l i) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (max_zero_sub_max_neg_zero_eq_self _).symm
  have hA : 0 ≤ ∑ i ∈ s, max (l i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hB : 0 ≤ ∑ i ∈ s, max (-l i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  rw [h1, h2, h3, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hc hB,
    ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_add hA (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.add_one_le_exp (c - ∑ i ∈ s, l i)
  rw [hL] at this ⊢
  linarith

/-- The positive part `(log (1/x))⁺` is a continuous function of `x : ℝ≥0∞`. -/
lemma continuous_toENNReal_log_inv : Continuous fun x : ℝ≥0∞ ↦ (log x⁻¹).toENNReal :=
  EReal.continuous_toENNReal.comp (continuous_log.comp continuous_inv)

/-- The positive part `(log (1/x))⁺` is an antitone function of `x : ℝ≥0∞`. -/
lemma antitone_toENNReal_log_inv : Antitone fun x : ℝ≥0∞ ↦ (log x⁻¹).toENNReal :=
  fun _ _ h ↦ EReal.toENNReal_le_toENNReal (log_le_log (ENNReal.inv_le_inv.2 h))

/-- **The positive part `(log (1/x))⁺` is a convex function** of `x : ℝ≥0∞`: for weights
`s, t : ℝ≥0∞` of sum `1`, `(log (1/(s x + t y)))⁺ ≤ s (log (1/x))⁺ + t (log (1/y))⁺`, with
`0 * ∞ = 0`. -/
lemma toENNReal_log_inv_mul_add_mul_le {s t : ℝ≥0∞} (hst : s + t = 1) (x y : ℝ≥0∞) :
    (log (s * x + t * y)⁻¹).toENNReal ≤ s * (log x⁻¹).toENNReal + t * (log y⁻¹).toENNReal := by
  lift s to ℝ≥0 using ne_top_of_le_ne_top one_ne_top (hst ▸ le_self_add)
  lift t to ℝ≥0 using ne_top_of_le_ne_top one_ne_top (hst ▸ le_add_self)
  have h (r : ℝ≥0) (z : ℝ≥0∞) :
      -((r * (log z⁻¹).toENNReal : ℝ≥0∞) : EReal) ≤ ((r : ℝ) : EReal) * log z := by
    rw [EReal.coe_ennreal_mul, EReal.neg_le, ← mul_neg, ← log_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (le_max_right _ _).trans_eq EReal.coe_toENNReal_eq_max.symm
  rw [← EReal.toENNReal_coe (x := s * (log x⁻¹).toENNReal + t * (log y⁻¹).toENNReal), log_inv]
  refine EReal.toENNReal_le_toENNReal (EReal.neg_le.1 ?_)
  rw [EReal.coe_ennreal_add, EReal.neg_add (.inl (EReal.coe_ennreal_ne_bot _))
    (.inr (EReal.coe_ennreal_ne_bot _)), sub_eq_add_neg]
  exact (add_le_add (h s x) (h t y)).trans (mul_log_add_mul_log_le_log (by exact_mod_cast hst) x y)

/-- For `x ≠ 0`, `(log (1/x))⁺` is the positive part of the real number `-log x`. -/
lemma toENNReal_log_inv_of_ne_zero {x : ℝ≥0∞} (hx : x ≠ 0) :
    (log x⁻¹).toENNReal = ENNReal.ofReal (-Real.log x.toReal) := by
  rcases eq_or_ne x ∞ with rfl | hx'
  · simp
  · rw [log_inv, log_pos_real hx hx', ← EReal.coe_neg, EReal.real_coe_toENNReal]

/-- For `x, y ≤ 1`, `log (1/(x y)) = log (1/x) + log (1/y)` in `ℝ≥0∞`, with both sides `∞` when
`x` or `y` is `0`. -/
lemma toENNReal_log_inv_mul {x y : ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) :
    (log (x * y)⁻¹).toENNReal = (log x⁻¹).toENNReal + (log y⁻¹).toENNReal := by
  rw [ENNReal.mul_inv (.inr (ne_top_of_le_ne_top one_ne_top hy))
    (.inl (ne_top_of_le_ne_top one_ne_top hx)), log_mul_add, EReal.toENNReal_add] <;>
  simpa

/-- For factors at most `1`, `log (1/∏ i ∈ s, x i) = ∑ i ∈ s, log (1/x i)` in `ℝ≥0∞`, with both
sides `∞` when a factor is `0`. -/
lemma toENNReal_log_inv_prod {ι : Type*} {s : Finset ι} {x : ι → ℝ≥0∞} (hx : ∀ i ∈ s, x i ≤ 1) :
    (log (∏ i ∈ s, x i)⁻¹).toENNReal = ∑ i ∈ s, (log (x i)⁻¹).toENNReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hx
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      toENNReal_log_inv_mul hx.1 (Finset.prod_le_one hx.2), ih hx.2]

/-- For `x ≤ 1`, `log (1/x)` in `ℝ≥0∞` is `-log x` in `EReal`. -/
lemma coe_toENNReal_log_inv {x : ℝ≥0∞} (hx : x ≤ 1) : ((log x⁻¹).toENNReal : EReal) = -log x := by
  rw [EReal.coe_toENNReal (by simpa using hx), log_inv]

/-- If `x` is at least `c ^ n`, then `log (1/x)` is at most `n (log (1/c))⁺`, in `EReal`. -/
lemma log_inv_le_natCast_mul_of_pow_le {c x : ℝ≥0∞} {n : ℕ} (h : c ^ n ≤ x) :
    log x⁻¹ ≤ n * ((log c⁻¹).toENNReal : EReal) := by
  calc log x⁻¹
  _ ≤ log (c⁻¹ ^ n) := by
    rw [← ENNReal.inv_pow]
    gcongr
  _ = n * log c⁻¹ := log_pow
  _ ≤ _ := by
    gcongr
    rw [EReal.coe_toENNReal_eq_max]
    exact le_max_right _ _

/-- `x (log (1/x))⁺` is the positive part of `negMulLog x`, for every `x : ℝ≥0∞`: both vanish at
`0` and at `∞`. -/
lemma mul_toENNReal_log_inv (x : ℝ≥0∞) :
    x * (log x⁻¹).toENNReal = ENNReal.ofReal (Real.negMulLog x.toReal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne x ∞ with rfl | hx'
  · simp
  rw [toENNReal_log_inv_of_ne_zero hx, Real.negMulLog, neg_mul_comm,
    ofReal_mul toReal_nonneg, ofReal_toReal hx']

/-- `x (log (1/x))⁺` is a continuous function of `x : ℝ≥0∞`. -/
lemma continuous_mul_toENNReal_log_inv :
    Continuous fun x : ℝ≥0∞ ↦ x * (log x⁻¹).toENNReal := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x ∞ with rfl | hx
  · -- the function vanishes on `[1, ∞]`
    refine continuousAt_const.congr (f := fun _ ↦ 0) ?_
    filter_upwards [lt_mem_nhds one_lt_top] with y hy
    simp [EReal.toENNReal_of_nonpos, hy.le]
  · simp_rw [mul_toENNReal_log_inv]
    exact (continuous_ofReal.comp Real.continuous_negMulLog).continuousAt.comp
      (tendsto_toReal hx)

/-- The level `log (1/α)`, in `ℝ`, tends to `∞` as `α` tends to `0` from above. -/
lemma tendsto_toReal_log_inv_nhdsGT_zero :
    Tendsto (fun α : ℝ≥0∞ ↦ (log α⁻¹).toReal) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  have hM : (0 : ℝ≥0∞) < (ENNReal.ofReal (Real.exp M))⁻¹ := ENNReal.inv_pos.2 ENNReal.ofReal_ne_top
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hM), self_mem_nhdsWithin]
    with α hα (hα0 : 0 < α)
  -- `exp M ≤ α⁻¹`, so `M ≤ log α⁻¹`
  have hle : (M : EReal) ≤ log α⁻¹ := by
    rw [← log_ofReal_exp M, log_le_log_iff, ENNReal.le_inv_iff_le_inv]
    exact hα.le
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (by simpa using hα0.ne')
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot M) hle)]
  exact hle

/-- The level `log (1/α)`, in `ℝ≥0∞`, tends to `∞` as `α` tends to `0` from above. -/
lemma tendsto_toENNReal_log_inv_nhdsGT_zero :
    Tendsto (fun α : ℝ≥0∞ ↦ (log α⁻¹).toENNReal) (𝓝[>] 0) (𝓝 ∞) := by
  simpa using (continuous_toENNReal_log_inv.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A function bounded by `K + log (1/α) * r` on `(0, 1)`, with `K` finite, has
`limsup_{α → 0} f α / log (1/α) ≤ r`: the constant `K` is negligible against the level
`log (1/α)`, which tends to `∞`. -/
lemma limsup_div_toENNReal_log_inv_le {f : ℝ≥0∞ → ℝ≥0∞} {K r : ℝ≥0∞} (hK : K ≠ ∞)
    (hf : ∀ α, 0 < α → α < 1 → f α ≤ K + (log α⁻¹).toENNReal * r) :
    limsup (fun α ↦ f α / (log α⁻¹).toENNReal) (𝓝[>] 0) ≤ r :=
  limsup_div_le_of_eventually_le_add_mul tendsto_toENNReal_log_inv_nhdsGT_zero hK (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨hα0, hα1⟩ using hf α hα0 hα1)

/-- A function that is at least `log (1/α) * r` for all small `α > 0` has
`r ≤ liminf_{α → 0} f α / log (1/α)`. -/
lemma le_liminf_div_toENNReal_log_inv {f : ℝ≥0∞ → ℝ≥0∞} {r : ℝ≥0∞}
    (hf : ∀ᶠ α in 𝓝[>] 0, (log α⁻¹).toENNReal * r ≤ f α) :
    r ≤ liminf (fun α ↦ f α / (log α⁻¹).toENNReal) (𝓝[>] 0) := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hf, Ioo_mem_nhdsGT zero_lt_one] with α hα ⟨hα0, hα1⟩
  have h0 : (log α⁻¹).toENNReal ≠ 0 :=
    EReal.toENNReal_ne_zero_iff.2 (zero_lt_log_iff.2 (ENNReal.one_lt_inv.2 hα1))
  have htop : (log α⁻¹).toENNReal ≠ ∞ := by simpa using hα0.ne'
  rwa [ENNReal.le_div_iff_mul_le (.inl h0) (.inl htop), mul_comm]

/-- A function that is eventually at most `A + B log x` is negligible with respect to `x`: its
quotient by `x` tends to `0` as `x → ∞`. -/
lemma tendsto_div_ofReal_of_eventually_le_ofReal_add_mul_log {f : ℝ → ℝ≥0∞} {A B : ℝ}
    (hf : ∀ᶠ x in atTop, f x ≤ ENNReal.ofReal (A + B * Real.log x)) :
    Tendsto (fun x ↦ f x / ENNReal.ofReal x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x ↦ ENNReal.ofReal ((A + B * Real.log x) / x)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := A)).div_atTop tendsto_id |>.add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul B)
    simpa [add_div, mul_div_assoc] using ENNReal.tendsto_ofReal h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hf, eventually_gt_atTop 0] with x hx hx0
  rw [ENNReal.ofReal_div_of_pos hx0]
  gcongr

/-- A sequence whose logarithm grows at a positive rate, `0 < liminf (1/n) log (x n)`, tends to
`∞`. -/
lemma tendsto_nhds_top_of_liminf_log_div_pos {x : ℕ → ℝ≥0∞}
    (hx : 0 < liminf (fun n : ℕ ↦ log (x n) / (n : EReal)) atTop) :
    Tendsto x atTop (𝓝 ∞) := by
  -- `hx` says that `log ∘ x` has a positive lower linear growth `LinearGrowth.linearGrowthInf`,
  -- so it tends to `⊤`, and `log` is a homeomorphism from `ℝ≥0∞` onto `EReal`
  rw [logHomeomorph.isInducing.tendsto_nhds_iff, Function.comp_def]
  simpa using LinearGrowth.tendsto_atTop_of_linearGrowthInf_pos (u := fun n ↦ log (x n)) hx

/-- A sequence whose logarithm decays at a positive rate, `limsup (1/n) log (x n) < 0`, tends to
`0`. -/
lemma tendsto_nhds_zero_of_limsup_log_div_neg {x : ℕ → ℝ≥0∞}
    (hx : limsup (fun n : ℕ ↦ log (x n) / (n : EReal)) atTop < 0) :
    Tendsto x atTop (𝓝 0) := by
  -- the inverses grow at a positive rate
  have hinv : (fun n : ℕ ↦ log (x n)⁻¹ / (n : EReal)) = -fun n : ℕ ↦ log (x n) / (n : EReal) := by
    ext n
    rw [log_inv, Pi.neg_apply, EReal.neg_div]
  have h := tendsto_nhds_top_of_liminf_log_div_pos (x := fun n ↦ (x n)⁻¹)
    (by rwa [hinv, EReal.liminf_neg, EReal.neg_pos])
  simpa using h.inv

end ENNReal
