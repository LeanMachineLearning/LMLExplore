/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Tail bounds for Gaussian distributions

For a standard Gaussian random variable `Z` with density `φ = gaussianPDFReal 0 1` and `t > 0`,

`t / (1 + t²) φ(t) ≤ P(Z ≥ t) ≤ min (φ(t) / t) (exp (-t² / 2) / 2)`,

and `φ(t) / (1 + t) ≤ P(Z ≥ t)` for `t ≥ 0`, a lower bound that stays meaningful at `t = 0`. The
bounds of the display are in Tau Ceti, stated for `1 - cdf (gaussianReal 0 1) t`. This file has the
last bound, and upper bounds for the Gaussian laws of every mean and variance.

The inverse `1 / P(Z > u)` of the tail grows like `(1 + u) / φ(u)`. Evaluated at a Gaussian
point `U ∼ N(-a, 1)` with `a > 0`, its excess over `1` has expectation
`𝔼[1 / P(Z > U) - 1] ≤ exp (-a² / 4) / √2 + exp (-a² / 2) (1 / a + 1 / a²)`, which is small for
large `a`. In Gaussian Thompson sampling, `P(Z > U)` is the probability that the sample of an arm
exceeds a level below its mean by `a` standard deviations of its posterior, and this bound controls
the expected number of rounds at which an optimal arm is underestimated [LS, Exercise 36.6(a)].

## Main statements

* `LMLExplore.measureReal_Ici_gaussianReal_le_div`: the Mills-ratio upper bound
  `P(X ≥ t) ≤ v φ(t) / (t - μ)` for `X ~ N(μ, v)` of density `φ` and `t > μ`.
* `LMLExplore.gaussianPDFReal_div_one_add_le_measureReal_Ici_gaussianReal_zero_one`: the lower
  bound `φ(t) / (1 + t) ≤ P(Z ≥ t)` for `t ≥ 0`.
* `LMLExplore.eventually_exp_neg_mul_sq_lt_measureReal_Ioi_gaussianReal`: for `a > 1 / (2 v)` and
  `X ~ N(m, v)`, `exp (-a u²) < P(X > u)` for every large enough `u`.
* `LMLExplore.measureReal_Ici_gaussianReal_le_exp`: the Chernoff bound
  `P(X ≥ t) ≤ exp (-(t - μ)² / (2 v))` for `X ~ N(μ, v)` and `t ≥ μ`, for every variance `v`.
* `LMLExplore.measureReal_Iic_gaussianReal_le_exp`: the same bound for `P(X ≤ t)` and `t ≤ μ`.
* `LMLExplore.lintegral_inv_gaussianReal_Ioi_sub_one_le`: for `a > 0` and `U ∼ N(-a, 1)`,
  `𝔼[1 / P(Z > U) - 1] ≤ exp (-a² / 4) / √2 + exp (-a² / 2) (1 / a + 1 / a²)`.

Along the way: the lower tail as an integral of `exp (-u² / (2 v))` over a bounded interval
(`measureReal_Iic_gaussianReal_eq_sub_integral`), and `∫ x in Ioi t, (x - μ) φ x = v φ t` for the
density `φ` of `N(μ, v)` (`integral_Ioi_sub_mul_gaussianPDFReal`).

## Implementation notes

The lower bound `gaussianPDFReal_div_one_add_le_measureReal_Ici_gaussianReal_zero_one` is a
consequence of the Birnbaum lower bound on the Mills ratio,
`TauCeti.Probability.sqrt_sq_add_four_sub_div_two_lt_millsRatio`. The one-sided Chernoff bounds
`measureReal_Ici_gaussianReal_le_exp` and `measureReal_Iic_gaussianReal_le_exp` are consequences of
the two-sided one, `TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le`.

`measureReal_Iic_gaussianReal_eq_sub_integral` and the Mills-ratio upper bound for every mean and
variance are adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/TaylorBounds.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

`eventually_exp_neg_mul_sq_lt_measureReal_Ioi_gaussianReal` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Independence/IteratedLogarithm.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Chapter 36 and Exercise 36.6, where these bounds enter the analysis of Thompson sampling.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal

namespace LMLExplore

/-- For `v ≠ 0`, the lower tail probability of `N(μ, v)` at `t` is `1 / 2` minus the integral of
`exp (-u² / (2 v)) / √(2 π v)` over `[0, μ - t]`, with the sign convention of interval integrals for
`t > μ`. -/
lemma measureReal_Iic_gaussianReal_eq_sub_integral (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) :
    (gaussianReal μ v).real (Iic t) =
      1 / 2 - (√(2 * π * v))⁻¹ * ∫ u in 0..(μ - t), exp (-((2 * (v : ℝ))⁻¹ * u ^ 2)) := by
  have hi := integrable_gaussianPDFReal μ v
  -- the mass of `[t, μ]`
  have h : ∫ x in t..μ, gaussianPDFReal μ v x =
      (√(2 * π * v))⁻¹ * ∫ u in 0..(μ - t), exp (-((2 * (v : ℝ))⁻¹ * u ^ 2)) := by
    have h3 := intervalIntegral.integral_comp_sub_left (a := t) (b := μ)
      (fun u ↦ (√(2 * π * v))⁻¹ * exp (-((2 * (v : ℝ))⁻¹ * u ^ 2))) μ
    rw [sub_self] at h3
    rw [← intervalIntegral.integral_const_mul, ← h3]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [gaussianPDFReal_def]
    congr 2
    field_simp
    ring
  have h4 := intervalIntegral.integral_Iic_sub_Iic (hi.integrableOn (s := Iic t))
    (hi.integrableOn (s := Iic μ))
  rw [← TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral μ hv,
    ← TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral μ hv, ← cdf_eq_real _ μ,
    TauCeti.Probability.cdf_gaussianReal_self μ hv, h] at h4
  linarith

/-- `∫ x in Ioi t, (x - μ) φ x = v φ t` for the Gaussian density `φ = gaussianPDFReal μ v`. -/
lemma integral_Ioi_sub_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫ x in Ioi t, (x - μ) * gaussianPDFReal μ v x = v * gaussianPDFReal μ v t := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hderiv : ∀ x, HasDerivAt (fun x ↦ -(v * gaussianPDFReal μ v x))
      ((x - μ) * gaussianPDFReal μ v x) x := fun x ↦
    ((TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).const_mul (v : ℝ)).neg.congr_deriv
      (by field_simp)
  have htend : Tendsto (fun x ↦ -(v * gaussianPDFReal μ v x)) atTop (𝓝 0) := by
    simpa using (((TauCeti.Probability.tendsto_gaussianPDFReal_cocompact μ v).mono_left
      atTop_le_cocompact).const_mul (v : ℝ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hderiv t).continuousAt.continuousWithinAt
    (fun x _ ↦ hderiv x) (integrable_sub_mul_gaussianPDFReal μ v).integrableOn htend]
  ring

/-- **Mills-ratio upper bound**: `P(X ≥ t) ≤ v φ(t) / (t - μ)` for `X ~ N(μ, v)` and `t > μ`, where
`φ = gaussianPDFReal μ v` is its density. -/
lemma measureReal_Ici_gaussianReal_le_div {μ t : ℝ} (v : ℝ≥0) (ht : μ < t) :
    (gaussianReal μ v).real (Ici t) ≤ v * gaussianPDFReal μ v t / (t - μ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ht]
  have ht' : 0 < t - μ := sub_pos.2 ht
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_setIntegral μ hv,
    integral_Ici_eq_integral_Ioi, le_div_iff₀ ht', ← integral_Ioi_sub_mul_gaussianPDFReal,
    ← integral_mul_const]
  refine setIntegral_mono_on ((integrable_gaussianPDFReal μ v).integrableOn.mul_const _)
    (integrable_sub_mul_gaussianPDFReal μ v).integrableOn measurableSet_Ioi fun x hx ↦ ?_
  rw [mul_comm]
  gcongr
  · exact gaussianPDFReal_nonneg _ _ _
  · exact (mem_Ioi.1 hx).le

/-- **Lower bound on the Gaussian tail**: `φ(t) / (1 + t) ≤ P(Z ≥ t)` for a standard Gaussian `Z`
and `t ≥ 0`, where `φ = gaussianPDFReal 0 1` is its density. Unlike the lower bound
`t / (1 + t²) φ(t)`, `TauCeti.Probability.mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf`, it
is not trivial at `t = 0`. -/
lemma gaussianPDFReal_div_one_add_le_measureReal_Ici_gaussianReal_zero_one {t : ℝ} (ht : 0 ≤ t) :
    gaussianPDFReal 0 1 t / (1 + t) ≤ (gaussianReal 0 1).real (Ici t) := by
  have hx0 : 0 ≤ (1 + t)⁻¹ := by positivity
  have hx1 : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hx : (1 + t)⁻¹ * (1 + t) = 1 := inv_mul_cancel₀ (by positivity)
  -- `1 / (1 + t)` is at most the Birnbaum lower bound on the Mills ratio
  have h : (1 + t)⁻¹ ≤ (√(t ^ 2 + 4) - t) / 2 := by
    have : 2 * (1 + t)⁻¹ + t ≤ √(t ^ 2 + 4) :=
      le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hx1 hx0])
    linarith
  calc gaussianPDFReal 0 1 t / (1 + t) = (1 + t)⁻¹ * gaussianPDFReal 0 1 t := by
        rw [div_eq_inv_mul]
    _ ≤ TauCeti.Probability.millsRatio t * gaussianPDFReal 0 1 t := by
        gcongr
        · exact gaussianPDFReal_nonneg 0 1 t
        · exact h.trans (TauCeti.Probability.sqrt_sq_add_four_sub_div_two_lt_millsRatio t).le
    _ = (gaussianReal 0 1).real (Ici t) := by
        simp [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_one_sub_cdf 0 one_ne_zero,
          TauCeti.Probability.millsRatio_mul_gaussianPDFReal]

/-- **The Gaussian tail decays no faster than its Chernoff bound, on the exponential scale**: for a
nonzero variance `v` and `a > 1 / (2 v)`, `exp (-a u²) < P(X > u)` for `X ~ N(m, v)` and every large
enough `u`. -/
lemma eventually_exp_neg_mul_sq_lt_measureReal_Ioi_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a : ℝ} (ha : 1 / (2 * v) < a) :
    ∀ᶠ u in atTop, exp (-(a * u ^ 2)) < (gaussianReal m v).real (Ioi u) := by
  have hs : 0 < √(v : ℝ) := by positivity
  have hs2 : √(v : ℝ) ^ 2 = v := sq_sqrt v.coe_nonneg
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  -- with `t = (u - m) / √v`, the exponent `a u² - t² / 2 - t` tends to infinity
  have hquad : Tendsto (fun u ↦ u * ((a - 1 / (2 * v)) * u + (m / v - 1 / √v)) +
      (m / √v - m ^ 2 / (2 * v))) atTop atTop :=
    tendsto_atTop_add_const_right _ _ <| tendsto_id.atTop_mul_atTop₀ <|
      tendsto_atTop_add_const_right _ _ <| tendsto_id.const_mul_atTop (sub_pos.2 ha)
  filter_upwards [hquad.eventually_gt_atTop (log √(2 * π)), eventually_ge_atTop m] with u hu hmu
  set t := (u - m) / √(v : ℝ) with ht
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hmu) hs.le
  have hu' : log √(2 * π) < a * u ^ 2 - t ^ 2 / 2 - t := by
    refine hu.trans_eq ?_
    rw [ht, div_pow, hs2]
    field_simp
    ring
  calc exp (-(a * u ^ 2)) < exp (-log √(2 * π) - t ^ 2 / 2 - t) := exp_lt_exp.2 (by linarith)
    _ = (exp (log √(2 * π)))⁻¹ * exp (-(t ^ 2 / 2)) / exp t := by
        rw [← exp_neg, ← exp_add, ← exp_sub, sub_eq_add_neg (-log _)]
    _ = gaussianPDFReal 0 1 t / exp t := by
        rw [exp_log (by positivity), TauCeti.Probability.gaussianPDFReal_zero_one]
    _ ≤ gaussianPDFReal 0 1 t / (1 + t) := by
        gcongr
        · exact gaussianPDFReal_nonneg 0 1 t
        · linarith [add_one_le_exp t]
    _ ≤ (gaussianReal 0 1).real (Ici t) :=
        gaussianPDFReal_div_one_add_le_measureReal_Ici_gaussianReal_zero_one ht0
    _ = (gaussianReal m v).real (Ioi u) := by
        rw [← measureReal_congr Ioi_ae_eq_Ici,
          TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv,
          TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
        simp [ht, ← neg_div]

/-- The Chernoff bound for the upper tail of a Gaussian distribution: for `X ~ N(μ, v)` and
`t ≥ μ`, `P(X ≥ t) ≤ exp (-(t - μ)² / (2 v))`. It holds for every variance `v`: for `v = 0` the
right-hand side is `exp 0 = 1` with Lean's division by zero. -/
lemma measureReal_Ici_gaussianReal_le_exp {μ t : ℝ} (v : ℝ≥0) (ht : μ ≤ t) :
    (gaussianReal μ v).real (Ici t) ≤ exp (-(t - μ) ^ 2 / (2 * v)) :=
  (measureReal_mono fun _ hx ↦
    mem_ofPred.2 ((sub_le_sub_right (mem_Ici.1 hx) μ).trans (le_abs_self _))).trans
    (TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le μ v (sub_nonneg.2 ht))

/-- The Chernoff bound for the lower tail of a Gaussian distribution: for `X ~ N(μ, v)` and
`t ≤ μ`, `P(X ≤ t) ≤ exp (-(t - μ)² / (2 v))`. It holds for every variance `v`: for `v = 0` the
right-hand side is `exp 0 = 1` with Lean's division by zero. -/
lemma measureReal_Iic_gaussianReal_le_exp {μ t : ℝ} (v : ℝ≥0) (ht : t ≤ μ) :
    (gaussianReal μ v).real (Iic t) ≤ exp (-(t - μ) ^ 2 / (2 * v)) := by
  rw [sub_sq_comm]
  refine (measureReal_mono fun x hx ↦ ?_).trans
    (TauCeti.Probability.measureReal_gaussianReal_abs_sub_ge_le μ v (sub_nonneg.2 ht))
  rw [mem_ofPred, abs_sub_comm]
  exact (sub_le_sub_left (mem_Iic.1 hx) μ).trans (le_abs_self _)

/-- For `u ≤ 0`, `1 / P(Z > u) - 1 ≤ exp (-u² / 2)` for a standard Gaussian `Z`: the tail
`q = P(Z > -u)` is at most `exp (-u² / 2) / 2 ≤ 1 / 2`, and `1 / (1 - q) - 1 ≤ 2 q`. -/
private lemma inv_measureReal_Ioi_sub_one_le_exp {u : ℝ} (hu : u ≤ 0) :
    ((gaussianReal 0 1).real (Ioi u))⁻¹ - 1 ≤ exp (-u ^ 2 / 2) := by
  have hq : (gaussianReal 0 1).real (Ioi u) + (gaussianReal 0 1).real (Ioi (-u)) = 1 := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
    simp [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  set q := (gaussianReal 0 1).real (Ioi (-u))
  have hq_le : q ≤ exp (-u ^ 2 / 2) / 2 := by
    rw [← neg_sq u]
    exact (Measure.measureReal_Ioi_eq_one_sub_cdf _ _).trans_le
      (TauCeti.Probability.one_sub_cdf_gaussianReal_le_exp_div_two (by linarith))
  have hexp : exp (-u ^ 2 / 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have hp : 0 < 1 - q := by linarith
  rw [show (gaussianReal 0 1).real (Ioi u) = 1 - q by linarith, inv_eq_one_div,
    div_sub_one hp.ne', div_le_iff₀ hp]
  have h_half : 1 / 2 ≤ 1 - q := by linarith
  nlinarith [exp_pos (-u ^ 2 / 2)]

/-- For `u ≥ 0`, `1 / P(Z > u) - 1 ≤ (1 + u) / φ(u)` for a standard Gaussian `Z` of density `φ`,
by `gaussianPDFReal_div_one_add_le_measureReal_Ici_gaussianReal_zero_one`. -/
private lemma inv_measureReal_Ioi_sub_one_le_div {u : ℝ} (hu : 0 ≤ u) :
    ((gaussianReal 0 1).real (Ioi u))⁻¹ - 1 ≤ (1 + u) / gaussianPDFReal 0 1 u := by
  have hφ := gaussianPDFReal_pos 0 1 u one_ne_zero
  have h := gaussianPDFReal_div_one_add_le_measureReal_Ici_gaussianReal_zero_one hu
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [← measureReal_congr Ioi_ae_eq_Ici] at h
  calc ((gaussianReal 0 1).real (Ioi u))⁻¹ - 1 ≤ ((gaussianReal 0 1).real (Ioi u))⁻¹ := by
        linarith
    _ ≤ (gaussianPDFReal 0 1 u / (1 + u))⁻¹ := by gcongr
    _ = (1 + u) / gaussianPDFReal 0 1 u := inv_div _ _

/-- The ratio of the densities of `N(-a, 1)` and `N(0, 1)`, times `1 + u`. -/
private lemma gaussianPDFReal_mul_div_gaussianPDFReal (a u : ℝ) :
    gaussianPDFReal (-a) 1 u * ((1 + u) / gaussianPDFReal 0 1 u) =
      (1 + u) * exp (-a * u - a ^ 2 / 2) := by
  have h : gaussianPDFReal (-a) 1 u = gaussianPDFReal 0 1 u * exp (-a * u - a ^ 2 / 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  rw [h]
  field_simp [(gaussianPDFReal_pos 0 1 u one_ne_zero).ne']

/-- An antiderivative of `(1 + u) exp (-a u - a² / 2)`. -/
private lemma hasDerivAt_one_add_mul_exp {a u : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun u ↦ -(exp (-a * u - a ^ 2 / 2) * (1 + u + 1 / a) / a))
      ((1 + u) * exp (-a * u - a ^ 2 / 2)) u := by
  have h1 : HasDerivAt (fun u ↦ -a * u - a ^ 2 / 2) (-a) u := by
    simpa using ((hasDerivAt_id u).const_mul (-a)).sub_const (a ^ 2 / 2)
  have h2 : HasDerivAt (fun u ↦ 1 + u + 1 / a) 1 u := by
    simpa using ((hasDerivAt_id u).const_add 1).add_const (1 / a)
  refine ((h1.exp.mul h2).div_const a).neg.congr_deriv ?_
  field_simp
  ring

private lemma tendsto_one_add_mul_exp_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u ↦ -(exp (-a * u - a ^ 2 / 2) * (1 + u + 1 / a) / a)) atTop (𝓝 0) := by
  have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a ha
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha
  simp only [Real.rpow_zero, one_mul, Real.rpow_one] at h0 h1
  have := ((h0.mul_const ((1 + 1 / a) * exp (-a ^ 2 / 2))).add
    (h1.mul_const (exp (-a ^ 2 / 2)))).div_const a |>.neg
  simp only [zero_mul, add_zero, zero_div, neg_zero] at this
  refine this.congr fun u ↦ ?_
  rw [sub_eq_add_neg, exp_add, neg_div]
  ring

private lemma integrableOn_Ioi_one_add_mul_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u ↦ (1 + u) * exp (-a * u - a ^ 2 / 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun _ _ ↦ hasDerivAt_one_add_mul_exp ha.ne')
    (fun u hu ↦ mul_nonneg (by linarith [hu.out]) (exp_nonneg _)) (tendsto_one_add_mul_exp_atTop ha)

private lemma integral_Ioi_one_add_mul_exp {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi 0, (1 + u) * exp (-a * u - a ^ 2 / 2) = exp (-a ^ 2 / 2) * (1 / a + 1 / a ^ 2) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ ↦ hasDerivAt_one_add_mul_exp ha.ne')
    (fun u hu ↦ mul_nonneg (by linarith [hu.out]) (exp_nonneg _))
    (tendsto_one_add_mul_exp_atTop ha)]
  field_simp
  ring_nf

/-- **The expected inverse of the Gaussian tail at a Gaussian point.** For `a > 0`, a standard
Gaussian `Z` and `U ∼ N(-a, 1)`,
`𝔼[1 / P(Z > U) - 1] ≤ exp (-a² / 4) / √2 + exp (-a² / 2) (1 / a + 1 / a²)`.
The two terms come from `U ≤ 0` and `U > 0`. For `a ≤ 0` the expectation is infinite, since
`1 / P(Z > u)` grows like `u exp (u² / 2)`. This is the Gaussian computation of
[LS, Exercise 36.6(a)]. -/
theorem lintegral_inv_gaussianReal_Ioi_sub_one_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ u, (gaussianReal 0 1 (Ioi u))⁻¹ - 1 ∂(gaussianReal (-a) 1) ≤
      ENNReal.ofReal (exp (-a ^ 2 / 4) / √2 + exp (-a ^ 2 / 2) * (1 / a + 1 / a ^ 2)) := by
  have hpt (u : ℝ) : (gaussianReal 0 1 (Ioi u))⁻¹ - 1 =
      ENNReal.ofReal (((gaussianReal 0 1).real (Ioi u))⁻¹ - 1) := by
    have hpos : 0 < (gaussianReal 0 1).real (Ioi u) := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
      exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos hpos,
      ofReal_measureReal]
  simp_rw [hpt]
  rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), compl_Iic,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr ?_ + ?_
  · -- left of `0`, the bound is Gaussian in `u`
    have hint : Integrable (fun u ↦ exp (-u ^ 2 / 2)) (gaussianReal (-a) 1) := by
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
      nlinarith
    calc ∫⁻ u in Iic 0, ENNReal.ofReal (((gaussianReal 0 1).real (Ioi u))⁻¹ - 1)
          ∂gaussianReal (-a) 1
        ≤ ∫⁻ u in Iic 0, ENNReal.ofReal (exp (-u ^ 2 / 2)) ∂gaussianReal (-a) 1 :=
          setLIntegral_mono (by fun_prop) fun u hu ↦
            ENNReal.ofReal_le_ofReal (inv_measureReal_Ioi_sub_one_le_exp hu)
      _ ≤ ∫⁻ u, ENNReal.ofReal (exp (-u ^ 2 / 2)) ∂gaussianReal (-a) 1 :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (exp (-a ^ 2 / 4) / √2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le),
            integral_exp_neg_sq_div_two_gaussianReal, neg_sq]
  · -- right of `0`, the density of `N(-a, 1)` compensates the factor `1 / φ(u)`
    calc ∫⁻ u in Ioi 0, ENNReal.ofReal (((gaussianReal 0 1).real (Ioi u))⁻¹ - 1)
          ∂gaussianReal (-a) 1
        ≤ ∫⁻ u in Ioi 0, ENNReal.ofReal ((1 + u) / gaussianPDFReal 0 1 u) ∂gaussianReal (-a) 1 :=
          setLIntegral_mono (by fun_prop) fun u hu ↦
            ENNReal.ofReal_le_ofReal (inv_measureReal_Ioi_sub_one_le_div (le_of_lt hu))
      _ = ∫⁻ u in Ioi 0, ENNReal.ofReal ((1 + u) * exp (-a * u - a ^ 2 / 2)) := by
          rw [gaussianReal_of_var_ne_zero _ one_ne_zero, restrict_withDensity measurableSet_Ioi,
            lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
          refine lintegral_congr fun u ↦ ?_
          rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
            gaussianPDFReal_mul_div_gaussianPDFReal]
      _ = ENNReal.ofReal (exp (-a ^ 2 / 2) * (1 / a + 1 / a ^ 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_one_add_mul_exp ha),
            integral_Ioi_one_add_mul_exp ha]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (by linarith [hu.out]) (exp_nonneg _)

end LMLExplore
