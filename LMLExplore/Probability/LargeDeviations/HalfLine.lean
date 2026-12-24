/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.LargeDeviations.Cramer
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Chernoff's theorem on a closed half-line, without moment conditions

Let `X 0, X 1, …` be independent identically distributed random variables with values in `(-∞, ∞]`.
Chernoff's theorem [Che52] says that `(1 / t) log P(∑ i < t, X i ≤ 0)` tends to `log ρ`, where
`ρ = inf_{s ≥ 0} E[exp (-(s X))]`, with the convention `exp (-(s ∞)) = 0` for every `s ≥ 0`, also at
`s = 0`: the expectation is over the event `X ≠ ∞`. Nothing is assumed on the moments of `X`. The
mean may be infinite or undefined, and `ρ = 0`, with the limit `-∞`, is allowed.

The theorem is Cramér's theorem for the closed half-line `(-∞, 0]`, but it does not follow from the
large deviation principle of `LMLExplore.Probability.LargeDeviations.Cramer`. The principle is
stated for integrable variables, and its lower bound is on open sets: when `X` charges `0` but not
`(-∞, 0)`, the rate function is infinite on `(-∞, 0)` and finite at `0`.

For products `∏ i < t, Y i` of independent identically distributed variables with values in
`(0, ∞]`, the statement is that `(1 / t) log P(∏ i < t, Y i ≤ 1)` tends to
`log inf_{s ≥ 0} E[Y ^ (-s)]`, with `∞ ^ (-s) = 0` for every `s ≥ 0`.

## Main statements

* `ProbabilityTheory.tendsto_log_pi_sum_nonpos_div`: for every finite measure `μ` on `ℝ`,
  `(1 / t) log μ^{⊗t} {y | ∑ i, y i ≤ 0}` tends to the logarithm of
  `inf_{s ≥ 0} ∫ exp (-(s x)) dμ(x)`.
* `ProbabilityTheory.iIndepFun.tendsto_log_measure_sum_nonpos_div`: **Chernoff's theorem** for
  variables with values in `(-∞, ∞]`.
* `ProbabilityTheory.iIndepFun.tendsto_log_measure_sum_real_nonpos_div`: the case of real variables.
* `ProbabilityTheory.iIndepFun.tendsto_log_measure_prod_le_one_div`: Chernoff's theorem for products
  of variables with values in `(0, ∞]`.

## Implementation notes

The law of `X` on the event `X ≠ ∞` is a finite measure `μ` on `ℝ`, and `P(∑ i < t, X i ≤ 0)` is the
mass of `{y | ∑ i, y i ≤ 0}` under `μ^{⊗t}`. A finite measure is a multiple `c • ν` of a probability
measure `ν`, and the factor `c` adds `log c` to both sides.

For a probability measure `μ`, the upper bound is Markov's inequality. For the lower bound, let `I`
be the rate function of `μ`. If `μ` does not charge `(-∞, 0)`, then `ρ ≤ μ {0}`, and the sum is `0`
when all the variables are. If `E[exp (θ X)] < 1` for some `θ > 0`, then `P(∑ i < t, X i > 0)` is at
most `E[exp (θ X)] ^ t`, and the limit is `0`. In the remaining case `I 0 ≤ -log ρ`, and
`I (-η) < ∞` for some `η > 0`. The lower bound of Cramér's theorem near the level `-(l η)` gives a
limit inferior of at least `-I (-(l η))`, which is at least `-(l I (-η) + I 0)` by convexity, for
every `l ∈ (0, 1]`.

Adapted from `EValuesResearch/ForLMLExplore/Probability/LargeDeviations/HalfLine.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the variables are real.

## References

* [Che52] H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the
  sum of observations*, Ann. Math. Statist. 23 (1952), 493–507.
* [DZ98] A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed.,
  Springer, 1998, Section 2.2.
-/

public section

open MeasureTheory Filter LMLExplore ExpGrowth
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {μ : Measure ℝ}

/-! ### The upper bound -/

/-- Markov's inequality for the exponential of a sum: the product measure of
`{y | 0 ≤ ∑ i, c * y i}` is at most `(∫ exp (c x) dμ(x)) ^ t`. -/
private lemma pi_sum_mul_nonneg_le [SigmaFinite μ] (t : ℕ) (c : ℝ) :
    (Measure.pi fun _ : Fin t ↦ μ) {y | 0 ≤ ∑ i, c * y i} ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂μ) ^ t := by
  have hprod : ∫⁻ y : Fin t → ℝ, ∏ i, ENNReal.ofReal (Real.exp (c * y i))
      ∂(Measure.pi fun _ : Fin t ↦ μ) = (∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂μ) ^ t := by
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin t ↦ μ)
      (f := fun _ x ↦ ENNReal.ofReal (Real.exp (c * x))) fun _ ↦ by fun_prop]
    simp
  rw [← hprod, ← one_mul (Measure.pi _ _)]
  refine le_trans (mul_le_mul_right (measure_mono fun y hy ↦ ?_) 1)
    (mul_meas_ge_le_lintegral₀ (Measurable.aemeasurable (by fun_prop)) 1)
  simp only [Set.mem_ofPred_eq] at hy ⊢
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
  exact ENNReal.one_le_ofReal.2 (Real.one_le_exp hy)

/-- The upper bound in Chernoff's theorem. -/
private lemma expGrowthSup_pi_sum_nonpos_le [SigmaFinite μ] :
    expGrowthSup (fun t ↦ (Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0}) ≤
      ENNReal.log (⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ) := by
  rw [← ENNReal.logOrderIso_apply, OrderIso.map_iInf]
  refine le_iInf fun s ↦ ?_
  rw [ENNReal.logOrderIso_apply, ← expGrowthSup_pow]
  refine expGrowthSup_monotone fun t ↦ ?_
  simp only [← neg_mul]
  refine (measure_mono fun y hy ↦ ?_).trans (pi_sum_mul_nonneg_le t (-s))
  simp only [Set.mem_ofPred_eq, ← Finset.mul_sum] at hy ⊢
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 s.coe_nonneg) hy

/-! ### The lower bound -/

/-- When `μ` does not charge `(-∞, 0)`, the infimum `ρ` is at most the mass of `0`. -/
private lemma iInf_lintegral_exp_le [IsFiniteMeasure μ] (hneg : μ (Set.Iio 0) = 0) :
    ⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ ≤ μ {0} := by
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hneg] with x hx using not_lt.1 hx
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (Real.exp (-(n * x))) ∂μ) atTop
      (𝓝 (∫⁻ x, Set.indicator {0} 1 x ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence 1 (fun n ↦ by fun_prop) (fun n ↦ ?_)
      (by simp) ?_
    · filter_upwards [hae] with x hx
      exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    · filter_upwards [hae] with x hx
      rcases hx.eq_or_lt with rfl | hx
      · simp
      · rw [Set.indicator_of_notMem (by simpa using hx.ne'), ← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hx))
  rw [lintegral_indicator_one (measurableSet_singleton 0)] at hlim
  exact ge_of_tendsto' hlim fun n ↦ (iInf_le _ (n : ℝ≥0)).trans_eq (by simp)

/-- The lower bound when `μ` does not charge `(-∞, 0)`: all the variables may be `0`. -/
private lemma log_iInf_le_expGrowthInf_of_Iio_eq_zero [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) :
    ENNReal.log (⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ) ≤
      expGrowthInf fun t ↦ (Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0} := by
  refine (ENNReal.log_le_log (iInf_lintegral_exp_le hneg)).trans ?_
  rw [← expGrowthInf_pow]
  refine expGrowthInf_monotone fun t ↦ ?_
  calc μ {0} ^ t = (Measure.pi fun _ : Fin t ↦ μ) (Set.univ.pi fun _ ↦ {0}) := by
        simp [Measure.pi_pi]
    _ ≤ _ := measure_mono fun y hy ↦ by
        have : ∀ i, y i = 0 := fun i ↦ by simpa using hy i (Set.mem_univ i)
        simp [this]

/-- When `E[exp (θ X)] < 1` for some `θ > 0`, the probability that the sum is at most `0` is bounded
from below, and its lower exponential growth is nonnegative. -/
private lemma zero_le_expGrowthInf_of_lintegral_exp_lt_one [IsProbabilityMeasure μ] {θ : ℝ}
    (hθ : 0 < θ) (h : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ < 1) :
    0 ≤ expGrowthInf fun t ↦ (Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0} := by
  set m := ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ
  rw [← expGrowthInf_const (tsub_pos_of_lt h).ne' (tsub_le_self.trans_lt ENNReal.one_lt_top).ne]
  refine expGrowthInf_eventually_monotone ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  have hmeas : MeasurableSet {y : Fin t → ℝ | ∑ i, y i ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  have hc : {y : Fin t → ℝ | ∑ i, y i ≤ 0}ᶜ ⊆ {y | 0 ≤ ∑ i, θ * y i} := fun y hy ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, ← Finset.mul_sum] at hy ⊢
    positivity
  rw [tsub_le_iff_right, ← prob_add_prob_compl hmeas (μ := Measure.pi fun _ : Fin t ↦ μ)]
  gcongr
  exact ((measure_mono hc).trans (pi_sum_mul_nonneg_le t θ)).trans
    (pow_le_of_le_one zero_le h.le ht)

/-- When `E[exp (θ X)] ≥ 1` for every `θ > 0`, the rate function at `0` is at most `-log ρ`. -/
private lemma rateFunction_zero_le [IsProbabilityMeasure μ]
    (h : ∀ θ : ℝ, 0 < θ → 1 ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ) :
    (rateFunction id μ 0 : EReal) ≤
      -ENNReal.log (⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ) := by
  set ρ := ⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ
  have hρ1 : ρ ≤ 1 := iInf_le_of_le 0 (by simp)
  have hρ (θ : ℝ) : ρ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ := by
    rcases lt_or_ge 0 θ with hθ | hθ
    · exact hρ1.trans (h θ hθ)
    · exact (iInf_le _ (Real.toNNReal (-θ))).trans_eq
        (by simp [Real.coe_toNNReal _ (neg_nonneg.2 hθ)])
  have h0 : 0 ≤ -ENNReal.log ρ := EReal.neg_nonneg.2 (ENNReal.log_le_zero_iff.2 hρ1)
  rw [← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine rateFunction_le_iff.2 fun θ hθ ↦ ?_
  rw [← EReal.real_coe_toENNReal]
  refine EReal.toENNReal_le_toENNReal ?_
  simp only [mul_zero, zero_sub, EReal.coe_neg, EReal.neg_le_neg_iff, cgf]
  rw [← ENNReal.log_ofReal_of_pos (mgf_pos' (NeZero.ne μ) hθ), ENNReal.log_le_log_iff, mgf,
    ofReal_integral_eq_lintegral_ofReal hθ (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact hρ θ

/-- A measure that charges `(-∞, 0)` charges `(-∞, -η]` for some `η > 0`. -/
private lemma exists_measure_Iic_neg_ne_zero (hneg : μ (Set.Iio 0) ≠ 0) :
    ∃ η : ℝ≥0, 0 < η ∧ μ (Set.Iic (-η)) ≠ 0 := by
  by_contra! hcon
  refine hneg (measure_mono_null (fun x hx ↦ ?_)
    (measure_iUnion_null fun n : ℕ ↦ hcon (1 / (n + 1)) (by positivity)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 (Set.mem_Iio.1 hx))
  refine Set.mem_iUnion.2 ⟨n, Set.mem_Iic.2 ?_⟩
  push_cast
  linarith

/-- When the rate function is finite at some level below `0`, the lower bound at the level `0`
holds on the closed half-line. -/
private lemma neg_rateFunction_zero_le_expGrowthInf [IsProbabilityMeasure μ] {η : ℝ≥0} (hη : 0 < η)
    (hI : rateFunction id μ (-η) ≠ ∞) :
    -(rateFunction id μ 0 : EReal) ≤
      expGrowthInf fun t ↦ (Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0} := by
  set L := expGrowthInf fun t ↦ (Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0}
  -- Step 1: the lower bound of Cramér's theorem on `(-∞, 0)`, a neighbourhood of `x < 0`
  have hle (x : ℝ) (hx : x < 0) : -(rateFunction id μ x : EReal) ≤ L := by
    have h := neg_rateFunction_le_liminf_log_measure (ν := μ) (Iio_mem_nhds hx)
    simp only [EReal.coe_nnreal_inv_natCast_mul] at h
    rw [← expGrowthInf] at h
    refine h.trans (expGrowthInf_eventually_monotone ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    exact measure_mono fun y hy ↦
      (neg_of_div_neg_left (Set.mem_Iio.1 hy) (Nat.cast_nonneg t)).le
  -- Step 2: the convexity of the rate function between `-η` and `0`
  have hconv (l : ℝ≥0) (hl : l ≤ 1) : rateFunction id μ (-(l * η : ℝ)) ≤
      l * rateFunction id μ (-η) + rateFunction id μ 0 := by
    have h := (convexOn_rateFunction id μ).2 (Set.mem_univ (-(η : ℝ))) (Set.mem_univ (0 : ℝ))
      (zero_le (a := l)) (zero_le (a := 1 - l)) (add_tsub_cancel_of_le hl)
    simp only [smul_zero, add_zero, NNReal.smul_def, smul_neg, smul_eq_mul] at h
    refine h.trans (add_le_add (ENNReal.smul_def _ _).le ((ENNReal.smul_def _ _).trans_le ?_))
    exact mul_le_of_le_one_left zero_le (by exact_mod_cast tsub_le_self)
  -- Step 3: `l` tends to `0`
  have hlim : Tendsto (fun l : ℝ≥0 ↦
      -((l * rateFunction id μ (-η) + rateFunction id μ 0 : ℝ≥0∞) : EReal)) (𝓝[>] 0)
      (𝓝 (-(rateFunction id μ 0 : EReal))) := by
    have h : Tendsto (fun l : ℝ≥0 ↦ (l * rateFunction id μ (-η) + rateFunction id μ 0 : ℝ≥0∞))
        (𝓝[>] 0) (𝓝 (0 * rateFunction id μ (-η) + rateFunction id μ 0)) :=
      (ENNReal.Tendsto.mul_const ((ENNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds)
        (.inr hI)).add_const _
    rw [zero_mul, zero_add] at h
    exact (continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp h)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ≥0)] with l ⟨hl0, hl1⟩
  refine le_trans ?_ (hle (-(l * η : ℝ)) (neg_neg_of_pos (by positivity)))
  exact EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hconv l hl1))

/-- The lower bound in Chernoff's theorem, for a probability measure. -/
private lemma log_iInf_le_expGrowthInf [IsProbabilityMeasure μ] :
    ENNReal.log (⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ) ≤
      expGrowthInf fun t ↦ (Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0} := by
  by_cases hneg : μ (Set.Iio 0) = 0
  · exact log_iInf_le_expGrowthInf_of_Iio_eq_zero hneg
  by_cases hθ : ∃ θ : ℝ, 0 < θ ∧ ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂μ < 1
  · obtain ⟨θ, hθ0, hθ1⟩ := hθ
    exact (ENNReal.log_le_zero_iff.2 (iInf_le_of_le 0 (by simp))).trans
      (zero_le_expGrowthInf_of_lintegral_exp_lt_one hθ0 hθ1)
  push Not at hθ
  -- `μ` charges `[0, ∞)`, since otherwise `E[exp X] < 1`
  have hpos : μ (Set.Ici 0) ≠ 0 := by
    refine fun h0 ↦ (hθ 1 one_pos).not_gt ?_
    have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (1 * x)) < 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      simpa using hx
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (1 * x)) ∂μ < ∫⁻ _, 1 ∂μ :=
          lintegral_strict_mono (NeZero.ne μ) aemeasurable_const
            ((lintegral_mono_ae (hlt.mono fun _ ↦ le_of_lt)).trans_lt (by simp)).ne hlt
      _ = 1 := by simp
  obtain ⟨η, hη, hη0⟩ := exists_measure_Iic_neg_ne_zero hneg
  have hI : rateFunction id μ (-η) ≠ ∞ := rateFunction_ne_top hη0 fun h ↦ hpos <|
    measure_mono_null (fun x hx ↦ (neg_nonpos.2 η.coe_nonneg).trans hx) h
  exact (EReal.le_neg_of_le_neg (rateFunction_zero_le hθ)).trans
    (neg_rateFunction_zero_le_expGrowthInf hη hI)

/-! ### Chernoff's theorem -/

/-- **Chernoff's theorem for the powers of a finite measure.** For every finite measure `μ` on `ℝ`,
`(1 / t) log μ^{⊗t} {y | ∑ i, y i ≤ 0}` tends to the logarithm of
`inf_{s ≥ 0} ∫ exp (-(s x)) dμ(x)`, which is `-∞` when this infimum is `0`. -/
theorem tendsto_log_pi_sum_nonpos_div [IsFiniteMeasure μ] :
    Tendsto (fun t : ℕ ↦
      ENNReal.log ((Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0}) / t) atTop
      (𝓝 (ENNReal.log (⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ))) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · refine tendsto_log_div_iff_expGrowth.2 ⟨by simp, expGrowthSup_pi_sum_nonpos_le⟩
  -- `μ` is a multiple of the probability measure `ν = μ[|univ]`
  have hc0 : μ Set.univ ≠ 0 := by simpa using NeZero.ne μ
  have hc : μ Set.univ ≠ ∞ := measure_ne_top _ _
  have := cond_isProbabilityMeasure hc0
  have hpi (t : ℕ) : (Measure.pi fun _ : Fin t ↦ μ) {y | ∑ i, y i ≤ 0} =
      μ Set.univ ^ t * (Measure.pi fun _ : Fin t ↦ μ[|Set.univ]) {y | ∑ i, y i ≤ 0} := by
    have h := Measure.pi_restrict_eq_pow_smul_pi_cond (ι := Fin t) hc0 hc
    simpa using congr($h {y | ∑ i, y i ≤ 0})
  have hρ : ⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ = μ Set.univ *
      ⨅ s : ℝ≥0, ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x))) ∂μ[|Set.univ] := by
    rw [ENNReal.mul_iInf_of_ne hc0 hc]
    refine iInf_congr fun s ↦ ?_
    simp [cond, lintegral_smul_measure, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc]
  rw [hρ, ENNReal.log_mul_add]
  simp only [hpi]
  exact tendsto_log_mul_div (tendsto_log_pow_div _)
    (tendsto_log_div_iff_expGrowth.2
      ⟨log_iInf_le_expGrowthInf (μ := μ[|Set.univ]), expGrowthSup_pi_sum_nonpos_le⟩)
    (.inl (by simp)) (.inl (by simpa using hc0))

/-- The mass of `{z | ∑ i, z i ≤ 0}` under the powers of a law `ν` on `(-∞, ∞]` is that of
`{y | ∑ i, y i ≤ 0}` under the powers of the finite measure on `ℝ` that `ν` induces outside `∞`. -/
private lemma pi_sum_nonpos_eq_pi_map_toReal {ν : Measure EReal} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ z ∂ν, z ≠ ⊥) (t : ℕ) :
    (Measure.pi fun _ : Fin t ↦ ν) {z | ∑ i, z i ≤ 0} =
      (Measure.pi fun _ : Fin t ↦ (ν.restrict {⊤}ᶜ).map EReal.toReal) {y | ∑ i, y i ≤ 0} := by
  have hmap : Measurable fun (z : Fin t → EReal) i ↦ (z i).toReal := by fun_prop
  have hmeas : MeasurableSet {y : Fin t → ℝ | ∑ i, y i ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  have hae : ∀ᵐ z ∂(Measure.pi fun _ : Fin t ↦ ν), ∀ i, z i ≠ ⊥ :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval (fun _ ↦ ν) i).quasiMeasurePreserving.ae hν
  rw [← Measure.pi_map_pi fun _ ↦ measurable_ereal_toReal.aemeasurable,
    Measure.map_apply hmap hmeas, ← Measure.restrict_pi_pi, Measure.restrict_apply (hmap hmeas)]
  refine measure_congr ?_
  filter_upwards [hae] with z hz
  by_cases htop : ∃ i, z i = ⊤
  · -- both events exclude the points with a coordinate `⊤`
    obtain ⟨i, hi⟩ := htop
    have hsum : ∑ i, z i = ⊤ := (EReal.sum_eq_top_iff fun i _ ↦ hz i).2 ⟨i, Finset.mem_univ i, hi⟩
    exact iff_of_false (by simp [hsum]) fun h ↦
      Set.mem_univ_pi.1 h.2 i (Set.mem_singleton_iff.2 hi)
  · push Not at htop
    have hsum : ∑ i, z i = ((∑ i, (z i).toReal : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (htop i) (hz i)).symm
    rw [hsum, EReal.coe_nonpos]
    simp [htop]

/-- **Chernoff's theorem on a closed half-line** [Che52], without a condition on the moments. For
independent identically distributed variables `X i` with values in `(-∞, ∞]`,
`(1 / t) log P(∑ i < t, X i ≤ 0)` tends to the logarithm of `inf_{s ≥ 0} E[exp (-(s X))]`, which is
`-∞` when this infimum is `0`. The expectation is over the event `X ≠ ∞`: this is the convention
`exp (-(s ∞)) = 0` for every `s ≥ 0`, also at `s = 0`. -/
theorem iIndepFun.tendsto_log_measure_sum_nonpos_div {X : ℕ → Ω → EReal} (hX : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hbot : ∀ᵐ ω ∂P, X 0 ω ≠ ⊥) :
    Tendsto (fun t : ℕ ↦ ENNReal.log (P {ω | ∑ i ∈ Finset.range t, X i ω ≤ 0}) / t) atTop
      (𝓝 (ENNReal.log (⨅ s : ℝ≥0,
        ∫⁻ ω in {ω | X 0 ω ≠ ⊤}, EReal.exp (-((s : ℝ) * X 0 ω)) ∂P))) := by
  have := hX.isProbabilityMeasure
  have hX0m := (hident 0).aemeasurable_fst
  have hX0 : HasLaw (X 0) (P.map (X 0)) P := ⟨hX0m, rfl⟩
  have := hX0.isProbabilityMeasure_iff.1 ‹_›
  -- the variables have the law `ν = P.map (X 0)`, which induces a finite measure on `ℝ`
  have hprob (t : ℕ) : P {ω | ∑ i ∈ Finset.range t, X i ω ≤ 0} =
      (Measure.pi fun _ : Fin t ↦ ((P.map (X 0)).restrict {⊤}ᶜ).map EReal.toReal)
        {y | ∑ i, y i ≤ 0} := by
    have hpi : HasLaw (fun ω (i : Fin t) ↦ X i ω) (Measure.pi fun _ ↦ P.map (X 0)) P :=
      iIndepFun.hasLaw_pi (fun i ↦ (hident i).symm.hasLaw hX0) (hX.precomp Fin.val_injective)
    have hbot' : ∀ᵐ z ∂P.map (X 0), z ≠ ⊥ :=
      (ae_map_iff hX0m (measurableSet_singleton ⊥).compl).2 hbot
    rw [← pi_sum_nonpos_eq_pi_map_toReal hbot', ← hpi.map_eq,
      Measure.map_apply_of_aemeasurable hpi.aemeasurable
        (measurableSet_le (by fun_prop) measurable_const)]
    simp [Finset.sum_range]
  have hexp (s : ℝ≥0) : ∫⁻ ω in {ω | X 0 ω ≠ ⊤}, EReal.exp (-((s : ℝ) * X 0 ω)) ∂P =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(s * x)))
        ∂((P.map (X 0)).restrict {⊤}ᶜ).map EReal.toReal := by
    have htop : MeasurableSet ({⊤}ᶜ : Set EReal) := (measurableSet_singleton ⊤).compl
    rw [lintegral_map (by fun_prop) measurable_ereal_toReal,
      Measure.restrict_map_of_aemeasurable hX0m htop, lintegral_map' (by fun_prop) hX0m.restrict]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hbot, ae_restrict_mem₀ (hX0m.nullMeasurableSet_preimage htop)]
      with ω hω hω'
    rw [← EReal.exp_coe, EReal.coe_neg, EReal.coe_mul, EReal.coe_toReal hω' hω]
  simp only [hprob, hexp]
  exact tendsto_log_pi_sum_nonpos_div

/-- **Chernoff's theorem on a closed half-line** [Che52] for independent identically distributed
real variables, without a condition on the moments: `(1 / t) log P(∑ i < t, X i ≤ 0)` tends to the
logarithm of `inf_{s ≥ 0} E[exp (-(s X))]`, which is `-∞` when this infimum is `0`. -/
theorem iIndepFun.tendsto_log_measure_sum_real_nonpos_div {X : ℕ → Ω → ℝ} (hX : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    Tendsto (fun t : ℕ ↦ ENNReal.log (P {ω | ∑ i ∈ Finset.range t, X i ω ≤ 0}) / t) atTop
      (𝓝 (ENNReal.log (⨅ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * X 0 ω))) ∂P))) := by
  have h := (hX.comp (fun _ ↦ Real.toEReal) fun _ ↦
    measurable_coe_real_ereal).tendsto_log_measure_sum_nonpos_div
    (fun i ↦ (hident i).comp measurable_coe_real_ereal) (.of_forall fun ω ↦ EReal.coe_ne_bot _)
  simpa [← EReal.coe_finsetSum, ← EReal.coe_mul, ← EReal.coe_neg] using h

/-- **Chernoff's theorem for products.** For independent identically distributed variables `Y i`
with values in `(0, ∞]`, without a condition on the moments, `(1 / t) log P(∏ i < t, Y i ≤ 1)` tends
to the logarithm of `inf_{s ≥ 0} E[Y ^ (-s)]`, which is `-∞` when this infimum is `0`. The
expectation is over the event `Y ≠ ∞`: this is the convention `∞ ^ (-s) = 0` for every `s ≥ 0`, also
at `s = 0`. -/
theorem iIndepFun.tendsto_log_measure_prod_le_one_div {Y : ℕ → Ω → ℝ≥0∞} (hY : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h0 : ∀ᵐ ω ∂P, Y 0 ω ≠ 0) :
    Tendsto (fun t : ℕ ↦ ENNReal.log (P {ω | ∏ i ∈ Finset.range t, Y i ω ≤ 1}) / t) atTop
      (𝓝 (ENNReal.log (⨅ s : ℝ≥0, ∫⁻ ω in {ω | Y 0 ω ≠ ∞}, Y 0 ω ^ (-s : ℝ) ∂P))) := by
  have h := (hY.comp (fun _ ↦ ENNReal.log) fun _ ↦
    ENNReal.measurable_log).tendsto_log_measure_sum_nonpos_div
    (fun i ↦ (hident i).comp ENNReal.measurable_log) (h0.mono fun ω hω ↦ by simpa)
  simpa [← ENNReal.log_prod, ← EReal.neg_mul, ← EReal.coe_neg, ← ENNReal.rpow_eq_exp_mul_log]
    using h

end ProbabilityTheory
