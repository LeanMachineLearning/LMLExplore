/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import LMLExplore.EValues.Confidence.ExtendedVille.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import LMLExplore.Analysis.Asymptotics.RegularVariation.UniformConvergence
import LMLExplore.EValues.Confidence.ExtendedVille.SampleMean
import LMLExplore.EValues.Confidence.ExtendedVille.Scaling
import LMLExplore.Probability.Distributions.Gaussian.Convolution
import LMLExplore.Probability.Distributions.Gaussian.HeavyTailConvolution
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# The extended Ville sets of a Gaussian mean under a heavy-tailed prior of small scale

Let `π` be a finite measure on `ℝ` that has on a half-line `(x₀, ∞)` a density, regularly varying of
index `-β` at `∞`, with `β > 1`. For Gaussian observations with an unknown mean, a finite sample
that is not empty and a level `α ∈ (0, 1)`, the extended Ville set of the prior `π` is not always an
interval once the variance of the observations is large. By a change of scale, the same holds for a
fixed variance and the image of `π` by the multiplication by a small `τ > 0`. In contrast, a
log-concave marginal density gives intervals [CKC25]
(`LMLExplore.EValues.Confidence.ExtendedVille.Gaussian`).

## Main statements

* `ProbabilityTheory.eventually_exists_not_ordConnected_extendedVilleSet_gaussianPDF`: for the prior
  `π` and every large enough variance, some sample gives a set that is not an interval.
* `ProbabilityTheory.exists_forall_not_ordConnected_extendedVilleSet_gaussianPDF_map_const_mul`:
  there is `τ₀ > 0` such that, for every variance `v` and every scale `0 < τ ≤ τ₀ * √v`, some sample
  gives, for the prior `π.map (τ * ·)`, a set that is not an interval.

## Implementation notes

The samples are constant, equal to `m = √(b * v * log v)` for a constant `b`, as the variance `v`
tends to `∞`. With `n` observations and `κ = (β - 1) / b` in `(n / (n + 1), 1)`, the calibration at
`x * m` has a limit in three cases.
* At `x = 1` the limit is `1`: the prior is seen through its density near `m`.
* For `√κ < x < 1` the limit is `0`: the marginal density of one observation is still given by the
  tail of the prior near `x * m`, and the likelihood of `x * m` is negligible.
* At `x = n / (n + 1)` the limit is `1`: an observation close to `x * m` is better explained by a
  parameter in a compact set and a large deviation of the noise.

So for large `v` the set contains `n / (n + 1) * m` and `m`, but not a point between them.

This file is adapted from `EValuesResearch/Results/ExtendedVille/HeavyTails.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [CKC25] S. Cortinovis, V. Kilian and F. Caron, *Confidence sequences with informative,
  bounded-influence priors*, arXiv:2506.22925v3.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 65, Section 5.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {π : Measure ℝ} {p : ℝ → ℝ} {α : ℝ≥0∞} {β b x x₀ : ℝ}
  {m s : ℝ≥0 → ℝ}

/-! ### The calibration for a constant sample -/

/-- The calibration at `t` for the constant sample `y`, as an integral over the standardized
observation `u`, if the marginal density at `y` is positive. -/
private lemma extendedVilleCalibration_const_eq_lintegral [Nonempty ι] [IsFiniteMeasure π]
    {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) {y : ℝ}
    (hC : 0 < gaussianConvPDFReal π (v / Fintype.card ι) y) :
    extendedVilleCalibration volume (fun θ ↦ gaussianPDF θ v) π t
        (mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π (fun _ : ι ↦ y) t) =
      ∫⁻ u, min (gaussianPDF 0 1 u) (ENNReal.ofReal
        (√v * gaussianPDFReal t (v / Fintype.card ι) y /
          gaussianConvPDFReal π (v / Fintype.card ι) y *
            gaussianConvPDFReal π v (t + √v * u))) := by
  have hv' : 0 < √(v : ℝ) := by positivity
  have h1 (F : ℝ → ℝ≥0∞) : ∫⁻ z, F z = ∫⁻ u, ENNReal.ofReal √v * F (t + √v * u) := by
    have h := Measure.lintegral_comp_smul volume (fun z ↦ F (t + z)) hv'.ne'
    simp only [smul_eq_mul, Module.finrank_self, pow_one] at h
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h, ← mul_assoc,
      ← ENNReal.ofReal_mul hv'.le]
    simp only [abs_of_pos (inv_pos.2 hv'), mul_inv_cancel₀ hv'.ne', ENNReal.ofReal_one, one_mul,
      lintegral_add_left_eq_self]
  rw [extendedVilleCalibration_gaussianPDF_eq_lintegral_min hv,
    Finset.expect_const Finset.univ_nonempty, h1]
  refine lintegral_congr fun u ↦ ?_
  have hφ : √v * gaussianPDFReal t v (t + √v * u) = gaussianPDFReal 0 1 u := by
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one t, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hv'.ne', mul_div_cancel₀ _ hv'.ne']
  simp only [mul_min, ← ofReal_gaussianConvPDFReal (lintegral_gaussianPDF_mean_ne_top π _ _)]
  simp only [gaussianPDF_def, ← ENNReal.ofReal_div_of_pos hC, ← ENNReal.ofReal_mul hv'.le, hφ,
    ← ENNReal.ofReal_mul (div_nonneg (gaussianPDFReal_nonneg _ _ _) hC.le), ← mul_assoc,
    ← mul_div_assoc]

/-- The limit of the calibration at `t v` for the constant sample `m v`, given the pointwise limit
of the second term of the minimum. -/
private lemma tendsto_extendedVilleCalibration_const [Nonempty ι] [IsFiniteMeasure π]
    {t : ℝ≥0 → ℝ} {L : ℝ → ℝ≥0∞}
    (hC : ∀ᶠ v in atTop, 0 < gaussianConvPDFReal π (v / Fintype.card ι) (m v))
    (h : ∀ u, Tendsto (fun v : ℝ≥0 ↦ ENNReal.ofReal
        (√v * gaussianPDFReal (t v) (v / Fintype.card ι) (m v) /
          gaussianConvPDFReal π (v / Fintype.card ι) (m v) *
            gaussianConvPDFReal π v (t v + √v * u))) atTop (𝓝 (L u))) :
    Tendsto (fun v : ℝ≥0 ↦ extendedVilleCalibration volume (fun θ ↦ gaussianPDF θ v) π (t v)
        (mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π (fun _ : ι ↦ m v) (t v)))
      atTop (𝓝 (∫⁻ u, min (gaussianPDF 0 1 u) (L u))) := by
  refine Tendsto.congr' (((eventually_ne_atTop 0).and hC).mono fun v hv ↦
    (extendedVilleCalibration_const_eq_lintegral hv.1 (t v) hv.2).symm) ?_
  refine tendsto_lintegral_filter_of_dominated_convergence (gaussianPDF 0 1)
    (.of_forall fun v ↦ ?_) (.of_forall fun v ↦ .of_forall fun u ↦ min_le_left _ _) ?_
    (.of_forall fun u ↦ tendsto_const_nhds.min (h u))
  · have := (contDiff_gaussianConvPDFReal (lintegral_gaussianPDF_mean_ne_top π v)
      (n := 0)).continuous.measurable
    fun_prop
  · rw [lintegral_gaussianPDF_eq_one 0 one_ne_zero]
    exact ENNReal.one_ne_top

/-- The likelihood of `x * y` for the mean `y` of `n` observations of variance `v ≠ 0`. -/
private lemma sqrt_mul_gaussianPDFReal_mul_self {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (hn : n ≠ 0)
    (x y : ℝ) :
    √v * gaussianPDFReal (x * y) (v / n) y =
      √(n / (2 * Real.pi)) * Real.exp (-(n * (1 - x) ^ 2 / 2 * (y ^ 2 / v))) := by
  have hn' : (0 : ℝ) < n := by positivity
  have h1 : -(y - x * y) ^ 2 / (2 * ((v / n : ℝ≥0) : ℝ)) =
      -(n * (1 - x) ^ 2 / 2 * (y ^ 2 / v)) := by
    push_cast
    field_simp
  simp only [gaussianPDFReal_def]
  rw [h1, ← mul_assoc]
  congr 1
  push_cast
  rw [← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_div hn'.le,
    Real.sqrt_mul (by positivity)]
  field_simp

/-! ### Observations of the order of `√(v * log v)` -/

/-- `log v → ∞` as `v → ∞` in `ℝ≥0`. -/
private lemma tendsto_log_coe : Tendsto (fun v : ℝ≥0 ↦ Real.log v) atTop atTop :=
  Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

/-- If `m ^ 2 / (v * log v) → b > 0` and `s / m → x > 0`, then `log s / log v → 1 / 2`. -/
private lemma tendsto_log_div_log_coe (hb : 0 < b) (hm : ∀ᶠ v in atTop, 0 < m v)
    (hmb : Tendsto (fun v : ℝ≥0 ↦ m v ^ 2 / (v * Real.log v)) atTop (𝓝 b)) (hx : 0 < x)
    (hs : Tendsto (fun v ↦ s v / m v) atTop (𝓝 x)) :
    Tendsto (fun v : ℝ≥0 ↦ Real.log (s v) / Real.log v) atTop (𝓝 (1 / 2)) := by
  have hlog := tendsto_log_coe
  have h1 := (hmb.log hb.ne').div_atTop hlog
  have h2 := (hs.log hx.ne').div_atTop hlog
  have h3 : Tendsto (fun v : ℝ≥0 ↦ Real.log (Real.log v) / Real.log v) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hlog).tendsto_div_nhds_zero
  have h4 := h2.add (((h1.add h3).add_const 1).const_mul (1 / 2))
  rw [add_zero, zero_add, zero_add, mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [hm, hs.eventually_const_lt hx, hlog.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with v hmv hsv hlv hv
  have hsv' : 0 < s v := (div_pos_iff_of_pos_right hmv).1 hsv
  have hv' : (0 : ℝ) < v := hv
  rw [Real.log_div hsv'.ne' hmv.ne', Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hv'.ne' hlv.ne']
  field_simp
  push_cast
  ring

/-- If `m ^ 2 / (v * log v) → b > 0`, then `(x * m + √v * u) / m → x`. -/
private lemma tendsto_add_sqrt_mul_div (hb : 0 < b) (hm : ∀ᶠ v in atTop, 0 < m v)
    (hmb : Tendsto (fun v : ℝ≥0 ↦ m v ^ 2 / (v * Real.log v)) atTop (𝓝 b)) (x u : ℝ) :
    Tendsto (fun v : ℝ≥0 ↦ (x * m v + √v * u) / m v) atTop (𝓝 x) := by
  have h : Tendsto (fun v : ℝ≥0 ↦ √v / m v) atTop (𝓝 0) := by
    have h := ((hmb.inv₀ hb.ne').mul tendsto_log_coe.inv_tendsto_atTop).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [hm, tendsto_log_coe.eventually_gt_atTop 0] with v hmv hlv
    rw [Pi.inv_apply, inv_div, ← div_eq_mul_inv, div_right_comm]
    rw [mul_div_cancel_right₀ _ hlv.ne', Real.sqrt_div (NNReal.coe_nonneg v), Real.sqrt_sq hmv.le]
  have h' := (h.mul_const u).const_add x
  rw [zero_mul, add_zero] at h'
  refine h'.congr' (hm.mono fun v hv ↦ ?_)
  field_simp

section Limits

variable (hp : IsRegularlyVarying p (-β) atTop) (hm : Tendsto m atTop atTop)
  (hmb : Tendsto (fun v : ℝ≥0 ↦ m v ^ 2 / (v * Real.log v)) atTop (𝓝 b))

include hp hm hmb

/-- For `s / m → x > 0` and `β - 1 < k * x ^ 2 * b`, the density at `s` of the convolution of the
prior with the Gaussian law of variance `v / k` is equivalent to `x ^ (-β) * p m`. -/
private lemma tendsto_gaussianConvPDFReal_div [IsFiniteMeasure π] (hβ : 1 ≤ β)
    (hπ : π.restrict (Ioi x₀) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀))
    (hb : 0 < b) (hx : 0 < x) (hs : Tendsto (fun v ↦ s v / m v) atTop (𝓝 x)) {k : ℝ≥0} (hk : k ≠ 0)
    (hbk : β - 1 < k * (x ^ 2 * b)) :
    Tendsto (fun v ↦ gaussianConvPDFReal π (v / k) (s v) / p (m v)) atTop (𝓝 (x ^ (-β))) := by
  have hk' : (0 : ℝ) < k := by positivity
  have hm0 := hm.eventually_gt_atTop 0
  have hs_top : Tendsto s atTop atTop :=
    (hs.pos_mul_atTop hx hm).congr' (hm0.mono fun v hv ↦ div_mul_cancel₀ _ hv.ne')
  obtain ⟨c, hc, hc'⟩ := exists_between (show 2 * (β - 1) < 2 * (k * (x ^ 2 * b)) by linarith)
  have hlim : Tendsto (fun v : ℝ≥0 ↦ k * ((s v / m v) ^ 2 * (m v ^ 2 / (v * Real.log v))) /
      (Real.log (s v) / Real.log v)) atTop (𝓝 (k * (x ^ 2 * b) / (1 / 2))) :=
    (((hs.pow 2).mul hmb).const_mul (k : ℝ)).div (tendsto_log_div_log_coe hb hm0 hmb hx hs)
      (by norm_num)
  have h := hp.isEquivalent_gaussianConvPDFReal hβ hπ hc hs_top (w := fun v ↦ v / k)
    ((eventually_ne_atTop 0).mono fun v hv ↦ by positivity) ?_
  · have h1 := ((isEquivalent_iff_tendsto_one ((hs_top.eventually hp.eventually_pos).mono
      fun _ h ↦ h.ne')).1 h).mul (hp.tendsto_comp_div hm hx hs)
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hs_top.eventually hp.eventually_pos] with v hv
    rw [Pi.div_apply, div_mul_div_cancel₀ hv.ne']
  · filter_upwards [hlim.eventually_const_lt (show c < k * (x ^ 2 * b) / (1 / 2) by linarith), hm0,
      tendsto_log_coe.eventually_gt_atTop 0, eventually_gt_atTop 0, hs_top.eventually_gt_atTop 1]
      with v hv hmv hlv hv0 hsv
    have hv0' : (0 : ℝ) < v := hv0
    have hls : 0 < Real.log (s v) := Real.log_pos hsv
    have h2 : k * ((s v / m v) ^ 2 * (m v ^ 2 / (v * Real.log v))) /
        (Real.log (s v) / Real.log v) = s v ^ 2 / (v / k * Real.log (s v)) := by field_simp
    rw [h2, lt_div_iff₀ (by positivity)] at hv
    push_cast
    linarith

/-- For `s / m → x` and `(2 * a + x ^ 2) * b < β - 1`, the density at `s` of the Gaussian law of
variance `v`, multiplied by `exp (-(a * m ^ 2 / v))`, is large with respect to `p m`. -/
private lemma tendsto_exp_div_mul_gaussianPDFReal_atTop {a : ℝ} (hb : 0 < b)
    (hs : Tendsto (fun v ↦ s v / m v) atTop (𝓝 x)) (hxb : (2 * a + x ^ 2) * b < β - 1) :
    Tendsto (fun v ↦ Real.exp (-(a * (m v ^ 2 / v))) / p (m v) * gaussianPDFReal 0 v (s v))
      atTop atTop := by
  have hm0 := hm.eventually_gt_atTop 0
  have hlog := tendsto_log_coe
  -- the logarithm of the function, up to a constant, divided by `log v`
  set E : ℝ≥0 → ℝ := fun v ↦
    -(a * (m v ^ 2 / v)) - Real.log v / 2 - s v ^ 2 / (2 * v) - Real.log (p (m v)) with hE
  have hElim : Tendsto (fun v ↦ E v / Real.log v) atTop
      (𝓝 (-(a * b) - 1 / 2 - x ^ 2 * b / 2 - -β * (1 / 2))) := by
    have h1 := ((hmb.const_mul a).neg.sub_const (1 / 2)).sub (((hs.pow 2).mul hmb).div_const 2)
    have h2 := (hp.tendsto_log_div_log.comp hm).mul (tendsto_log_div_log_coe hb hm0 hmb one_pos
      (s := m) (tendsto_const_nhds.congr' (hm0.mono fun v hv ↦ (div_self hv.ne').symm)))
    refine (h1.sub h2).congr' ?_
    filter_upwards [hm0, hlog.eventually_gt_atTop 0, eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp hm).eventually_gt_atTop 0] with v hmv hlv hv hlm
    have hv' : (0 : ℝ) < v := hv
    simp only [Function.comp_apply] at hlm ⊢
    rw [hE]
    field_simp
  have hEtop : Tendsto (fun v ↦ Real.exp (E v)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((hElim.pos_mul_atTop (by linarith) hlog).congr'
      ((hlog.eventually_gt_atTop 0).mono fun v hv ↦ div_mul_cancel₀ _ hv.ne'))
  refine (hEtop.const_mul_atTop (show 0 < (√(2 * Real.pi))⁻¹ by positivity)).congr' ?_
  filter_upwards [hm.eventually hp.eventually_pos, eventually_gt_atTop 0] with v hpv hv
  have hv' : (0 : ℝ) < v := hv
  simp only [hE, gaussianPDFReal_def]
  rw [Real.sqrt_mul (x := 2 * Real.pi) (by positivity) v, sub_zero, neg_div,
    Real.exp_neg (_ / (2 * _))]
  simp only [Real.exp_sub, Real.exp_half, Real.exp_log hpv, Real.exp_log hv']
  field_simp

/-! ### The three limits of the calibration -/

variable [Nonempty ι] [IsFiniteMeasure π] (hβ : 1 ≤ β)
  (hπ : π.restrict (Ioi x₀) =
    (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀))
  (hb : β - 1 < b)

include hβ hπ hb

/-- The density of the prior gives the marginal density of the mean of the sample at `m`. -/
private lemma tendsto_gaussianConvPDFReal_card_div :
    Tendsto (fun v ↦ gaussianConvPDFReal π (v / Fintype.card ι) (m v) / p (m v)) atTop (𝓝 1) := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := tendsto_gaussianConvPDFReal_div (s := m) (k := Fintype.card ι) hp hm hmb hβ hπ
    (by linarith) one_pos (tendsto_const_nhds.congr'
      ((hm.eventually_gt_atTop 0).mono fun v hv ↦ (div_self hv.ne').symm)) (by positivity) (by
        push_cast
        nlinarith)
  rwa [Real.one_rpow] at h

/-- The marginal density of the mean of the sample is positive at `m`, for a large variance. -/
private lemma eventually_gaussianConvPDFReal_card_pos :
    ∀ᶠ v in atTop, 0 < gaussianConvPDFReal π (v / Fintype.card ι) (m v) := by
  filter_upwards [(tendsto_gaussianConvPDFReal_card_div (ι := ι) hp hm hmb hβ hπ
    hb).eventually_const_lt one_pos, hm.eventually hp.eventually_pos] with v hv hpv
  exact (div_pos_iff_of_pos_right hpv).1 hv

/-- For `x > 0` with `β - 1 < x ^ 2 * b`, the limit of the calibration at `x * m`, given the limit
`c` of the likelihood of `x * m`. -/
private lemma tendsto_calibration_of_tail (hx : 0 < x) (hxb : β - 1 < x ^ 2 * b) {c : ℝ}
    (hc : Tendsto (fun v : ℝ≥0 ↦ √v * gaussianPDFReal (x * m v) (v / Fintype.card ι) (m v)) atTop
      (𝓝 c)) :
    Tendsto (fun v : ℝ≥0 ↦ extendedVilleCalibration volume (fun θ ↦ gaussianPDF θ v) π (x * m v)
        (mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π (fun _ : ι ↦ m v) (x * m v)))
      atTop (𝓝 (∫⁻ u, min (gaussianPDF 0 1 u) (ENNReal.ofReal (c * x ^ (-β))))) := by
  have hb0 : 0 < b := by linarith
  refine tendsto_extendedVilleCalibration_const (eventually_gaussianConvPDFReal_card_pos hp hm hmb
    hβ hπ hb) fun u ↦ ENNReal.tendsto_ofReal ?_
  have h := (hc.div (tendsto_gaussianConvPDFReal_card_div (ι := ι) hp hm hmb hβ hπ hb)
    one_ne_zero).mul (tendsto_gaussianConvPDFReal_div hp hm hmb hβ hπ hb0 hx
      (tendsto_add_sqrt_mul_div hb0 (hm.eventually_gt_atTop 0) hmb x u) one_ne_zero
        (by simpa using hxb))
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually hp.eventually_pos] with v hv
  rw [Pi.div_apply, div_one]
  field_simp

/-- The calibration at `m` tends to `1`. -/
private lemma tendsto_calibration_self :
    Tendsto (fun v : ℝ≥0 ↦ extendedVilleCalibration volume (fun θ ↦ gaussianPDF θ v) π (m v)
        (mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π (fun _ : ι ↦ m v) (m v)))
      atTop (𝓝 1) := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : Tendsto (fun v : ℝ≥0 ↦ √v * gaussianPDFReal (1 * m v) (v / Fintype.card ι) (m v)) atTop
      (𝓝 √(Fintype.card ι / (2 * Real.pi))) := by
    refine tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun v hv ↦ ?_)
    beta_reduce
    rw [sqrt_mul_gaussianPDFReal_mul_self hv Fintype.card_ne_zero]
    simp
  have h := tendsto_calibration_of_tail hp hm hmb hβ hπ hb one_pos (by simpa using hb) h1
  have hmin (u : ℝ) : min (gaussianPDF 0 1 u) (ENNReal.ofReal
      (√(Fintype.card ι / (2 * Real.pi)) * 1 ^ (-β))) = gaussianPDF 0 1 u := by
    refine min_eq_left ((TauCeti.Probability.gaussianPDF_le 0 1 u).trans
      (ENNReal.ofReal_le_ofReal ?_))
    simp only [NNReal.coe_one, mul_one, Real.one_rpow]
    rw [← Real.sqrt_inv, ← one_div]
    gcongr
  simpa only [hmin, lintegral_gaussianPDF_eq_one 0 one_ne_zero, one_mul] using h

/-- For `0 < x < 1` with `β - 1 < x ^ 2 * b`, the calibration at `x * m` tends to `0`. -/
private lemma tendsto_calibration_zero (hx : 0 < x) (hx1 : x < 1) (hxb : β - 1 < x ^ 2 * b) :
    Tendsto (fun v : ℝ≥0 ↦ extendedVilleCalibration volume (fun θ ↦ gaussianPDF θ v) π (x * m v)
        (mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π (fun _ : ι ↦ m v) (x * m v)))
      atTop (𝓝 0) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hx' : 0 < 1 - x := sub_pos.2 hx1
  have h0 : Tendsto (fun v : ℝ≥0 ↦ m v ^ 2 / v) atTop atTop := by
    refine (hmb.pos_mul_atTop (by linarith) tendsto_log_coe).congr' ?_
    filter_upwards [tendsto_log_coe.eventually_gt_atTop 0] with v hv
    field_simp
  have h1 : Tendsto (fun v : ℝ≥0 ↦ √v * gaussianPDFReal (x * m v) (v / Fintype.card ι) (m v)) atTop
      (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h0.const_mul_atTop
      (show 0 < Fintype.card ι * (1 - x) ^ 2 / 2 by positivity))).const_mul
        √(Fintype.card ι / (2 * Real.pi))
    rw [mul_zero] at h
    exact h.congr' ((eventually_ne_atTop 0).mono fun v hv ↦
      (sqrt_mul_gaussianPDFReal_mul_self hv Fintype.card_ne_zero x (m v)).symm)
  simpa using tendsto_calibration_of_tail hp hm hmb hβ hπ hb hx hxb h1

/-- For `x > 0` with `(n * (1 - x) ^ 2 + x ^ 2) * b < β - 1`, where `n` is the size of the sample,
the calibration at `x * m` tends to `1`. -/
private lemma tendsto_calibration_one [NeZero π] (hx : 0 < x)
    (hxb : (Fintype.card ι * (1 - x) ^ 2 + x ^ 2) * b < β - 1) :
    Tendsto (fun v : ℝ≥0 ↦ extendedVilleCalibration volume (fun θ ↦ gaussianPDF θ v) π (x * m v)
        (mixtureLikelihoodRatio (fun θ ↦ gaussianPDF θ v) π (fun _ : ι ↦ m v) (x * m v)))
      atTop (𝓝 1) := by
  have hb0 : 0 < b := by linarith
  have hm0 := hm.eventually_gt_atTop 0
  have hC := eventually_gaussianConvPDFReal_card_pos (ι := ι) hp hm hmb hβ hπ hb
  -- an interval `[-K, K]` with a positive mass
  obtain ⟨K, hK⟩ := exists_pos_ball (0 : ℝ) (NeZero.ne π)
  replace hK : 0 < π.real (Icc (-K) K) := by
    refine ENNReal.toReal_pos (hK.trans_le (measure_mono ?_)).ne' (measure_ne_top _ _)
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact Ioo_subset_Icc_self
  suffices h : ∀ u, Tendsto (fun v : ℝ≥0 ↦
      √v * gaussianPDFReal (x * m v) (v / Fintype.card ι) (m v) /
        gaussianConvPDFReal π (v / Fintype.card ι) (m v) *
          gaussianConvPDFReal π v (x * m v + √v * u)) atTop atTop by
    have h' := tendsto_extendedVilleCalibration_const (ι := ι) (π := π) (L := fun _ ↦ ∞) hC fun u ↦
      ENNReal.tendsto_ofReal_atTop.comp (h u)
    simpa [lintegral_gaussianPDF_eq_one 0 one_ne_zero] using h'
  intro u
  have hs : Tendsto (fun v ↦ (|x * m v + √v * u| + K) / m v) atTop (𝓝 x) := by
    have h := (tendsto_add_sqrt_mul_div hb0 hm0 hmb x u).abs.add (hm.const_div_atTop (K : ℝ))
    rw [abs_of_pos hx, add_zero] at h
    refine h.congr' (hm0.mono fun v hv ↦ ?_)
    rw [abs_div, abs_of_pos hv, ← add_div]
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine tendsto_atTop_mono' _ ?_ ((tendsto_exp_div_mul_gaussianPDFReal_atTop
    (a := Fintype.card ι * (1 - x) ^ 2 / 2) hp hm hmb hb0 hs (by linarith)).const_mul_atTop
      (show 0 < √(Fintype.card ι / (2 * Real.pi)) / 2 * π.real (Icc (-K) K) by positivity))
  filter_upwards [(tendsto_gaussianConvPDFReal_card_div (ι := ι) hp hm hmb hβ hπ
    hb).eventually_lt_const one_lt_two, hm.eventually hp.eventually_pos, eventually_gt_atTop 0, hC]
    with v hv hpv hv0 hCpos
  rw [div_lt_iff₀ hpv] at hv
  calc _ = √v * gaussianPDFReal (x * m v) (v / Fintype.card ι) (m v) / (2 * p (m v)) *
        (π.real (Icc (-K) K) * gaussianPDFReal 0 v (|x * m v + √v * u| + K)) := by
        rw [sqrt_mul_gaussianPDFReal_mul_self hv0.ne' Fintype.card_ne_zero]
        ring
    _ ≤ _ := by
        have h1 := gaussianPDFReal_nonneg (x * m v) (v / Fintype.card ι) (m v)
        have h2 := gaussianPDFReal_nonneg 0 v (|x * m v + √v * u| + K)
        gcongr
        exact measureReal_Icc_mul_gaussianPDFReal_le (lintegral_gaussianPDF_mean_ne_top π v _) K

end Limits

/-! ### The sets that are not intervals -/

/-- A measure with a regularly varying density on a half-line `(x₀, ∞)` is not `0`. -/
private lemma neZero_of_restrict_Ioi_eq (hp : IsRegularlyVarying p (-β) atTop)
    (hπ : π.restrict (Ioi x₀) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀)) : NeZero π := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨X, hX⟩ := eventually_atTop.1 hp.eventually_pos
  rw [h, Measure.restrict_zero, restrict_withDensity measurableSet_Ioi] at hπ
  replace hπ := (withDensity_eq_zero_iff hp.measurable.ennreal_ofReal.aemeasurable).1 hπ.symm
  have h2 : volume (Ioi (max X x₀)) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2
      (((ae_restrict_iff' measurableSet_Ioi).1 hπ).mono fun t hp0 ht ↦ ?_)
    rw [mem_Ioi, max_lt_iff] at ht
    exact (ENNReal.ofReal_pos.2 (hX t ht.1.le)).ne' (hp0 ht.2)
  simp at h2

/-- **Heavy-tailed priors do not give intervals when the noise is large** [EVR26, Note 65,
Section 5]. Let the prior `π` be a finite measure that has on `(x₀, ∞)` the density `p`, regularly
varying of index `-β` at `∞`, with `β > 1`. Then for every level `α` with `0 < α < 1`, every
nonempty finite index type of the sample and every large enough variance `v`, some sample gives an
extended Ville set of the Gaussian mean that is not an interval. -/
theorem eventually_exists_not_ordConnected_extendedVilleSet_gaussianPDF [Nonempty ι]
    [IsFiniteMeasure π] (hβ : 1 < β) (hp : IsRegularlyVarying p (-β) atTop)
    (hπ : π.restrict (Ioi x₀) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀))
    (hα0 : α ≠ 0) (hα1 : α < 1) :
    ∀ᶠ v : ℝ≥0 in atTop, ∃ y : ι → ℝ,
      ¬ (extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) π α y).OrdConnected := by
  have := neZero_of_restrict_Ioi_eq hp hπ
  have hβ' : 0 < β - 1 := sub_pos.2 hβ
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  -- the constants `x₁ < x₂ < 1` and `κ`
  set x₁ : ℝ := Fintype.card ι / (Fintype.card ι + 1) with hx₁
  have hx₁0 : 0 < x₁ := by positivity
  obtain ⟨κ, hκ, hκ1⟩ := exists_between ((div_lt_one (by positivity)).2 (lt_add_one _) : x₁ < 1)
  have hκ0 : 0 < κ := hx₁0.trans hκ
  obtain ⟨x₂, hx₂, hx₂1⟩ := exists_between ((Real.sqrt_lt' one_pos).2 (by rwa [one_pow]) : √κ < 1)
  have hx₂0 : 0 < x₂ := (Real.sqrt_nonneg κ).trans_lt hx₂
  have hκx₂ : κ < x₂ ^ 2 := (Real.sqrt_lt' hx₂0).1 hx₂
  have h12 : x₁ < x₂ := by nlinarith
  have hb : β - 1 < (β - 1) / κ := (lt_div_iff₀ hκ0).2 (mul_lt_of_lt_one_right hβ' hκ1)
  -- the observations
  set m : ℝ≥0 → ℝ := fun v ↦ √((β - 1) / κ * (v * Real.log v)) with hm_def
  have hm : Tendsto m atTop atTop := Real.tendsto_sqrt_atTop.comp
    (((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_atTop₀ tendsto_log_coe).const_mul_atTop
      (by positivity))
  have hmb : Tendsto (fun v : ℝ≥0 ↦ m v ^ 2 / (v * Real.log v)) atTop (𝓝 ((β - 1) / κ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_log_coe.eventually_gt_atTop 0, eventually_gt_atTop 0] with v hlv hv
    have hv' : (0 : ℝ) < v := hv
    rw [hm_def, Real.sq_sqrt (by positivity)]
    field_simp
  -- the values of the calibration at `x₁ * m`, `x₂ * m` and `m`
  have h₁ := (tendsto_calibration_one (ι := ι) hp hm hmb hβ.le hπ hb hx₁0 (by
    have h : Fintype.card ι * (1 - x₁) ^ 2 + x₁ ^ 2 = x₁ := by rw [hx₁]; field_simp; ring
    rw [h, mul_div_left_comm]
    exact mul_lt_of_lt_one_right hβ' ((div_lt_one hκ0).2 hκ))).eventually_const_le hα1
  have h₂ := (tendsto_calibration_zero (ι := ι) hp hm hmb hβ.le hπ hb hx₂0 hx₂1 (by
    rw [mul_div_left_comm]
    exact lt_mul_of_one_lt_right hβ' ((one_lt_div hκ0).2 hκx₂))).eventually_lt_const hα0.bot_lt
  have h₃ := (tendsto_calibration_self (ι := ι) hp hm hmb hβ.le hπ hb).eventually_const_le hα1
  filter_upwards [h₁, h₂, h₃, hm.eventually_gt_atTop 0] with v hv₁ hv₂ hv₃ hv
  exact ⟨fun _ ↦ m v, fun h ↦ hv₂.not_ge (mem_extendedVilleSet_iff.1
    (h.out (mem_extendedVilleSet_iff.2 hv₁) (mem_extendedVilleSet_iff.2 hv₃)
      ⟨by gcongr, mul_le_of_le_one_left hv.le hx₂1.le⟩))⟩

/-- **Heavy-tailed priors of small scale do not give intervals** [EVR26, Note 65, Section 5]. Let
`π` be a finite measure that has on `(x₀, ∞)` the density `p`, regularly varying of index `-β` at
`∞`, with `β > 1`. Then for every level `α` with `0 < α < 1` and every nonempty finite index type of
the sample there is `τ₀ > 0` such that, for every variance `v` and every scale `0 < τ ≤ τ₀ * √v`,
some sample gives an extended Ville set of the Gaussian mean, for the prior `π.map (τ * ·)`, that is
not an interval. -/
theorem exists_forall_not_ordConnected_extendedVilleSet_gaussianPDF_map_const_mul [Nonempty ι]
    [IsFiniteMeasure π] (hβ : 1 < β) (hp : IsRegularlyVarying p (-β) atTop)
    (hπ : π.restrict (Ioi x₀) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀))
    (hα0 : α ≠ 0) (hα1 : α < 1) :
    ∃ τ₀ > 0, ∀ v : ℝ≥0, ∀ τ ∈ Ioc 0 (τ₀ * √v), ∃ y : ι → ℝ,
      ¬ (extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) (π.map (τ * ·)) α y).OrdConnected := by
  obtain ⟨V, hV⟩ := eventually_atTop.1
    ((eventually_exists_not_ordConnected_extendedVilleSet_gaussianPDF (ι := ι) hβ hp hπ hα0
      hα1).and (eventually_gt_atTop 0))
  have hV0 : (0 : ℝ) < V := (hV V le_rfl).2
  refine ⟨(√V)⁻¹, by positivity, fun v τ hτ ↦ ?_⟩
  have hτ0 : τ ≠ 0 := hτ.1.ne'
  -- by the change of scale, the prior is `π` and the variance `v / τ ^ 2`
  have hv' : v = .mk (τ ^ 2) (sq_nonneg _) * (v / .mk (τ ^ 2) (sq_nonneg _)) := by
    refine (mul_div_cancel₀ _ fun h ↦ pow_ne_zero 2 hτ0 ?_).symm
    simpa using congrArg NNReal.toReal h
  have hle : V ≤ v / .mk (τ ^ 2) (sq_nonneg _) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_mk, le_div_iff₀ (pow_pos hτ.1 2)]
    calc (V : ℝ) * τ ^ 2 ≤ V * ((√V)⁻¹ * √v) ^ 2 := by
          gcongr
          exacts [hτ.1.le, hτ.2]
      _ = (v : ℝ) := by
          simp only [mul_pow, inv_pow, Real.sq_sqrt hV0.le, Real.sq_sqrt v.coe_nonneg]
          field_simp
  obtain ⟨y, hy⟩ := (hV _ hle).1
  refine ⟨fun i ↦ τ * y i, ?_⟩
  rw [hv']
  rwa [ordConnected_extendedVilleSet_gaussianPDF_map_const_mul_iff hτ0]

end ProbabilityTheory
