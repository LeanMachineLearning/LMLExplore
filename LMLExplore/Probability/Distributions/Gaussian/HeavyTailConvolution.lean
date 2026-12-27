/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import LMLExplore.Probability.Distributions.Gaussian.Convolution

import LMLExplore.Analysis.Asymptotics.RegularVariation.UniformConvergence
import LMLExplore.Probability.Distributions.Gaussian.Real

/-!
# Convolution of a heavy-tailed law with a Gaussian law

Let `π` be a finite measure on `ℝ` that has on a half-line `(x₀, ∞)` a density `p`, regularly
varying of index `-β` at `∞`, with `β ≥ 1`. The density of `π ∗ 𝒩(0, w)` at a point `z` is then
equivalent to `p z`, as `z → ∞`, as long as the variance `w` is not too large: it is enough that
`c * w * log z ≤ z ^ 2` for a constant `c > 2 * (β - 1)`. In this range, an observation `z` of
variance `w` is explained by a parameter close to `z`, in the tail of `π`, and not by a large
deviation of the noise. Nothing is assumed on `π` outside of `(x₀, ∞)`, and `p` is not assumed to be
monotone.

For every variance, the density at `z` is at least the contribution of the parameters in `[-K, K]`,
which gives a lower bound by a multiple of a Gaussian density.

## Main statements

* `Asymptotics.IsRegularlyVarying.isEquivalent_gaussianConvPDFReal`: the equivalence, along any
  filter, for variances that depend on the index and are eventually not `0`.
* `ProbabilityTheory.measureReal_Icc_mul_gaussianPDFReal_le`: for every finite measure `π`, the
  density of `π ∗ 𝒩(0, v)` at `x` is at least the mass that `π` gives to `[-K, K]` times the density
  of `𝒩(0, v)` at `|x| + K`.

## Implementation notes

The integral over the parameter `θ` is split at `δ * z`, for a small `δ > 0`. The part `θ ≤ δ * z`
is at most a multiple of the density of `𝒩(δ * z, w)` at `z`, which is negligible with respect to
`p z`. The part `θ > δ * z`, divided by `p z`, is the integral of `p θ / p z` against `𝒩(z, w)`,
which tends to `1` by dominated convergence.

This file is adapted from `EValuesResearch/Results/ExtendedVille/HeavyTailsMarginal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- For a finite measure `π`, the density `gaussianConvPDFReal π v` at `x` is at least the mass that
`π` gives to `[-K, K]` times the density of `𝒩(0, v)` at `|x| + K`. -/
lemma measureReal_Icc_mul_gaussianPDFReal_le (π : Measure ℝ) [IsFiniteMeasure π] (v : ℝ≥0)
    (K x : ℝ) :
    π.real (Icc (-K) K) * gaussianPDFReal 0 v (|x| + K) ≤ gaussianConvPDFReal π v x := by
  rw [gaussianConvPDFReal_def, ← smul_eq_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (-K) K)
    (integrable_gaussianPDFReal_mean π v x) (.of_forall fun θ ↦ gaussianPDFReal_nonneg θ v x))
  refine setIntegral_ge_of_const_le measurableSet_Icc (measure_ne_top _ _) (fun θ hθ ↦ ?_)
    (integrable_gaussianPDFReal_mean π v x).integrableOn
  have h : |x - θ| ≤ |x| + K := (abs_sub _ _).trans (by gcongr; exact abs_le.2 hθ)
  simp only [gaussianPDFReal_def, sub_zero]
  rw [← sq_abs (x - θ)]
  gcongr

end ProbabilityTheory

namespace Asymptotics.IsRegularlyVarying

variable {ι : Type*} {l : Filter ι} {π : Measure ℝ} {p : ℝ → ℝ} {β δ c x₀ : ℝ} {w : ι → ℝ≥0}
  {z : ι → ℝ}

/-! ### The parameters far below the observation -/

/-- For `r ≥ 0` and `b > 0`, `√r * exp (-(b * r))` is at most `1 + 1 / b`. -/
private lemma sqrt_mul_exp_neg_mul_le {b r : ℝ} (hb : 0 < b) (hr : 0 ≤ r) :
    √r * Real.exp (-(b * r)) ≤ 1 + 1 / b := by
  have h1 : √r ≤ 1 + r := by nlinarith [Real.sq_sqrt hr, sq_nonneg (√r - 1)]
  have h2 : b * r * Real.exp (-(b * r)) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one _).trans (Real.exp_le_one_iff.2 (by norm_num))
  have h3 : Real.exp (-(b * r)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h4 : r * Real.exp (-(b * r)) ≤ 1 / b := by
    rw [le_div_iff₀ hb]
    linarith
  calc √r * Real.exp (-(b * r)) ≤ (1 + r) * Real.exp (-(b * r)) := by gcongr
    _ ≤ 1 + 1 / b := by linarith

/-- If `t > 0`, `v ≠ 0`, `c * v * log t ≤ t ^ 2` and `0 ≤ a < (1 - δ) ^ 2`, then the density at `t`
of the Gaussian law of mean `δ * t` and variance `v` is at most a multiple of
`t ^ (-(1 + a * c / 2))`. -/
private lemma gaussianPDFReal_mul_self_le {a t : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (ht : 0 < t)
    (hvt : c * v * Real.log t ≤ t ^ 2) (ha0 : 0 ≤ a) (ha : a < (1 - δ) ^ 2) :
    gaussianPDFReal (δ * t) v t ≤
      (1 + 1 / (((1 - δ) ^ 2 - a) / 2)) * t ^ (-(1 + a * c / 2)) := by
  have hv' : (0 : ℝ) < v := by positivity
  set b := ((1 - δ) ^ 2 - a) / 2 with hb
  have hb0 : 0 < b := half_pos (sub_pos.2 ha)
  -- in terms of `r = t² / v`, the density is `√r * exp (-(1 - δ)² r / 2) / t`, up to a factor
  set r := t ^ 2 / v with hr
  have hexp : Real.exp (-(a / 2 * r)) ≤ t ^ (-(a * c / 2)) := by
    have h1 : c * Real.log t ≤ r := by
      rw [hr, le_div_iff₀ hv']
      linarith
    rw [Real.rpow_def_of_pos ht, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left h1 ha0]
  have hpdf : gaussianPDFReal (δ * t) v t =
      (√(2 * Real.pi))⁻¹ * t⁻¹ * (√r * Real.exp (-(b * r))) * Real.exp (-(a / 2 * r)) := by
    have h1 : -(t - δ * t) ^ 2 / (2 * v) = -(b * r) + -(a / 2 * r) := by
      rw [hb, hr]
      field_simp
      ring
    have h2 : √r = t / √v := by rw [hr, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht.le]
    simp only [gaussianPDFReal_def]
    rw [h1, Real.exp_add, h2, Real.sqrt_mul (by positivity)]
    field_simp
  have hpi : (√(2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
  calc gaussianPDFReal (δ * t) v t
      ≤ 1 * t⁻¹ * (1 + 1 / b) * t ^ (-(a * c / 2)) := by
        rw [hpdf]
        gcongr
        exact sqrt_mul_exp_neg_mul_le hb0 (by positivity)
    _ = (1 + 1 / b) * t ^ (-(1 + a * c / 2)) := by
        rw [neg_add, Real.rpow_add ht, Real.rpow_neg_one]
        ring

/-- If `c * w * log z ≤ z ^ 2` and `2 * (β - 1) < (1 - δ) ^ 2 * c`, the density at `z` of the
Gaussian law of mean `δ * z` and variance `w` is negligible with respect to `p z`. -/
private lemma tendsto_gaussianPDFReal_mul_self_div (hp : IsRegularlyVarying p (-β) atTop)
    (hβ : 1 ≤ β) (hc : 0 < c) (hδ : 2 * (β - 1) < (1 - δ) ^ 2 * c) (hz : Tendsto z l atTop)
    (hw : ∀ᶠ i in l, w i ≠ 0) (hwz : ∀ᶠ i in l, c * w i * Real.log (z i) ≤ z i ^ 2) :
    Tendsto (fun i ↦ gaussianPDFReal (δ * z i) (w i) (z i) / p (z i)) l (𝓝 0) := by
  obtain ⟨a, ha, haδ⟩ := exists_between ((div_lt_iff₀ hc).2 hδ)
  have ha0 : 0 ≤ a := (div_nonneg (by linarith) hc.le).trans ha.le
  rw [div_lt_iff₀ hc] at ha
  -- the bound of the density, divided by `p`, is regularly varying of negative index
  have h0 : Tendsto (fun i ↦ (1 + 1 / (((1 - δ) ^ 2 - a) / 2)) *
      (p (z i) / z i ^ (-(1 + a * c / 2)))⁻¹) l (𝓝 0) := by
    have h := (hp.div (isRegularlyVarying_rpow (-(1 + a * c / 2)) (eventually_gt_atTop 0))
      ).tendsto_atTop (by linarith)
    simpa using ((tendsto_inv_atTop_zero.comp h).comp hz).const_mul _
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [hz.eventually hp.eventually_pos] with i hi
    exact div_nonneg (gaussianPDFReal_nonneg _ _ _) hi.le
  · filter_upwards [hz.eventually hp.eventually_pos, hz.eventually_gt_atTop 0, hw, hwz]
      with i hpi hzi hwi hi
    rw [inv_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (gaussianPDFReal_mul_self_le hwi hzi hi ha0 haδ) hpi.le

/-- The part `θ ≤ δ * z` of the integral that gives the density of `π ∗ 𝒩(0, w)` at `z` is
negligible with respect to `p z`. -/
private lemma tendsto_setIntegral_Iic_div [IsFiniteMeasure π]
    (hp : IsRegularlyVarying p (-β) atTop) (hβ : 1 ≤ β) (hc : 0 < c) (hδ1 : δ ≤ 1)
    (hδ : 2 * (β - 1) < (1 - δ) ^ 2 * c) (hz : Tendsto z l atTop) (hw : ∀ᶠ i in l, w i ≠ 0)
    (hwz : ∀ᶠ i in l, c * w i * Real.log (z i) ≤ z i ^ 2) :
    Tendsto (fun i ↦ (∫ θ in Iic (δ * z i), gaussianPDFReal θ (w i) (z i) ∂π) / p (z i)) l
      (𝓝 0) := by
  have h := (tendsto_gaussianPDFReal_mul_self_div hp hβ hc hδ hz hw hwz).const_mul (π.real univ)
  rw [mul_zero] at h
  have hpz := hz.eventually hp.eventually_pos
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hpz] with i hi
    exact div_nonneg (integral_nonneg fun θ ↦ gaussianPDFReal_nonneg _ _ _) hi.le
  filter_upwards [hpz, hz.eventually_ge_atTop 0] with i hi hzi
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hi.le
  calc ∫ θ in Iic (δ * z i), gaussianPDFReal θ (w i) (z i) ∂π
      ≤ ∫ _ in Iic (δ * z i), gaussianPDFReal (δ * z i) (w i) (z i) ∂π := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal_mean π _ _).integrableOn
          (integrable_const _).integrableOn measurableSet_Iic fun θ hθ ↦ ?_
        have h1 : 0 ≤ z i - δ * z i := sub_nonneg.2 (mul_le_of_le_one_left hzi hδ1)
        simp only [gaussianPDFReal_def]
        gcongr
        exact hθ
    _ ≤ π.real univ * gaussianPDFReal (δ * z i) (w i) (z i) := by
        rw [setIntegral_const, smul_eq_mul]
        gcongr
        exacts [gaussianPDFReal_nonneg _ _ _, measure_ne_top _ _, subset_univ _]

/-! ### The parameters in the tail -/

/-- The integral of `p θ / p z` over `θ > δ * z`, against the Gaussian law of mean `z` and variance
`w`, tends to `1` if `√w / z` tends to `0`. -/
private lemma tendsto_integral_indicator_gaussianReal_div [l.IsCountablyGenerated]
    (hp : IsRegularlyVarying p (-β) atTop) (hβ : 0 < β) (hz : Tendsto z l atTop)
    (hwz : Tendsto (fun i ↦ √(w i) / z i) l (𝓝 0)) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun i ↦ (∫ θ, (Ioi (δ * z i)).indicator p θ ∂gaussianReal (z i) (w i)) / p (z i)) l
      (𝓝 1) := by
  -- the variable is `√w * u + z` for a standard Gaussian variable `u`
  have hmap (i : ι) : gaussianReal (z i) (w i) =
      (gaussianReal 0 1).map fun u ↦ √(w i) * u + z i := by
    have h := Measure.map_map (μ := gaussianReal 0 1) (measurable_add_const (z i))
      (measurable_const_mul √(w i))
    simp only [gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add,
      mul_one] at h
    refine Eq.trans ?_ h
    congr 1
    ext
    simp
  have hmeas (i : ι) : Measurable fun θ ↦ (Ioi (δ * z i)).indicator p θ / p (z i) :=
    (hp.measurable.indicator measurableSet_Ioi).div_const _
  simp_rw [← integral_div, hmap, fun i ↦ integral_map (μ := gaussianReal 0 1)
    (φ := fun u ↦ √(w i) * u + z i) (by fun_prop) (hmeas i).aestronglyMeasurable]
  obtain ⟨M, hM⟩ := hp.exists_eventually_forall_div_le (neg_neg_of_pos hβ) hδ0
  rw [show (1 : ℝ) = ∫ _, 1 ∂gaussianReal 0 1 by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max M 0)
    (.of_forall fun i ↦ ((hmeas i).comp (by fun_prop)).aestronglyMeasurable) ?_
    (integrable_const _) (.of_forall fun u ↦ ?_)
  · filter_upwards [hz.eventually hM, hz.eventually hp.eventually_pos,
      (hz.const_mul_atTop hδ0).eventually (eventually_forall_ge_atTop.2 hp.eventually_pos)]
      with i hMi hpi hpi'
    refine .of_forall fun u ↦ ?_
    rw [indicator_apply]
    split_ifs with h
    · rw [Real.norm_of_nonneg (div_nonneg (hpi' _ (mem_Ioi.1 h).le).le hpi.le)]
      exact le_max_of_le_left (hMi _ (mem_Ioi.1 h).le)
    · simp
  · have ht : Tendsto (fun i ↦ (√(w i) * u + z i) / z i) l (𝓝 1) := by
      have h := (hwz.mul_const u).add_const 1
      rw [zero_mul, zero_add] at h
      refine h.congr' ?_
      filter_upwards [hz.eventually_gt_atTop 0] with i hi
      field_simp
    have h := hp.tendsto_comp_div hz one_pos ht
    rw [Real.one_rpow] at h
    refine h.congr' ?_
    filter_upwards [hz.eventually_gt_atTop 0, ht.eventually_const_lt hδ1] with i hi hui
    rw [indicator_of_mem (mem_Ioi.2 ((lt_div_iff₀ hi).1 hui))]

/-- If `c * w * log z ≤ z ^ 2` with `c > 0` and `z → ∞`, then `√w / z` tends to `0`. -/
private lemma tendsto_sqrt_div (hc : 0 < c) (hz : Tendsto z l atTop)
    (hwz : ∀ᶠ i in l, c * w i * Real.log (z i) ≤ z i ^ 2) :
    Tendsto (fun i ↦ √(w i) / z i) l (𝓝 0) := by
  have h := ((Real.tendsto_log_atTop.comp hz).const_mul_atTop hc).inv_tendsto_atTop.sqrt
  rw [Real.sqrt_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hz.eventually_ge_atTop 0] with i hi
    positivity
  · filter_upwards [hz.eventually_gt_atTop 1, hwz] with i hi hi'
    have hz0 := one_pos.trans hi
    have hlog := Real.log_pos hi
    refine Real.le_sqrt_of_sq_le ?_
    simp only [Pi.inv_apply, Function.comp_apply]
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg _), ← one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- If `π` has the density `p` on `(x₀, ∞)`, with `p` nonnegative on `(t, ∞)` and `x₀ ≤ t`, then the
integral over `θ > t` of the density at `s` of `𝒩(θ, v)` is the integral of `p` over `(t, ∞)`
against `𝒩(s, v)`. -/
private lemma setIntegral_Ioi_gaussianPDFReal_eq {v : ℝ≥0} {t : ℝ} (hp : Measurable p)
    (hπ : π.restrict (Ioi x₀) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀))
    (hv : v ≠ 0) (ht : x₀ ≤ t) (hpt : ∀ x, t < x → 0 ≤ p x) (s : ℝ) :
    ∫ θ in Ioi t, gaussianPDFReal θ v s ∂π = ∫ θ, (Ioi t).indicator p θ ∂gaussianReal s v := by
  have h1 : π.restrict (Ioi t) =
      (volume.restrict (Ioi t)).withDensity fun x ↦ ENNReal.ofReal (p x) := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ.restrict (Ioi t)) hπ
    simpa only [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left ht,
      restrict_withDensity measurableSet_Ioi] using h
  rw [h1, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ ↦
    ENNReal.ofReal_lt_top), integral_gaussianReal_eq_integral_smul hv,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  by_cases hθ : θ ∈ Ioi t
  · simp [hθ, ENNReal.toReal_ofReal (hpt θ hθ), LMLExplore.gaussianPDFReal_comm s, mul_comm]
  · simp [hθ]

/-! ### The equivalence -/

/-- The equivalence of the main theorem, along a countably generated filter. -/
private lemma isEquivalent_gaussianConvPDFReal_aux [l.IsCountablyGenerated] [IsFiniteMeasure π]
    (hp : IsRegularlyVarying p (-β) atTop) (hβ : 1 ≤ β)
    (hπ : π.restrict (Ioi x₀) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀))
    (hc : 2 * (β - 1) < c) (hz : Tendsto z l atTop) (hw : ∀ᶠ i in l, w i ≠ 0)
    (hwz : ∀ᶠ i in l, c * w i * Real.log (z i) ≤ z i ^ 2) :
    (fun i ↦ gaussianConvPDFReal π (w i) (z i)) ~[l] fun i ↦ p (z i) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ, 2 * (β - 1) < (1 - δ) ^ 2 * c ∧ 0 < δ ∧ δ < 1 := by
    have h1 : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ 2 * c) 0 := by fun_prop
    have h2 : 2 * (β - 1) < (fun δ : ℝ ↦ (1 - δ) ^ 2 * c) 0 := by simpa using hc
    exact (((h1.eventually_const_lt h2).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT one_pos)).exists
  refine (isEquivalent_iff_tendsto_one
    ((hz.eventually hp.eventually_pos).mono fun _ h ↦ h.ne')).2 ?_
  have h := (tendsto_setIntegral_Iic_div (π := π) hp hβ hc0 hδ1.le hδ hz hw hwz).add
    (tendsto_integral_indicator_gaussianReal_div hp (by linarith) hz
      (tendsto_sqrt_div hc0 hz hwz) hδ0 hδ1)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hw, (hz.const_mul_atTop hδ0).eventually_ge_atTop x₀,
    (hz.const_mul_atTop hδ0).eventually (eventually_forall_ge_atTop.2 hp.eventually_pos)]
    with i hi hix hip
  rw [Pi.div_apply, gaussianConvPDFReal_def,
    ← integral_add_compl measurableSet_Iic (integrable_gaussianPDFReal_mean π _ _)]
  rw [compl_Iic, add_div,
    setIntegral_Ioi_gaussianPDFReal_eq hp.measurable hπ hi hix fun x hx ↦ (hip x hx.le).le]

/-- **The convolution of a heavy-tailed law with a Gaussian law.** Let `π` be a finite measure on
`ℝ` that has on `(x₀, ∞)` the density `p`, regularly varying of index `-β` at `∞`, with `β ≥ 1`. If
`z → ∞` along a filter and `w ≠ 0` is a variance such that `c * w * log z ≤ z ^ 2`, eventually and
for a constant `c > 2 * (β - 1)`, then the density `gaussianConvPDFReal π w z` of `π ∗ 𝒩(0, w)` at
`z` is equivalent to `p z`. -/
theorem isEquivalent_gaussianConvPDFReal [IsFiniteMeasure π]
    (hp : IsRegularlyVarying p (-β) atTop) (hβ : 1 ≤ β)
    (hπ : π.restrict (Ioi x₀) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (p x)).restrict (Ioi x₀))
    (hc : 2 * (β - 1) < c) (hz : Tendsto z l atTop) (hw : ∀ᶠ i in l, w i ≠ 0)
    (hwz : ∀ᶠ i in l, c * w i * Real.log (z i) ≤ z i ^ 2) :
    (fun i ↦ gaussianConvPDFReal π (w i) (z i)) ~[l] fun i ↦ p (z i) := by
  -- the largest filter on the pairs `(w, z)` for which the assumptions hold is countably generated
  let L : Filter (ℝ≥0 × ℝ) :=
    comap Prod.snd atTop ⊓ 𝓟 {q | q.1 ≠ 0 ∧ c * q.1 * Real.log q.2 ≤ q.2 ^ 2}
  have hL : ∀ᶠ q in L, q.1 ≠ 0 ∧ c * q.1 * Real.log q.2 ≤ q.2 ^ 2 :=
    mem_inf_of_right (mem_principal_self _)
  exact (isEquivalent_gaussianConvPDFReal_aux hp hβ hπ hc (tendsto_comap.mono_left inf_le_left)
    (hL.mono fun _ h ↦ h.1) (hL.mono fun _ h ↦ h.2)).comp_tendsto (k := fun i ↦ (w i, z i))
      (tendsto_inf.2 ⟨tendsto_comap_iff.2 hz, tendsto_principal.2 (hw.and hwz)⟩)

end Asymptotics.IsRegularlyVarying
