/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import LMLExplore.Analysis.Asymptotics.RegularVariation.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The representation theorem for regularly varying functions

A measurable function `f` is regularly varying of index `ρ` at `∞` if and only if, for some `a > 0`,
`f x = c x * x ^ ρ * exp (∫ u in a..x, ε u / u)` for all large `x`, where `c` has a positive limit
at `∞` and `ε` tends to `0`. The same formula holds at `0⁺`, for all small `x > 0`.

## Main statements

* `Asymptotics.IsRegularlyVarying.exists_eq_mul_exp_integral`,
  `Asymptotics.IsRegularlyVarying.exists_eq_mul_exp_integral_nhdsGT_zero`: a regularly varying
  function has the representation, at `∞` and at `0⁺`.
* `Asymptotics.isRegularlyVarying_of_eventually_eq_mul_exp_integral`: a measurable function with the
  representation is regularly varying, along a filter of positive reals such as `atTop` or
  `𝓝[>] 0`.
* `Asymptotics.eventually_exists_eq_add_integral_of_tendsto_add_sub`: the representation theorem in
  additive form, for a measurable function `h` whose increments `h (x + u) - h x` tend to `ρ * u`.

## Implementation notes

The additive form is applied to `h x = log (f (exp x))`, whose increments `h (x + u) - h x` tend to
`ρ * u`. The increments of `k x = h x - ρ * x` tend to `0`. With `e t = k (t + 1) - k t`, the
difference `k x - ∫ t in X..x, e t` is, up to a constant, the integral of `k x - k t` over
`t ∈ [x, x + 1]`, which tends to `0` by the uniform convergence theorem. The representation of `f`
is that of `h` after the change of variables `t = log u`.

At `0⁺`, the integral from `a` to `x < a` is oriented: it is `-∫ u in x..a, ε u / u`.

## References

* [BGT87] N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular variation*, Cambridge University
  Press, 1987.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Asymptotics

variable {f h k : ℝ → ℝ} {ρ : ℝ}

/-! ### Functions with the representation are regularly varying -/

/-- If `ε` tends to `0` along a filter `l` of positive reals that is compatible with the intervals
(`TendstoIxxClass Icc l l`, as for `atTop` and `𝓝[>] 0`), then the integral of `ε u / u` from `x` to
`t * x` tends to `0` along `l`, for every `t > 0` such that `x ↦ t * x` preserves `l`. -/
lemma tendsto_integral_div_const_mul {l : Filter ℝ} [TendstoIxxClass Icc l l] {ε : ℝ → ℝ}
    (hl0 : ∀ᶠ x in l, 0 < x) (hε : Tendsto ε l (𝓝 0)) {t : ℝ} (ht : 0 < t)
    (hlt : Tendsto (fun x ↦ t * x) l l) :
    Tendsto (fun x ↦ ∫ u in x..(t * x), ε u / u) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hη' : 0 < η / (|Real.log t| + 1) := by positivity
  have h1 := (tendsto_id.uIcc hlt).eventually <| eventually_smallSets_forall.2 <|
    hl0.and (hε.abs.eventually_lt_const (abs_zero.trans_lt hη'))
  filter_upwards [h1, hl0] with x hx hx0
  simp only [id_eq] at hx
  have h0 : 0 ∉ uIcc x (t * x) := fun h ↦ (hx 0 h).1.false
  have h2 : ‖∫ u in x..(t * x), ε u / u‖ ≤
      |∫ u in x..(t * x), η / (|Real.log t| + 1) * u⁻¹| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
      ((intervalIntegrable_inv_iff.2 (.inr h0)).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    obtain ⟨hu0, hu'⟩ := hx u (uIoc_subset_uIcc hu)
    rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hu0.le, div_eq_mul_inv]
    gcongr
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 (mul_pos ht hx0),
    mul_div_cancel_right₀ t hx0.ne', abs_mul, abs_of_pos hη'] at h2
  rw [dist_zero_right]
  refine h2.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith

/-- **Representation theorem**, converse half: if a measurable function `f` is eventually equal to
`c x * x ^ ρ * exp (∫ u in a..x, ε u / u)` along `l`, where `c` tends to `c₀ > 0` and `ε` to `0`,
and the integrals exist, then `f` is regularly varying of index `ρ` along `l`. The filter `l` is
`atTop`, `𝓝[>] 0`, or another filter of positive reals, compatible with the intervals, that the maps
`x ↦ t * x`, `t > 0`, preserve. For `ρ = 0` and `atTop`, it is one direction of
[BGT87, Theorem 1.3.1]. -/
theorem isRegularlyVarying_of_eventually_eq_mul_exp_integral {l : Filter ℝ}
    [TendstoIxxClass Icc l l] (hl0 : ∀ᶠ x in l, 0 < x)
    (hl : ∀ t : ℝ, 0 < t → Tendsto (fun x ↦ t * x) l l)
    (hf : Measurable f) {a c₀ : ℝ} {c ε : ℝ → ℝ} (hc₀ : 0 < c₀) (hc : Tendsto c l (𝓝 c₀))
    (hε : Tendsto ε l (𝓝 0)) (hint : ∀ᶠ x in l, IntervalIntegrable (fun u ↦ ε u / u) volume a x)
    (hfc : ∀ᶠ x in l, f x = c x * x ^ ρ * Real.exp (∫ u in a..x, ε u / u)) :
    IsRegularlyVarying f ρ l := by
  have hc0 : ∀ᶠ x in l, 0 < c x := hc.eventually_const_lt hc₀
  refine ⟨hf, ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hl0, hc0, hfc] with x hx hcx hfx
    rw [hfx]
    positivity
  · have h1 := (((hc.comp (hl t ht)).div hc hc₀.ne').mul_const (t ^ ρ)).mul
      (tendsto_integral_div_const_mul hl0 hε ht (hl t ht)).rexp
    rw [div_self hc₀.ne', one_mul, Real.exp_zero, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hl0, hc0, hfc, hint, (hl t ht).eventually hfc, (hl t ht).eventually hint]
      with x hx hcx hfx hix hftx hitx
    rw [hfx, hftx, ← intervalIntegral.integral_interval_sub_left hitx hix, Real.exp_sub,
      Real.mul_rpow ht.le hx.le]
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp

/-! ### Regularly varying functions have the representation -/

/-- If the increments `k (x + u) - k x` tend to `0` as `x → ∞`, for every `u`, and `k` is integrable
on the bounded intervals of `[X, ∞)`, then the difference between `k x` and the integral from `X` to
`x` of `t ↦ k (t + 1) - k t` has a finite limit as `x → ∞`. -/
private lemma tendsto_sub_integral_add_one_sub (hk : Measurable k)
    (hlim : ∀ u, Tendsto (fun x ↦ k (x + u) - k x) atTop (𝓝 0)) {X : ℝ}
    (hkint : ∀ a b, X ≤ a → X ≤ b → IntervalIntegrable k volume a b) :
    Tendsto (fun x ↦ k x - ∫ t in X..x, (k (t + 1) - k t)) atTop (𝓝 (∫ t in X..(X + 1), k t)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hunif := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_add_sub (ρ := 0) hk
    (by simpa using hlim) (Metric.isBounded_Icc 0 1)) (η / 2) (half_pos hη)
  filter_upwards [eventually_ge_atTop X, hunif] with x hx hxu
  have hkx : IntervalIntegrable k volume x (x + 1) := hkint _ _ hx (by linarith)
  have h1 : ∫ t in X..x, (k (t + 1) - k t) =
      (∫ t in x..(x + 1), k t) - ∫ t in X..(X + 1), k t := by
    have h2 : IntervalIntegrable (fun t ↦ k (t + 1)) volume X x :=
      (IntervalIntegrable.comp_add_right_iff).2 (hkint _ _ (by linarith) (by linarith))
    rw [← intervalIntegral.integral_interval_sub_interval_comm'
      (hkint _ _ (by linarith) (by linarith)) (hkint X x le_rfl hx)
      (hkint _ _ (by linarith) le_rfl), ← intervalIntegral.integral_comp_add_right,
      ← intervalIntegral.integral_sub h2 (hkint X x le_rfl hx)]
  have h2 : k x - (∫ t in X..x, (k (t + 1) - k t)) - ∫ t in X..(X + 1), k t =
      ∫ t in x..(x + 1), (k x - k t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hkx, h1,
      intervalIntegral.integral_const, add_sub_cancel_left, one_smul]
    ring
  rw [Real.dist_eq, h2, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η / 2) fun t ht ↦ ?_).trans_lt
    (by simpa using hη)
  rw [uIoc_of_le (by linarith)] at ht
  have h3 := hxu (t - x) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [zero_mul, dist_zero_left, add_sub_cancel] at h3
  rw [norm_sub_rev]
  exact h3.le

/-- **Representation theorem, additive form**: if `h` is measurable and `h (x + u) - h x` tends to
`ρ * u` as `x → ∞`, for every `u`, then for every large `X`,
`h x = d x + ρ * x + ∫ t in X..x, e t` for all `x`, with a measurable function `d` that has a finite
limit at `∞`, and a measurable function `e` with values in `[-1, 1]` and limit `0` at `∞`. -/
theorem eventually_exists_eq_add_integral_of_tendsto_add_sub (hh : Measurable h)
    (hlim : ∀ u, Tendsto (fun x ↦ h (x + u) - h x) atTop (𝓝 (ρ * u))) :
    ∀ᶠ X in atTop, ∃ C : ℝ, ∃ d e : ℝ → ℝ, Measurable d ∧ Measurable e ∧ (∀ t, |e t| ≤ 1) ∧
      Tendsto d atTop (𝓝 C) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ x, h x = d x + ρ * x + ∫ t in X..x, e t := by
  let k : ℝ → ℝ := fun x ↦ h x - ρ * x
  have hk : Measurable k := by fun_prop
  have hklim (u : ℝ) : Tendsto (fun x ↦ k (x + u) - k x) atTop (𝓝 0) := by
    refine ((hlim u).sub_const (ρ * u)).congr' (.of_forall fun x ↦ ?_) |>.trans_eq (by simp)
    simp only [k]
    ring
  have hkint := eventually_intervalIntegrable_of_tendsto_add_sub (ρ := 0) hk (by simpa using hklim)
  rw [prod_atTop_atTop_eq] at hkint
  obtain ⟨X₁, hX₁⟩ := eventually_atTop_prod_self.1 hkint
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.1 <|
    (hklim 1).abs.eventually_le_const (abs_zero.trans_lt one_pos)
  filter_upwards [eventually_ge_atTop X₁, eventually_ge_atTop X₂] with X hXX₁ hXX₂
  let e : ℝ → ℝ := (Ici X).indicator fun t ↦ k (t + 1) - k t
  have he : Measurable e := Measurable.indicator (by fun_prop) measurableSet_Ici
  have he_of_ge {t : ℝ} (ht : X ≤ t) : e t = k (t + 1) - k t := indicator_of_mem (mem_Ici.2 ht) _
  have he1 (t : ℝ) : |e t| ≤ 1 := by
    by_cases ht : t ∈ Ici X
    · simpa [e, ht] using hX₂ t (hXX₂.trans ht)
    · simp [e, ht]
  have heint (a b : ℝ) : IntervalIntegrable e volume a b :=
    intervalIntegrable_const.mono_fun' he.aestronglyMeasurable (.of_forall he1)
  refine ⟨∫ t in X..(X + 1), k t, fun x ↦ k x - ∫ t in X..x, e t, e,
    hk.sub (intervalIntegral.continuous_primitive heint X).measurable, he, he1, ?_, ?_,
    fun x ↦ by simp only [k]; ring⟩
  · refine (tendsto_sub_integral_add_one_sub hk hklim fun a b ha hb ↦
      hX₁ a b (hXX₁.trans ha) (hXX₁.trans hb)).congr' ?_
    filter_upwards [eventually_ge_atTop X] with x hx
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    exact (he_of_ge ht.1).symm
  · refine (hklim 1).congr' ?_
    filter_upwards [eventually_ge_atTop X] with t ht using (he_of_ge ht).symm

namespace IsRegularlyVarying

/-- **Representation theorem**, at `∞`: if `f` is regularly varying of index `ρ` at `∞`, then
`f x = c x * x ^ ρ * exp (∫ u in a..x, ε u / u)` for all `x ≥ a`, for some `a > 0` and measurable
functions `c` and `ε`, where `c` has a positive limit at `∞`, and `ε` has values in `[-1, 1]` and
tends to `0` at `∞`. For `ρ = 0`, it is one direction of [BGT87, Theorem 1.3.1]. -/
theorem exists_eq_mul_exp_integral (hf : IsRegularlyVarying f ρ atTop) :
    ∃ a c₀ : ℝ, ∃ c ε : ℝ → ℝ, 0 < a ∧ 0 < c₀ ∧ Measurable c ∧ Measurable ε ∧
      (∀ u, |ε u| ≤ 1) ∧ Tendsto c atTop (𝓝 c₀) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ x ≥ a, f x = c x * x ^ ρ * Real.exp (∫ u in a..x, ε u / u) := by
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually hf.eventually_pos)
  obtain ⟨X, ⟨C, d, e, hd, he, he1, hdlim, helim, hde⟩, hX⟩ :=
    ((eventually_exists_eq_add_integral_of_tendsto_add_sub
      (hf.measurable.comp Real.measurable_exp).log hf.tendsto_log_exp_add_sub).and
        (eventually_ge_atTop X₁)).exists
  refine ⟨Real.exp X, Real.exp C, fun x ↦ Real.exp (d (Real.log x)), fun u ↦ e (Real.log u),
    Real.exp_pos X, Real.exp_pos C, (hd.comp Real.measurable_log).exp,
    he.comp Real.measurable_log, fun u ↦ he1 _, (hdlim.comp Real.tendsto_log_atTop).rexp,
    helim.comp Real.tendsto_log_atTop, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := (Real.exp_pos X).trans_le hx
  have hfx : 0 < f x := by
    simpa [Real.exp_log hx0] using
      hX₁ (Real.log x) (hX.trans ((Real.le_log_iff_exp_le hx0).2 hx))
  -- the change of variables `t = log u`
  have hsub : ∫ u in Real.exp X..x, e (Real.log u) / u = ∫ t in X..Real.log x, e t := by
    have hpos : ∀ u ∈ uIcc (Real.exp X) x, 0 < u := fun u hu ↦
      (lt_min (Real.exp_pos X) hx0).trans_le hu.1
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := e)
      (Real.continuousOn_log.mono fun u hu ↦ (hpos u hu).ne')
      (fun u hu ↦ Real.hasDerivAt_log (hpos u (Ioo_subset_Icc_self hu)).ne')
      (fun u hu ↦ (inv_pos.2 (hpos u (Ioo_subset_Icc_self hu))).le)
    simpa only [Real.log_exp, div_eq_mul_inv, Function.comp_apply] using h
  have h1 := hde (Real.log x)
  simp only [Function.comp_apply, Real.exp_log hx0] at h1
  rw [hsub, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, ← Real.exp_log hfx, h1]
  ring_nf

/-- **Representation theorem**, at `0⁺`: if `f` is regularly varying of index `ρ` at `0⁺`, then
`f x = c x * x ^ ρ * exp (∫ u in a..x, ε u / u)` for all `x ∈ (0, a]`, for some `a > 0` and some
measurable functions `c` and `ε`, where `c` has a positive limit at `0⁺`, and `ε` has values in
`[-1, 1]` and tends to `0` at `0⁺`. -/
theorem exists_eq_mul_exp_integral_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) :
    ∃ a c₀ : ℝ, ∃ c ε : ℝ → ℝ, 0 < a ∧ 0 < c₀ ∧ Measurable c ∧ Measurable ε ∧
      (∀ u, |ε u| ≤ 1) ∧ Tendsto c (𝓝[>] 0) (𝓝 c₀) ∧ Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ x ∈ Ioc 0 a, f x = c x * x ^ ρ * Real.exp (∫ u in a..x, ε u / u) := by
  obtain ⟨a, c₀, c, ε, ha, hc₀, hcm, hεm, hεM, hc, hε, hfc⟩ :=
    (isRegularlyVarying_comp_inv_atTop_iff.2 hf).exists_eq_mul_exp_integral
  refine ⟨a⁻¹, c₀, fun x ↦ c x⁻¹, fun x ↦ -ε x⁻¹, inv_pos.2 ha, hc₀, by fun_prop, by fun_prop,
    fun u ↦ (abs_neg _).trans_le (hεM _), hc.comp tendsto_inv_nhdsGT_zero,
    by simpa using (hε.comp tendsto_inv_nhdsGT_zero).neg, fun x hx ↦ ?_⟩
  -- the change of variables `v = u⁻¹`
  have hsub : ∫ u in a⁻¹..x, -ε u⁻¹ / u = ∫ v in a..x⁻¹, ε v / v := by
    have hpos : ∀ u ∈ uIcc a⁻¹ x, 0 < u := fun u hu ↦
      (lt_min (inv_pos.2 ha) hx.1).trans_le hu.1
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := fun v ↦ ε v / v)
      (continuousOn_inv₀.mono fun u hu ↦ (hpos u hu).ne')
      (fun u hu ↦ hasDerivAt_inv (hpos u (Ioo_subset_Icc_self hu)).ne')
      (fun u _ ↦ neg_nonpos.2 (inv_nonneg.2 (sq_nonneg u)))
    rw [inv_inv] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have := (hpos u hu).ne'
    simp only [Function.comp_apply]
    field_simp
  have h1 := hfc x⁻¹ ((le_inv_comm₀ hx.1 ha).1 hx.2)
  rw [inv_inv, Real.inv_rpow hx.1.le, Real.rpow_neg hx.1.le, inv_inv] at h1
  rw [h1, hsub]

end IsRegularlyVarying

end Asymptotics
