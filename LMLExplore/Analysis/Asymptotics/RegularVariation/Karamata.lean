/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import LMLExplore.Analysis.Asymptotics.RegularVariation.UniformConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Karamata's theorem for the integrals of a regularly varying function

Let `f` be regularly varying of index `ρ` at `∞` or at `0⁺`. The integral of `f` between `x` and one
of the ends `0` and `∞` of the half-line behaves as if `f` were a power: it is equivalent to
`x * f x / |ρ + 1|` as `x` tends to the point where `f` is regularly varying. The end is the one at
which a power of exponent `ρ` is integrable, that is, `0` for `ρ > -1` and `∞` for `ρ < -1`. When
this end is not the point where `f` is regularly varying, it is replaced by a fixed point `a`. This
is the direct half of Karamata's theorem [BGT87, Theorem 1.5.11], without the case `ρ = -1`. The
proof is by dominated convergence, after the change of variables `y = s * x`: Potter's bounds
dominate the ratios `f (s * x) / f x` by integrable powers of `s`.

For the integrals of `y ^ p * f y`, apply the statements to the product, which is regularly varying
of index `p + ρ` (`Asymptotics.isRegularlyVarying_rpow`, `Asymptotics.IsRegularlyVarying.mul`).

If `f` is the density of a measure with respect to the Lebesgue measure, these integrals are the
masses of `(x, ∞)`, `(0, x]` and `[-x, x]`.

## Main statements

In the namespace `Asymptotics.IsRegularlyVarying`:

* `tendsto_atTop`, `tendsto_nhdsGT_zero_atTop`: a regularly varying function of index `ρ` tends to
  `∞` at `∞` if `ρ > 0`, and at `0⁺` if `ρ < 0`.
* `isEquivalent_integral_Ioi`: **Karamata's theorem** for `∫_x^∞ f`, for `ρ < -1` at `∞`. The
  function is integrable on `(x, ∞)` for all large `x` (`eventually_integrableOn_Ioi`).
* `isEquivalent_intervalIntegral_atTop`: **Karamata's theorem** for `∫_a^x f`, for `ρ > -1` at `∞`.
* `isEquivalent_integral_Ioc_nhdsGT_zero`: **Karamata's theorem** for `∫_0^x f`, for `ρ > -1` at
  `0⁺`. The function is integrable on `(0, x]` for all small `x`
  (`eventually_integrableOn_Ioc_nhdsGT_zero`).
* `isEquivalent_intervalIntegral_nhdsGT_zero`: **Karamata's theorem** for `∫_x^a f`, for `ρ < -1` at
  `0⁺`.
* `isEquivalent_measureReal_Ioi`, `isEquivalent_measureReal_Ioc_nhdsGT_zero`,
  `isEquivalent_measureReal_Icc_neg`: the masses of `(x, ∞)`, of `(0, x]` and of `[-x, x]` for the
  measure of density `f`.

In the namespace `Asymptotics`:

* `isEquivalent_measureReal_Icc_of_isEquivalent_abs_rpow`: if a measure has a density equivalent to
  `c * |x| ^ p` at `0`, for `c > 0` and `p > -1`, then the mass of `[-x, x]` is equivalent to
  `2 * c * x ^ (p + 1) / (p + 1)` as `x → 0⁺`.

## Implementation notes

`isEquivalent_measureReal_Icc_of_isEquivalent_abs_rpow` is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation/Density.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the density is integrable.

## References

* [BGT87] N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular variation*, Cambridge University
  Press, 1987.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Asymptotics

variable {f F : ℝ → ℝ} {ρ δ : ℝ} {l : Filter ℝ}

namespace IsRegularlyVarying

/-! ### Limits -/

/-- A regularly varying function of positive index at `∞` tends to `∞` at `∞`. -/
lemma tendsto_atTop (hf : IsRegularlyVarying f ρ atTop) (hρ : 0 < ρ) : Tendsto f atTop atTop := by
  have h : Tendsto (fun x ↦ Real.log (f x)) atTop atTop := by
    refine (hf.tendsto_log_div_log.pos_mul_atTop hρ Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_mul_cancel₀ _ (Real.log_pos hx).ne'
  refine (Real.tendsto_exp_atTop.comp h).congr' ?_
  filter_upwards [hf.eventually_pos] with x hx using Real.exp_log hx

/-- A regularly varying function of negative index at `0⁺` tends to `∞` at `0⁺`. -/
lemma tendsto_nhdsGT_zero_atTop (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) (hρ : ρ < 0) :
    Tendsto f (𝓝[>] 0) atTop := by
  have h := ((isRegularlyVarying_comp_inv_atTop_iff.2 hf).tendsto_atTop (neg_pos.2 hρ)).comp
    tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def, inv_inv] using h

/-! ### Restriction to a neighborhood of the limit point -/

/-- Potter's bounds for a function `f` that is regularly varying at `∞`, restricted to a half-line
`[X, ∞)`: they hold for all the ratios `F (s * x) / F x` with `s > 0` and `x ≥ X`. -/
private lemma exists_indicator_Ici (hf : IsRegularlyVarying f ρ atTop) (hδ : 0 < δ) (a : ℝ) :
    ∃ X, a ≤ X ∧ 0 < X ∧ IsRegularlyVarying ((Ici X).indicator f) ρ atTop ∧
      ∀ x ∈ Ici X, ∀ s, 0 < s → ‖(Ici X).indicator f (s * x) / (Ici X).indicator f x‖ ≤
        2 * max (s ^ (ρ + δ)) (s ^ (ρ - δ)) := by
  obtain ⟨t, ht, hP⟩ := mem_prod_self_iff.1 (hf.eventually_div_le_mul_max one_lt_two hδ)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hf.eventually_pos.and ht)
  set X := max X₀ (max a 1)
  have hX : X₀ ≤ X := le_max_left _ _
  have hX1 : 0 < X := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨X, (le_max_left _ _).trans (le_max_right _ _), hX1, ?_, fun x hx s hs ↦ ?_⟩
  · refine hf.of_isEquivalent (hf.measurable.indicator measurableSet_Ici) ?_
      fun t ht ↦ tendsto_id.const_mul_atTop ht
    refine EventuallyEq.isEquivalent ?_
    filter_upwards [eventually_ge_atTop X] with x hx using indicator_of_mem (mem_Ici.2 hx) f
  · obtain ⟨hfx, hxt⟩ := hX₀ x (hX.trans hx)
    have hx0 : 0 < x := hX1.trans_le hx
    rw [indicator_of_mem hx]
    by_cases hsx : s * x ∈ Ici X
    · obtain ⟨hfs, hst⟩ := hX₀ (s * x) (hX.trans hsx)
      have h : f (s * x) / f x ≤ 2 * max ((s * x / x) ^ (ρ + δ)) ((s * x / x) ^ (ρ - δ)) :=
        hP (mk_mem_prod hxt hst)
      rw [mul_div_cancel_right₀ s hx0.ne'] at h
      rwa [indicator_of_mem hsx, Real.norm_of_nonneg (div_pos hfs hfx).le]
    · rw [indicator_of_notMem hsx, zero_div, norm_zero]
      positivity

/-- Potter's bounds for a function `f` that is regularly varying at `0⁺`, restricted to an interval
`(0, X]`: they hold for all the ratios `F (s * x) / F x` with `s > 0` and `x ∈ (0, X]`. -/
private lemma exists_indicator_Ioc (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) (hδ : 0 < δ) {a : ℝ}
    (ha : 0 < a) : ∃ X, X ≤ a ∧ 0 < X ∧ IsRegularlyVarying ((Ioc 0 X).indicator f) ρ (𝓝[>] 0) ∧
      ∀ x ∈ Ioc 0 X, ∀ s, 0 < s → ‖(Ioc 0 X).indicator f (s * x) / (Ioc 0 X).indicator f x‖ ≤
        2 * max (s ^ (ρ + δ)) (s ^ (ρ - δ)) := by
  obtain ⟨t, ht, hP⟩ := mem_prod_self_iff.1
    (hf.eventually_div_le_mul_max_nhdsGT_zero one_lt_two hδ)
  obtain ⟨X₀, hX₀0, hX₀⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hf.eventually_pos.and ht)
  have hX : 0 < min X₀ a := lt_min hX₀0 ha
  refine ⟨min X₀ a, min_le_right _ _, hX, ?_, fun x hx s hs ↦ ?_⟩
  · refine hf.of_isEquivalent (hf.measurable.indicator measurableSet_Ioc) ?_
      fun t ht _ h ↦ eventually_nhdsGT_zero_mul_left ht h
    refine EventuallyEq.isEquivalent ?_
    filter_upwards [Ioc_mem_nhdsGT hX] with x hx using indicator_of_mem hx f
  · obtain ⟨hfx, hxt⟩ := hX₀ (Ioc_subset_Ioc_right (min_le_left _ _) hx)
    rw [indicator_of_mem hx]
    by_cases hsx : s * x ∈ Ioc 0 (min X₀ a)
    · obtain ⟨hfs, hst⟩ := hX₀ (Ioc_subset_Ioc_right (min_le_left _ _) hsx)
      have h : f (s * x) / f x ≤ 2 * max ((s * x / x) ^ (ρ + δ)) ((s * x / x) ^ (ρ - δ)) :=
        hP (mk_mem_prod hxt hst)
      rw [mul_div_cancel_right₀ s hx.1.ne'] at h
      rwa [indicator_of_mem hsx, Real.norm_of_nonneg (div_pos hfs hfx).le]
    · rw [indicator_of_notMem hsx, zero_div, norm_zero]
      positivity

/-! ### The common part of the four limits -/

/-- If the ratios `F (s * x) / F x`, for `s` in a set `S` of positive numbers, are dominated by an
integrable power of `s`, then their integrals converge to that of `s ^ ρ`. -/
private lemma tendsto_setIntegral_comp_mul_div [l.IsCountablyGenerated]
    (hF : IsRegularlyVarying F ρ l) {S : Set ℝ} (hS : MeasurableSet S) (hS0 : S ⊆ Ioi 0) {p : ℝ}
    (hb : ∀ᶠ x in l, ∀ s ∈ S, ‖F (s * x) / F x‖ ≤ 2 * s ^ p)
    (hp : IntegrableOn (fun s : ℝ ↦ s ^ p) S) :
    Tendsto (fun x ↦ ∫ s in S, F (s * x) / F x) l (𝓝 (∫ s in S, s ^ ρ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ 2 * s ^ p)
    (.of_forall fun x ↦ ?_) ?_ (hp.integrable.const_mul 2) ?_
  · exact ((hF.measurable.comp (measurable_mul_const x)).div_const _).aestronglyMeasurable
  · filter_upwards [hb] with x hx
    filter_upwards [ae_restrict_mem hS] with s hs using hx s hs
  · filter_upwards [ae_restrict_mem hS] with s hs using hF.tendsto_div s (hS0 hs)

/-- The integral over `(x, ∞)`, for a function `F` whose ratios are dominated. -/
private lemma isEquivalent_setIntegral_Ioi [l.IsCountablyGenerated] (hl : ∀ᶠ x in l, 0 < x)
    (hF : IsRegularlyVarying F ρ l) (hδ : 0 < δ) (hρ : ρ + δ < -1)
    (hb : ∀ᶠ x in l, ∀ s, 0 < s → ‖F (s * x) / F x‖ ≤ 2 * max (s ^ (ρ + δ)) (s ^ (ρ - δ))) :
    (∀ᶠ x in l, IntegrableOn F (Ioi x)) ∧
      (fun x ↦ ∫ y in Ioi x, F y) ~[l] fun x ↦ -(x * F x) / (ρ + 1) := by
  have hb' : ∀ᶠ x in l, ∀ s ∈ Ioi (1 : ℝ), ‖F (s * x) / F x‖ ≤ 2 * s ^ (ρ + δ) := by
    filter_upwards [hb] with x hx s hs
    have hs : 1 < s := hs
    refine (hx s (one_pos.trans hs)).trans_eq ?_
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_le hs.le (by linarith))]
  have hp := integrableOn_Ioi_rpow_of_lt hρ one_pos
  have hρ' : ρ + 1 ≠ 0 := by linarith
  constructor
  · filter_upwards [hb', hl, hF.eventually_pos] with x hx hx0 hFx
    have h : IntegrableOn (fun s ↦ F (s * x) / F x) (Ioi 1) :=
      (hp.integrable.const_mul 2).mono'
        ((hF.measurable.comp (measurable_mul_const x)).div_const _).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono hx)
    have h1 := (integrableOn_Ioi_comp_mul_right_iff F 1 hx0).1 <|
      (h.integrable.mul_const (F x)).congr (.of_forall fun s ↦ div_mul_cancel₀ _ hFx.ne')
    rwa [one_mul] at h1
  · have hne : ∀ᶠ x in l, -(x * F x) / (ρ + 1) ≠ 0 := by
      filter_upwards [hl, hF.eventually_pos] with x hx hFx
      exact div_ne_zero (neg_ne_zero.2 (mul_pos hx hFx).ne') hρ'
    refine (isEquivalent_iff_tendsto_one hne).2 ?_
    have h := (tendsto_setIntegral_comp_mul_div hF measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one) hb' hp).const_mul (-(ρ + 1))
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show -(ρ + 1) * (-1 / (ρ + 1)) = 1 by field_simp] at h
    refine h.congr' ?_
    filter_upwards [hl, hF.eventually_pos] with x hx hFx
    rw [integral_div, integral_comp_mul_right_Ioi F 1 hx, one_mul, smul_eq_mul, Pi.div_apply]
    field_simp

/-- The integral over `(0, x]`, for a function `F` whose ratios are dominated. -/
private lemma isEquivalent_setIntegral_Ioc [l.IsCountablyGenerated] (hl : ∀ᶠ x in l, 0 < x)
    (hF : IsRegularlyVarying F ρ l) (hδ : 0 < δ) (hρ : -1 < ρ - δ)
    (hb : ∀ᶠ x in l, ∀ s, 0 < s → ‖F (s * x) / F x‖ ≤ 2 * max (s ^ (ρ + δ)) (s ^ (ρ - δ))) :
    (∀ᶠ x in l, IntegrableOn F (Ioc 0 x)) ∧
      (fun x ↦ ∫ y in Ioc 0 x, F y) ~[l] fun x ↦ x * F x / (ρ + 1) := by
  have hb' : ∀ᶠ x in l, ∀ s ∈ Ioc (0 : ℝ) 1, ‖F (s * x) / F x‖ ≤ 2 * s ^ (ρ - δ) := by
    filter_upwards [hb] with x hx s hs
    refine (hx s hs.1).trans_eq ?_
    rw [max_eq_right (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith))]
  have hp : IntegrableOn (fun s : ℝ ↦ s ^ (ρ - δ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' hρ)
  have hρ' : ρ + 1 ≠ 0 := by linarith
  constructor
  · filter_upwards [hb', hl, hF.eventually_pos] with x hx hx0 hFx
    have h : IntegrableOn (fun s ↦ F (s * x) / F x) (Ioc 0 1) :=
      (hp.integrable.const_mul 2).mono'
        ((hF.measurable.comp (measurable_mul_const x)).div_const _).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono hx)
    have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
      (h.integrable.mul_const (F x)).congr (.of_forall fun s ↦ div_mul_cancel₀ _ hFx.ne')
    have h2 := h1.comp_mul_right (c := x⁻¹)
    simp only [zero_div, one_div, inv_inv, inv_mul_cancel_right₀ hx0.ne'] at h2
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le).1 h2
  · have hne : ∀ᶠ x in l, x * F x / (ρ + 1) ≠ 0 := by
      filter_upwards [hl, hF.eventually_pos] with x hx hFx
      exact div_ne_zero (mul_pos hx hFx).ne' hρ'
    refine (isEquivalent_iff_tendsto_one hne).2 ?_
    have h := (tendsto_setIntegral_comp_mul_div hF measurableSet_Ioc
      (fun _ hs ↦ hs.1) hb' hp).const_mul (ρ + 1)
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (.inl (by linarith)),
      Real.one_rpow, Real.zero_rpow hρ', sub_zero, mul_one_div_cancel hρ'] at h
    refine h.congr' ?_
    filter_upwards [hl, hF.eventually_pos] with x hx hFx
    rw [integral_div, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_right F hx.ne', zero_mul, one_mul, smul_eq_mul,
      intervalIntegral.integral_of_le hx.le, Pi.div_apply]
    field_simp

/-! ### Integrals up to the limit point -/

/-- For `ρ < -1`: a function that is regularly varying of index `ρ` at `∞` is integrable on
`(x, ∞)` for all large `x`, with an integral equivalent to `-(x * f x) / (ρ + 1)`. -/
private lemma integrableOn_and_isEquivalent_atTop (hf : IsRegularlyVarying f ρ atTop)
    (hρ : ρ < -1) : (∀ᶠ x in atTop, IntegrableOn f (Ioi x)) ∧
      (fun x ↦ ∫ y in Ioi x, f y) ~[atTop] fun x ↦ -(x * f x) / (ρ + 1) := by
  obtain ⟨X, -, -, hF, hb⟩ := hf.exists_indicator_Ici (δ := (-1 - ρ) / 2) (by linarith) 0
  obtain ⟨h1, h2⟩ := isEquivalent_setIntegral_Ioi (eventually_gt_atTop 0) hF (by linarith)
    (by linarith) (eventually_atTop.2 ⟨X, hb⟩)
  have heq (x : ℝ) (hx : X ≤ x) : EqOn ((Ici X).indicator f) f (Ioi x) := fun y hy ↦
    indicator_of_mem (mem_Ici.2 (hx.trans (le_of_lt hy))) f
  constructor
  · filter_upwards [h1, eventually_ge_atTop X] with x hx hxX
    exact (integrableOn_congr_fun (heq x hxX) measurableSet_Ioi).1 hx
  · refine (h2.congr_left ?_).congr_right ?_
    · filter_upwards [eventually_ge_atTop X] with x hx
      exact setIntegral_congr_fun measurableSet_Ioi (heq x hx)
    · filter_upwards [eventually_ge_atTop X] with x hx
      rw [indicator_of_mem (mem_Ici.2 hx)]

/-- A function that is regularly varying of index `ρ < -1` at `∞` is integrable on `(x, ∞)`, for all
large `x`. -/
theorem eventually_integrableOn_Ioi (hf : IsRegularlyVarying f ρ atTop) (hρ : ρ < -1) :
    ∀ᶠ x in atTop, IntegrableOn f (Ioi x) :=
  (hf.integrableOn_and_isEquivalent_atTop hρ).1

/-- **Karamata's theorem** for `∫_x^∞`, direct half [BGT87, Theorem 1.5.11 (ii)]: if `f` is
regularly varying of index `ρ < -1` at `∞`, then `∫_x^∞ f` is equivalent to `-(x * f x) / (ρ + 1)`
as `x → ∞`. -/
theorem isEquivalent_integral_Ioi (hf : IsRegularlyVarying f ρ atTop) (hρ : ρ < -1) :
    (fun x ↦ ∫ y in Ioi x, f y) ~[atTop] fun x ↦ -(x * f x) / (ρ + 1) :=
  (hf.integrableOn_and_isEquivalent_atTop hρ).2

/-- For `ρ > -1`: a function that is regularly varying of index `ρ` at `0⁺` is integrable on
`(0, x]` for all small `x > 0`, with an integral equivalent to `x * f x / (ρ + 1)`. -/
private lemma integrableOn_and_isEquivalent_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0))
    (hρ : -1 < ρ) : (∀ᶠ x in 𝓝[>] 0, IntegrableOn f (Ioc 0 x)) ∧
      (fun x ↦ ∫ y in Ioc 0 x, f y) ~[𝓝[>] 0] fun x ↦ x * f x / (ρ + 1) := by
  obtain ⟨X, -, hX, hF, hb⟩ := hf.exists_indicator_Ioc (δ := (ρ + 1) / 2) (by linarith) one_pos
  have hXm : Ioc 0 X ∈ 𝓝[>] 0 := Ioc_mem_nhdsGT hX
  obtain ⟨h1, h2⟩ := isEquivalent_setIntegral_Ioc self_mem_nhdsWithin hF (by linarith)
    (by linarith) (mem_of_superset hXm hb)
  have heq (x : ℝ) (hx : x ∈ Ioc 0 X) : EqOn ((Ioc 0 X).indicator f) f (Ioc 0 x) := fun y hy ↦
    indicator_of_mem (Ioc_subset_Ioc_right hx.2 hy) f
  constructor
  · filter_upwards [h1, hXm] with x hx hxX
    exact (integrableOn_congr_fun (heq x hxX) measurableSet_Ioc).1 hx
  · refine (h2.congr_left ?_).congr_right ?_
    · filter_upwards [hXm] with x hx using setIntegral_congr_fun measurableSet_Ioc (heq x hx)
    · filter_upwards [hXm] with x hx
      rw [indicator_of_mem hx]

/-- A function that is regularly varying of index `ρ > -1` at `0⁺` is integrable on `(0, x]`, for
all small `x > 0`. -/
theorem eventually_integrableOn_Ioc_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0))
    (hρ : -1 < ρ) : ∀ᶠ x in 𝓝[>] 0, IntegrableOn f (Ioc 0 x) :=
  (hf.integrableOn_and_isEquivalent_nhdsGT_zero hρ).1

/-- **Karamata's theorem** for `∫_0^x` at `0⁺`, direct half: if `f` is regularly varying of index
`ρ > -1` at `0⁺`, then `∫_0^x f` is equivalent to `x * f x / (ρ + 1)` as `x → 0⁺`. -/
theorem isEquivalent_integral_Ioc_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0))
    (hρ : -1 < ρ) :
    (fun x ↦ ∫ y in Ioc 0 x, f y) ~[𝓝[>] 0] fun x ↦ x * f x / (ρ + 1) :=
  (hf.integrableOn_and_isEquivalent_nhdsGT_zero hρ).2

/-! ### Integrals from a fixed point -/

/-- **Karamata's theorem** for `∫_a^x`, direct half [BGT87, Theorem 1.5.11 (i)]: if `f` is regularly
varying of index `ρ > -1` at `∞`, and integrable on every interval `[a, x]`, then `∫_a^x f` is
equivalent to `x * f x / (ρ + 1)` as `x → ∞`. -/
theorem isEquivalent_intervalIntegral_atTop (hf : IsRegularlyVarying f ρ atTop) (hρ : -1 < ρ)
    {a : ℝ} (ha : ∀ x, a ≤ x → IntervalIntegrable f volume a x) :
    (fun x ↦ ∫ y in a..x, f y) ~[atTop] fun x ↦ x * f x / (ρ + 1) := by
  obtain ⟨X, haX, hX, hF, hb⟩ := hf.exists_indicator_Ici (δ := (ρ + 1) / 2) (by linarith) a
  have h1 := (isEquivalent_setIntegral_Ioc (eventually_gt_atTop 0) hF (by linarith)
    (by linarith) (eventually_atTop.2 ⟨X, hb⟩)).2
  have h2 : Tendsto (fun x ↦ x * (Ici X).indicator f x / (ρ + 1)) atTop atTop := by
    have h := (((isRegularlyVarying_rpow 1 (eventually_gt_atTop 0)).mul hF).tendsto_atTop
      (by linarith)).atTop_div_const (r := ρ + 1) (by linarith)
    simpa only [Real.rpow_one] using h
  have h3 := h1.add_isLittleO (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp h2)) :
    (fun _ ↦ ∫ y in a..X, f y) =o[atTop] fun x ↦ x * (Ici X).indicator f x / (ρ + 1))
  refine (h3.congr_left ?_).congr_right ?_
  · filter_upwards [eventually_ge_atTop X] with x hx
    have h4 : ∫ y in Ioc 0 x, (Ici X).indicator f y = ∫ y in X..x, f y := by
      rw [setIntegral_indicator measurableSet_Ici, intervalIntegral.integral_of_le hx,
        ← integral_Icc_eq_integral_Ioc]
      congr 2
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hX.trans_le h.1, h.2⟩, h.1⟩⟩
    rw [Pi.add_apply, h4, add_comm, intervalIntegral.integral_add_adjacent_intervals (ha X haX)
      ((ha X haX).symm.trans (ha x (haX.trans hx)))]
  · filter_upwards [eventually_ge_atTop X] with x hx
    rw [indicator_of_mem (mem_Ici.2 hx)]

/-- **Karamata's theorem** for `∫_x^a` at `0⁺`, direct half: if `f` is regularly varying of index
`ρ < -1` at `0⁺`, and integrable on every interval `[x, a]` with `0 < x`, then `∫_x^a f` is
equivalent to `-(x * f x) / (ρ + 1)` as `x → 0⁺`. -/
theorem isEquivalent_intervalIntegral_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0))
    (hρ : ρ < -1) {a : ℝ} (ha0 : 0 < a) (ha : ∀ x ∈ Ioc 0 a, IntervalIntegrable f volume x a) :
    (fun x ↦ ∫ y in x..a, f y) ~[𝓝[>] 0] fun x ↦ -(x * f x) / (ρ + 1) := by
  obtain ⟨X, haX, hX, hF, hb⟩ := hf.exists_indicator_Ioc (δ := (-1 - ρ) / 2) (by linarith) ha0
  have hXm : Ioc 0 X ∈ 𝓝[>] 0 := Ioc_mem_nhdsGT hX
  have h1 := (isEquivalent_setIntegral_Ioi self_mem_nhdsWithin hF (by linarith)
    (by linarith) (mem_of_superset hXm hb)).2
  have h2 : Tendsto (fun x ↦ -(x * (Ioc 0 X).indicator f x) / (ρ + 1)) (𝓝[>] 0) atTop := by
    have h := (((isRegularlyVarying_rpow 1 self_mem_nhdsWithin).mul hF).tendsto_nhdsGT_zero_atTop
      (by linarith)).atTop_div_const (r := -(ρ + 1)) (by linarith)
    simpa only [Real.rpow_one, div_neg, neg_div] using h
  have h3 := h1.add_isLittleO (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp h2)) :
    (fun _ ↦ ∫ y in X..a, f y) =o[𝓝[>] 0] fun x ↦ -(x * (Ioc 0 X).indicator f x) / (ρ + 1))
  refine (h3.congr_left ?_).congr_right ?_
  · filter_upwards [hXm] with x hx
    have h4 : ∫ y in Ioi x, (Ioc 0 X).indicator f y = ∫ y in x..X, f y := by
      rw [setIntegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hx.2]
      congr 2
      ext y
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hx.1.trans h.1, h.2⟩⟩
    have h5 := ha X ⟨hX, haX⟩
    rw [Pi.add_apply, h4, intervalIntegral.integral_add_adjacent_intervals
      ((ha x ⟨hx.1, hx.2.trans haX⟩).trans h5.symm) h5]
  · filter_upwards [hXm] with x hx
    rw [indicator_of_mem hx]

/-! ### Measures with a regularly varying density -/

/-- If `f` is nonnegative on `s`, the mass of `s` for the measure of density `f` is the integral of
`f` on `s`. -/
private lemma measureReal_withDensity_ofReal {s : Set ℝ} (hs : MeasurableSet s)
    (hf : Measurable f) (hf0 : ∀ᵐ x ∂volume.restrict s, 0 ≤ f x) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).real s = ∫ x in s, f x := by
  rw [measureReal_def, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae hf0 hf.aestronglyMeasurable]

/-- **The tail of a law with a regularly varying density.** If a measure has a density `f` with
respect to the Lebesgue measure that is regularly varying of index `ρ < -1` at `∞`, then the mass of
`(x, ∞)` is equivalent to `-(x * f x) / (ρ + 1)` as `x → ∞`. -/
theorem isEquivalent_measureReal_Ioi (hf : IsRegularlyVarying f ρ atTop) (hρ : ρ < -1) :
    (fun x ↦ (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).real (Ioi x)) ~[atTop]
      fun x ↦ -(x * f x) / (ρ + 1) := by
  refine (hf.isEquivalent_integral_Ioi hρ).congr_left ?_
  obtain ⟨X, hX⟩ := eventually_atTop.1 hf.eventually_pos
  filter_upwards [eventually_ge_atTop X] with x hx
  refine (measureReal_withDensity_ofReal measurableSet_Ioi hf.measurable ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (hX y (hx.trans (le_of_lt hy))).le

/-- If a measure has a density `f` with respect to the Lebesgue measure that is regularly varying of
index `ρ > -1` at `0⁺`, then the mass of `(0, x]` is equivalent to `x * f x / (ρ + 1)` as
`x → 0⁺`. -/
theorem isEquivalent_measureReal_Ioc_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0))
    (hρ : -1 < ρ) :
    (fun x ↦ (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).real (Ioc 0 x)) ~[𝓝[>] 0]
      fun x ↦ x * f x / (ρ + 1) := by
  refine (hf.isEquivalent_integral_Ioc_nhdsGT_zero hρ).congr_left ?_
  obtain ⟨X, hX0, hX⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hf.eventually_pos
  filter_upwards [Ioc_mem_nhdsGT hX0] with x hx
  refine (measureReal_withDensity_ofReal measurableSet_Ioc hf.measurable ?_).symm
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact (hX (Ioc_subset_Ioc_right hx.2 hy)).le

/-- **The mass of small symmetric intervals.** If a measure has a density `f` with respect to the
Lebesgue measure that is regularly varying of index `ρ > -1` at `0⁺`, and `f (-x)` is equivalent to
`f x` as `x → 0⁺`, then the mass of `[-x, x]` is equivalent to `2 * (x * f x) / (ρ + 1)` as
`x → 0⁺`. -/
theorem isEquivalent_measureReal_Icc_neg (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) (hρ : -1 < ρ)
    (hs : (fun x ↦ f (-x)) ~[𝓝[>] 0] f) :
    (fun x ↦ (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).real (Icc (-x) x)) ~[𝓝[>] 0]
      fun x ↦ 2 * (x * f x) / (ρ + 1) := by
  have hg : IsRegularlyVarying (fun x ↦ f (-x)) ρ (𝓝[>] 0) :=
    hf.of_isEquivalent (hf.measurable.comp measurable_neg) hs
      fun t ht _ h ↦ eventually_nhdsGT_zero_mul_left ht h
  -- the integrals on the two sides of `0` are equivalent to the same function
  have h1 := hf.isEquivalent_integral_Ioc_nhdsGT_zero hρ
  have h2 : (fun x ↦ ∫ y in Ioc 0 x, f (-y)) ~[𝓝[>] 0] fun x ↦ x * f x / (ρ + 1) :=
    (hg.isEquivalent_integral_Ioc_nhdsGT_zero hρ).trans
      ((IsEquivalent.refl.mul hs).div IsEquivalent.refl)
  have h3 : (fun x ↦ (∫ y in Ioc 0 x, f (-y)) + ∫ y in Ioc 0 x, f y) ~[𝓝[>] 0]
      fun x ↦ 2 * (x * f x) / (ρ + 1) := by
    refine ((h2.isLittleO.add h1.isLittleO).const_mul_right two_ne_zero).congr
      (fun x ↦ ?_) fun x ↦ ?_
    · simp only [Pi.sub_apply]
      ring
    · ring
  refine h3.congr_left ?_
  have hnonneg {g : ℝ → ℝ} (hg : ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < g y) :
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ y ∈ Ioc 0 x, 0 < g y := by
    obtain ⟨X, hX0, hX⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hg
    filter_upwards [Ioc_mem_nhdsGT hX0] with x hx y hy using hX (Ioc_subset_Ioc_right hx.2 hy)
  filter_upwards [self_mem_nhdsWithin, hnonneg hf.eventually_pos, hnonneg hg.eventually_pos,
    hf.eventually_integrableOn_Ioc_nhdsGT_zero hρ, hg.eventually_integrableOn_Ioc_nhdsGT_zero hρ]
    with x (hx : 0 < x) hf0 hg0 hfi hgi
  have hfi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 hfi
  have hgi' : IntervalIntegrable f volume (-x) 0 := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 hgi
    simpa using (IntervalIntegrable.iff_comp_neg (f := fun y ↦ f (-y))).1 h.symm
  rw [measureReal_withDensity_ofReal measurableSet_Icc hf.measurable ?_,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.le,
    ← intervalIntegral.integral_of_le hx.le, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_neg, neg_zero,
    intervalIntegral.integral_add_adjacent_intervals hgi' hfi']
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (Measure.ae_ne volume 0)]
    with y hy hy0
  rcases lt_or_gt_of_ne hy0 with hy' | hy'
  · simpa using (hg0 (-y) ⟨by linarith, by linarith [hy.1]⟩).le
  · exact (hf0 y ⟨hy', hy.2⟩).le

end IsRegularlyVarying

/-- If a measure has a measurable density `f` with respect to the Lebesgue measure that is
equivalent to `c * |x| ^ p` at `0`, for `c > 0` and `p > -1`, then the mass of `[-x, x]` is
equivalent to `2 * c * x ^ (p + 1) / (p + 1)` as `x → 0⁺`. -/
theorem isEquivalent_measureReal_Icc_of_isEquivalent_abs_rpow {c p : ℝ}
    (hf : Measurable f) (hc : 0 < c) (hp : -1 < p) (h : f ~[𝓝[≠] 0] fun x ↦ c * |x| ^ p) :
    (fun x ↦ (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).real (Icc (-x) x)) ~[𝓝[>] 0]
      fun x ↦ 2 * c * x ^ (p + 1) / (p + 1) := by
  have hpow : IsRegularlyVarying (fun x ↦ c * x ^ p) p (𝓝[>] 0) :=
    (isRegularlyVarying_rpow p self_mem_nhdsWithin).const_mul hc
  have h1 : f ~[𝓝[>] 0] fun x ↦ c * x ^ p := by
    refine (h.mono (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)).congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [abs_of_pos hx]
  have h2 : (fun x ↦ f (-x)) ~[𝓝[>] 0] fun x ↦ c * x ^ p := by
    have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using neg_ne_zero.2 hx.ne'
    refine (h.comp_tendsto hneg).congr_right ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Function.comp_apply, abs_neg, abs_of_pos hx]
  have hreg := hpow.of_isEquivalent hf h1 fun t ht _ h ↦ eventually_nhdsGT_zero_mul_left ht h
  refine ((hreg.isEquivalent_measureReal_Icc_neg hp (h2.trans h1.symm)).trans
    (((IsEquivalent.refl (u := fun _ ↦ 2)).mul (IsEquivalent.refl.mul h1)).div
      IsEquivalent.refl)).congr_right ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [Real.rpow_add_one hx.ne']
  ring

end Asymptotics
