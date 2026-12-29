/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Order

/-!
# The uniform convergence theorem and Potter's bounds for regularly varying functions

If `f` is regularly varying of index `ρ`, then the convergence `f (t * x) / f x → t ^ ρ` is uniform
on the compact sets of `t` in `(0, ∞)`, and `f y / f x` is at most
`A * max ((y / x) ^ (ρ + δ)) ((y / x) ^ (ρ - δ))` near the limit point, for every `A > 1` and
`δ > 0`. The statements are given at `∞`, along `atTop`, and at `0⁺`, along `𝓝[>] 0`.

## Main statements

* `Asymptotics.tendstoUniformlyOn_add_sub`: the uniform convergence theorem in additive form, for
  the increments `h (x + u) - h x` of a measurable function.
* `Asymptotics.eventually_abs_sub_sub_le`: Potter's bounds in additive form.
* `Asymptotics.eventually_intervalIntegrable_of_tendsto_add_sub`: a measurable function `h` whose
  increments `h (x + u) - h x` tend to `ρ * u` is integrable from `a` to `b` for all large `a` and
  `b`.
* `Asymptotics.IsRegularlyVarying.tendstoUniformlyOn`,
  `Asymptotics.IsRegularlyVarying.tendstoUniformlyOn_nhdsGT_zero`: the uniform convergence theorem.
* `Asymptotics.IsRegularlyVarying.tendsto_comp_div`,
  `Asymptotics.IsRegularlyVarying.tendsto_comp_div_nhdsGT_zero`: if `v i → ∞` (respectively
  `v i → 0⁺`) and `u i / v i → t > 0`, then `f (u i) / f (v i) → t ^ ρ`.
* `Asymptotics.IsRegularlyVarying.eventually_div_le_mul_max`,
  `Asymptotics.IsRegularlyVarying.eventually_div_le_mul_max_nhdsGT_zero`: Potter's bounds.
* `Asymptotics.IsRegularlyVarying.exists_eventually_forall_div_le`,
  `Asymptotics.IsRegularlyVarying.exists_eventually_forall_div_le_nhdsGT_zero`: for `δ > 0`, the
  ratios `f y / f x` with `y ≥ δ * x` are bounded, uniformly in all large `x`, for a negative index
  at `∞`, and those with `0 < y ≤ δ * x`, uniformly in all small `x > 0`, for a positive index at
  `0⁺`.
* `Asymptotics.IsRegularlyVarying.exists_forall_div_le_mul_max`,
  `Asymptotics.IsRegularlyVarying.exists_forall_div_le_mul_max_nhdsGT_zero`: Potter's bounds on all
  of `(0, ∞)`, for a function that is slowly varying at `∞` and bounded away from `0` and from `∞`
  on every `(0, R]`, `R > 0`, or slowly varying at `0⁺` and bounded in this way on every `[R, ∞)`,
  `R > 0`.
* `Asymptotics.IsRegularlyVarying.tendsto_log_div_log`,
  `Asymptotics.IsRegularlyVarying.tendsto_log_div_log_nhdsGT_zero`: `log (f x) / log x → ρ`.
* `Asymptotics.IsRegularlyVarying.tendsto_atTop`,
  `Asymptotics.IsRegularlyVarying.tendsto_nhdsGT_zero_atTop`: a regularly varying function of index
  `ρ` tends to `∞` at `∞` if `ρ > 0`, and at `0⁺` if `ρ < 0`.

## Implementation notes

The proofs are for the function `h x = log (f (exp x))`, whose increments `h (x + u) - h x` tend to
`ρ * u`. For the uniform convergence, take `ρ = 0` and `0 ≤ u ≤ A`. By dominated convergence, the
set of the `t ∈ [0, 2 * A]` with `|h (x + t) - h x| ≥ ε / 2` has a measure less than `A / 2` for
all large `x`. The interval `[x + u, x + 2 * A]` then contains a point where `h` is at a distance
less than `ε / 2` from both `h x` and `h (x + u)`. The additive form of Potter's bounds follows by
steps of length `1`. The statements at `0⁺` are those at `∞` for the function `x ↦ f x⁻¹`.

The function `f` is only assumed to be measurable, as in the definition, and not monotone.

## References

* [BGT87] N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Asymptotics

variable {f h : ℝ → ℝ} {ρ : ℝ}

/-! ### The additive form -/

/-- If the increments `h (x + u) - h x` tend to `0` as `x → ∞`, for every `u`, then they are smaller
than `ε` for every `u ∈ [0, A]` at once, for all large `x`. -/
private lemma eventually_forall_mem_Icc_abs_sub_lt (hh : Measurable h)
    (hlim : ∀ u, Tendsto (fun x ↦ h (x + u) - h x) atTop (𝓝 0)) {A ε : ℝ} (hA : 0 < A)
    (hε : 0 < ε) : ∀ᶠ x in atTop, ∀ u ∈ Icc 0 A, |h (x + u) - h x| < ε := by
  -- the set of the `t ∈ [0, 2 A]` for which the increment from `x` to `x + t` is large
  let E (x : ℝ) : Set ℝ := Icc 0 (2 * A) ∩ {t | ε / 2 ≤ |h (x + t) - h x|}
  have hE (x : ℝ) : MeasurableSet (E x) :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (by fun_prop))
  have hvol : Tendsto (fun x ↦ volume (E x)) atTop (𝓝 0) := by
    have hE0 := tendsto_measure_of_tendsto_indicator atTop (A := ∅) (μ := volume) hE
      measurableSet_Icc measure_Icc_lt_top.ne (.of_forall fun x ↦ inter_subset_left) (fun t ↦ ?_)
    · simpa using hE0
    · filter_upwards [(hlim t).abs.eventually_lt_const (abs_zero.trans_lt (half_pos hε))] with x hx
      simp [E, hx]
  obtain ⟨X, hX⟩ := eventually_atTop.1
    (hvol.eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos hA)))
  filter_upwards [eventually_ge_atTop X] with x hx u hu
  -- some `t ∈ [u, 2 A]` is neither in `E x` nor in the translate by `u` of `E (x + u)`
  obtain ⟨t, ht, htE⟩ : ∃ t ∈ Icc u (2 * A), t ∉ E x ∪ (fun t ↦ t - u) ⁻¹' E (x + u) := by
    refine not_subset.1 fun hsub ↦ lt_irrefl (ENNReal.ofReal A) ?_
    calc ENNReal.ofReal A
      _ ≤ volume (Icc u (2 * A)) := by
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal (by linarith [hu.2])
      _ ≤ volume (E x) + volume (E (x + u)) := by
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
          simp_rw [sub_eq_add_neg, measure_preimage_add_right]
      _ < ENNReal.ofReal (A / 2) + ENNReal.ofReal (A / 2) :=
          ENNReal.add_lt_add (hX x hx) (hX (x + u) (by linarith [hu.1]))
      _ = ENNReal.ofReal A := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  simp only [E, mem_union, mem_inter_iff, mem_preimage, mem_Icc, mem_ofPred_eq, not_or, not_and,
    not_le] at ht htE
  have h1 := htE.1 ⟨hu.1.trans ht.1, ht.2⟩
  have h2 := htE.2 ⟨sub_nonneg.2 ht.1, by linarith [hu.1]⟩
  rw [add_add_sub_cancel] at h2
  calc |h (x + u) - h x|
    _ = |(h (x + t) - h x) - (h (x + t) - h (x + u))| := by ring_nf
    _ ≤ |h (x + t) - h x| + |h (x + t) - h (x + u)| := abs_sub _ _
    _ < ε := by linarith

/-- **Uniform convergence theorem, additive form**: if `h` is measurable and `h (x + u) - h x` tends
to `ρ * u` as `x → ∞`, for every `u`, then the convergence is uniform on the bounded sets of `u`.
The case `ρ = 0` is the additive form of [BGT87, Theorem 1.2.1]. -/
theorem tendstoUniformlyOn_add_sub (hh : Measurable h)
    (hlim : ∀ u, Tendsto (fun x ↦ h (x + u) - h x) atTop (𝓝 (ρ * u))) {K : Set ℝ}
    (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn (fun x u ↦ h (x + u) - h x) (fun u ↦ ρ * u) atTop K := by
  obtain ⟨A, hA, hKA⟩ := hK.subset_closedBall_lt 0 0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 := eventually_forall_mem_Icc_abs_sub_lt (h := fun x ↦ h x - ρ * x) (A := 2 * A)
    (by fun_prop) (fun u ↦ ?_) (by positivity) (half_pos hε)
  · filter_upwards [(tendsto_atTop_add_const_right atTop (-A) tendsto_id).eventually h0]
      with x hx u hu
    have hu' := abs_le.1 (by simpa using hKA hu)
    have h1 := hx (u + A) ⟨by linarith, by linarith⟩
    have h2 := hx A ⟨hA.le, by linarith⟩
    have hxu : x + -A + (u + A) = x + u := by ring
    simp only [id_eq, neg_add_cancel_right, hxu] at h1 h2
    rw [dist_comm, Real.dist_eq]
    calc |h (x + u) - h x - ρ * u|
      _ = |(h (x + u) - ρ * (x + u) - (h (x + -A) - ρ * (x + -A))) -
            (h x - ρ * x - (h (x + -A) - ρ * (x + -A)))| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ < ε := by linarith
  · refine ((hlim u).sub_const (ρ * u)).congr' (.of_forall fun x ↦ ?_) |>.trans_eq (by simp)
    ring

/-- **Potter's bounds, additive form**: if `h` is measurable and `h (x + u) - h x` tends to `ρ * u`
as `x → ∞`, for every `u`, then for every `η > 0`, `h y - h x` differs from `ρ * (y - x)` by at most
`η * (|y - x| + 1)` for all large `x` and `y`. -/
theorem eventually_abs_sub_sub_le (hh : Measurable h)
    (hlim : ∀ u, Tendsto (fun x ↦ h (x + u) - h x) atTop (𝓝 (ρ * u))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop,
      |h p.2 - h p.1 - ρ * (p.2 - p.1)| ≤ η * (|p.2 - p.1| + 1) := by
  have h0 := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_add_sub hh hlim (Metric.isBounded_Icc 0 1)) η hη
  obtain ⟨X, hX⟩ := eventually_atTop.1 h0
  -- the bound for `y ∈ [x, x + n]`, by induction on `n`
  have hstep (n : ℕ) : ∀ x ≥ X, ∀ y ∈ Icc x (x + n), |h y - h x - ρ * (y - x)| ≤ n * η := by
    induction n with
    | zero =>
      intro x _ y hy
      obtain rfl : y = x := by simpa using hy
      simp
    | succ n ih =>
      intro x hx y hy
      push_cast at hy ⊢
      have h1 (u : ℝ) (hu : u ∈ Icc 0 1) : |h (x + u) - h x - ρ * u| < η := by
        rw [← Real.dist_eq, dist_comm]
        exact hX x hx u hu
      rcases le_total y (x + 1) with hy1 | hy1
      · have h2 := h1 (y - x) ⟨by linarith [hy.1], by linarith⟩
        rw [add_sub_cancel] at h2
        exact h2.le.trans (le_mul_of_one_le_left hη.le (by simp))
      · have h2 := h1 1 ⟨zero_le_one, le_rfl⟩
        have h3 := ih (x + 1) (by linarith) y ⟨hy1, by linarith [hy.2]⟩
        calc |h y - h x - ρ * (y - x)|
          _ = |(h y - h (x + 1) - ρ * (y - (x + 1))) + (h (x + 1) - h x - ρ * 1)| := by ring_nf
          _ ≤ n * η + η := (abs_add_le _ _).trans (add_le_add h3 h2.le)
          _ = (n + 1) * η := by ring
  have hle (x y : ℝ) (hx : X ≤ x) (hxy : x ≤ y) :
      |h y - h x - ρ * (y - x)| ≤ η * (|y - x| + 1) := by
    have hn : (⌈y - x⌉₊ : ℝ) ≤ |y - x| + 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 hxy)]
      exact (Nat.ceil_lt_add_one (sub_nonneg.2 hxy)).le
    refine (hstep ⌈y - x⌉₊ x hx y ⟨hxy, by linarith [Nat.le_ceil (y - x)]⟩).trans ?_
    rw [mul_comm η]
    gcongr
  filter_upwards [(eventually_ge_atTop X).prod_mk (eventually_ge_atTop X)] with ⟨x, y⟩ hxy
  rcases le_total x y with hxy' | hxy'
  · exact hle x y hxy.1 hxy'
  · have h1 := hle y x hxy.2 hxy'
    rw [abs_sub_comm x y, ← abs_neg] at h1
    convert h1 using 2
    ring

/-- If `h` is measurable and `h (x + u) - h x` tends to `ρ * u` as `x → ∞`, for every `u`, then `h`
is integrable from `a` to `b` for all large `a` and `b`. -/
theorem eventually_intervalIntegrable_of_tendsto_add_sub (hh : Measurable h)
    (hlim : ∀ u, Tendsto (fun x ↦ h (x + u) - h x) atTop (𝓝 (ρ * u))) :
    ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop, IntervalIntegrable h volume p.1 p.2 := by
  -- Potter's bounds from a fixed point `x` bound `h` by a continuous function on `[X, ∞)`
  obtain ⟨x, hx⟩ := (eventually_abs_sub_sub_le hh hlim one_pos).curry.exists
  obtain ⟨X, hX⟩ := eventually_atTop.1 hx
  filter_upwards [(eventually_ge_atTop X).prod_mk (eventually_ge_atTop X)] with ⟨a, b⟩ ⟨ha, hb⟩
  have hg : Continuous fun y ↦ 1 * (|y - x| + 1) + |ρ * (y - x) + h x| := by fun_prop
  refine (hg.intervalIntegrable a b).mono_fun' hh.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
  calc |h y|
    _ = |(h y - h x - ρ * (y - x)) + (ρ * (y - x) + h x)| := by ring_nf
    _ ≤ 1 * (|y - x| + 1) + |ρ * (y - x) + h x| :=
      (abs_add_le _ _).trans (add_le_add_left (hX y ((le_min ha hb).trans hy.1.le)) _)

/-- For a regularly varying function `f` of index `ρ` at `∞`, the increments of `log ∘ f ∘ exp` from
`x` to `x + u` tend to `ρ * u`. -/
lemma IsRegularlyVarying.tendsto_log_exp_add_sub (hf : IsRegularlyVarying f ρ atTop) (u : ℝ) :
    Tendsto (fun x ↦ Real.log (f (Real.exp (x + u))) - Real.log (f (Real.exp x))) atTop
      (𝓝 (ρ * u)) := by
  have hu : 0 < Real.exp u := Real.exp_pos u
  have h1 := ((hf.tendsto_div _ hu).comp Real.tendsto_exp_atTop).log
    (Real.rpow_pos_of_pos hu ρ).ne'
  rw [Real.log_rpow hu, Real.log_exp] at h1
  refine h1.congr' ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually hf.eventually_pos,
    Real.tendsto_exp_atTop.eventually (hf.eventually_pos_const_mul hu)] with x hx hx'
  rw [Function.comp_apply, Real.log_div hx'.ne' hx.ne', ← Real.exp_add, add_comm u]

namespace IsRegularlyVarying

private lemma measurable_log_comp_exp (hf : IsRegularlyVarying f ρ atTop) :
    Measurable fun x ↦ Real.log (f (Real.exp x)) :=
  (hf.measurable.comp Real.measurable_exp).log

/-! ### The uniform convergence theorem -/

/-- **Uniform convergence theorem**, at `∞`: if `f` is regularly varying of index `ρ` at `∞`, then
`f (t * x) / f x` tends to `t ^ ρ` as `x → ∞`, uniformly on the compact sets of `t` in `(0, ∞)`. The
case `ρ = 0` is [BGT87, Theorem 1.2.1]. -/
theorem tendstoUniformlyOn (hf : IsRegularlyVarying f ρ atTop) {K : Set ℝ} (hK : IsCompact K)
    (hK0 : K ⊆ Ioi 0) :
    TendstoUniformlyOn (fun x t ↦ f (t * x) / f x) (fun t ↦ t ^ ρ) atTop K := by
  have hL : IsCompact (Real.log '' K) :=
    hK.image_of_continuousOn (Real.continuousOn_log.mono fun t ht ↦ (mem_Ioi.1 (hK0 ht)).ne')
  obtain ⟨b, hb⟩ := hL.bddBelow
  obtain ⟨v, hv⟩ := (hL.image (continuous_const_mul ρ)).bddAbove
  replace hv : ∀ u ∈ Real.log '' K, ρ * u ≤ v := fun u hu ↦ hv (mem_image_of_mem _ hu)
  have h1 := tendstoUniformlyOn_add_sub hf.measurable_log_comp_exp hf.tendsto_log_exp_add_sub
    hL.isBounded
  have h2 := (Real.uniformContinuousOn_exp_Iic (v + 1)).comp_tendstoUniformlyOn_eventually
    (TendstoUniformlyOn.eventually_forall_le (lt_add_one v) h1 hv)
    (fun u hu ↦ (hv u hu).trans (lt_add_one v).le) h1
  rw [Metric.tendstoUniformlyOn_iff] at h2 ⊢
  intro ε hε
  filter_upwards [Real.tendsto_log_atTop.eventually (h2 ε hε), hf.eventually_pos,
    eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (Real.exp_pos b)).eventually
      (eventually_forall_ge_atTop.2 hf.eventually_pos)] with x hx hfx hx0 hfb t ht
  have ht0 : 0 < t := mem_Ioi.1 (hK0 ht)
  have hbt : Real.exp b ≤ t := (Real.le_log_iff_exp_le ht0).1 (hb (mem_image_of_mem _ ht))
  have hftx : 0 < f (t * x) := hfb _ (mul_le_mul_of_nonneg_right hbt hx0.le)
  simpa only [Real.exp_add, Real.exp_sub, Real.exp_log, hx0, ht0, hftx, hfx, mul_comm x, mul_comm ρ,
    ← Real.rpow_def_of_pos] using hx (Real.log t) (mem_image_of_mem _ ht)

/-- **Uniform convergence theorem**, at `0⁺`: if `f` is regularly varying of index `ρ` at `0⁺`, then
`f (t * x) / f x` tends to `t ^ ρ` as `x → 0⁺`, uniformly on the compact sets of `t` in `(0, ∞)`. -/
theorem tendstoUniformlyOn_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) {K : Set ℝ}
    (hK : IsCompact K) (hK0 : K ⊆ Ioi 0) :
    TendstoUniformlyOn (fun x t ↦ f (t * x) / f x) (fun t ↦ t ^ ρ) (𝓝[>] 0) K := by
  have hinv : IsCompact (Inv.inv '' K) :=
    hK.image_of_continuousOn (continuousOn_inv₀.mono fun t ht ↦ (mem_Ioi.1 (hK0 ht)).ne')
  have h1 := (isRegularlyVarying_comp_inv_atTop_iff.2 hf).tendstoUniformlyOn hinv
    (image_subset_iff.2 fun t ht ↦ mem_Ioi.2 (inv_pos.2 (hK0 ht)))
  rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
  intro ε hε
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (h1 ε hε)] with x hx t ht
  simpa only [mul_inv, inv_inv, Real.rpow_neg_eq_inv_rpow] using hx t⁻¹ (mem_image_of_mem _ ht)

/-- If `f` is regularly varying of index `ρ` at `∞`, `v i → ∞` and `u i / v i → t > 0`, then
`f (u i) / f (v i) → t ^ ρ`. -/
theorem tendsto_comp_div {ι : Type*} {m : Filter ι} {u v : ι → ℝ}
    (hf : IsRegularlyVarying f ρ atTop) (hv : Tendsto v m atTop) {t : ℝ} (ht : 0 < t)
    (huv : Tendsto (fun i ↦ u i / v i) m (𝓝 t)) :
    Tendsto (fun i ↦ f (u i) / f (v i)) m (𝓝 (t ^ ρ)) := by
  have hmem : Icc (t / 2) (2 * t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have h1 := hf.tendstoUniformlyOn (K := Icc (t / 2) (2 * t)) isCompact_Icc
    fun s hs ↦ (half_pos ht).trans_le hs.1
  have h2 : TendstoUniformlyOn (fun i s ↦ f (s * v i) / f (v i)) (fun s ↦ s ^ ρ) m
      (Icc (t / 2) (2 * t)) := fun U hU ↦ hv.eventually (h1 U hU)
  refine (h2.tendsto_comp (Real.continuousAt_rpow_const t ρ (.inl ht.ne')).continuousWithinAt
    (tendsto_nhdsWithin_iff.2 ⟨huv, huv.eventually hmem⟩)).congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0] with i hi
  rw [div_mul_cancel₀ _ hi.ne']

/-- If `f` is regularly varying of index `ρ` at `0⁺`, `v i → 0⁺` and `u i / v i → t > 0`, then
`f (u i) / f (v i) → t ^ ρ`. -/
theorem tendsto_comp_div_nhdsGT_zero {ι : Type*} {m : Filter ι} {u v : ι → ℝ}
    (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) (hv : Tendsto v m (𝓝[>] 0)) {t : ℝ} (ht : 0 < t)
    (huv : Tendsto (fun i ↦ u i / v i) m (𝓝 t)) :
    Tendsto (fun i ↦ f (u i) / f (v i)) m (𝓝 (t ^ ρ)) := by
  have h := (isRegularlyVarying_comp_inv_atTop_iff.2 hf).tendsto_comp_div (u := fun i ↦ (u i)⁻¹)
    (tendsto_inv_nhdsGT_zero.comp hv) (inv_pos.2 ht)
    ((huv.inv₀ ht.ne').congr fun i ↦ by simp [div_eq_mul_inv, mul_comm])
  simpa only [Function.comp_apply, inv_inv, Real.rpow_neg_eq_inv_rpow] using h

/-! ### Potter's bounds -/

/-- **Potter's bounds**, at `∞` [BGT87, Theorem 1.5.6 (iii)]: if `f` is regularly varying of index
`ρ` at `∞`, then for every `A > 1` and `δ > 0`,
`f y / f x ≤ A * max ((y / x) ^ (ρ + δ)) ((y / x) ^ (ρ - δ))` for all large `x` and `y`. -/
theorem eventually_div_le_mul_max (hf : IsRegularlyVarying f ρ atTop) {A δ : ℝ} (hA : 1 < A)
    (hδ : 0 < δ) : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop,
      f p.2 / f p.1 ≤ A * max ((p.2 / p.1) ^ (ρ + δ)) ((p.2 / p.1) ^ (ρ - δ)) := by
  have hη : 0 < min δ (Real.log A) := lt_min hδ (Real.log_pos hA)
  have h1 := eventually_abs_sub_sub_le hf.measurable_log_comp_exp hf.tendsto_log_exp_add_sub hη
  have hpos : ∀ᶠ x in atTop, 0 < x ∧ 0 < f x := (eventually_gt_atTop 0).and hf.eventually_pos
  filter_upwards [(Real.tendsto_log_atTop.prodMap Real.tendsto_log_atTop).eventually h1,
    hpos.prod_mk hpos] with ⟨x, y⟩ h2 ⟨⟨hx, hfx⟩, hy, hfy⟩
  simp only [Prod.map_apply, Real.exp_log hx, Real.exp_log hy] at h2
  rw [← Real.log_div hy.ne' hx.ne', ← Real.log_div hfy.ne' hfx.ne'] at h2
  rw [Real.max_rpow_add_rpow_sub (div_pos hy hx) ρ hδ.le, ← Real.exp_log (zero_lt_one.trans hA),
    ← Real.exp_add, ← Real.log_le_iff_le_exp (div_pos hfy hfx)]
  set v := Real.log (y / x)
  have h3 : min δ (Real.log A) * (|v| + 1) ≤ δ * |v| + Real.log A := by
    rw [mul_add, mul_one]
    gcongr
    exacts [min_le_left _ _, min_le_right _ _]
  linarith [le_abs_self (Real.log (f y / f x) - ρ * v)]

/-- If `f` is regularly varying of index `ρ < 0` at `∞` and `δ > 0`, then `f y / f x` is bounded
over the `y ≥ δ * x`, by a constant that does not depend on `x`, for all large `x`. -/
theorem exists_eventually_forall_div_le (hf : IsRegularlyVarying f ρ atTop) (hρ : ρ < 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ M, ∀ᶠ x in atTop, ∀ y, δ * x ≤ y → f y / f x ≤ M := by
  -- Potter's bounds with the exponents `0` and `2 * ρ`
  refine ⟨2 * max 1 (δ ^ (ρ - -ρ)), ?_⟩
  have h := hf.eventually_div_le_mul_max one_lt_two (neg_pos.2 hρ)
  rw [prod_atTop_atTop_eq, eventually_atTop_prod_self] at h
  obtain ⟨X, hX⟩ := h
  filter_upwards [eventually_ge_atTop X, eventually_gt_atTop 0,
    (tendsto_id.const_mul_atTop hδ).eventually_ge_atTop X] with x hx hx0 hδx y hy
  refine (hX x y hx (hδx.trans hy)).trans ?_
  rw [add_neg_cancel, Real.rpow_zero]
  gcongr 2 * max 1 ?_
  exact Real.rpow_le_rpow_of_nonpos hδ ((le_div_iff₀ hx0).2 hy) (by linarith)

/-- If `f` is regularly varying of index `ρ > 0` at `0⁺` and `δ > 0`, then `f y / f x` is bounded
over the `0 < y ≤ δ * x`, by a constant that does not depend on `x`, for all small `x > 0`. -/
theorem exists_eventually_forall_div_le_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0))
    (hρ : 0 < ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, ∀ᶠ x in 𝓝[>] 0, ∀ y, 0 < y → y ≤ δ * x → f y / f x ≤ M := by
  obtain ⟨M, hM⟩ := (isRegularlyVarying_comp_inv_atTop_iff.2 hf).exists_eventually_forall_div_le
    (neg_neg_of_pos hρ) (inv_pos.2 hδ)
  refine ⟨M, (tendsto_inv_nhdsGT_zero.eventually hM).mono fun x hx y hy hyx ↦ ?_⟩
  simpa only [inv_inv] using hx y⁻¹ (by rw [← mul_inv]; exact inv_anti₀ hy hyx)

/-- **Potter's bounds**, at `0⁺`: if `f` is regularly varying of index `ρ` at `0⁺`, then for every
`A > 1` and `δ > 0`, `f y / f x ≤ A * max ((y / x) ^ (ρ + δ)) ((y / x) ^ (ρ - δ))` for all small
`x > 0` and `y > 0`. -/
theorem eventually_div_le_mul_max_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) {A δ : ℝ}
    (hA : 1 < A) (hδ : 0 < δ) : ∀ᶠ p : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0,
      f p.2 / f p.1 ≤ A * max ((p.2 / p.1) ^ (ρ + δ)) ((p.2 / p.1) ^ (ρ - δ)) := by
  have h1 := (isRegularlyVarying_comp_inv_atTop_iff.2 hf).eventually_div_le_mul_max hA hδ
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [(tendsto_inv_nhdsGT_zero.prodMap tendsto_inv_nhdsGT_zero).eventually h1,
    hpos.prod_mk hpos] with ⟨x, y⟩ h2 ⟨hx, hy⟩
  have hpow (s : ℝ) : (y⁻¹ / x⁻¹) ^ (-s) = (y / x) ^ s := by
    rw [Real.rpow_neg_eq_inv_rpow, inv_div_inv, inv_div]
  have h3 : -ρ + δ = -(ρ - δ) := by ring
  have h4 : -ρ - δ = -(ρ + δ) := by ring
  simp only [Prod.map_apply, inv_inv, h3, h4, hpow] at h2
  rwa [max_comm]

/-- **Potter's bounds** on `(0, ∞)` [BGT87, Theorem 1.5.6 (ii)]: if `f` is slowly varying at `∞`,
and bounded away from `0` and from `∞` on `(0, R]` for every `R > 0`, then for every `δ > 0` there
is a constant `A` with `f y / f x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ))` for all `x > 0` and
`y > 0`. -/
theorem exists_forall_div_le_mul_max (hf : IsRegularlyVarying f 0 atTop) {δ : ℝ} (hδ : 0 < δ)
    (hbdd : ∀ R, 0 < R → ∃ m M, 0 < m ∧ ∀ x ∈ Ioc 0 R, f x ∈ Icc m M) :
    ∃ A, ∀ x, 0 < x → ∀ y, 0 < y → f y / f x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  have hP := hf.eventually_div_le_mul_max one_lt_two hδ
  rw [prod_atTop_atTop_eq] at hP
  obtain ⟨X, hX⟩ := eventually_atTop_prod_self.1 hP
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hf.eventually_pos.and (eventually_gt_atTop 0))
  set Z := max X Y
  have hZ0 : 0 < Z := (hY Z (le_max_right _ _)).2
  obtain ⟨m, M, hm, hmM⟩ := hbdd Z hZ0
  have hmM' : 1 ≤ M / m :=
    (one_le_div hm).2 ((hmM Z ⟨hZ0, le_rfl⟩).1.trans (hmM Z ⟨hZ0, le_rfl⟩).2)
  -- replacing `z` by `max z Z` changes `f z` at most by the factor `M / m`
  have hB (z : ℝ) (hz : 0 < z) :
      0 < f z ∧ f z ≤ M / m * f (max z Z) ∧ f (max z Z) ≤ M / m * f z := by
    rcases le_total z Z with h | h
    · obtain ⟨h1, h2⟩ := hmM z ⟨hz, h⟩
      obtain ⟨h3, h4⟩ := hmM Z ⟨hZ0, le_rfl⟩
      have hM : 0 ≤ M / m := zero_le_one.trans hmM'
      have hMm : M / m * m = M := div_mul_cancel₀ M hm.ne'
      rw [max_eq_right h]
      exact ⟨hm.trans_le h1, h2.trans (hMm.symm.trans_le (mul_le_mul_of_nonneg_left h3 hM)),
        h4.trans (hMm.symm.trans_le (mul_le_mul_of_nonneg_left h1 hM))⟩
    · have hfz : 0 < f z := (hY z ((le_max_right _ _).trans h)).1
      rw [max_eq_left h]
      exact ⟨hfz, le_mul_of_one_le_left hfz.le hmM', le_mul_of_one_le_left hfz.le hmM'⟩
  refine ⟨M / m * 2 * (M / m), fun x hx y hy ↦ ?_⟩
  obtain ⟨hfx, -, hx1⟩ := hB x hx
  obtain ⟨-, hy1, -⟩ := hB y hy
  have hx' : 0 < max x Z := hx.trans_le (le_max_left _ _)
  have hy' : 0 < max y Z := hy.trans_le (le_max_left _ _)
  have hfx' : 0 < f (max x Z) := (hY _ ((le_max_right _ _).trans (le_max_right _ _))).1
  have h1 := hX _ _ ((le_max_left X Y).trans (le_max_right x Z))
    ((le_max_left X Y).trans (le_max_right y Z))
  have habs : |Real.log (max y Z / max x Z)| ≤ |Real.log (y / x)| := by
    have hlog (z : ℝ) (hz : 0 < z) : Real.log (max z Z) = max (Real.log z) (Real.log Z) :=
      Real.strictMonoOn_log.monotoneOn.map_max hz hZ0
    rw [Real.log_div hy'.ne' hx'.ne', Real.log_div hy.ne' hx.ne', hlog x hx, hlog y hy]
    exact abs_max_sub_max_le_abs _ _ _
  have hmax {r : ℝ} (hr : 0 < r) : max (r ^ δ) (r ^ (-δ)) = Real.exp (δ * |Real.log r|) := by
    simpa using Real.max_rpow_add_rpow_sub hr 0 hδ.le
  simp only [zero_add, zero_sub] at h1
  rw [hmax (div_pos hy' hx'), div_le_iff₀ hfx'] at h1
  rw [hmax (div_pos hy hx), div_le_iff₀ hfx]
  calc f y
    _ ≤ M / m * f (max y Z) := hy1
    _ ≤ M / m * (2 * Real.exp (δ * |Real.log (max y Z / max x Z)|) * f (max x Z)) := by gcongr
    _ ≤ M / m * (2 * Real.exp (δ * |Real.log (y / x)|) * (M / m * f x)) := by gcongr
    _ = M / m * 2 * (M / m) * Real.exp (δ * |Real.log (y / x)|) * f x := by ring

/-- **Potter's bounds** on `(0, ∞)`, for slow variation at `0⁺`: if `f` is slowly varying at `0⁺`,
and bounded away from `0` and from `∞` on `[R, ∞)` for every `R > 0`, then for every `δ > 0` there
is a constant `A` with `f y / f x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ))` for all `x > 0` and
`y > 0`. -/
theorem exists_forall_div_le_mul_max_nhdsGT_zero (hf : IsRegularlyVarying f 0 (𝓝[>] 0)) {δ : ℝ}
    (hδ : 0 < δ) (hbdd : ∀ R, 0 < R → ∃ m M, 0 < m ∧ ∀ x ∈ Ici R, f x ∈ Icc m M) :
    ∃ A, ∀ x, 0 < x → ∀ y, 0 < y → f y / f x ≤ A * max ((y / x) ^ δ) ((y / x) ^ (-δ)) := by
  have hf' : IsRegularlyVarying (fun x ↦ f x⁻¹) 0 atTop := by
    simpa using isRegularlyVarying_comp_inv_atTop_iff.2 hf
  obtain ⟨A, hA⟩ := hf'.exists_forall_div_le_mul_max hδ fun R hR ↦ by
    obtain ⟨m, M, hm, hmM⟩ := hbdd R⁻¹ (inv_pos.2 hR)
    exact ⟨m, M, hm, fun x hx ↦ hmM x⁻¹ (mem_Ici.2 (inv_anti₀ hx.1 hx.2))⟩
  refine ⟨A, fun x hx y hy ↦ ?_⟩
  simpa only [inv_inv, inv_div_inv, Real.rpow_neg_eq_inv_rpow, inv_div, max_comm] using
    hA x⁻¹ (inv_pos.2 hx) y⁻¹ (inv_pos.2 hy)

/-! ### The logarithm of a regularly varying function -/

/-- If `f` is regularly varying of index `ρ` at `∞`, then `log (f x) / log x` tends to `ρ` as
`x → ∞`. The case `ρ = 0` is [BGT87, Proposition 1.3.6 (i)]. -/
theorem tendsto_log_div_log (hf : IsRegularlyVarying f ρ atTop) :
    Tendsto (fun x ↦ Real.log (f x) / Real.log x) atTop (𝓝 ρ) := by
  suffices h : Tendsto (fun x ↦ Real.log (f (Real.exp x)) / x) atTop (𝓝 ρ) by
    refine (h.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, Real.exp_log hx]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- a point `x` from which the additive form of Potter's bounds holds with the constant `ε / 2`
  obtain ⟨x, hx0, hx⟩ := ((eventually_gt_atTop 0).and (eventually_abs_sub_sub_le
    hf.measurable_log_comp_exp hf.tendsto_log_exp_add_sub (half_pos hε)).curry).exists
  set k := fun x ↦ Real.log (f (Real.exp x))
  filter_upwards [hx, eventually_gt_atTop x,
    eventually_gt_atTop ((|k x - ρ * x| + ε / 2) / (ε / 2))] with y hy hxy hy'
  have hy0 : 0 < y := hx0.trans hxy
  rw [div_lt_iff₀ (half_pos hε)] at hy'
  rw [abs_of_pos (sub_pos.2 hxy)] at hy
  rw [Real.dist_eq, div_sub' hy0.ne', abs_div]
  rw [abs_of_pos hy0, div_lt_iff₀ hy0]
  calc |k y - y * ρ|
    _ = |(k y - k x - ρ * (y - x)) + (k x - ρ * x)| := by ring_nf
    _ ≤ ε / 2 * (y - x + 1) + |k x - ρ * x| := (abs_add_le _ _).trans (by gcongr)
    _ < ε * y := by nlinarith

/-- If `f` is regularly varying of index `ρ` at `0⁺`, then `log (f x) / log x` tends to `ρ` as
`x → 0⁺`. -/
theorem tendsto_log_div_log_nhdsGT_zero (hf : IsRegularlyVarying f ρ (𝓝[>] 0)) :
    Tendsto (fun x ↦ Real.log (f x) / Real.log x) (𝓝[>] 0) (𝓝 ρ) := by
  have h1 := (isRegularlyVarying_comp_inv_atTop_iff.2 hf).tendsto_log_div_log
  simpa [Function.comp_def, div_neg] using (h1.comp tendsto_inv_nhdsGT_zero).neg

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

end IsRegularlyVarying

end Asymptotics
