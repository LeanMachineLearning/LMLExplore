/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.EValues.Utility.Log
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Basic.ENNReal.Real
import LMLExplore.MeasureTheory.Integral.EReal
import Statlib.EValues.NumeraireExistence
import TauCeti.Topology.Instances.EReal

/-!
# Expected logarithms of nonnegative functions with bounded means

Under a probability measure `Q`, a function `f : Ω → ℝ≥0∞` with `∫⁻ f ∂Q ≤ 1` has a nonpositive
expected logarithm, by Jensen's inequality for Statlib's logarithmic utility. More generally, if
the mean of `f` weighted by `exp (-g)`, for a real function `g`, is at most `exp c`, then the
expected logarithm of `f` is at most `∫ g ∂Q + c`.

The converse of the first statement fails, but it holds along segments: for an almost everywhere
measurable `f`, `∫⁻ f ∂Q ≤ 1` exactly when `∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ∈ (0, 1)`, as
in the proof of [LRR25, Theorem 4.7]. The derivative at `t = 0` of the expected logarithm is
`∫ (f - 1) ∂Q`, so that a nonpositive expected logarithm along the whole segment forces
`∫⁻ f ∂Q ≤ 1`.

Unless stated otherwise, `f : Ω → ℝ≥0∞` is almost everywhere measurable with respect to `Q`.

This equivalence is the form in which the first-order conditions of the reverse information
projection pass from a logarithmic condition, which is concave in the alternative measure, to the
linear condition `∫⁻ dP/dR ∂Q ≤ 1` (`LMLExplore.EValues.Numeraire.Duality`).

Statlib's `boundedLogUtility`, the utility `z ↦ log (N z / (N + z))`, is at most `log z`, and at
least `log z - z / N`. For functions whose means are at most a common finite `C`, the error in the
expected logarithm is thus at most `C / N`, uniformly. Lower bounds on expected logarithms then pass
to the almost everywhere limits of convex combinations of the tails of a sequence of functions.

## Main statements

* `ProbabilityTheory.eintegral_log_nonpos_of_lintegral_le_one`: **Jensen's inequality for the
  logarithm**: `∫⁻ f ∂Q ≤ 1` implies `∫ log f ∂Q ≤ 0`.
* `ProbabilityTheory.eintegral_log_le_eintegral_add_of_lintegral_mul_exp_neg_le`:
  `∫⁻ f * exp (-g) ∂Q ≤ exp c` implies `∫ log f ∂Q ≤ ∫ g ∂Q + c`.
* `ProbabilityTheory.eintegral_log_le_eintegral_log_of_lintegral_mul_inv_le_one`:
  `∫⁻ f * g⁻¹ ∂Q ≤ 1` implies `∫ log f ∂Q ≤ ∫ log g ∂Q`. More generally,
  `ProbabilityTheory.eintegral_log_le_eintegral_log_add_log_of_lintegral_div_le`:
  `∫⁻ f / g ∂Q ≤ C` with `C ≠ 0, ∞` implies `∫ log f ∂Q ≤ ∫ log g ∂Q + log C`.
* `ProbabilityTheory.ae_ne_top_of_eintegral_log_one_sub_add_mul_nonpos`: under a finite measure,
  a function with `∫ log (1 - t + t f) ∂Q ≤ 0` for one `t ∈ (0, 1)` is almost surely finite.
* `ProbabilityTheory.lintegral_le_one_iff_forall_eintegral_log_one_sub_add_mul_nonpos`:
  `∫⁻ f ∂Q ≤ 1` exactly when `∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ∈ (0, 1)` (proof of
  [LRR25, Theorem 4.7]). Negated, this is [RW, Theorem 3.14, (3.2)] with `λ` restricted to
  `(0, 1)`: `1 < ∫⁻ f ∂Q` exactly when `0 < ∫ log (1 - t + t f) ∂Q` for some `t ∈ (0, 1)`.
* `ProbabilityTheory.eintegral_log_mul_nonpos`: if `f` and `g` have expectations at most `1`, the
  expected logarithm of `f * g` is nonpositive, although `f * g` can have a large expectation.
* `ProbabilityTheory.boundedLogUtility_le_log` and
  `ProbabilityTheory.log_le_boundedLogUtility_add`: the bounded approximation of `log z` at level
  `N` is at most `log z`, and at least `log z - z / N`.
* `ProbabilityTheory.eintegral_log_le_eintegral_boundedLogUtility_add`: if `∫⁻ f ∂Q ≤ C < ∞`, then
  `∫ log f ∂Q` is at most the mean of the bounded approximation at level `N`, plus `C / N`.
* `ProbabilityTheory.le_eintegral_log_liminf_of_mem_convexHull`: under a finite measure, for
  measurable functions `E n` with means at most `C < ∞` and expected logarithms at least `a`, if
  convex combinations of `E n, E (n + 1), …` converge almost everywhere, then the expected logarithm
  of their limit inferior is at least `a`.

## Implementation notes

For the converse, `log y ≥ 1 - 1 / y` and `-log y ≤ 1 / y - 1` give, with `x = f` finite,
`∫ (x - 1)⁺ / (1 + t (x - 1)⁺) ∂Q ≤ (1 - t)⁻¹ ∫ (1 - x)⁺ ∂Q`, and `t → 0` with Fatou's lemma gives
`∫ (x - 1)⁺ ∂Q ≤ ∫ (1 - x)⁺ ∂Q`, that is, `∫ x ∂Q ≤ 1`.

The proofs are adapted from `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/Duality.lean`
in `RemyDegenne/Larsson2025Numeraire` at commit `ba7355f`.

The bound for a function weighted by `exp (-g)` is adapted from `maxEPower_le_integral_add` in
`EValuesResearch/ForLMLExplore/EValues/KLInf/Bounds.lean` of `RemyDegenne/evalues_research` at
commit `6db2ef6`, which states it for the e-variables of a null and an integrable `g`. Integrability
is not needed for an integral in `EReal`, which is `⊥` when the positive and the negative parts of
`g` both have an infinite integral.

The bounds for `boundedLogUtility` and the limit of convex combinations are adapted from
`EValuesResearch/ForLMLExplore/EValues/EffectiveSet/IncreasingNull.lean` in the same repository, at
the same commit. The limit uses that `boundedLogUtility` is concave, continuous and bounded above,
the reverse Fatou lemma, and then `N → ∞`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, Theorem 3.14.
-/

public section

open MeasureTheory Set Filter

open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {f : Ω → ℝ≥0∞}

/-- The logarithm of a function with a finite expectation has an integral in the extended reals,
with no measurability assumption. -/
lemma eintegrable_log_of_lintegral_ne_top (h : ∫⁻ ω, f ω ∂Q ≠ ∞) :
    EIntegrable (fun ω ↦ ENNReal.log (f ω)) Q :=
  .inl (ne_top_of_le_ne_top h (lintegral_toENNReal_log_le f Q))

/-- **Jensen's inequality for the logarithm**: a function whose expectation under a probability
measure is at most `1` has a nonpositive expected logarithm. -/
lemma eintegral_log_nonpos_of_lintegral_le_one [IsProbabilityMeasure Q] (hf : AEMeasurable f Q)
    (h : ∫⁻ ω, f ω ∂Q ≤ 1) : ∫ᵉ ω, ENNReal.log (f ω) ∂Q ≤ 0 := by
  have h_jensen := Utility.eintegral_le_map logUtility hf
  simp only [logUtility_apply] at h_jensen
  exact h_jensen.trans (ENNReal.log_le_zero_iff.mpr h)

/-- **Expected logarithm of a function with a weighted mean bound.** For a probability measure `Q`
and a real function `g`, if the mean of `f` weighted by `exp (-g)` is at most `exp c`, then the
expected logarithm of `f` is at most `∫ g ∂Q + c`. The integral of `g` is taken in `EReal`; for an
integrable `g` it is the Bochner integral (Statlib's `eintegral_eq_integral`). -/
lemma eintegral_log_le_eintegral_add_of_lintegral_mul_exp_neg_le [IsProbabilityMeasure Q]
    (hf : AEMeasurable f Q) {g : Ω → ℝ} (hg : AEMeasurable g Q) {c : ℝ}
    (h : ∫⁻ ω, f ω * ENNReal.ofReal (Real.exp (-g ω)) ∂Q ≤ ENNReal.ofReal (Real.exp c)) :
    ∫ᵉ ω, ENNReal.log (f ω) ∂Q ≤ ∫ᵉ ω, (g ω : EReal) ∂Q + c := by
  set Z : Ω → ℝ≥0∞ := fun ω ↦ f ω * ENNReal.ofReal (Real.exp (-g ω)) with hZ_def
  have hZ : AEMeasurable Z Q := by fun_prop
  rcases eq_or_ne (∫ᵉ ω, (g ω : EReal) ∂Q) ⊤ with hg_top | hg_top
  · simp [hg_top]
  have hZ_int : EIntegrable (fun ω ↦ ENNReal.log (Z ω)) Q :=
    eintegrable_log_of_lintegral_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  -- Jensen's inequality for `Z`
  have hZ_le : ∫ᵉ ω, ENNReal.log (Z ω) ∂Q ≤ c := by
    refine (Utility.eintegral_le_map logUtility hZ).trans ?_
    rw [logUtility_apply, ← ENNReal.log_ofReal_exp]
    exact ENNReal.log_le_log h
  calc ∫ᵉ ω, ENNReal.log (f ω) ∂Q
  _ = ∫ᵉ ω, ((g ω : EReal) + ENNReal.log (Z ω)) ∂Q := eintegral_congr fun ω ↦ by
    rw [hZ_def, ENNReal.log_mul_add, ENNReal.log_ofReal_exp, add_left_comm, ← EReal.coe_add]
    simp
  _ = ∫ᵉ ω, (g ω : EReal) ∂Q + ∫ᵉ ω, ENNReal.log (Z ω) ∂Q :=
    eintegral_add (by fun_prop) (by fun_prop) hZ_int
      (.inr (ne_top_of_le_ne_top (EReal.coe_ne_top c) hZ_le)) (.inl hg_top)
  _ ≤ ∫ᵉ ω, (g ω : EReal) ∂Q + c := by gcongr

/-- **Comparison of expected logarithms.** For a probability measure `Q`, if the mean of `f * g⁻¹`
is at most `1`, then the expected logarithm of `f` is at most that of `g`. -/
lemma eintegral_log_le_eintegral_log_of_lintegral_mul_inv_le_one [IsProbabilityMeasure Q]
    (hf : AEMeasurable f Q) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g Q)
    (h : ∫⁻ ω, f ω * (g ω)⁻¹ ∂Q ≤ 1) :
    ∫ᵉ ω, ENNReal.log (f ω) ∂Q ≤ ∫ᵉ ω, ENNReal.log (g ω) ∂Q := by
  rcases eq_or_ne (∫ᵉ ω, ENNReal.log (g ω) ∂Q) ⊥ with hg_bot | hg_bot
  · -- `(log g)⁻ ≤ (log f)⁻ + (log (f / g))⁺`, so that the expected logarithm of `f` is also `⊥`
    rw [hg_bot, le_bot_iff]
    by_contra hf_bot
    have hfg := ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top h)
      (lintegral_toENNReal_log_le _ Q)
    refine eintegral_ne_bot_iff_lintegral_ne_top.2 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
      ⟨hfg, eintegral_ne_bot_iff_lintegral_ne_top.1 hf_bot⟩) ?_) hg_bot
    rw [← lintegral_add_left' (by fun_prop)]
    refine lintegral_mono fun ω ↦ ?_
    simpa [div_eq_mul_inv, ENNReal.log_inv] using
      ENNReal.toENNReal_log_div_le_add 1 (f ω) (g ω)
  rcases eq_or_ne (∫ᵉ ω, ENNReal.log (g ω) ∂Q) ⊤ with hg_top | hg_top
  · simp [hg_top]
  -- `g` is almost everywhere the exponential of a real function
  have hg0 := ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top hg hg_bot hg_top
  have hlog : ∀ᵐ ω ∂Q, ((ENNReal.log (g ω)).toReal : EReal) = ENNReal.log (g ω) :=
    hg0.mono fun ω hω ↦ EReal.coe_toReal (by simpa using hω.2) (by simpa using hω.1)
  have key := eintegral_log_le_eintegral_add_of_lintegral_mul_exp_neg_le hf
    (g := fun ω ↦ (ENNReal.log (g ω)).toReal) (by fun_prop) (c := 0) ?_
  · rwa [eintegral_congr_ae hlog, EReal.coe_zero, add_zero] at key
  · refine (lintegral_congr_ae ?_).trans_le (h.trans_eq (by simp))
    filter_upwards [hlog] with ω hω
    rw [← ENNReal.log_eq_iff, ENNReal.log_mul_add, ENNReal.log_mul_add, ENNReal.log_ofReal_exp,
      ENNReal.log_inv, EReal.coe_neg, hω]

/-- **Comparison of expected logarithms, up to a constant.** For a probability measure `Q` and a
constant `C ≠ 0, ∞`, if the mean of `f / g` is at most `C`, then the expected logarithm of `f` is at
most that of `g` plus `log C`. -/
lemma eintegral_log_le_eintegral_log_add_log_of_lintegral_div_le [IsProbabilityMeasure Q]
    (hf : AEMeasurable f Q) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g Q) {C : ℝ≥0∞} (hC0 : C ≠ 0)
    (hC : C ≠ ∞) (h : ∫⁻ ω, f ω / g ω ∂Q ≤ C) :
    ∫ᵉ ω, ENNReal.log (f ω) ∂Q ≤ ∫ᵉ ω, ENNReal.log (g ω) ∂Q + ENNReal.log C := by
  rw [← eintegral_log_const_mul hC0 hC hg]
  refine eintegral_log_le_eintegral_log_of_lintegral_mul_inv_le_one hf (hg.const_mul C) ?_
  calc ∫⁻ ω, f ω * (C * g ω)⁻¹ ∂Q
  _ = C⁻¹ * ∫⁻ ω, f ω / g ω ∂Q := by
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hC0)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.mul_inv (.inl hC0) (.inl hC), div_eq_mul_inv]
    ring
  _ ≤ C⁻¹ * C := by gcongr
  _ = 1 := ENNReal.inv_mul_cancel hC0 hC

/-- Under a finite measure, a function `f` with `∫ log (1 - t + t f) ∂Q ≤ 0` for some
`t ∈ (0, 1)` is almost everywhere finite. -/
lemma ae_ne_top_of_eintegral_log_one_sub_add_mul_nonpos [IsFiniteMeasure Q]
    (hf : AEMeasurable f Q) {t : ℝ≥0∞} (ht0 : t ≠ 0) (ht1 : t < 1)
    (h : ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0) : ∀ᵐ ω ∂Q, f ω ≠ ∞ := by
  -- the negative part of `log (1 - t + t f)` is at most `-log (1 - t)`, which is finite
  have h_neg : ∫⁻ ω, (-ENNReal.log (1 - t + t * f ω)).toENNReal ∂Q ≠ ∞ := by
    have h_ne : (-ENNReal.log (1 - t)).toENNReal ≠ ∞ := by
      rw [ne_eq, EReal.toENNReal_eq_top_iff, EReal.neg_eq_top_iff, ENNReal.log_eq_bot_iff]
      exact (tsub_pos_of_lt ht1).ne'
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (-ENNReal.log (1 - t)).toENNReal ∂Q)
      (by simp [lintegral_const, ENNReal.mul_eq_top, h_ne]) (lintegral_mono fun ω ↦ ?_)
    exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ENNReal.log_le_log le_self_add))
  -- so is its positive part, which is infinite where `f` is
  have h_pos : ∫⁻ ω, (ENNReal.log (1 - t + t * f ω)).toENNReal ∂Q ≠ ∞ :=
    ne_top_of_le_ne_top h_neg (eintegral_nonpos_iff_lintegral_le.mp h)
  filter_upwards [ae_lt_top' (by fun_prop) h_pos] with ω hω h_top
  simp [h_top, ENNReal.mul_top ht0] at hω

/-- For `t ∈ [0, 1)` and a finite `x`, `log (1 - t + t x)` in `ℝ≥0∞` is the real logarithm. -/
private lemma log_one_sub_ofReal_add_ofReal_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {x : ℝ≥0∞}
    (hx : x ≠ ∞) :
    ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * x) =
      (Real.log (1 - t + t * x.toReal) : EReal) := by
  rw [← ENNReal.ofReal_toReal hx,
    ENNReal.one_sub_ofReal_add_ofReal_mul_ofReal ht0 ht1.le ENNReal.toReal_nonneg,
    ENNReal.log_ofReal_of_pos (by nlinarith [x.toReal_nonneg]),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]

/-- An almost everywhere finite function `f` with `∫ log (1 - t + t f) ∂Q ≤ 0` for some
`t ∈ (0, 1)` has `∫ (f - 1)⁺ / (1 + t (f - 1)⁺) ∂Q ≤ (1 - t)⁻¹ ∫ (1 - f)⁺ ∂Q`. -/
private lemma lintegral_ofReal_max_sub_one_div_le (hf_top : ∀ᵐ ω ∂Q, f ω ≠ ∞)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (h : ∫ᵉ ω, ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω) ∂Q ≤ 0) :
    ∫⁻ ω, ENNReal.ofReal (max ((f ω).toReal - 1) 0 / (1 + t * max ((f ω).toReal - 1) 0)) ∂Q ≤
      (∫⁻ ω, ENNReal.ofReal (max (1 - (f ω).toReal) 0) ∂Q) * (ENNReal.ofReal (1 - t))⁻¹ := by
  have h1t : 0 < 1 - t := by linarith
  -- the positive part of the logarithm is above `t` times the left integrand
  have h_lhs : ∫⁻ ω, ENNReal.ofReal t * ENNReal.ofReal (max ((f ω).toReal - 1) 0 /
        (1 + t * max ((f ω).toReal - 1) 0)) ∂Q ≤
      ∫⁻ ω, (ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω)).toENNReal ∂Q := by
    refine lintegral_mono_ae ?_
    filter_upwards [hf_top] with ω hω
    rw [log_one_sub_ofReal_add_ofReal_mul ht0.le ht1 hω, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_mul ht0.le, ← mul_div_assoc]
    exact (ENNReal.ofReal_le_ofReal (Real.mul_max_sub_one_div_le_max_log ht0.le)).trans_eq
      (by simp)
  -- the negative part of the logarithm is below `t` times the right integrand
  have h_rhs : ∫⁻ ω, (-ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω)).toENNReal ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal t *
        (ENNReal.ofReal (max (1 - (f ω).toReal) 0) * (ENNReal.ofReal (1 - t))⁻¹) ∂Q := by
    refine lintegral_mono_ae ?_
    filter_upwards [hf_top] with ω hω
    calc (-ENNReal.log (1 - ENNReal.ofReal t + ENNReal.ofReal t * f ω)).toENNReal
    _ = ENNReal.ofReal (max (-Real.log (1 - t + t * (f ω).toReal)) 0) := by
      rw [log_one_sub_ofReal_add_ofReal_mul ht0.le ht1 hω, ← EReal.coe_neg,
        EReal.real_coe_toENNReal]
      simp
    _ ≤ ENNReal.ofReal (t * max (1 - (f ω).toReal) 0 / (1 - t)) := ENNReal.ofReal_le_ofReal
      (Real.max_neg_log_le_mul_max_one_sub_div ht0.le ENNReal.toReal_nonneg ht1)
    _ = _ := by
      rw [mul_div_assoc, ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_div_of_pos h1t, div_eq_mul_inv]
  have h_le := (h_lhs.trans (eintegral_nonpos_iff_lintegral_le.mp h)).trans h_rhs
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h1t).ne')] at h_le
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top).mp
    h_le

/-- An almost everywhere finite function `f` with `∫ log (1 - t + t f) ∂Q ≤ 0` for every
`t ∈ (0, 1)` has `∫ (f - 1)⁺ ∂Q ≤ ∫ (1 - f)⁺ ∂Q`. -/
private lemma lintegral_ofReal_max_sub_one_le (hf : AEMeasurable f Q) (hf_top : ∀ᵐ ω ∂Q, f ω ≠ ∞)
    (h : ∀ t ∈ Ioo (0 : ℝ≥0∞) 1, ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0) :
    ∫⁻ ω, ENNReal.ofReal (max ((f ω).toReal - 1) 0) ∂Q ≤
      ∫⁻ ω, ENNReal.ofReal (max (1 - (f ω).toReal) 0) ∂Q := by
  set x : Ω → ℝ := fun ω ↦ (f ω).toReal with hx_def
  set B : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (1 - x ω) 0) ∂Q with hB_def
  -- `t → 0` along `(n + 2)⁻¹`, with Fatou's lemma
  set t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹ with ht_def
  have ht0 (n : ℕ) : 0 < t n := by positivity
  have ht1 (n : ℕ) : t n < 1 := inv_lt_one_of_one_lt₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have ht_lim : Tendsto t atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h_bound : Tendsto (fun n ↦ B * (ENNReal.ofReal (1 - t n))⁻¹) atTop (𝓝 B) := by
    have h1 : Tendsto (fun n ↦ ENNReal.ofReal (1 - t n)) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim)
    have h2 : Tendsto (fun n ↦ (ENNReal.ofReal (1 - t n))⁻¹) atTop (𝓝 1) := by
      simpa using h1.inv
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inl one_ne_zero) (a := B)
  calc ∫⁻ ω, ENNReal.ofReal (max (x ω - 1) 0) ∂Q
  _ = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal
        (max (x ω - 1) 0 / (1 + t n * max (x ω - 1) 0))) atTop ∂Q := by
    refine lintegral_congr fun ω ↦ (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).symm
    have h_den : Tendsto (fun n ↦ 1 + t n * max (x ω - 1) 0) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (ht_lim.mul_const (max (x ω - 1) 0))
    have h_lim := (tendsto_const_nhds (x := max (x ω - 1) 0)).div h_den one_ne_zero
    rw [div_one] at h_lim
    exact h_lim
  _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal
        (max (x ω - 1) 0 / (1 + t n * max (x ω - 1) 0)) ∂Q) atTop :=
    lintegral_liminf_le' fun n ↦ by fun_prop
  _ ≤ liminf (fun n ↦ B * (ENNReal.ofReal (1 - t n))⁻¹) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n ↦ lintegral_ofReal_max_sub_one_div_le hf_top
      (ht0 n) (ht1 n) (h _ ⟨ENNReal.ofReal_pos.mpr (ht0 n), ENNReal.ofReal_lt_one.mpr (ht1 n)⟩))
  _ = B := h_bound.liminf_eq

/-- **Expected logarithms along a segment bound the mean** (proof of [LRR25, Theorem 4.7]).
For a probability measure `Q`, an almost everywhere measurable function `f` with
`∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ∈ (0, 1)` has `∫⁻ f ∂Q ≤ 1`. -/
lemma lintegral_le_one_of_forall_eintegral_log_one_sub_add_mul_nonpos [IsProbabilityMeasure Q]
    (hf : AEMeasurable f Q)
    (h : ∀ t ∈ Ioo (0 : ℝ≥0∞) 1, ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0) :
    ∫⁻ ω, f ω ∂Q ≤ 1 := by
  -- Step 1: `f` is almost surely finite.
  have hf_top : ∀ᵐ ω ∂Q, f ω ≠ ∞ :=
    ae_ne_top_of_eintegral_log_one_sub_add_mul_nonpos hf (t := 2⁻¹) (by simp)
      (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
      (h 2⁻¹ ⟨by simp, ENNReal.inv_lt_one.mpr ENNReal.one_lt_two⟩)
  -- Step 2: `∫ (x - 1)⁺ ∂Q ≤ ∫ (1 - x)⁺ ∂Q ≤ 1` for `x = f`.
  set x : Ω → ℝ := fun ω ↦ (f ω).toReal with hx_def
  have hx0 (ω : Ω) : 0 ≤ x ω := ENNReal.toReal_nonneg
  set B : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (max (1 - x ω) 0) ∂Q with hB_def
  have hB : B ≤ 1 := by
    calc B ≤ ∫⁻ _, 1 ∂Q := lintegral_mono fun ω ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (max_le (by linarith [hx0 ω]) zero_le_one)
    _ = 1 := by simp
  have h_pos : ∫⁻ ω, ENNReal.ofReal (max (x ω - 1) 0) ∂Q ≤ B :=
    lintegral_ofReal_max_sub_one_le hf hf_top h
  -- Step 3: `x + (1 - x)⁺ = 1 + (x - 1)⁺`, integrated.
  have h_pt (ω : Ω) : ENNReal.ofReal (x ω) + ENNReal.ofReal (max (1 - x ω) 0) =
      1 + ENNReal.ofReal (max (x ω - 1) 0) := by
    rw [← ENNReal.ofReal_add (hx0 ω) (le_max_right _ _), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (le_max_right _ _)]
    congr 1
    rcases le_total (x ω) 1 with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  have h_int : ∫⁻ ω, f ω ∂Q + B = 1 + ∫⁻ ω, ENNReal.ofReal (max (x ω - 1) 0) ∂Q := by
    rw [lintegral_congr_ae (g := fun ω ↦ ENNReal.ofReal (x ω)) ?_, hB_def,
      ← lintegral_add_left' (by fun_prop), lintegral_congr h_pt,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    filter_upwards [hf_top] with ω hω using (ENNReal.ofReal_toReal hω).symm
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hB) ?_
  rw [h_int]
  gcongr

/-- **Jensen's inequality along a segment**: for a probability measure `Q` and a function `f` with
`∫⁻ f ∂Q ≤ 1`, `∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ≤ 1`. -/
lemma eintegral_log_one_sub_add_mul_nonpos [IsProbabilityMeasure Q] (hf : AEMeasurable f Q)
    (h : ∫⁻ ω, f ω ∂Q ≤ 1) {t : ℝ≥0∞} (ht : t ≤ 1) :
    ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0 := by
  refine eintegral_log_nonpos_of_lintegral_le_one (by fun_prop) ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top ht)]
  calc 1 - t + t * ∫⁻ ω, f ω ∂Q ≤ 1 - t + t * 1 := by gcongr
  _ = 1 := by rw [mul_one, tsub_add_cancel_of_le ht]

/-- For a probability measure `Q`, `∫⁻ f ∂Q ≤ 1` exactly when `∫ log (1 - t + t f) ∂Q ≤ 0` for
every `t ∈ (0, 1)` (proof of [LRR25, Theorem 4.7]). Negated, this is [RW, Theorem 3.14, (3.2)]
with `λ` restricted to `(0, 1)`: `1 < ∫⁻ f ∂Q` exactly when `0 < ∫ log (1 - t + t f) ∂Q` for some
`t ∈ (0, 1)`. -/
lemma lintegral_le_one_iff_forall_eintegral_log_one_sub_add_mul_nonpos [IsProbabilityMeasure Q]
    (hf : AEMeasurable f Q) :
    ∫⁻ ω, f ω ∂Q ≤ 1 ↔ ∀ t ∈ Ioo (0 : ℝ≥0∞) 1, ∫ᵉ ω, ENNReal.log (1 - t + t * f ω) ∂Q ≤ 0 :=
  ⟨fun h _ ht ↦ eintegral_log_one_sub_add_mul_nonpos hf h ht.2.le,
    lintegral_le_one_of_forall_eintegral_log_one_sub_add_mul_nonpos hf⟩

/-- The logarithm of the product of two functions with finite expectations has an integral in the
extended reals. Only `f` is assumed to be almost everywhere measurable. -/
lemma eintegrable_log_mul {g : Ω → ℝ≥0∞} (hf : AEMeasurable f Q)
    (hf' : ∫⁻ ω, f ω ∂Q ≠ ∞) (hg' : ∫⁻ ω, g ω ∂Q ≠ ∞) :
    EIntegrable (fun ω ↦ ENNReal.log (f ω * g ω)) Q := by
  -- the positive part is at most twice that of the logarithm of the mean of `f` and `g`
  refine .inl (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf', hg'⟩) ?_)
  rw [← lintegral_add_left' hf]
  refine lintegral_mono fun ω ↦ ?_
  calc (ENNReal.log (f ω * g ω)).toENNReal
      ≤ 2 * (ENNReal.log (2⁻¹ * f ω + 2⁻¹ * g ω)).toENNReal := by
        refine (EReal.toENNReal_le_toENNReal (ENNReal.log_mul_le_two_mul_log _ _)).trans_eq ?_
        rw [EReal.toENNReal_mul (by exact_mod_cast zero_le_two)]
        simp
    _ ≤ 2 * (2⁻¹ * f ω + 2⁻¹ * g ω) := by
        gcongr
        simpa using ENNReal.toENNReal_log_le_div_add one_pos ENNReal.one_ne_top
    _ = f ω + g ω := by
        rw [← mul_add, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]

/-- **The expected logarithm of a product.** If `f` and `g` have expectations at most `1` under a
probability measure, the expected logarithm of `f * g` is nonpositive, although `f * g` can have a
large expectation. -/
lemma eintegral_log_mul_nonpos [IsProbabilityMeasure Q] {g : Ω → ℝ≥0∞} (hf : AEMeasurable f Q)
    (hg : AEMeasurable g Q) (hf1 : ∫⁻ ω, f ω ∂Q ≤ 1) (hg1 : ∫⁻ ω, g ω ∂Q ≤ 1) :
    ∫ᵉ ω, ENNReal.log (f ω * g ω) ∂Q ≤ 0 := by
  -- the mean of `f` and `g` has an expectation at most `1`
  have h1 : ∫⁻ ω, 2⁻¹ * f ω + 2⁻¹ * g ω ∂Q ≤ 1 := by
    rw [lintegral_add_left' (hf.const_mul _), lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (by simp)]
    calc 2⁻¹ * ∫⁻ ω, f ω ∂Q + 2⁻¹ * ∫⁻ ω, g ω ∂Q ≤ 2⁻¹ * 1 + 2⁻¹ * 1 := by gcongr
      _ = 1 := by rw [mul_one, ENNReal.inv_two_add_inv_two]
  refine (eintegral_mono fun ω ↦ ENNReal.log_mul_le_two_mul_log (f ω) (g ω)).trans ?_
  rw [eintegral_real_const_mul_of_nonneg zero_le_two]
  exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast zero_le_two)
    (eintegral_log_nonpos_of_lintegral_le_one ((hf.const_mul _).add (hg.const_mul _)) h1)

/-! ### Bounded approximations of the logarithm -/

/-- The bounded approximation of the logarithm at level `N` is at most the logarithm. -/
lemma boundedLogUtility_le_log {N : ℝ} (hN : 0 < N) (z : ℝ≥0∞) :
    boundedLogUtility hN z ≤ ENNReal.log z := by
  rw [boundedLogUtility_apply]
  exact ENNReal.log_monotone (harmonicTrunc_le_left _ _)

/-- The logarithm is above its bounded approximation at level `N` by at most `z / N`. -/
lemma log_le_boundedLogUtility_add {N : ℝ} (hN : 0 < N) (z : ℝ≥0∞) :
    ENNReal.log z ≤ boundedLogUtility hN z + ((z / ENNReal.ofReal N : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  rcases eq_or_ne z ∞ with rfl | hz
  · rw [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, EReal.coe_ennreal_top,
      boundedLogUtility_apply, harmonicTrunc_top, ENNReal.log_ofReal_of_pos hN, EReal.coe_add_top]
    exact le_top
  have hmul : z = harmonicTrunc (ENNReal.ofReal N) z * (1 + z / ENNReal.ofReal N) := by
    have h : 1 + z / ENNReal.ofReal N = z * (z⁻¹ + (ENNReal.ofReal N)⁻¹) := by
      rw [mul_add, ENNReal.mul_inv_cancel hz0 hz, div_eq_mul_inv]
    rw [h, harmonicTrunc, mul_left_comm, ENNReal.inv_mul_cancel (by simp [hz]) (by simp [hz0, hN]),
      mul_one]
  calc ENNReal.log z = boundedLogUtility hN z + ENNReal.log (1 + z / ENNReal.ofReal N) := by
        rw [boundedLogUtility_apply, ← ENNReal.log_mul_add, ← hmul]
    _ ≤ _ := add_le_add le_rfl (ENNReal.log_one_add_le _)

/-- For a function `f` of mean at most `C < ∞` under a measure `Q`, the expected logarithm is above
the mean of the bounded approximation of the logarithm at level `N` by at most `C / N`. -/
lemma eintegral_log_le_eintegral_boundedLogUtility_add (hf : AEMeasurable f Q) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∫⁻ ω, f ω ∂Q ≤ C) {N : ℝ} (hN : 0 < N) :
    ∫ᵉ ω, ENNReal.log (f ω) ∂Q ≤
      ∫ᵉ ω, boundedLogUtility hN (f ω) ∂Q + ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal) := by
  have hN0 : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.2 hN).ne'
  have hbound : ∫⁻ ω, f ω / ENNReal.ofReal N ∂Q ≤ C / ENNReal.ofReal N := by
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hN0)]
    gcongr
  calc ∫ᵉ ω, ENNReal.log (f ω) ∂Q
  _ ≤ ∫ᵉ ω, (boundedLogUtility hN (f ω) + ((f ω / ENNReal.ofReal N : ℝ≥0∞) : EReal)) ∂Q :=
    eintegral_mono fun ω ↦ log_le_boundedLogUtility_add hN _
  _ = ∫ᵉ ω, boundedLogUtility hN (f ω) ∂Q +
      ((∫⁻ ω, f ω / ENNReal.ofReal N ∂Q : ℝ≥0∞) : EReal) := by
    rw [← eintegral_coe_ennreal]
    refine eintegral_add' (by fun_prop) (by fun_prop) ?_ ?_ <;> rw [eintegral_coe_ennreal]
    · simpa using ne_top_of_le_ne_top (ENNReal.div_ne_top hC hN0) hbound
    · exact EReal.coe_ennreal_ne_bot _
  _ ≤ _ := add_le_add le_rfl (EReal.coe_ennreal_le_coe_ennreal_iff.2 hbound)

/-- **Expected logarithms and convex combinations of the tails of a sequence.** Let `E n` be
measurable functions with values in `[0, ∞]` whose means under a finite measure `Q` are at most
`C < ∞` and whose expected logarithms are at least `a`. If convex combinations `F n` of
`E n, E (n + 1), …` converge almost surely, the expected logarithm of their limit inferior is at
least `a`. -/
lemma le_eintegral_log_liminf_of_mem_convexHull [IsFiniteMeasure Q] {E F : ℕ → Ω → ℝ≥0∞}
    {Flim : Ω → ℝ≥0∞} {C : ℝ≥0∞} {a : EReal} (hE : ∀ n, Measurable (E n)) (hC : C ≠ ∞)
    (hEC : ∀ n, ∫⁻ ω, E n ω ∂Q ≤ C) (hEa : ∀ n, a ≤ ∫ᵉ ω, ENNReal.log (E n ω) ∂Q)
    (hF_mem : ∀ n, F n ∈ convexHull ℝ≥0∞ (range fun m ↦ E (n + m)))
    (hF_tendsto : ∀ᵐ ω ∂Q, Tendsto (F · ω) atTop (𝓝 (Flim ω))) :
    a ≤ ∫ᵉ ω, ENNReal.log (liminf (fun n ↦ F n ω) atTop) ∂Q := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun b hb ↦ ?_
  -- Step 1: a bound for the bounded approximation of the logarithm at each level `N`
  have key (N : ℕ) (hN : (0 : ℝ) < N) : (b : EReal) - ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (liminf (fun n ↦ F n ω) atTop) ∂Q := by
    set U := boundedLogUtility hN
    set u : EReal := (b : EReal) - ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal)
    have hUE (n : ℕ) : u ≤ ∫ᵉ ω, U (E n ω) ∂Q := EReal.sub_le_of_le_add
      ((hb.le.trans (hEa n)).trans
        (eintegral_log_le_eintegral_boundedLogUtility_add (hE n).aemeasurable hC (hEC n) hN))
    -- the bounded approximations are concave, so the bound passes to convex combinations
    have hUF (n : ℕ) : F n ∈ {Z | Measurable Z ∧ u ≤ ∫ᵉ ω, U (Z ω) ∂Q} := by
      refine convexHull_min ?_ (convex_eintegral_utility_ge u U.concave U.measurable
        (boundedLogUtility_le hN) (EReal.coe_ne_top _)) (hF_mem n)
      rintro _ ⟨m, rfl⟩
      exact ⟨hE _, hUE _⟩
    calc u ≤ limsup (fun n ↦ ∫ᵉ ω, U (F n ω) ∂Q) atTop :=
          le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ (hUF n).2) (by isBoundedDefault)
      _ ≤ ∫ᵉ ω, limsup (fun n ↦ U (F n ω)) atTop ∂Q :=
          limsup_eintegral_le_of_le_const (fun n ↦ U.measurable.comp (hUF n).1)
            fun n ↦ ae_of_all _ fun ω ↦ boundedLogUtility_le hN _
      _ = ∫ᵉ ω, U (liminf (fun n ↦ F n ω) atTop) ∂Q := by
          refine eintegral_congr_ae ?_
          filter_upwards [hF_tendsto] with ω hω
          rw [hω.liminf_eq]
          exact ((U.continuous.tendsto _).comp hω).limsup_eq
      _ ≤ _ := eintegral_mono fun ω ↦ boundedLogUtility_le_log hN _
  -- Step 2: let the level `N` tend to infinity
  have hlim : Tendsto (fun N : ℕ ↦ (b : EReal) - ((C / ENNReal.ofReal N : ℝ≥0∞) : EReal)) atTop
      (𝓝 b) := by
    have h1 : Tendsto (fun N : ℕ ↦ C / ENNReal.ofReal N) atTop (𝓝 0) := by
      simp_rw [ENNReal.ofReal_natCast]
      exact ENNReal.Tendsto.const_div ENNReal.tendsto_nat_nhds_top (.inr hC)
        |>.trans_eq (by simp)
    have h2 : Tendsto (fun N : ℕ ↦ -((C / ENNReal.ofReal N : ℝ≥0∞) : EReal)) atTop (𝓝 0) := by
      simpa using ((continuous_coe_ennreal_ereal.tendsto 0).comp h1).neg
    simpa [sub_eq_add_neg] using EReal.Tendsto.add (tendsto_const_nhds (x := (b : EReal))) h2
      (.inl (EReal.coe_ne_top b)) (.inl (EReal.coe_ne_bot b))
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact key N (by exact_mod_cast hN)

end ProbabilityTheory
