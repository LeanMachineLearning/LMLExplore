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

/-!
# Expected logarithms of nonnegative functions with mean at most one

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

## Main statements

* `ProbabilityTheory.eintegral_log_nonpos_of_lintegral_le_one`: **Jensen's inequality for the
  logarithm**: `∫⁻ f ∂Q ≤ 1` implies `∫ log f ∂Q ≤ 0`.
* `ProbabilityTheory.eintegral_log_le_eintegral_add_of_lintegral_mul_exp_neg_le`:
  `∫⁻ f * exp (-g) ∂Q ≤ exp c` implies `∫ log f ∂Q ≤ ∫ g ∂Q + c`.
* `ProbabilityTheory.ae_ne_top_of_eintegral_log_one_sub_add_mul_nonpos`: under a finite measure,
  a function with `∫ log (1 - t + t f) ∂Q ≤ 0` for one `t ∈ (0, 1)` is almost surely finite.
* `ProbabilityTheory.lintegral_le_one_iff_forall_eintegral_log_one_sub_add_mul_nonpos`:
  `∫⁻ f ∂Q ≤ 1` exactly when `∫ log (1 - t + t f) ∂Q ≤ 0` for every `t ∈ (0, 1)` (proof of
  [LRR25, Theorem 4.7]). Negated, this is [RW, Theorem 3.14, (3.2)] with `λ` restricted to
  `(0, 1)`: `1 < ∫⁻ f ∂Q` exactly when `0 < ∫ log (1 - t + t f) ∂Q` for some `t ∈ (0, 1)`.
* `ProbabilityTheory.eintegral_log_mul_nonpos`: if `f` and `g` have expectations at most `1`, the
  expected logarithm of `f * g` is nonpositive, although `f * g` can have a large expectation.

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
  -- the positive part of `log Z` is at most `Z`, which has a finite mean
  have hZ_int : EIntegrable (fun ω ↦ ENNReal.log (Z ω)) Q :=
    .inl <| ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) <|
      lintegral_mono fun ω ↦ by
        simpa using ENNReal.toENNReal_log_le_div_add (a := Z ω) one_pos ENNReal.one_ne_top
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

/-- The logarithm of a function with a finite expectation has an integral in the extended reals,
with no measurability assumption. -/
lemma eintegrable_log_of_lintegral_ne_top (h : ∫⁻ ω, f ω ∂Q ≠ ∞) :
    EIntegrable (fun ω ↦ ENNReal.log (f ω)) Q := by
  refine .inl (ne_top_of_le_ne_top h (lintegral_mono fun ω ↦ ?_))
  simpa using ENNReal.toENNReal_log_le_div_add (a := f ω) one_pos ENNReal.one_ne_top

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

end ProbabilityTheory
