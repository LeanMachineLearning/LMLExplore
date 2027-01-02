/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Log.TruncLog
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import TauCeti.Data.ENat.ENNReal

/-!
# Finite sums, differences, monotone convergence and Fatou's lemma for the extended integral

Statlib's extended integral `∫ᵉ x, f x ∂μ` of a function `f` with values in `EReal` is the
difference of the lower Lebesgue integrals of its positive and negative parts. Truncating `f`
above at `k` leaves its negative part unchanged, and the positive parts of the truncations
`min f k` increase to that of `f`, so a bound on the extended integrals of the truncations is a
bound on the extended integral of `f`.

For `f = log E` with `E` nonnegative, the truncations are bounded by real integrals: mixing `E`
with a constant `ε ∈ (0, 1)` bounds its logarithm below, at a cost of at most `- log (1 - ε)`.

Fatou's lemma `∫ liminf f n ≤ liminf ∫ f n` holds for functions whose negative parts are bounded
by a common function of finite integral; it follows from the reverse Fatou lemma, for functions
whose positive parts are bounded in this way, applied to `-f n`. The reverse lemma is Statlib's
`limsup_eintegral_le` without its side condition. Integrating the inequality [LRR25, (4.5)] bounds
`∫ min (|u|, u²)` for `u = log a - log b` by the expected logarithms of `m / a` and `m / b`, with
`m` the midpoint of `a` and `b`; Larsson, Ramdas and Ruf use it to show that the log-densities
`log p_n` of members of a convex null are Cauchy in `L¹(Q)` when
`sup_{P'} ∫ log (p' / p_n) dQ → 0` [LRR25, proof of Corollary 4.10].

The extended integral of a finite sum is the sum of the extended integrals when none of them is
`⊥`, by induction from Statlib's `eintegral_add`. This lemma is adapted from
`EValuesResearch/Results/SaturationAux.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`. The lemmas `bot_lt_eintegral_of_le` and
`setEIntegral_log_eq_eintegral_log_piecewise` are adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/LogOptimal.lean` in the paper project
`RemyDegenne/Larsson2025Numeraire` at commit `77e709e01f193a2587166f5dfb93ba20dc67b12d`, and
`eintegral_liminf_le` from `eintegral_le_liminf_eintegral` in
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/EntropyMinimizing.lean` of the same project
at commit `d4a60a9b6c32`, which states it for an almost everywhere limit, and
`lintegral_min_abs_log_sub_sq_div_nine_le` from the lemma of the same name there, stated for
`(a + b) / 2` rather than `2⁻¹ * a + 2⁻¹ * b`. The lemma `eintegral_log_ofReal_mul_pow_toNat` is
adapted from a step of
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in the paper project
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`.

## Main statements

* `MeasureTheory.eintegral_finsetSum`: the extended integral of a finite sum of functions whose
  extended integrals are not `⊥` is the sum of their extended integrals.
* `MeasureTheory.EIntegrable.add`: the sum of two functions that have an extended integral has one,
  if the sum of the two integrals is not of the form `⊥ + ⊤`.
* `MeasureTheory.eintegral_coe_sub_coe_ennreal`: the extended integral of `f - k`, for an integrable
  real function `f` and an almost everywhere measurable `k` with values in `[0, ∞]`, is
  `∫ f - ∫⁻ k`.
* `MeasureTheory.eintegral_le_of_forall_min_le`: if the extended integrals of the truncations
  `min f k`, `k ∈ ℕ`, are at most `D`, so is the extended integral of `f`.
* `MeasureTheory.eintegral_min_log_le_integral_truncLog_sub`: under a probability measure, the
  extended integral of `min (log E) k` is at most the integral of the truncated logarithm
  `ENNReal.truncLog k ((1 - ε) E + ε)`, minus `log (1 - ε)`.
* `EReal.le_of_forall_le_sub_log_one_sub`: a bound `x ≤ D - log (1 - ε)` for every
  `ε ∈ (0, 1)` gives `x ≤ D`, which removes the cost of the mixing constant.
* `MeasureTheory.eintegral_log_le_of_forall_integral_truncLog_le`: under a probability measure, a
  bound `D` on the integrals of the truncated logarithms `ENNReal.truncLog k ((1 - ε) E + ε)`, for
  every level `k` and every `ε ∈ (0, 1)`, is a bound on the extended integral of `log E`.
* `MeasureTheory.exists_lt_integral_truncLog_of_lt_eintegral_log`: under a probability measure,
  if the extended integral of `log E` exceeds `a - log (1 - ε)`, then the integral of the truncated
  logarithm `ENNReal.truncLog k ((1 - ε) E + ε)` exceeds `a` for some level `k`.
* `MeasureTheory.integral_truncLog_le_of_eventually_eq`: **dominated convergence** for truncated
  logarithms of functions bounded below by `ε > 0`, when they are eventually equal to their limit.
* `MeasureTheory.exists_integrable_truncLog_lt_integral`: if the extended integral of `log f`
  exceeds a real `a`, and the negative part of `log f` has a finite mean, then so does the integral
  of the truncated logarithm `ENNReal.truncLog c f` for some level `c`.
* `MeasureTheory.ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top`: if the extended integral
  of `log f` is finite, then `f` is almost everywhere positive and finite.
* `MeasureTheory.lintegral_toENNReal_log_le`: for every measure and every `f`, the integral of the
  positive part of `log f` is at most `∫⁻ f`.
* `MeasureTheory.ae_ne_top_of_lintegral_toENNReal_log_ne_top`: if the positive part of `log f`
  has a finite mean, then `f` is almost everywhere finite.
* `MeasureTheory.bot_lt_eintegral_of_le`: under a finite measure, the extended integral of a
  function almost everywhere at least some `b ≠ ⊥` is not `⊥`.
* `MeasureTheory.ae_eq_zero_of_eintegral_nonpos`: an almost everywhere nonnegative function with
  a nonpositive extended integral is almost everywhere zero.
* `MeasureTheory.setEIntegral_log_eq_eintegral_log_piecewise`: the extended integral of `log f`
  over a measurable set `s` is that over the whole space of the logarithm of `f` replaced by `1`
  outside `s`.
* `MeasureTheory.limsup_eintegral_le_of_toENNReal_le`: the **reverse Fatou lemma** for the extended
  integral of functions whose positive parts are bounded by a common function of finite integral.
* `MeasureTheory.limsup_eintegral_le_of_le_const`: the same under a finite measure for functions
  bounded above by a common real.
* `MeasureTheory.eintegral_liminf_le`: **Fatou's lemma** for the extended integral of functions
  whose negative parts are bounded by a common function of finite integral.
* `MeasureTheory.lintegral_min_abs_log_sub_sq_div_nine_le`: the inequality [LRR25, (4.5)] in
  expectation, `∫ min (|u|, u²) / 9 ≤ ∫ log (m / a) + ∫ log (m / b)` for `u = log a - log b`
  and `m = (a + b) / 2`, under a finite measure.
* `MeasureTheory.eintegral_trim`: a function measurable for a sub-σ-algebra has the same extended
  integral for a measure and for its restriction to this σ-algebra.
* `MeasureTheory.eintegral_add_const`: under a probability measure, the extended integral of
  `f + c`, for a constant `c ≠ ⊥, ⊤`, is that of `f` plus `c`.
* `MeasureTheory.eintegral_log_const_mul`: under a probability measure, the extended integral of
  `log (c * f)`, for a constant `c ≠ 0, ∞`, is that of `log f` plus `log c`.
* `MeasureTheory.eintegral_log_ofReal_mul_pow_toNat`: under a probability measure, the extended
  integral of `log (c * r ^ f)`, for `c, r > 0` and a function `f` with values in `WithTop ℕ` and
  with a finite mean, such as an alarm time, is `log c + (∫⁻ f) * log r`.
* `MeasureTheory.eintegral_log_ofReal_le_integral_log_add_log`: under a finite measure, the
  extended integral of `log f⁺`, for a real function `f ≤ K * h` with `log h` integrable, is at most
  `∫ (log K + log h)`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4.
-/

public section

open scoped ENNReal

namespace EReal

/-- **Removing the mixing constant.** Mixing with a constant `ε`, as in `(1 - ε) x + ε`, costs
`- log (1 - ε)`, which tends to `0` with `ε`: a bound `x ≤ D - log (1 - ε)` for every
`ε ∈ (0, 1)` gives `x ≤ D`. -/
lemma le_of_forall_le_sub_log_one_sub {x : EReal} {D : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → x ≤ ((D - Real.log (1 - ε) : ℝ) : EReal)) : x ≤ D := by
  refine le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hη : 0 < z - D := _root_.sub_pos.2 (EReal.coe_lt_coe_iff.1 hz)
  have hexp : Real.exp (-(z - D)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h' := h (1 - Real.exp (-(z - D))) (by linarith) (by linarith [Real.exp_pos (-(z - D))])
  rwa [sub_sub_cancel, Real.log_exp, sub_neg_eq_add, add_sub_cancel] at h'

end EReal

namespace MeasureTheory

/-- A sum of two functions that have an extended integral has one, if the sum of the integrals is
not of the form `⊥ + ⊤` or `⊤ + ⊥`. Under these hypotheses, Statlib's `eintegral_add` gives its
value. -/
theorem EIntegrable.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → EReal}
    (hf_int : EIntegrable f μ) (hg_int : EIntegrable g μ) (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (h_bot_top : ∫ᵉ x, f x ∂μ ≠ ⊥ ∨ ∫ᵉ x, g x ∂μ ≠ ⊤)
    (h_top_bot : ∫ᵉ x, f x ∂μ ≠ ⊤ ∨ ∫ᵉ x, g x ∂μ ≠ ⊥) :
    EIntegrable (fun x ↦ f x + g x) μ := by
  by_cases h : ∫ᵉ x, f x ∂μ ≠ ⊥ ∧ ∫ᵉ x, g x ∂μ ≠ ⊥
  · exact eintegrable_add_of_ne_bot hf hg h.1 h.2
  -- Otherwise neither integral is `⊤`, and both positive parts have a finite integral.
  have hf_top : ∫ᵉ x, f x ∂μ ≠ ⊤ := by grind
  have hg_top : ∫ᵉ x, g x ∂μ ≠ ⊤ := by grind
  refine .inl (ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨lintegral_toENNReal_ne_top_of_eintegral_ne_top hf_int hf_top,
      lintegral_toENNReal_ne_top_of_eintegral_ne_top hg_int hg_top⟩) ?_)
  rw [← lintegral_add_left' (by fun_prop)]
  exact lintegral_mono fun _ ↦ EReal.toENNReal_add_le

/-- **The extended integral of a finite sum** is the sum of the extended integrals, when none of
them is `⊥`: no sum `⊥ + ⊤` then arises. -/
theorem eintegral_finsetSum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → EReal} (hf : ∀ i ∈ s, AEMeasurable (f i) μ)
    (hf_bot : ∀ i ∈ s, ∫ᵉ x, f i x ∂μ ≠ ⊥) :
    ∫ᵉ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ᵉ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eintegral_zero]
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf hf_bot
    have hsum_bot : ∫ᵉ x, ∑ i ∈ s, f i x ∂μ ≠ ⊥ := by
      rw [ih hf.2 hf_bot.2]
      exact EReal.sum_ne_bot.2 hf_bot.2
    simp_rw [Finset.sum_insert ha]
    rw [eintegral_add hf.1 (Finset.aemeasurable_fun_sum s hf.2)
      (eintegrable_of_eintegral_ne_bot hsum_bot) (.inl hf_bot.1) (.inr hsum_bot), ih hf.2 hf_bot.2]

/-- The extended integral of the difference of an integrable real function `f` and of an almost
everywhere measurable function `k` with values in `[0, ∞]` is the difference of the integral of `f`
and of the lower Lebesgue integral of `k`. It is `-∞` when the latter is infinite. -/
theorem eintegral_coe_sub_coe_ennreal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    {k : Ω → ℝ≥0∞} (hf : Integrable f μ) (hk : AEMeasurable k μ) :
    ∫ᵉ x, ((f x : EReal) - (k x : EReal)) ∂μ =
      ((∫ x, f x ∂μ : ℝ) : EReal) - ((∫⁻ x, k x ∂μ : ℝ≥0∞) : EReal) := by
  have hfe := eintegral_eq_integral hf
  rw [eintegral_sub hf.aemeasurable.coe_real_ereal hk.coe_ereal_ennreal
    (eintegrable_of_nonneg fun x ↦ EReal.coe_ennreal_nonneg _) (.inl (by simp [hfe]))
    (.inl (by simp [hfe])), hfe, eintegral_coe_ennreal]

/-- **Monotone convergence for truncations.** If the extended integrals of the truncations
`min f k`, `k ∈ ℕ`, are at most `D`, so is the extended integral of `f`. No measurability
assumption on `f` is needed. -/
theorem eintegral_le_of_forall_min_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → EReal} {D : EReal} (h : ∀ k : ℕ, ∫ᵉ x, min (f x) k ∂μ ≤ D) :
    ∫ᵉ x, f x ∂μ ≤ D := by
  have hmono : Monotone EReal.toENNReal := fun _ _ h ↦ EReal.toENNReal_le_toENNReal h
  have hpos (k : ℕ) (x : Ω) : (min (f x) k).toENNReal = min (f x).toENNReal k := by
    rw [hmono.map_min, show ((k : EReal)) = ((k : ℝ≥0∞) : EReal) by simp, EReal.toENNReal_coe]
  have hneg (k : ℕ) (x : Ω) : (-min (f x) k).toENNReal = (-f x).toENNReal := by
    by_cases hk : f x ≤ k
    · rw [min_eq_left hk]
    · rw [not_le] at hk
      have hk0 : (0 : EReal) ≤ k := by exact_mod_cast Nat.zero_le k
      rw [min_eq_right hk.le, EReal.toENNReal_of_nonpos (by simp),
        EReal.toENNReal_of_nonpos (by simpa using hk0.trans hk.le)]
  have h' (k : ℕ) : ((∫⁻ x, min (f x).toENNReal k ∂μ : ℝ≥0∞) : EReal) -
      ((∫⁻ x, (-f x).toENNReal ∂μ : ℝ≥0∞) : EReal) ≤ D := by
    have := h k
    simp only [eintegral, hpos, hneg] at this
    exact this
  rw [eintegral, lintegral_eq_iSup_lintegral_min_natCast (fun x ↦ (f x).toENNReal)]
  set b := ∫⁻ x, (-f x).toENNReal ∂μ
  by_cases hb : b = ∞
  · rw [hb, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  have hb' : (b : EReal) ≠ ⊤ := by simpa using hb
  have hb'' : (b : EReal) ≠ ⊥ := by simp
  rw [EReal.sub_le_iff_le_add (.inl hb'') (.inl hb')]
  have hk (k : ℕ) : ((∫⁻ x, min (f x).toENNReal k ∂μ : ℝ≥0∞) : EReal) ≤ D + b :=
    (EReal.sub_le_iff_le_add (.inl hb'') (.inl hb')).1 (h' k)
  have hD : 0 ≤ D + b := (EReal.coe_ennreal_nonneg _).trans (hk 0)
  rw [← EReal.coe_toENNReal hD] at hk ⊢
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2
    (iSup_le fun k ↦ EReal.coe_ennreal_le_coe_ennreal_iff.1 (hk k))

/-- Mixing with a constant, in expectation: the extended integral of the truncation at `k` of
`log E` is at most the integral of the truncated logarithm of `(1 - ε) E + ε`, minus
`log (1 - ε)`. -/
theorem eintegral_min_log_le_integral_truncLog_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → ℝ≥0∞} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (k : ℕ) (hint : Integrable
      (fun x ↦ ENNReal.truncLog k (ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε)) μ) :
    ∫ᵉ x, min (ENNReal.log (E x)) k ∂μ ≤
      ((∫ x, ENNReal.truncLog k (ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε) ∂μ -
        Real.log (1 - ε) : ℝ) : EReal) := by
  calc ∫ᵉ x, min (ENNReal.log (E x)) k ∂μ
  _ ≤ ∫ᵉ x, ((ENNReal.truncLog k (ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε) -
      Real.log (1 - ε) : ℝ) : EReal) ∂μ := eintegral_mono fun x ↦ by
    have := ENNReal.min_log_le_truncLog_sub hε0 hε1 (k : ℝ) (E x)
    rwa [EReal.coe_natCast] at this
  _ = ((∫ x, (ENNReal.truncLog k (ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε) -
      Real.log (1 - ε)) ∂μ : ℝ) : EReal) :=
    eintegral_eq_integral (hint.sub (integrable_const _))
  _ = _ := by
    rw [integral_sub hint (integrable_const _), integral_const]
    simp

/-- **A truncation level from the expected logarithm.** Under a probability
measure, if the extended integral of `log E` exceeds `a - log (1 - ε)`, for some `ε ∈ (0, 1)`,
then for some level `k` the integral of the truncated logarithm `ENNReal.truncLog k` of the
mixture `(1 - ε) E + ε` exceeds `a`. -/
theorem exists_lt_integral_truncLog_of_lt_eintegral_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → ℝ≥0∞} (hE : Measurable E) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {a : ℝ}
    (ha : ((a - Real.log (1 - ε) : ℝ) : EReal) < ∫ᵉ x, ENNReal.log (E x) ∂μ) :
    ∃ k : ℕ, a < ∫ x, ENNReal.truncLog k (ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε) ∂μ := by
  by_contra! h
  refine ha.not_ge (eintegral_le_of_forall_min_le fun k ↦
    (eintegral_min_log_le_integral_truncLog_sub hε0 hε1 k
      (ENNReal.integrable_truncLog_comp hε0 ((measurable_const.mul hE).add measurable_const)
        fun _ ↦ le_add_self)).trans ?_)
  exact EReal.coe_le_coe_iff.2 (by linarith [h k])

/-- **The expected logarithm from the mixtures.** Under a probability measure, if for every level
`k` and every `ε ∈ (0, 1)` the integral of the truncated logarithm `ENNReal.truncLog k` of the
mixture `(1 - ε) E + ε` is at most `D`, then the extended integral of `log E` is at most `D`:
truncate the logarithm, mix with `ε`, and let `ε` tend to `0`. -/
theorem eintegral_log_le_of_forall_integral_truncLog_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → ℝ≥0∞} (hE : Measurable E) {D : ℝ}
    (h : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
      ∫ x, ENNReal.truncLog k (ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε) ∂μ ≤ D) :
    ∫ᵉ x, ENNReal.log (E x) ∂μ ≤ D :=
  EReal.le_of_forall_le_sub_log_one_sub fun ε hε0 hε1 ↦ not_lt.1 fun hlt ↦
    let ⟨k, hk⟩ := exists_lt_integral_truncLog_of_lt_eintegral_log hE hε0 hε1 hlt
    (h k ε hε0 hε1).not_gt hk

/-- **Dominated convergence for truncated logarithms.** Let `V k` be measurable functions bounded
below by `ε > 0` which are, almost everywhere, eventually equal to `W`. Under a finite measure, a
bound `D` on the integrals of the truncated logarithms `ENNReal.truncLog c (V k)` is a bound on
the integral of `ENNReal.truncLog c W`. -/
theorem integral_truncLog_le_of_eventually_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {V : ℕ → Ω → ℝ≥0∞} {W : Ω → ℝ≥0∞} {c ε D : ℝ} (hε : 0 < ε)
    (hV : ∀ k, Measurable (V k)) (hVε : ∀ k x, ENNReal.ofReal ε ≤ V k x)
    (hVW : ∀ᵐ x ∂μ, ∀ᶠ k in Filter.atTop, V k x = W x)
    (h : ∀ k, ∫ x, ENNReal.truncLog c (V k x) ∂μ ≤ D) :
    ∫ x, ENNReal.truncLog c (W x) ∂μ ≤ D :=
  le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ ↦ max |Real.log ε| |c|)
    (fun k ↦ ((ENNReal.measurable_truncLog c).comp (hV k)).aestronglyMeasurable)
    (integrable_const _)
    (fun k ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
      (ENNReal.abs_truncLog_le hε (hVε k x)))
    (hVW.mono fun _ hx ↦ tendsto_nhds_of_eventually_eq (hx.mono fun _ hk ↦ congrArg _ hk))) h

/-- **Truncation of an expected logarithm.** Let `f` be measurable, with a logarithm whose negative
part has a finite mean under a finite measure (so `f` is almost everywhere nonzero). If the extended
mean of `log f` exceeds `a`, then for some level `c` the logarithm truncated at `c` is integrable
with mean above `a`: the truncations at the levels `0, 1, 2, …` increase to `log f`. -/
theorem exists_integrable_truncLog_lt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hneg : ∫⁻ x, (-ENNReal.log (f x)).toENNReal ∂μ ≠ ∞) {a : ℝ}
    (ha : (a : EReal) < ∫ᵉ x, ENNReal.log (f x) ∂μ) :
    ∃ c : ℝ, Integrable (fun x ↦ ENNReal.truncLog c (f x)) μ ∧
      a < ∫ x, ENNReal.truncLog c (f x) ∂μ := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, (a : EReal) < ∫ᵉ x, min (ENNReal.log (f x)) (c : EReal) ∂μ := by
    by_contra! h
    exact ha.not_ge (eintegral_le_of_forall_min_le h)
  have hi := ENNReal.integrable_truncLog_comp_of_lintegral_ne_top hf hneg c
  refine ⟨c, hi, ?_⟩
  have heq : ∫ᵉ x, min (ENNReal.log (f x)) (c : EReal) ∂μ =
      ∫ᵉ x, (ENNReal.truncLog c (f x) : EReal) ∂μ := by
    refine eintegral_congr_ae ?_
    filter_upwards [ae_lt_top' (ENNReal.measurable_log.comp hf).neg.ereal_toENNReal.aemeasurable
      hneg] with x hx
    have hx0 : f x ≠ 0 := by
      rintro h0
      simp [h0] at hx
    rw [ENNReal.coe_truncLog hx0, EReal.coe_natCast]
  rw [heq, eintegral_eq_integral hi] at hc
  exact_mod_cast hc

/-- **A finite expected logarithm.** If the extended integral of `log f` is neither `⊥` nor `⊤`,
then `f` is almost everywhere positive and finite. -/
theorem ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ)
    (h_bot : ∫ᵉ x, ENNReal.log (f x) ∂μ ≠ ⊥) (h_top : ∫ᵉ x, ENNReal.log (f x) ∂μ ≠ ⊤) :
    ∀ᵐ x ∂μ, f x ≠ 0 ∧ f x ≠ ∞ := by
  have hf_log : AEMeasurable (fun x ↦ ENNReal.log (f x)) μ := by fun_prop
  filter_upwards [ae_ne_bot_of_eintegral_ne_bot hf_log h_bot,
    ae_ne_top_of_eintegral_ne_top hf_log (eintegrable_of_eintegral_ne_bot h_bot) h_top]
    with x h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- The integral of the positive part of the logarithm of a function is at most the integral of the
function, for every measure and with no measurability assumption. -/
theorem lintegral_toENNReal_log_le {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ≥0∞) (μ : Measure Ω) :
    ∫⁻ ω, (ENNReal.log (f ω)).toENNReal ∂μ ≤ ∫⁻ ω, f ω ∂μ :=
  lintegral_mono fun ω ↦ by
    simpa using ENNReal.toENNReal_log_le_div_add (a := f ω) one_pos ENNReal.one_ne_top

/-- If the positive part of `log f` has a finite mean, then `f` is almost everywhere finite. -/
theorem ae_ne_top_of_lintegral_toENNReal_log_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ)
    (h : ∫⁻ x, (ENNReal.log (f x)).toENNReal ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, f x ≠ ∞ := by
  filter_upwards [ae_lt_top' (by fun_prop) h] with x hx h_top
  simp [h_top] at hx

/-- Under a finite measure, the extended integral of a function that is almost everywhere at least
some `b ≠ ⊥` is not `⊥`. Statlib's `eintegral_lt_top_of_le` is the bound from above. -/
theorem bot_lt_eintegral_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → EReal} {b : EReal} (hf : ∀ᵐ x ∂μ, b ≤ f x) (hb : b ≠ ⊥) :
    ⊥ < ∫ᵉ x, f x ∂μ := by
  refine lt_of_lt_of_le ?_ ((eintegral_const b μ).symm.trans_le (eintegral_mono_ae hf))
  induction b using EReal.rec with
  | bot => exact absurd rfl hb
  | coe b =>
    rw [← EReal.coe_ennreal_toReal (measure_ne_top μ Set.univ), ← EReal.coe_mul]
    exact EReal.bot_lt_coe _
  | top => exact EReal.bot_lt_zero.trans_le (EReal.mul_nonneg le_top (EReal.coe_ennreal_nonneg _))

/-- An almost everywhere nonnegative function with a nonpositive extended integral is almost
everywhere zero. -/
theorem ae_eq_zero_of_eintegral_nonpos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → EReal} (hf_meas : AEMeasurable f μ) (hf : 0 ≤ᵐ[μ] f) (h : ∫ᵉ x, f x ∂μ ≤ 0) :
    f =ᵐ[μ] 0 := by
  rw [eintegral_eq_lintegral_of_nonneg_ae hf, ← EReal.coe_ennreal_zero,
    EReal.coe_ennreal_le_coe_ennreal_iff, nonpos_iff_eq_zero] at h
  filter_upwards [(lintegral_eq_zero_iff' hf_meas.ereal_toENNReal).1 h, hf] with x hx hx0
  exact le_antisymm (EReal.toENNReal_eq_zero_iff.1 hx) hx0

/-- The extended integral of `log f` over a measurable set `s` is the extended integral over the
whole space of the logarithm of the function equal to `f` on `s` and to `1` outside `s`. -/
theorem setEIntegral_log_eq_eintegral_log_piecewise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} [∀ x, Decidable (x ∈ s)] (hs : MeasurableSet s)
    (f : Ω → ℝ≥0∞) :
    ∫ᵉ x in s, ENNReal.log (f x) ∂μ = ∫ᵉ x, ENNReal.log (s.piecewise f 1 x) ∂μ := by
  rw [eintegral_eq_setEIntegral_of_eq_zero (μ := μ) hs (ae_of_all _ fun x hx ↦ by
    rw [Set.piecewise_eq_of_notMem _ _ _ hx, Pi.one_apply, ENNReal.log_one])]
  refine eintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Set.piecewise_eq_of_mem _ _ _ hx]

open Filter in
/-- **The reverse Fatou lemma for the extended integral, dominated version**: measurable functions
`f n` whose positive parts are almost everywhere at most a common function `g` with `∫⁻ g < ∞` have
`limsup ∫ f n ≤ ∫ limsup f n`. Statlib's `limsup_eintegral_le` has an additional hypothesis on the
integrals of the positive and negative parts. -/
theorem limsup_eintegral_le_of_toENNReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) {g : Ω → ℝ≥0∞}
    (h_bound : ∀ n, EReal.toENNReal ∘ f n ≤ᵐ[μ] g) (h_fin : ∫⁻ x, g x ∂μ ≠ ∞) :
    limsup (fun n ↦ ∫ᵉ x, f n x ∂μ) atTop ≤ ∫ᵉ x, limsup (fun n ↦ f n x) atTop ∂μ := by
  refine limsup_eintegral_le hf h_bound h_fin (.inl ?_)
  refine ne_top_of_le_ne_top (EReal.coe_ennreal_eq_top_iff.not.mpr h_fin) ?_
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_mono_ae (h_bound n))

open Filter in
/-- **The reverse Fatou lemma for functions bounded above**: under a finite measure, measurable
functions `f n` that are almost everywhere at most a common real `B` have
`limsup ∫ f n ≤ ∫ limsup f n`. -/
theorem limsup_eintegral_le_of_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) {B : ℝ}
    (hB : ∀ n, ∀ᵐ x ∂μ, f n x ≤ B) :
    limsup (fun n ↦ ∫ᵉ x, f n x ∂μ) atTop ≤ ∫ᵉ x, limsup (fun n ↦ f n x) atTop ∂μ :=
  limsup_eintegral_le_of_toENNReal_le hf (g := fun _ ↦ (B : EReal).toENNReal)
    (fun n ↦ (hB n).mono fun _ hx ↦ EReal.toENNReal_le_toENNReal hx)
    (by simp [ENNReal.mul_eq_top])

open Filter in
/-- **Fatou's lemma for the extended integral**: measurable functions `f n` whose negative parts
are almost everywhere at most a common function `g` with `∫⁻ g < ∞` have
`∫ liminf f n ≤ liminf ∫ f n`. -/
theorem eintegral_liminf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) {g : Ω → ℝ≥0∞}
    (h_bound : ∀ n, EReal.toENNReal ∘ (fun x ↦ -f n x) ≤ᵐ[μ] g) (h_fin : ∫⁻ x, g x ∂μ ≠ ∞) :
    ∫ᵉ x, liminf (fun n ↦ f n x) atTop ∂μ ≤ liminf (fun n ↦ ∫ᵉ x, f n x ∂μ) atTop := by
  have h_int {φ : Ω → EReal} (hφ : EReal.toENNReal ∘ (fun x ↦ -φ x) ≤ᵐ[μ] g) :
      EIntegrable φ μ :=
    .inr (ne_top_of_le_ne_top h_fin (lintegral_mono_ae hφ))
  -- the negative part of `liminf f n` is also at most `g`
  have h_lim_bound : EReal.toENNReal ∘ (fun x ↦ -liminf (fun n ↦ f n x) atTop) ≤ᵐ[μ] g := by
    filter_upwards [ae_all_iff.2 h_bound] with x hx
    have h : -liminf (fun n ↦ f n x) atTop ≤ (g x : EReal) := by
      rw [← EReal.limsup_neg]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      calc -f n x ≤ max 0 (-f n x) := le_max_right _ _
      _ = ((-f n x).toENNReal : EReal) := EReal.coe_toENNReal_eq_max.symm
      _ ≤ g x := EReal.coe_ennreal_le_coe_ennreal_iff.2 (hx n)
    rw [Function.comp_apply, ← EReal.toENNReal_coe (x := g x)]
    exact EReal.toENNReal_le_toENNReal h
  -- the reverse Fatou lemma applies to `-f n`
  have h_fatou := limsup_eintegral_le_of_toENNReal_le (f := fun n x ↦ -f n x) (fun n ↦ (hf n).neg)
    h_bound h_fin
  have h_lim : ∫ᵉ x, limsup (fun n ↦ -f n x) atTop ∂μ =
      -∫ᵉ x, liminf (fun n ↦ f n x) atTop ∂μ := by
    rw [← eintegral_neg (h_int h_lim_bound)]
    exact eintegral_congr fun x ↦ EReal.limsup_neg
  have h_neg : (fun n ↦ ∫ᵉ x, -f n x ∂μ) = -fun n ↦ ∫ᵉ x, f n x ∂μ :=
    funext fun n ↦ eintegral_neg (h_int (h_bound n))
  rwa [h_lim, h_neg, EReal.limsup_neg, EReal.neg_le_neg_iff] at h_fatou

/-- **The inequality [LRR25, (4.5)] in expectation.** Under a finite measure, for functions `a`
and `b` that are almost everywhere positive and finite, with `u = log a - log b` and
`m = (a + b) / 2`, `∫ min (|u|, u²) / 9 ≤ ∫ log (m / a) + ∫ log (m / b)`. -/
theorem lintegral_min_abs_log_sub_sq_div_nine_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b : Ω → ℝ≥0∞} (ha : AEMeasurable a μ)
    (hb : AEMeasurable b μ) (ha0 : ∀ᵐ x ∂μ, a x ≠ 0) (ha_top : ∀ᵐ x ∂μ, a x ≠ ∞)
    (hb0 : ∀ᵐ x ∂μ, b x ≠ 0) (hb_top : ∀ᵐ x ∂μ, b x ≠ ∞) :
    (∫⁻ x, ENNReal.ofReal (min |Real.log (a x).toReal - Real.log (b x).toReal|
      ((Real.log (a x).toReal - Real.log (b x).toReal) ^ 2) / 9) ∂μ : EReal) ≤
      ∫ᵉ x, ENNReal.log ((a x + b x) / 2 / a x) ∂μ +
        ∫ᵉ x, ENNReal.log ((a x + b x) / 2 / b x) ∂μ := by
  -- both logarithms are at least `log 2⁻¹`, so that their extended integrals are not `⊥`
  have h_ge {x y : ℝ≥0∞} (hx0 : x ≠ 0) (hx : x ≠ ∞) (hxy : x ≤ y) :
      ((Real.log 2⁻¹ : ℝ) : EReal) ≤ ENNReal.log (y / 2 / x) := by
    rw [← ENNReal.log_ofReal_of_pos (by norm_num), ENNReal.log_le_log_iff,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    calc (2 : ℝ≥0∞)⁻¹ = x / 2 / x := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm,
            ENNReal.inv_mul_cancel hx0 hx, mul_one]
    _ ≤ y / 2 / x := by gcongr
  have hA := (bot_lt_eintegral_of_le (ha0.and ha_top |>.mono fun x hx ↦
    h_ge (y := a x + b x) hx.1 hx.2 le_self_add) (EReal.coe_ne_bot _)).ne'
  have hB := (bot_lt_eintegral_of_le (hb0.and hb_top |>.mono fun x hx ↦
    h_ge (y := a x + b x) hx.1 hx.2 le_add_self) (EReal.coe_ne_bot _)).ne'
  rw [← eintegral_add (by fun_prop) (by fun_prop) (eintegrable_of_eintegral_ne_bot hB) (.inl hA)
    (.inr hB), ← eintegral_coe_ennreal]
  refine eintegral_mono_ae ?_
  filter_upwards [ha0, ha_top, hb0, hb_top] with x ha0 ha_top hb0 hb_top
  exact ENNReal.ofReal_min_abs_log_sub_sq_div_nine_le_log_add_log ha0 ha_top hb0 hb_top

/-- A function measurable for a sub-σ-algebra `m` has the same extended integral for a measure and
for its restriction to `m`. This is the version of Mathlib's `lintegral_trim` for `∫ᵉ`. -/
theorem eintegral_trim {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} (hm : m ≤ mΩ)
    {f : Ω → EReal} (hf : Measurable[m] f) : ∫ᵉ x, f x ∂μ.trim hm = ∫ᵉ x, f x ∂μ := by
  rw [trim_eq_map hm, eintegral_map (mβ := m) hf (measurable_id'' hm)]
  simp only [id_eq]

/-- Under a probability measure, the extended integral of `f + c`, for a constant `c ≠ ⊥, ⊤`, is
the extended integral of `f` plus `c`. -/
theorem eintegral_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → EReal} (hf : AEMeasurable f μ) {c : EReal} (hc_bot : c ≠ ⊥)
    (hc_top : c ≠ ⊤) : ∫ᵉ x, f x + c ∂μ = ∫ᵉ x, f x ∂μ + c := by
  rw [eintegral_add' hf aemeasurable_const (by simpa) (by simpa)]
  simp

/-- Under a probability measure, the extended integral of `log (c * f)`, for a constant
`c ≠ 0, ∞`, is the extended integral of `log f` plus `log c`. -/
theorem eintegral_log_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (hf : AEMeasurable f μ) :
    ∫ᵉ x, ENNReal.log (c * f x) ∂μ = ∫ᵉ x, ENNReal.log (f x) ∂μ + ENNReal.log c := by
  simp_rw [ENNReal.log_mul_add, add_comm (ENNReal.log c)]
  exact eintegral_add_const (ENNReal.measurable_log.comp_aemeasurable hf) (by simpa) (by simpa)

/-- **The expected logarithm of a geometric function of a random time.** Under a probability
measure, for an a.e.-measurable `f` with values in `WithTop ℕ` and with a finite mean, and for
`c, r > 0`, the extended integral of `log (c * r ^ f)` is `log c + (∫⁻ f) * log r`. -/
theorem eintegral_log_ofReal_mul_pow_toNat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → WithTop ℕ} (hf : AEMeasurable f μ)
    (hfμ : ∫⁻ ω, ENat.toENNReal (f ω) ∂μ ≠ ∞) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∫ᵉ ω, ENNReal.log (ENNReal.ofReal c * ENNReal.ofReal r ^ ENat.toNat (f ω)) ∂μ =
      ((Real.log c + (∫⁻ ω, ENat.toENNReal (f ω) ∂μ).toReal * Real.log r : ℝ) : EReal) := by
  have hfe : AEMeasurable (fun ω ↦ ENat.toENNReal (f ω)) μ :=
    Measurable.of_discrete.comp_aemeasurable hf
  have hlog (ω : Ω) : ENNReal.log (ENNReal.ofReal c * ENNReal.ofReal r ^ ENat.toNat (f ω)) =
      ((Real.log c + (ENat.toENNReal (f ω)).toReal * Real.log r : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hc.le,
      ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_pow]
    exact congrArg (fun t : ℝ ↦ ((Real.log c + t * Real.log r : ℝ) : EReal))
      (ENat.toReal_toENNReal (f ω)).symm
  have hint := (integrable_toReal_of_lintegral_ne_top hfe hfμ).mul_const (Real.log r)
  have hint' : Integrable (fun ω ↦ Real.log c + (ENat.toENNReal (f ω)).toReal * Real.log r) μ :=
    (integrable_const _).add hint
  rw [eintegral_congr hlog, eintegral_eq_integral hint', integral_add (integrable_const _) hint,
    integral_mul_const]
  rw [integral_toReal hfe (ae_lt_top' hfe hfμ)]
  simp

/-- The extended integral of `log f⁺`, for a real function `f` almost everywhere at most `K * h`,
is at most the integral of `log K + log h`, when `log h` is integrable for a finite measure. No sign
of `K` or `h` is assumed: `Real.log` is the logarithm of the absolute value. -/
theorem eintegral_log_ofReal_le_integral_log_add_log {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f h : Ω → ℝ} {K : ℝ}
    (hh : Integrable (fun x ↦ Real.log (h x)) μ) (hf : ∀ᵐ x ∂μ, f x ≤ K * h x) :
    ∫ᵉ x, ENNReal.log (ENNReal.ofReal (f x)) ∂μ ≤
      ((∫ x, (Real.log K + Real.log (h x)) ∂μ : ℝ) : EReal) := by
  have hint : Integrable (fun x ↦ Real.log K + Real.log (h x)) μ := (integrable_const _).add hh
  rw [← eintegral_eq_integral hint]
  refine eintegral_mono_ae ?_
  filter_upwards [hf] with x hx
  rcases le_or_gt (f x) 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  have hKh : K * h x ≠ 0 := (h0.trans_le hx).ne'
  rw [ENNReal.log_ofReal_of_pos h0, ← Real.log_mul (left_ne_zero_of_mul hKh)
    (right_ne_zero_of_mul hKh), EReal.coe_le_coe_iff]
  exact Real.log_le_log h0 hx

end MeasureTheory
