/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.Process.Stopping
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecialFunctions.Pow.NNReal
import LMLExplore.Data.ENat.Basic
import LMLExplore.Data.EReal.Basic
import LMLExplore.Probability.Process.LevelCrossing
import LMLExplore.Probability.Process.StoppedValue
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Random times at which a slowly growing process is large

Let `E : ℕ → Ω → ℝ≥0∞` be a process whose logarithm grows at most at a random rate `L`: almost
surely, `limsup (1/n) log (E n) ≤ L`. A random time `τ` with `𝔼[(E τ)⁻¹ 𝟙{τ < ∞}] ≤ C α` stops where
`E` is of order at least `1/α`, except on an event of small probability. So it is at least about
`log (1/α) / L` when `α` is small. This file proves it almost surely, in expectation and in
probability, with no hypothesis on the integrability of `E` or `L` [EVR26, Note 62].

The main example is a test of a null. If `E n` is the ratio of the likelihoods, under the
alternative `Q` and under a law `P` of the null, of what is observed until the time `n`, then
`𝔼_Q[(E τ)⁻¹ 𝟙{τ < ∞}] ≤ P(τ < ∞)` for a stopping time `τ`, which is at most `α` for a test of level
`α`: see `LMLExplore/EValues/DependentNulls/StoppingTime.lean`. The first time at which `E` itself
reaches `1/α` is another one, for which the bounds are in
`LMLExplore/Probability/Process/LevelCrossing.lean`, with the matching upper bounds. The random
times here need not be stopping times, and those for different levels `α` are not related. The
values of the process and the random times are only assumed almost everywhere measurable.

The almost sure bound is along sequences of levels `α k` with `∑ k, α k ^ ε < ∞` for all `ε > 0`. By
Markov's inequality and the Borel–Cantelli lemma, `E` is at least `α k ^ (-q)` at the time `τ k` for
all large `k`, for every `q < 1`, so that `τ k` is at least the first time at which `E` reaches this
level. The other two bounds follow, since levels that tend to `0` have subsequences of this kind.

## Main statements

* `ProbabilityTheory.ae_forall_eventually_inv_rpow_le_stoppedValue`: almost surely, for every
  `q < 1` and all large `k`, `E` is at least `α k ^ (-q)` at the time `τ k`, if it is finite.
* `ProbabilityTheory.ae_inv_toENNReal_le_liminf_div_log`: almost surely,
  `1 / L ≤ liminf_k τ k / log (1 / α k)`.
* `ProbabilityTheory.lintegral_inv_toENNReal_le_liminf_lintegral_div_log`:
  `𝔼[1 / L] ≤ liminf_{α → 0} 𝔼[τ α] / log (1/α)`.
* `ProbabilityTheory.tendsto_measure_le_mul_log_inv`: `P(τ α ≤ c * log (1/α)) → 0` as `α → 0`, for
  every random `c < 1 / L`.

## Implementation notes

The results are adapted from `EValuesResearch/Results/DependentNulls/Lemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the times are stopping times of tests of a
null of laws of sequences.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {E : ℕ → Ω → ℝ≥0∞} {L : Ω → EReal}
  {C : ℝ≥0∞}

/-- **Random times at which the inverse of a process has a small mean, almost surely.** Let
`α k > 0` be levels with `∑ k, α k ^ ε < ∞` for every `ε > 0`, and `τ k` random times with
`𝔼[(E (τ k))⁻¹ 𝟙{τ k < ∞}] ≤ C α k`. Almost surely, for every rational `q < 1` and all large `k`,
the process `E` is at least `α k ^ (-q)` at the time `τ k`, if it is finite. -/
theorem ae_forall_eventually_inv_rpow_le_stoppedValue {α : ℕ → ℝ≥0∞} {τ : ℕ → Ω → WithTop ℕ}
    (hEm : ∀ n, AEMeasurable (E n) μ) (hτ : ∀ k, AEMeasurable (τ k) μ) (hC : C ≠ ∞)
    (hα0 : ∀ k, α k ≠ 0) (hα : ∀ ε : ℝ, 0 < ε → ∑' k, α k ^ ε ≠ ∞)
    (h : ∀ k, ∫⁻ ω in {ω | τ k ω ≠ ⊤}, (stoppedValue E (τ k) ω)⁻¹ ∂μ ≤ C * α k) :
    ∀ᵐ ω ∂μ, ∀ q : ℚ, (q : ℝ) < 1 → ∀ᶠ k in atTop, τ k ω ≠ ⊤ →
      (α k ^ (q : ℝ))⁻¹ ≤ stoppedValue E (τ k) ω := by
  refine ae_all_iff.2 fun q ↦ ?_
  by_cases hq : (q : ℝ) < 1
  swap
  · exact .of_forall fun ω h ↦ absurd h hq
  have hsum : ∑' k, μ {ω | τ k ω ≠ ⊤ ∧ α k ^ (q : ℝ) ≤ (stoppedValue E (τ k) ω)⁻¹} ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (hα (1 - q) (sub_pos.2 hq))) ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    have hαk : α k ≠ ∞ := ne_top_of_le_ne_top (hα 1 one_pos)
      (by simpa using le_tsum (fun k ↦ α k ^ (1 : ℝ)) k)
    have hq0 : α k ^ (q : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hα0 k, hαk]
    have hqt : α k ^ (q : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero (hα0 k) hαk
    have hm : AEMeasurable (fun ω ↦ (stoppedValue E (τ k) ω)⁻¹) μ :=
      (aemeasurable_stoppedValue_of_countable hEm (hτ k)).inv
    rw [ENNReal.rpow_sub _ _ (hα0 k) hαk, ENNReal.rpow_one, ← mul_div_assoc,
      ENNReal.le_div_iff_mul_le (.inl hq0) (.inl hqt), mul_comm]
    refine le_trans ?_ (h k)
    refine le_trans ?_ (mul_meas_ge_le_lintegral₀ hm.restrict (α k ^ (q : ℝ)))
    refine mul_le_mul' le_rfl
      (le_trans (measure_mono fun ω hω ↦ ?_) (Measure.le_restrict_apply _ _))
    exact ⟨hω.2, hω.1⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω _
  filter_upwards [hω] with k hk hkτ
  simp only [not_and, not_le] at hk
  exact ENNReal.inv_le_iff_inv_le.1 (hk hkτ).le

/-- **Random times at which a slowly growing process is large are late, almost surely.** Let the
logarithm of `E` grow almost surely at most at a random rate `L`, not necessarily measurable:
`limsup (1/n) log (E n) ≤ L`, with finite values `E n` where `L ≠ ⊤`. Let `α k > 0` be levels with
`∑ k, α k ^ ε < ∞` for every `ε > 0`, for instance `exp (-k)`, and `τ k` random times with
`𝔼[(E (τ k))⁻¹ 𝟙{τ k < ∞}] ≤ C α k`. Then `1 / L ≤ liminf_k τ k / log (1 / α k)` almost surely. -/
theorem ae_inv_toENNReal_le_liminf_div_log {α : ℕ → ℝ≥0∞} {τ : ℕ → Ω → WithTop ℕ}
    (hEm : ∀ n, AEMeasurable (E n) μ) (hτ : ∀ k, AEMeasurable (τ k) μ) (hC : C ≠ ∞)
    (hα0 : ∀ k, α k ≠ 0) (hα : ∀ ε : ℝ, 0 < ε → ∑' k, α k ^ ε ≠ ∞)
    (h : ∀ k, ∫⁻ ω in {ω | τ k ω ≠ ⊤}, (stoppedValue E (τ k) ω)⁻¹ ∂μ ≤ C * α k)
    (hL : ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ L ω)
    (hE : ∀ᵐ ω ∂μ, L ω ≠ ⊤ → ∀ n, E n ω ≠ ∞) :
    ∀ᵐ ω ∂μ, (L ω).toENNReal⁻¹ ≤
      liminf (fun k ↦ ENat.toENNReal (τ k ω) / (ENNReal.log (α k)⁻¹).toENNReal) atTop := by
  have hαlim : Tendsto α atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hα0⟩
    simpa using ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hα 1 one_pos)
  filter_upwards [ae_forall_eventually_inv_rpow_le_stoppedValue hEm hτ hC hα0 hα h, hL, hE]
    with ω hω hωL hωE
  -- the times `τ k ω` are at least the first times at which `E` reaches `α k ^ (-q)`
  have key (q : ℚ) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) : ENNReal.ofReal q * (L ω).toENNReal⁻¹ ≤
      liminf (fun k ↦ ENat.toENNReal (τ k ω) / (ENNReal.log (α k)⁻¹).toENNReal) atTop := by
    have hβ : Tendsto (fun k ↦ α k ^ (q : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ ?_⟩
      · simpa [ENNReal.zero_rpow_of_pos hq0, Function.comp_def] using
          (ENNReal.continuous_rpow_const (y := (q : ℝ))).continuousAt.tendsto.comp
            (tendsto_nhds_of_tendsto_nhdsWithin hαlim)
      · exact ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 (hα0 k)) hq0.le
    have h1 := (inv_toENNReal_le_liminf_toENNReal_hittingAfter_div_log hωL hωE).trans
      hβ.liminf_le_liminf_comp
    have hq0' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    calc ENNReal.ofReal q * (L ω).toENNReal⁻¹
    _ ≤ ENNReal.ofReal q * _ := by gcongr
    _ = _ := (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ _ := by
      refine liminf_le_liminf ?_
      filter_upwards [hω q hq1] with k hk
      have hlog : (ENNReal.log (α k ^ (q : ℝ))⁻¹).toENNReal =
          ENNReal.ofReal q * (ENNReal.log (α k)⁻¹).toENNReal := by
        rw [← ENNReal.inv_rpow, ENNReal.log_rpow, EReal.toENNReal_mul (by exact_mod_cast hq0.le),
          EReal.real_coe_toENNReal]
      have hle : hittingAfter E (Set.Ici (α k ^ (q : ℝ))⁻¹) 0 ω ≤ τ k ω := by
        by_cases hkτ : τ k ω = ⊤
        · simp [hkτ]
        rw [← WithTop.natCast_untopA hkτ]
        exact hittingAfter_le_of_mem (Nat.zero_le _) (hk hkτ)
      rw [Function.comp_apply, hlog, div_eq_mul_inv,
        ENNReal.mul_inv (.inl hq0') (.inl ENNReal.ofReal_ne_top), mul_left_comm, ← mul_assoc,
        ← mul_assoc, ENNReal.mul_inv_cancel_right hq0' ENNReal.ofReal_ne_top, ← div_eq_mul_inv]
      gcongr
      exact ENat.toENNReal_le.2 hle
  rw [← one_mul (L ω).toENNReal⁻¹]
  refine ENNReal.mul_le_of_forall_lt fun a ha b hb ↦ ?_
  obtain ⟨q, -, haq, hq1⟩ := ENNReal.lt_iff_exists_rat_btwn.1 ha
  have hq0 : 0 < (q : ℝ) := ENNReal.ofReal_pos.1 (zero_le.trans_lt haq)
  refine le_trans ?_ (key q hq0 (ENNReal.ofReal_lt_one.1 hq1))
  gcongr
  exact haq.le

/-- **Random times at which a slowly growing process is large are late, in expectation.** Let the
logarithm of `E` grow almost surely at most at a random rate `L`, not necessarily measurable:
`limsup (1/n) log (E n) ≤ L`, with finite values `E n` where `L ≠ ⊤`. If the random times `τ α` have
`𝔼[(E (τ α))⁻¹ 𝟙{τ α < ∞}] ≤ C α` for all small `α`, then
`𝔼[1 / L] ≤ liminf_{α → 0} 𝔼[τ α] / log (1/α)`. The first time at which `E` reaches `1/α` attains
this bound if `E` grows at the rate `L` with few exceptions
(`limsup_lintegral_hittingAfter_div_log_le_lintegral_inv`). -/
theorem lintegral_inv_toENNReal_le_liminf_lintegral_div_log {τ : ℝ≥0∞ → Ω → WithTop ℕ}
    (hEm : ∀ n, AEMeasurable (E n) μ) (hτ : ∀ᶠ α in 𝓝[>] 0, AEMeasurable (τ α) μ)
    (hC : C ≠ ∞)
    (h : ∀ᶠ α in 𝓝[>] 0, ∫⁻ ω in {ω | τ α ω ≠ ⊤}, (stoppedValue E (τ α) ω)⁻¹ ∂μ ≤ C * α)
    (hL : ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ L ω)
    (hE : ∀ᵐ ω ∂μ, L ω ≠ ⊤ → ∀ n, E n ω ≠ ∞) :
    ∫⁻ ω, (L ω).toENNReal⁻¹ ∂μ ≤
      liminf (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂μ) / (ENNReal.log α⁻¹).toENNReal)
        (𝓝[>] 0) := by
  by_contra! hlt
  obtain ⟨b, hb, hbL⟩ := exists_between hlt
  obtain ⟨x, hx0, hx, hp⟩ := ENNReal.exists_seq_tsum_rpow_ne_top_of_frequently
    ((frequently_lt_of_liminf_lt (by isBoundedDefault) hb).and_eventually (hτ.and h))
  refine hbL.not_ge ?_
  have hm (k : ℕ) : AEMeasurable (fun ω ↦ ENat.toENNReal (τ (x k) ω)) μ :=
    Measurable.of_discrete.comp_aemeasurable (hp k).2.1
  calc ∫⁻ ω, (L ω).toENNReal⁻¹ ∂μ
  _ ≤ ∫⁻ ω, liminf (fun k ↦ ENat.toENNReal (τ (x k) ω) / (ENNReal.log (x k)⁻¹).toENNReal)
        atTop ∂μ :=
    lintegral_mono_ae (ae_inv_toENNReal_le_liminf_div_log hEm (fun k ↦ (hp k).2.1) hC hx0 hx
      (fun k ↦ (hp k).2.2) hL hE)
  _ ≤ liminf (fun k ↦ ∫⁻ ω, ENat.toENNReal (τ (x k) ω) / (ENNReal.log (x k)⁻¹).toENNReal ∂μ)
        atTop :=
    lintegral_liminf_le' fun k ↦ (hm k).div_const _
  _ ≤ b := by
    refine liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun k ↦ ?_))
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const'' _ (hm k), ← div_eq_mul_inv]
    exact (hp k).1.le

/-- **Random times at which a slowly growing process is large are late, in probability.** Under the
hypotheses of `lintegral_inv_toENNReal_le_liminf_lintegral_div_log`, for a finite measure and every
almost everywhere measurable `c` with `c < 1 / L` almost surely, the probability that
`τ α ≤ c * log (1/α)` tends to `0` with `α`. For a `c` with `c < 1 / L` on an event only, apply it
to the restriction of the measure to this event. -/
theorem tendsto_measure_le_mul_log_inv [IsFiniteMeasure μ] {τ : ℝ≥0∞ → Ω → WithTop ℕ}
    (hEm : ∀ n, AEMeasurable (E n) μ) (hτ : ∀ᶠ α in 𝓝[>] 0, AEMeasurable (τ α) μ)
    (hC : C ≠ ∞)
    (h : ∀ᶠ α in 𝓝[>] 0, ∫⁻ ω in {ω | τ α ω ≠ ⊤}, (stoppedValue E (τ α) ω)⁻¹ ∂μ ≤ C * α)
    (hL : ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ ENNReal.log (E n ω) / (n : EReal)) atTop ≤ L ω)
    (hE : ∀ᵐ ω ∂μ, L ω ≠ ⊤ → ∀ n, E n ω ≠ ∞) {c : Ω → ℝ≥0∞} (hc : AEMeasurable c μ)
    (hcL : ∀ᵐ ω ∂μ, c ω < (L ω).toENNReal⁻¹) :
    Tendsto (fun α ↦ μ {ω | ENat.toENNReal (τ α ω) ≤ c ω * (ENNReal.log α⁻¹).toENNReal})
      (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  by_contra hlt
  simp only [not_eventually, not_le] at hlt
  obtain ⟨x, hx0, hx, hp⟩ := ENNReal.exists_seq_tsum_rpow_ne_top_of_frequently
    (hlt.and_eventually (hτ.and h))
  set A : ℕ → Set Ω := fun k ↦
    {ω | ENat.toENNReal (τ (x k) ω) ≤ c ω * (ENNReal.log (x k)⁻¹).toENNReal}
  have hA (k : ℕ) : NullMeasurableSet (A k) μ :=
    nullMeasurableSet_le (Measurable.of_discrete.comp_aemeasurable (hp k).2.1) (hc.mul_const _)
  have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    MeasurableSet.empty (fun k ↦ measurableSet_toMeasurable μ (A k)) ?_
  · simp only [measure_toMeasurable, measure_empty] at hlim
    exact hε.not_ge (ge_of_tendsto' hlim fun k ↦ (hp k).1.le)
  filter_upwards [ae_inv_toENNReal_le_liminf_div_log hEm (fun k ↦ (hp k).2.1) hC hx0 hx
      (fun k ↦ (hp k).2.2) hL hE, hcL,
    ae_all_iff.2 fun k ↦ (hA k).toMeasurable_ae_eq.mem_iff] with ω hω hcω hAω
  filter_upwards [eventually_lt_of_lt_liminf (hcω.trans_le hω)] with k hk
  simp only [hAω, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  exact (ENNReal.lt_div_iff_mul_lt (.inr hk.ne_top) (.inl (by simpa using hx0 k))).1 hk

end ProbabilityTheory
