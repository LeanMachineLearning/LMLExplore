/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Statlib.EValues.RIPr
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Process.ChangeOfMeasure

/-!
# One process that bounds all the e-processes and all the tests

Let `S` be a null on a space with a filtration `ℱ` indexed by `ℕ`, and `P` a measure, in general
outside the null: the law of the data. An adapted real process `Ξ` is a log-bound of the e-processes
for `S` under `P` when `∫⁻ ω in {τ ≠ ⊤}, Y ω * exp (-Ξ (τ ω) ω) ∂P ≤ 1` for every stopping time `τ`
and every e-variable `Y` for `S` that is measurable for the σ-algebra at `τ`: weighted by
`exp (-Ξ)`, the measure `P` behaves as a member of the null at every stopping time. Equivalently,
the product `W n * exp (-Ξ n)` is an e-process for the simple null `{P}`, for every e-process `W`
for `S`.

One such process bounds, under `P`, the evidence that any method can collect against `S`
[EVR26, Notes 58 and 60]. The logarithm of every e-process for `S` is below `Ξ + log (1 / η)` at all
times, except with probability at most `η`. After a level-`β` sequential test has rejected `S`, the
process `Ξ` is above `log (η / β)` at all times, except with probability at most `η`: the test
cannot reject before `Ξ` reaches that level. The levels `β` and `η` are any elements of `ℝ≥0∞`, and
`log` is `ENNReal.log`, with values in `EReal`.

For a simple null `{Q}`, the process of the log-likelihood ratios of `P` against `Q` is a log-bound
as soon as `P` is absolutely continuous with respect to `Q` on the σ-algebra `ℱ n` of each time `n`.
This condition is weaker than `P ≪ Q`, which fails for the laws of i.i.d. sequences with two
different marginals, and it cannot be weakened: if some real process is a log-bound for `{Q}`, the
condition holds. A log-bound for a null is one for every larger null, and a log-bound for the
effective null `effectiveSet S` is one for `S`. So, under the same condition, the log-likelihood
ratios of `P` against a member of `S`, a mixture of members of `S`, or any other member of
`effectiveSet S` are a log-bound for `S`.

The form of these results at one time is about the expected logarithm of an e-variable:
`ProbabilityTheory.eintegral_log_le_eintegral_add_of_lintegral_mul_exp_neg_le` and
`ProbabilityTheory.maxEPower_le_eintegral_add`.

## Main definitions

* `ProbabilityTheory.IsEProcessLogBound Ξ ℱ S P`: the adapted real process `Ξ` is a log-bound, under
  `P`, of the e-processes for the null `S` and the filtration `ℱ`.

## Main statements

* `ProbabilityTheory.isEProcessLogBound_iff_forall_isEProcess`: an adapted process `Ξ` is a
  log-bound exactly when `W n * exp (-Ξ n)` is an e-process for `{P}` for every e-process `W` for
  `S`.
* `ProbabilityTheory.IsEProcessLogBound.setLIntegral_mul_exp_neg_le_one`: the inequality of the
  definition holds for the variables `Y` known at `τ` with `∫⁻ ω in {τ ≠ ⊤}, Y ω ∂Q ≤ 1` for every
  `Q ∈ S`, the e-variables at `τ`.
* `ProbabilityTheory.IsEProcessLogBound.mono_ae`, `ProbabilityTheory.IsEProcessLogBound.mono_set`,
  `ProbabilityTheory.isEProcessLogBound_effectiveSet_iff`: an adapted process that is almost surely
  above a log-bound is one, a log-bound for a null is one for every larger null, and a null and its
  effective null have the same log-bounds.
* `ProbabilityTheory.IsEProcessLogBound.anti_filtration`: a log-bound for a filtration is one for
  every coarser filtration to which it is adapted.
* `ProbabilityTheory.IsEProcessLogBound.measure_exists_add_log_inv_le_log_le`: with probability at
  most `η`, the logarithm of an e-process for `S` reaches `Ξ + log (1 / η)` at some time.
* `ProbabilityTheory.IsEProcessLogBound.measure_exists_le_log_div_le`,
  `ProbabilityTheory.IsEProcessLogBound.measure_stoppedValue_le_log_div_le`: with probability at
  most `η`, `Ξ` is at most `log (η / β)` at some time from the rejection of a level-`β` sequential
  test on, and in particular at the time of the rejection.
* `ProbabilityTheory.isEProcessLogBound_llr_trim`: the process of the log-likelihood ratios is a
  log-bound for a simple null.
* `ProbabilityTheory.exists_isEProcessLogBound_singleton_iff`: some process is a log-bound for `{Q}`
  under `P` exactly when `P` is absolutely continuous with respect to `Q` on each `ℱ n`.

## Implementation notes

The bounds on the e-processes and on the tests are adapted from
`EValuesResearch/ForLMLExplore/EValues/EProcess/LikelihoodWalk.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which applies Markov's inequality at the first
time that the e-process reaches the bound. Here both follow from Ville's inequality for the
e-process `W n * exp (-Ξ n)`, which gives the bound on the tests at all the times after the
rejection.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Corollary 6, and Note 60.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S T : Set (Measure Ω)}
  {P Q : Measure Ω} {Ξ Ξ' : ℕ → Ω → ℝ} {W : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ} {β : ℝ≥0∞}

/-! ### Log-bounds of the e-processes -/

/-- The real process `Ξ` is a **log-bound of the e-processes** for the null `S` and the filtration
`ℱ` under the measure `P`: it is adapted and, for every stopping time `τ` and every e-variable `Y`
for `S` that is measurable for the σ-algebra at `τ`,
`∫⁻ ω in {τ ≠ ⊤}, Y ω * exp (-Ξ (τ ω) ω) ∂P ≤ 1`. Under `P`, such a process bounds the logarithms of
all the e-processes for `S`, uniformly in time and up to `log (1 / η)`, except with probability at
most `η` (`ProbabilityTheory.IsEProcessLogBound.measure_exists_add_log_inv_le_log_le`). -/
structure IsEProcessLogBound (Ξ : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (S : Set (Measure Ω))
    (P : Measure Ω) : Prop where
  adapted : Adapted ℱ Ξ
  setLIntegral_le_one ⦃τ : Ω → WithTop ℕ⦄ (hτ : IsStoppingTime ℱ τ) ⦃Y : Ω → ℝ≥0∞⦄
    (hY : IsEVar Y S) (hYτ : Measurable[hτ.measurableSpace] Y) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Y ω * ENNReal.ofReal (Real.exp (-stoppedValue Ξ τ ω)) ∂P ≤ 1

/-- Let `Ξ` be a log-bound of the e-processes for `S` under `P`, `τ` a stopping time and `Y` a
variable known at `τ` that is an e-variable at `τ` for `S`: `∫⁻ ω in {τ ≠ ⊤}, Y ω ∂Q ≤ 1` for every
`Q ∈ S`, with no condition on `Y` where `τ` is infinite. Then
`∫⁻ ω in {τ ≠ ⊤}, Y ω * exp (-Ξ (τ ω) ω) ∂P ≤ 1`. -/
theorem IsEProcessLogBound.setLIntegral_mul_exp_neg_le_one (hΞ : IsEProcessLogBound Ξ ℱ S P)
    (hτ : IsStoppingTime ℱ τ) {Y : Ω → ℝ≥0∞} (hYτ : Measurable[hτ.measurableSpace] Y)
    (hY : ∀ Q ∈ S, ∫⁻ ω in {ω | τ ω ≠ ⊤}, Y ω ∂Q ≤ 1) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Y ω * ENNReal.ofReal (Real.exp (-stoppedValue Ξ τ ω)) ∂P ≤ 1 := by
  have hs : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  have hsτ : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    hτ.measurable (measurableSet_singleton ⊤).compl
  -- the restriction of `Y` to the event `{τ ≠ ⊤}` is an e-variable
  have hYs := hYτ.indicator hsτ
  refine le_of_eq_of_le (setLIntegral_congr_fun hs fun ω hω ↦ ?_)
    (hΞ.setLIntegral_le_one hτ (isEVar_iff_lintegral_le_one.2
      ⟨hYs.mono hτ.measurableSpace_le le_rfl, fun Q hQ ↦ ?_⟩) hYs)
  · rw [indicator_of_mem hω]
  · rw [lintegral_indicator hs]
    exact hY Q hQ

/-- For a log-bound `Ξ` of the e-processes for `S` under `P` and an e-process `W` for `S`, the
process `W n * exp (-Ξ n)` is an e-process for the simple null `{P}`. -/
theorem IsEProcessLogBound.isEProcess_mul_exp_neg (hΞ : IsEProcessLogBound Ξ ℱ S P)
    (hW : IsEProcess W ℱ S) :
    IsEProcess (fun n ω ↦ W n ω * ENNReal.ofReal (Real.exp (-Ξ n ω))) ℱ {P} := by
  refine .of_lintegral_le_one
    (fun n ↦ (hW.adapted n).mul (hΞ.adapted n).neg.exp.ennreal_ofReal) fun τ hτ N hτN Q hQ ↦ ?_
  have h := hΞ.setLIntegral_le_one hτ (hW.isEVar_stoppedValue_of_le hτ hτN)
    (hW.adapted.measurable_stoppedValue hτ)
  have hτ_top : {ω | τ ω ≠ ⊤} = univ :=
    eq_univ_of_forall fun ω ↦ WithTop.ne_top_of_le_natCast (hτN ω)
  rw [hτ_top, Measure.restrict_univ] at h
  rwa [mem_singleton_iff.1 hQ]

/-- **Log-bounds in terms of the e-processes.** A real process `Ξ` is a log-bound of the e-processes
for `S` under `P` exactly when it is adapted and, for every e-process `W` for `S`, the process
`W n * exp (-Ξ n)` is an e-process for the simple null `{P}`. -/
theorem isEProcessLogBound_iff_forall_isEProcess :
    IsEProcessLogBound Ξ ℱ S P ↔ Adapted ℱ Ξ ∧ ∀ W, IsEProcess W ℱ S →
      IsEProcess (fun n ω ↦ W n ω * ENNReal.ofReal (Real.exp (-Ξ n ω))) ℱ {P} := by
  refine ⟨fun hΞ ↦ ⟨hΞ.adapted, fun W hW ↦ hΞ.isEProcess_mul_exp_neg hW⟩,
    fun ⟨hΞ, h⟩ ↦ ⟨hΞ, fun τ hτ Y hY hYτ ↦ ?_⟩⟩
  -- the bet `Y` held from time `τ` on is an e-process for `S`, equal to `Y` at `τ`
  have hE := h _ (isEProcess_indicator_le hτ hY hYτ)
  have hs : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  refine le_of_eq_of_le (setLIntegral_congr_fun hs fun ω hω ↦ ?_)
    (hE.setLIntegral_stoppedValue_le_one hτ (mem_singleton P))
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast_of_ne_top (mem_ofPred.1 hω)
  simp [stoppedValue_of_eq hn, hn]

/-- An adapted process that is `P`-almost surely at least a log-bound at every time is a
log-bound. -/
theorem IsEProcessLogBound.mono_ae (hΞ : IsEProcessLogBound Ξ ℱ S P) (hΞ' : Adapted ℱ Ξ')
    (h : ∀ n, Ξ n ≤ᵐ[P] Ξ' n) : IsEProcessLogBound Ξ' ℱ S P := by
  refine isEProcessLogBound_iff_forall_isEProcess.2 ⟨hΞ', fun W hW ↦
    (hΞ.isEProcess_mul_exp_neg hW).mono_ae
      (fun n ↦ (hW.adapted n).mul (hΞ' n).neg.exp.ennreal_ofReal) fun n ↦ ?_⟩
  rw [quasiSure_singleton]
  filter_upwards [h n] with ω hω
  gcongr

/-- A log-bound of the e-processes for `S` is one for every null that contains `S`, which has fewer
e-processes. -/
theorem IsEProcessLogBound.mono_set (hΞ : IsEProcessLogBound Ξ ℱ S P) (hST : S ⊆ T) :
    IsEProcessLogBound Ξ ℱ T P :=
  ⟨hΞ.adapted, fun _ hτ _ hY hYτ ↦ hΞ.setLIntegral_le_one hτ (hY.anti_set hST) hYτ⟩

/-- A log-bound of the e-processes for a filtration `ℱ` is one for every coarser filtration `𝒢` to
which it is adapted. -/
theorem IsEProcessLogBound.anti_filtration {𝒢 : Filtration ℕ mΩ} (hΞ : IsEProcessLogBound Ξ ℱ S P)
    (h𝒢ℱ : 𝒢 ≤ ℱ) (hΞ𝒢 : Adapted 𝒢 Ξ) : IsEProcessLogBound Ξ 𝒢 S P := by
  refine ⟨hΞ𝒢, fun τ hτ Y hY hYτ ↦ ?_⟩
  -- a stopping time of `𝒢` is one of `ℱ`, and a variable known at this time for `𝒢` is for `ℱ`
  have hid (n : ℕ) : Measurable[ℱ n, 𝒢 n] id := measurable_id'' (h𝒢ℱ n)
  exact hΞ.setLIntegral_le_one (hτ.comp hid) hY (hYτ.comp (hτ.measurable_comp hid))

/-- A null and its effective null have the same log-bounds, as they have the same e-variables
(Statlib's `isEVar_effectiveSet_iff`). -/
@[simp]
theorem isEProcessLogBound_effectiveSet_iff :
    IsEProcessLogBound Ξ ℱ (effectiveSet S) P ↔ IsEProcessLogBound Ξ ℱ S P :=
  ⟨fun h ↦ ⟨h.adapted, fun _ hτ _ hY ↦ h.setLIntegral_le_one hτ (isEVar_effectiveSet_iff.2 hY)⟩,
    fun h ↦ h.mono_set subset_effectiveSet⟩

/-! ### The bounds on the e-processes and on the sequential tests -/

/-- **One process bounds all the e-processes** [EVR26, Note 58, proof of Corollary 6, item 2]. Let
`Ξ` be a log-bound of the e-processes for `S` under `P`. For every e-process `W` for `S` and every
`η`, the probability under `P` that `log (W n)` is at least `Ξ n + log (1 / η)` at some time `n` is
at most `η`. -/
theorem IsEProcessLogBound.measure_exists_add_log_inv_le_log_le (hΞ : IsEProcessLogBound Ξ ℱ S P)
    (hW : IsEProcess W ℱ S) (η : ℝ≥0∞) :
    P {ω | ∃ n, (Ξ n ω : EReal) + ENNReal.log η⁻¹ ≤ ENNReal.log (W n ω)} ≤ η := by
  -- Ville's inequality for the e-process `W n * exp (-Ξ n)`
  refine (measure_mono ?_).trans
    ((hΞ.isEProcess_mul_exp_neg hW).measure_exists_inv_le_le (mem_singleton P) η)
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [← ENNReal.log_le_log_iff, ENNReal.log_mul_add, ENNReal.log_ofReal_exp, EReal.coe_neg]
  exact (EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2
    ((add_comm _ _).trans_le hn)

/-- **One process bounds all the sequential tests, after the rejection.** Let `Ξ` be a log-bound of
the e-processes for `S` under `P`, and `τ` a level-`β` sequential test for `S`. For every `η`, the
probability under `P` that `Ξ n ≤ log (η / β)` at some time `n ≥ τ` is at most `η`. -/
theorem IsEProcessLogBound.measure_exists_le_log_div_le (hΞ : IsEProcessLogBound Ξ ℱ S P)
    (hτ : IsLevelStoppingTime τ ℱ S β) (η : ℝ≥0∞) :
    P {ω | ∃ n : ℕ, τ ω ≤ n ∧ (Ξ n ω : EReal) ≤ ENNReal.log (η / β)} ≤ η := by
  -- the bound on the e-process `β⁻¹ * 𝟙{τ ≤ n}` of the test
  refine (measure_mono ?_).trans
    (hΞ.measure_exists_add_log_inv_le_log_le hτ.isEProcess_inv_mul_indicator η)
  rintro ω ⟨n, hn, hΞn⟩
  refine ⟨n, ?_⟩
  rw [← ENNReal.log_ofReal_exp, ENNReal.log_le_log_iff, ENNReal.div_eq_inv_mul] at hΞn
  rw [indicator_of_mem (mem_ofPred_eq ▸ hn), Pi.one_apply, mul_one, ← ENNReal.log_ofReal_exp]
  rw [← ENNReal.log_mul_add, ENNReal.log_le_log_iff]
  exact ENNReal.div_le_of_le_mul hΞn

/-- **One process bounds all the sequential tests** [EVR26, Note 58, proof of Corollary 6, item 3].
Let `Ξ` be a log-bound of the e-processes for `S` under `P`, and `τ` a level-`β` sequential test for
`S`. For every `η`, the probability under `P` that the test rejects at a time at which `Ξ` is at
most `log (η / β)` is at most `η`. -/
theorem IsEProcessLogBound.measure_stoppedValue_le_log_div_le (hΞ : IsEProcessLogBound Ξ ℱ S P)
    (hτ : IsLevelStoppingTime τ ℱ S β) (η : ℝ≥0∞) :
    P {ω | τ ω ≠ ⊤ ∧ ((stoppedValue Ξ τ ω : ℝ) : EReal) ≤ ENNReal.log (η / β)} ≤ η := by
  refine (measure_mono ?_).trans (hΞ.measure_exists_le_log_div_le hτ η)
  rintro ω ⟨hω, h⟩
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast_of_ne_top hω
  exact ⟨n, hn.le, by rwa [stoppedValue_of_eq hn] at h⟩

/-! ### The log-likelihood ratios of a simple null -/

/-- If the e-processes for `S` have a log-bound under `P`, then an event of the σ-algebra of some
time `n` that is null under every member of `S` is null under `P`. -/
theorem IsEProcessLogBound.measure_eq_zero (hΞ : IsEProcessLogBound Ξ ℱ S P) {n : ℕ} {s : Set Ω}
    (hs : MeasurableSet[ℱ n] s) (hSs : ∀ Q ∈ S, Q s = 0) : P s = 0 := by
  -- the bet at time `n` that is infinite on `s` is an e-process
  have hW : IsEProcess (fun k ω ↦ if k = n then s.indicator (fun _ ↦ ∞) ω else 0) ℱ S :=
    isEProcess_ite_eq (measurable_const.indicator hs) fun Q hQ ↦ by
      simp [lintegral_indicator_const (ℱ.le n s hs), hSs Q hQ]
  refine measure_mono_null (fun ω hω ↦ ?_)
    (nonpos_iff_eq_zero.1 (hΞ.measure_exists_add_log_inv_le_log_le hW 0))
  exact ⟨n, by simp [hω]⟩

/-- **The log-likelihood ratios are a log-bound for a simple null.** Let `P` and `Q` be measures
that are σ-finite on the filtration, with `P` absolutely continuous with respect to `Q` on the
σ-algebra `ℱ n` of every time `n`. The process of the log-likelihood ratios of the restrictions of
`P` and `Q` to the `ℱ n` is a log-bound, under `P`, of the e-processes for the simple null `{Q}`. -/
theorem isEProcessLogBound_llr_trim [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    (hPQ : ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n)) :
    IsEProcessLogBound (fun n ↦ llr (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))) ℱ {Q} P := by
  -- `Z` is the likelihood ratio process
  set Z : ℕ → Ω → ℝ≥0∞ := fun n ↦ (P.trim (ℱ.le n)).rnDeriv (Q.trim (ℱ.le n))
  have hZ : Adapted ℱ Z := fun n ↦ Measure.measurable_rnDeriv _ _
  have hZ_top : ∀ᵐ ω ∂Q, ∀ n, Z n ω ≠ ∞ :=
    ae_all_iff.2 fun n ↦ ae_of_ae_trim (ℱ.le n) (Measure.rnDeriv_ne_top _ _)
  have hZ_trim (n : ℕ) : (Q.withDensity (Z n)).trim (ℱ.le n) = P.trim (ℱ.le n) := by
    rw [trim_withDensity (ℱ.le n) (hZ n), Measure.withDensity_rnDeriv_eq _ _ (hPQ n)]
  have hΞ : Adapted ℱ fun n ↦ llr (P.trim (ℱ.le n)) (Q.trim (ℱ.le n)) :=
    fun n ↦ measurable_llr _ _
  refine ⟨hΞ, fun τ hτ Y hY hYτ ↦ ?_⟩
  have hYΞ : Measurable[hτ.measurableSpace] fun ω ↦ Y ω * ENNReal.ofReal
      (Real.exp (-stoppedValue (fun n ↦ llr (P.trim (ℱ.le n)) (Q.trim (ℱ.le n))) τ ω)) :=
    hYτ.mul (hΞ.measurable_stoppedValue hτ).neg.exp.ennreal_ofReal
  -- on the σ-algebra at `τ`, the value of `Z` at `τ` is the density of `P` with respect to `Q`
  rw [← lintegral_mul_eq_lintegral_of_trim_withDensity_eq hτ.measurableSpace_le
    ((hZ.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl).aemeasurable
    (hτ.trim_withDensity_stoppedValue_eq hZ_trim) hYΞ]
  refine (lintegral_mono_ae ?_).trans
    ((setLIntegral_le_lintegral _ _).trans (hY.lintegral_le_one (mem_singleton Q)))
  -- where `Z` is finite, `exp (-log Z) * Z` is `1`, or `0` where `Z = 0`
  filter_upwards [ae_restrict_of_ae hZ_top] with ω hω
  specialize hω (τ ω).untopA
  simp only [stoppedValue, llr]
  rcases eq_or_ne (Z (τ ω).untopA ω) 0 with h0 | h0
  · simp [h0]
  have h_pos := ENNReal.toReal_pos h0 hω
  rw [Real.exp_neg, Real.exp_log h_pos, ENNReal.ofReal_inv_of_pos h_pos, ENNReal.ofReal_toReal hω]
  rw [mul_assoc, ENNReal.inv_mul_cancel h0 hω, mul_one]

/-- **The absolute continuity that a simple null needs.** For measures `P` and `Q` that are σ-finite
on the filtration, the e-processes for the simple null `{Q}` have a log-bound under `P` exactly when
`P` is absolutely continuous with respect to `Q` on the σ-algebra `ℱ n` of every time `n`. The
log-likelihood ratios are then one (`ProbabilityTheory.isEProcessLogBound_llr_trim`). -/
theorem exists_isEProcessLogBound_singleton_iff [SigmaFiniteFiltration P ℱ]
    [SigmaFiniteFiltration Q ℱ] :
    (∃ Ξ, IsEProcessLogBound Ξ ℱ {Q} P) ↔ ∀ n, P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n) := by
  refine ⟨fun ⟨Ξ, hΞ⟩ n ↦ .mk fun s hs hQs ↦ ?_, fun h ↦ ⟨_, isEProcessLogBound_llr_trim h⟩⟩
  rw [trim_measurableSet_eq _ hs] at hQs ⊢
  exact hΞ.measure_eq_zero hs (by simpa using hQs)

end ProbabilityTheory
