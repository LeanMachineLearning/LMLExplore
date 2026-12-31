/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LeanMachineLearning.SequentialLearning.StationaryEnv
public import LeanMachineLearning.SequentialLearning.StoppedHistory
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.EValues.BipolarRate.Design.Algorithm
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.SequentialLearning.StoppedHistory

/-!
# The information lower bound for alarm times, with several streams

An algorithm `alg : Learning.Algorithm Unit α 𝓧` chooses at each round which of finitely many
streams `a : α` to observe, from the past rounds and possibly at random, and an instance
`ν : Kernel α 𝓧` gives the law of the observations of each stream. An alarm on these data is the
hitting time `T` of a stopping rule `S`, a set of histories: `T` is the number of rounds, hence of
observations, after which the history is in `S` for the first time. The laws of the streams before
the change are those of an instance of a set `Λ`, and after the change those of the instance `κ`.

An alarm with the fixed-horizon false-alarm bounds `P_ν (T ≤ n) ≤ n / γ` for every `ν ∈ Λ` and every
`n` cannot be raised quickly when the change is before the first observation. With `E = 𝔼_κ[T]` and
`D* = designRate κ Λ` the rate of the designs, `log γ ≤ D* E + 2 log (1 + E)`
[EVR26, Note 61, Theorem 13], for every adaptive choice of the streams.

For one stream, `D*` is the bipolar rate (`ProbabilityTheory.designRate_unique`), and the sharp form
of the bound is that of `LMLExplore.EValues.BipolarRate.Alarm.Time` for i.i.d. observations
[Ram26, Proposition 4.7].

The bound at `n = 0` says that `T ≥ 1`: an alarm needs at least one observation.

## Main statements

* `Learning.IsAlgEnvSeq.log_le_designRate_mul_add_mul_log_sub`: if `E` and `D*` are finite, then
  `log γ ≤ D* E + E log E - (E - 1) log (E - 1)`.
* `Learning.IsAlgEnvSeq.log_le_designRate_mul_add_two_mul_log`:
  `log γ ≤ D* E + 2 log (1 + E)` in `EReal`, for a nonempty `Λ`, with no finiteness hypothesis.

## Implementation notes

The statement is the first part of [EVR26, Note 61, Theorem 13]. The proof is not the one of the
note, which uses the e-variable `γ / (T (T + 1))`; it is that of the bound for i.i.d. observations,
`ProbabilityTheory.log_le_mul_add_mul_log_sub_of_measure_le_div`. The false-alarm bounds make
`γ (1 - ρ) / ρ * ρ ^ T` an e-variable at the time `T` for `Λ`, for every `ρ ∈ (0, 1)`
(`MeasureTheory.setLIntegral_ofReal_mul_pow_toNat_le_one`), the Wald inequality with a design
(`Learning.IsAlgEnvSeq.eintegral_log_le_designRate_mul_lintegral`) bounds its expected logarithm by
`D* E`, and `ρ = (E - 1) / E` optimizes the bound
(`Real.le_add_mul_log_sub_mul_log_of_forall_le`). The first theorem is sharper than the second since
`E log E - (E - 1) log (E - 1) ≤ log E + 1 ≤ 2 log (1 + E)` for `E ≥ 1`.

As in the Wald inequality with a design, the alarm is the hitting time of a stopping rule, and the
space of the streams is standard Borel, as is every finite space in which singletons are measurable.
The false-alarm bounds are stated for the canonical run `Learning.trajMeasure` against each
instance; the hitting time has the same law for every run of the algorithm against that instance.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 61, and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Learning

variable {α 𝓧 Ω : Type*} {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}
  {mΩ : MeasurableSpace Ω} {alg : Algorithm Unit α 𝓧} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {R : ℕ → Ω → 𝓧} {P : Measure Ω} {S : Set (Σ n, Hist Unit α 𝓧 n)} {κ : Kernel α 𝓧}
  {Λ : Set (Kernel α 𝓧)} {γ : ℝ}

/-- An alarm with the false-alarm bound `P_ν (T ≤ 0) ≤ 0 / γ` for the instances `ν` of a nonempty
set `Λ` is not raised before the first observation, so its expectation is at least `1` for every
run. -/
private lemma one_le_lintegral_hittingAfter_of_measure_le_div [IsProbabilityMeasure P]
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hΛne : Λ.Nonempty)
    (hfix : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∀ n : ℕ,
      trajMeasure alg (Environment.bandit ν)
        {ω | Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≤ n} ≤
          n / ENNReal.ofReal γ) :
    1 ≤ ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P := by
  obtain ⟨ν, hν⟩ := hΛne
  have := hΛ ν hν
  -- if `S` contained the empty history, the alarm would always be raised at time `0`
  have hS0 : (⟨0, default⟩ : Σ n, Hist Unit α 𝓧 n) ∉ S := fun hS0 ↦ by
    simpa [hittingAfter_sigmaHistory_eq_zero_iff.2 hS0] using hfix ν hν 0
  exact one_le_lintegral_toENNReal (ae_of_all _ fun ω ↦
    WithTop.one_le_iff_ne_zero.2 (hittingAfter_sigmaHistory_eq_zero_iff.not.2 hS0))

/-- **The information bound for one bet.** For an alarm `T` with the false-alarm bounds
`P_ν (T ≤ n) ≤ n / γ` for the instances `ν` of a nonempty set `Λ`, and with a finite expectation `E`
in the run against `κ`, `log γ + log ((1 - ρ) / ρ) + E log ρ ≤ D* E` for every `ρ ∈ (0, 1)`, with
`D*` the rate of the designs of `κ` against `Λ`. -/
private lemma log_add_log_add_mul_log_le_designRate_mul [Fintype α] [StandardBorelSpace α]
    [IsProbabilityMeasure P] [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit κ) P) (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (hΛne : Λ.Nonempty) (hγ : 0 < γ) (hS : MeasurableSet S)
    (hfix : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∀ n : ℕ,
      trajMeasure alg (Environment.bandit ν)
        {ω | Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≤ n} ≤
          n / ENNReal.ofReal γ)
    (hE : ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P ≠ ⊤)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ((Real.log γ + Real.log ((1 - ρ) / ρ) + (∫⁻ ω, ENat.toENNReal
        (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P).toReal * Real.log ρ : ℝ) : EReal) ≤
      designRate (fun a ↦ κ a) ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ) *
        ((∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P : ℝ≥0∞) :
          EReal) := by
  have hc : 0 < (1 - ρ) / ρ := div_pos (by linarith) hρ0
  have hTm := measurable_hittingAfter_sigmaHistory h.measurable_obs h.measurable_action
    h.measurable_feedback hS
  have hT := ae_ne_top_of_lintegral_toENNReal_ne_top hTm.aemeasurable hE
  -- the bet on the alarm time, as a function of the stopped history, whose length is that time
  set G : (Σ n, Hist Unit α 𝓧 n) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (γ * ((1 - ρ) / ρ)) * ENNReal.ofReal ρ ^ x.1
  have hG : Measurable G :=
    (Measurable.of_discrete (f := fun n : ℕ ↦
      ENNReal.ofReal (γ * ((1 - ρ) / ρ)) * ENNReal.ofReal ρ ^ n)).comp measurable_sigma_fst
  -- Step 1: it is an e-variable at the alarm time for `Λ`
  have hGΛ (ν : Kernel α 𝓧) [IsMarkovKernel ν] (hν : ν ∈ Λ) :
      ∫⁻ x in S, G x ∂stoppedHistMeasure alg (Environment.bandit ν) S ≤ 1 := by
    have hTν := measurable_hittingAfter_sigmaHistory (𝓞 := Unit) (𝓐 := α) (𝓨 := 𝓧) IT.measurable_obs
      IT.measurable_action IT.measurable_feedback hS
    rw [← (IT.isAlgEnvSeq_trajMeasure alg
      (Environment.bandit ν)).setLIntegral_comp_stoppedValue_sigmaHistory hS hG]
    refine (setLIntegral_congr_fun ((measurableSet_singleton ⊤).compl.preimage hTν) fun ω hω ↦ ?_)
      |>.trans_le (setLIntegral_ofReal_mul_pow_toNat_le_one hTν.aemeasurable hγ hρ0 hρ1 (hfix ν hν))
    simp only [G, fst_stoppedValue_sigmaHistory, WithTop.untopA_eq_toNat hω]
  -- Step 2: its expected logarithm is `log (γ (1 - ρ) / ρ) + E log ρ`
  have hlog : ∫ᵉ ω, ENNReal.log (G (stoppedValue (sigmaHistory O A R)
      (fun ω ↦ Function.hittingAfter (sigmaHistory O A R · ω) S 0) ω)) ∂P = _ :=
    (eintegral_congr_ae (hT.mono fun ω hω ↦ by
      simp only [G, fst_stoppedValue_sigmaHistory, WithTop.untopA_eq_toNat hω])).trans
      (eintegral_log_ofReal_mul_pow_toNat hTm.aemeasurable hE (mul_pos hγ hc) hρ0)
  -- Step 3: the Wald inequality with a design
  rw [← Real.log_mul hγ.ne' hc.ne', ← hlog]
  exact h.eintegral_log_le_designRate_mul_lintegral hΛ hΛne hS hG hGΛ hT

/-- **The information lower bound for alarm times, with several streams**, in its sharp form. Let
`alg` be an algorithm on finitely many streams, run against the instance `κ`
(`IsAlgEnvSeq O A R alg (Environment.bandit κ) P`), and let `T` be the hitting time of a stopping
rule `S` with `P_ν (T ≤ n) ≤ n / γ` for every instance `ν ∈ Λ` and every `n`, where `γ > 0` and
`P_ν` is the law of the run of `alg` against `ν`. If the expectation `E` of `T` in the run against
`κ` and the rate `D* = designRate κ Λ` of the designs are finite, then
`log γ ≤ D* E + E log E - (E - 1) log (E - 1)`, with `0 log 0 = 0`. -/
theorem IsAlgEnvSeq.log_le_designRate_mul_add_mul_log_sub [Fintype α] [StandardBorelSpace α]
    [IsProbabilityMeasure P] [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit κ) P) (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (hγ : 0 < γ) (hS : MeasurableSet S)
    (hfix : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∀ n : ℕ,
      trajMeasure alg (Environment.bandit ν)
        {ω | Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≤ n} ≤
          n / ENNReal.ofReal γ)
    (hE : ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P ≠ ⊤)
    (hD : designRate (fun a ↦ κ a) ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ) ≠ ⊤) :
    Real.log γ ≤
      (designRate (fun a ↦ κ a) ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ)).toReal *
        (∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P).toReal +
      ((∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P).toReal *
          Real.log (∫⁻ ω, ENat.toENNReal
            (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P).toReal -
        ((∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P).toReal -
          1) *
          Real.log ((∫⁻ ω, ENat.toENNReal
            (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P).toReal - 1)) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure (alg.policyZero ())
  have hΛne := Set.image_nonempty.1 (nonempty_of_designRate_ne_top hD)
  have hE1 := one_le_lintegral_hittingAfter_of_measure_le_div (O := O) (A := A) (R := R) (P := P)
    hΛ hΛne hfix
  refine Real.le_add_mul_log_sub_mul_log_of_forall_le
    (by simpa using ENNReal.toReal_mono hE hE1) fun ρ hρ0 hρ1 ↦ ?_
  have h1 := log_add_log_add_mul_log_le_designRate_mul h hΛ hΛne hγ hS hfix hE hρ0 hρ1
  rwa [← EReal.coe_ennreal_toReal hE, ← EReal.coe_toReal hD
    (ne_bot_of_le_ne_bot EReal.zero_ne_bot (designRate_nonneg _ _)), ← EReal.coe_mul,
    EReal.coe_le_coe_iff] at h1

/-- **The information lower bound for alarm times, with several streams**, the first part of
[EVR26, Note 61, Theorem 13]. Let `alg` be an algorithm on finitely many streams, run against the
instance `κ` (`IsAlgEnvSeq O A R alg (Environment.bandit κ) P`), and let `T` be the hitting time of
a stopping rule `S` with `P_ν (T ≤ n) ≤ n / γ` for every instance `ν` of a nonempty set `Λ` and
every `n`, where `γ > 0` and `P_ν` is the law of the run of `alg` against `ν`. With `E` the
expectation of `T` in the run against `κ`, which is the expected number of observations, and
`D* = designRate κ Λ` the rate of the designs, `log γ ≤ D* E + 2 log (1 + E)`.

The inequality is in `EReal`. No finiteness is assumed: the right side is `⊤` if `E` or `D*` is
infinite. For finite `E` and `D*`, `Learning.IsAlgEnvSeq.log_le_designRate_mul_add_mul_log_sub` is
sharper. The set `Λ` is nonempty since for `Λ = ∅` the alarm can be raised at time `0`, and the
right side is then `⊤ * 0 + 2 log 1 = 0`. -/
theorem IsAlgEnvSeq.log_le_designRate_mul_add_two_mul_log [Fintype α] [StandardBorelSpace α]
    [IsProbabilityMeasure P] [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit κ) P) (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (hΛne : Λ.Nonempty) (hγ : 0 < γ) (hS : MeasurableSet S)
    (hfix : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ → ∀ n : ℕ,
      trajMeasure alg (Environment.bandit ν)
        {ω | Function.hittingAfter (sigmaHistory IT.obs IT.action IT.feedback · ω) S 0 ≤ n} ≤
          n / ENNReal.ofReal γ) :
    (Real.log γ : EReal) ≤
      designRate (fun a ↦ κ a) ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ) *
        ((∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P : ℝ≥0∞) :
          EReal) +
      2 * ENNReal.log (1 + ∫⁻ ω, ENat.toENNReal
        (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P) := by
  have hE1 := one_le_lintegral_hittingAfter_of_measure_le_div (O := O) (A := A) (R := R) (P := P)
    hΛ hΛne hfix
  have hsharp := h.log_le_designRate_mul_add_mul_log_sub hΛ hγ hS hfix
  set E := ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P
  set D := designRate (fun a ↦ κ a) ((fun (ν : Kernel α 𝓧) a ↦ ν a) '' Λ)
  have hD0 : D ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot (designRate_nonneg _ _)
  -- the right side is `⊤` if `E` or `D*` is infinite, both of its terms being nonnegative
  rcases eq_or_ne E ⊤ with hE | hE
  · rw [hE, add_top, ENNReal.log_top, EReal.mul_top_of_pos zero_lt_two, EReal.add_top_of_ne_bot]
    · exact le_top
    · exact ne_bot_of_le_ne_bot EReal.zero_ne_bot
        (mul_nonneg (designRate_nonneg _ _) (EReal.coe_ennreal_nonneg _))
  rcases eq_or_ne D ⊤ with hD | hD
  · rw [hD, EReal.top_mul_of_pos (by exact_mod_cast zero_lt_one.trans_le hE1),
      EReal.top_add_of_ne_bot]
    · exact le_top
    · exact ne_bot_of_le_ne_bot EReal.zero_ne_bot (mul_nonneg zero_le_two (by simp))
  -- otherwise the sharp bound is at most the right side, as `E ≥ 1`
  have hm : 1 ≤ E.toReal := by simpa using ENNReal.toReal_mono hE hE1
  have hreal : Real.log γ ≤ D.toReal * E.toReal + 2 * Real.log (1 + E.toReal) := by
    linarith [hsharp hE hD, Real.mul_log_sub_mul_log_le_log_add_one hm,
      Real.log_add_one_le_two_mul_log_one_add (zero_lt_one.trans_le hm)]
  have hlog : ENNReal.log (1 + E) = (Real.log (1 + E.toReal) : ℝ) := by
    rw [ENNReal.log_pos_real (by simp) (by simpa), ENNReal.toReal_add (by simp) hE,
      ENNReal.toReal_one]
  have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := by norm_cast
  rw [hlog, h2, ← EReal.coe_ennreal_toReal hE, ← EReal.coe_toReal hD hD0]
  exact_mod_cast hreal

end Learning
