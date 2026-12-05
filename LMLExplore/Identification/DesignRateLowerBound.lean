/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.EValues.BipolarRate.Design.Algorithm
import LMLExplore.EValues.TestBet
import LMLExplore.Probability.HasLaw

/-!
# The lower bounds with the designs, for algorithms `δ`-correct when they stop

Let `A` be an identification algorithm `δ`-correct when it stops on an identification task
(`IdentTask.IsDeltaCorrectOnStop`), with `δ ≤ 1 / 2`: on every admissible model, it stops with an
answer that is not correct with probability at most `δ`, and nothing is asked when it does not
stop. Let `θ` be an admissible model with the single correct answer `i` and an alternative, at
which `A` stops almost surely. Then `kl(δ, 1 - δ) ≤ D* E_θ[τ]`, where `D*` is the rate of the
designs of the laws of the arms at `θ` against those at the alternatives to `i`: the expected
stopping time is at least `kl(δ, 1 - δ) / D*` [DS26, Corollary 6.8].

In `ℝ≥0∞`, `kl(δ, 1 - δ) / D* ≤ E_θ[τ]` whether or not `i` has an alternative and `A` stops almost
surely at `θ`. For a family of algorithms `A δ` that are `δ`-correct when they stop for all small
`δ`, this gives `c log (1 / δ) ≤ E_θ[τ_δ]` for small `δ` and every `c < 1 / D*`, that is
`1 / D* ≤ liminf_{δ → 0} E_θ[τ_δ] / log (1 / δ)`: if such algorithms attain a constant `c` at `θ`,
then `D* ≥ 1 / c` [EVR26, Note 41]. Where `D* = 0`, an algorithm `δ`-correct when it stops with
`δ < 1 / 2` does not stop almost surely [EVR26, Note 49, remark after Theorem 3].

If the stopping time has a finite mean at `θ`, then `kl(δ, 1 - δ) ≤ G (E_θ[N τ])`, where `N τ` is
the vector of the numbers of pulls of the arms before the stopping time and `G` is the growth of
the designs proportional to a vector (`ProbabilityTheory.designGrowth`, written D-bar in [EVR26]),
for the same laws [DS26, Corollary 6.8]. This bound needs no alternative to `i`. When
there is one, it is sharper than the bound with `D*`, since `G x ≤ D* ∑ a, x a`
(`ProbabilityTheory.designGrowth_le_designRate_mul`), and it depends on the expected number of
pulls of each arm, not only on their sum.

At `θ`, the algorithm stops and answers `i` with probability at least `1 - δ`, since it stops
almost surely and errs with probability at most `δ`; at every alternative to `i`, with
probability at most `δ`, since it errs when it answers `i`. Given the history at the stopping
time, the probability that the algorithm stops and answers `i` is therefore a test of level `δ`
for the alternatives to `i`, of power at least `1 - δ` at `θ`. The bet on it
(`ProbabilityTheory.testBet`) is an e-variable at the stopping time whose expected logarithm at
`θ` is at least `kl(1 - δ, δ) = kl(δ, 1 - δ)`, and the Wald inequality with a design bounds that
expected logarithm by `D* E_θ[τ]`
(`Learning.IsAlgEnvSeq.eintegral_log_le_designRate_mul_lintegral`) and, when the mean is finite,
by `G (E_θ[N τ])` (`Learning.IsAlgEnvSeq.eintegral_log_le_designGrowth`).
Only the stopping at `θ` is used, not at the alternatives: the bounds hold for the algorithm that
learns the design [EVR26, Note 49], which is `δ`-correct when it stops but need not be
`δ`-correct.

## Main statements

* `IdentTask.IsDeltaCorrectOnStop.klBer_le_designRate_mul_expectedStoppingTime`: the lower bound
  `kl(δ, 1 - δ) ≤ D* E_θ[τ]` for an algorithm `δ`-correct when it stops.
* `IdentTask.IsDeltaCorrectOnStop.klBer_div_designRate_le_expectedStoppingTime`: the lower bound
  `kl(δ, 1 - δ) / D* ≤ E_θ[τ]` in `ℝ≥0∞`, with neither an alternative nor almost sure stopping.
* `IdentTask.IsDeltaCorrectOnStop.not_stopsAS_of_designRate_eq_zero`: where `D* = 0`, an algorithm
  `δ`-correct when it stops with `δ < 1 / 2` does not stop almost surely.
* `IdentTask.eventually_mul_ofReal_log_le_expectedStoppingTime_of_isDeltaCorrectOnStop`: for
  algorithms `δ`-correct when they stop and `c < 1 / D*`, `c log (1 / δ) ≤ E_θ[τ_δ]` for small `δ`.
* `IdentTask.inv_toENNReal_designRate_le_liminf_expectedStoppingTime_div_log`: for algorithms
  `δ`-correct when they stop, `1 / D* ≤ liminf_{δ → 0} E_θ[τ_δ] / log (1 / δ)`.
* `IdentTask.inv_le_designRate_of_forall_frequently_expectedStoppingTime_le`: for algorithms
  `δ`-correct when they stop, if for every `c' > c`, `E_θ[τ_δ] ≤ c' log (1 / δ)` for arbitrarily
  small `δ`, then `1 / c ≤ D*`.
* `IdentTask.IsDeltaCorrectOnStop.klBer_le_designGrowth`: the lower bound
  `kl(δ, 1 - δ) ≤ G (E_θ[N τ])`, with `G` the growth of the designs, for an algorithm `δ`-correct
  when it stops whose stopping time has a finite mean.

## Implementation notes

The bound with `D*` and its proof are adapted from `EValuesResearch/Results/DesignLearningWald.lean`
(commit `cb8238f`) in the paper project `RemyDegenne/evalues_research`, and the bound with `G`
and its proof from `EValuesResearch/Results/DesignWaldGrowth.lean` in the same project, written on
top of its commit `fa943a5` [DS26, Corollary 6.8]. Both are rewritten on the API of
LMLExplore, with the case `δ ≤ 0` deduced from small positive levels. The asymptotic lower bound is
adapted from a proof in `EValuesResearch/Results/DesignLearning.lean` (commit `cb8238f`) in the same
project, and the bound `1 / c ≤ D*` from `EValuesResearch/Results/DesignTesting.lean` (commit
`cb8238f`) in the same project, with the limit superior replaced by a bound for arbitrarily small
`δ`. The bounds with `D* E_θ[τ]` and with `G (E_θ[N τ])` share the bet and the reduction to
positive levels (private lemmas). The bound for `δ`-correct algorithms,
`IdentTask.IsDeltaCorrect.klBer_le_designRate_mul_expectedStoppingTime` in
`Identification/LowerBound.lean`, is derived from the first one.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal NNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} {mℐ : MeasurableSpace ℐ} [MeasurableSingletonClass ℐ]
  {task : IdentTask α Θ ℐ 𝓨} {A : IdentAlg Unit α 𝓨 ℐ} {δ : ℝ} {θ : Θ} {i : ℐ}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- Let `A` be `δ`-correct when it stops with `0 < δ ≤ 1 / 2`, and let `i` be the only correct
answer of the admissible model `θ`, at which `A` stops almost surely. There is a measurable
function `Y` of the stopped history which is an e-variable at the stopping time for the
alternatives to `i`, and whose expected logarithm at `θ` is at least `kl(δ, 1 - δ)`. -/
private lemma IsDeltaCorrectOnStop.exists_klBer_le_eintegral_log
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    ∃ Y : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞, Measurable Y ∧
      (∀ (ν : Kernel α 𝓨) [IsMarkovKernel ν], ν ∈ task.ν '' task.alt i →
        ∫⁻ h in A.stopSet, Y h ∂stoppedHistMeasure A.alg (Environment.bandit ν) A.stopSet ≤ 1) ∧
      (klBer δ (1 - δ) : EReal) ≤ ∫ᵉ ω, ENNReal.log (Y (stoppedValue
        (sigmaHistory IT.obs IT.action IT.feedback)
        (hittingAfter (sigmaHistory IT.obs IT.action IT.feedback) A.stopSet 0) ω))
          ∂trajMeasure A.alg (Environment.bandit (task.ν θ)) := by
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg (Environment.bandit (task.ν θ))
  -- the probability `φ h` that `A` stops and answers `i` given the stopped history `h` is a test
  -- of level `δ` against the alternatives to `i`, of power at least `1 - δ` at `θ`
  set φ : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞ := A.stopSet.indicator fun h ↦ A.output h {i}
  have hφm : Measurable φ := A.measurable_indicator_output i
  have hφ1 (h : Σ n : ℕ, Hist Unit α 𝓨 n) : φ h ≤ 1 := A.indicator_output_le_one i h
  have hφθ : ENNReal.ofReal (1 - δ) ≤
      ∫⁻ h, φ h ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet :=
    hA.ofReal_one_sub_le_lintegral_indicator_output hθ hi hstop
  -- the bet on that test is an e-variable at the stopping time against the alternatives
  refine ⟨testBet δ (1 - δ) φ, hφm.testBet, ?_, ?_⟩
  · rintro _ _ ⟨θ', hθ', rfl⟩
    exact (setLIntegral_le_lintegral _ _).trans (lintegral_testBet_le_one hφm hφ1
      ⟨hδ0, by linarith⟩ (by linarith) (by linarith) prob_le_one
      (hA.lintegral_indicator_output_le hθ'))
  -- `kl(δ, 1 - δ) = kl(1 - δ, δ) ≤ 𝔼_θ[log Y]`, an expectation under the law of the stopped
  -- history, which is that of the history stopped at the stopping time on the trajectory
  calc (klBer δ (1 - δ) : EReal) = klBer (1 - δ) δ := by
        rw [← klBer_one_sub_one_sub, sub_sub_cancel]
  _ ≤ ∫ᵉ h, ENNReal.log (testBet δ (1 - δ) φ h)
      ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet :=
    klBer_le_eintegral_log_testBet hφm hφ1 hδ0 (by linarith) (by linarith) hφθ
  _ = _ := ((hseq.hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).eintegral_comp
    (ENNReal.measurable_log.comp hφm.testBet).aemeasurable).symm

omit [Fintype α] [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] in
/-- A bound `kl(ε, 1 - ε) ≤ x` that holds at every level `ε ∈ (0, 1 / 2]` at which `A` is
`ε`-correct when it stops holds at every level `δ ≤ 1 / 2` at which `A` is `δ`-correct when it
stops. -/
private lemma IsDeltaCorrectOnStop.klBer_le_of_forall_pos {x : EReal}
    (hx : ∀ ε, 0 < ε → ε ≤ 1 / 2 → task.IsDeltaCorrectOnStop A ε →
      (klBer ε (1 - ε) : EReal) ≤ x)
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ : δ ≤ 1 / 2) :
    (klBer δ (1 - δ) : EReal) ≤ x := by
  rcases lt_or_ge 0 δ with hδ0 | hδ0
  · exact hx δ hδ0 hδ hA
  -- for `δ ≤ 0`, `A` is `ε`-correct when it stops for every level `ε > 0`, and `kl(ε, 1 - ε)` is
  -- unbounded as `ε → 0`, so that `x = ⊤`
  rw [klBer_one_sub_right_eq_top fun h ↦ hδ0.not_gt h.1]
  refine ((EReal.eq_top_iff_forall_lt _).2 fun y ↦ ?_).ge
  obtain ⟨ε, hy, hε⟩ := ((tendsto_klBer_one_sub_right_nhdsGT_zero.eventually
    (eventually_gt_nhds (ENNReal.ofReal_lt_top (r := y)))).and
    (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  calc (y : EReal) ≤ (ENNReal.ofReal y : EReal) := by
        rw [EReal.coe_ennreal_ofReal]
        exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  _ < (klBer ε (1 - ε) : EReal) := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hy
  _ ≤ x := hx ε hε.1 hε.2 (hA.mono (hδ0.trans hε.1.le))

/-- **Lower bound on the sample complexity with the rate of the designs, for algorithms
`δ`-correct when they stop** [DS26, Corollary 6.8]. Let `A` be `δ`-correct when
it stops with `δ ≤ 1 / 2`, let `i` be the only correct answer of the admissible model `θ`, and
suppose that `i` has an alternative and that `A` stops almost surely on `θ`. Then
`kl(δ, 1 - δ) ≤ D* E_θ[τ]`, where `D*` is the rate of the designs of the laws of the arms at `θ`
against those at the alternatives to `i`: `E_θ[τ] ≥ kl(δ, 1 - δ) / D*`.

This is the Wald inequality with a design
(`Learning.IsAlgEnvSeq.eintegral_log_le_designRate_mul_lintegral`) for the bet on the event that
`A` stops and answers `i`, randomized by the output rule. The product is in `EReal`. Almost sure
stopping is assumed at `θ` only: at the alternatives, `A` may not stop. -/
theorem IsDeltaCorrectOnStop.klBer_le_designRate_mul_expectedStoppingTime
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ : δ ≤ 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (h_alt : (task.alt i).Nonempty)
    (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    (klBer δ (1 - δ) : EReal) ≤
      designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) *
        (expectedStoppingTime A (Environment.bandit (task.ν θ)) : EReal) := by
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg (Environment.bandit (task.ν θ))
  have hτ := hstop.ae_stoppingTime_ne_top hseq
  rw [IdentAlg.stoppingTime_def] at hτ
  refine hA.klBer_le_of_forall_pos (fun ε hε0 hε hAε ↦ ?_) hδ
  obtain ⟨Y, hYm, hYalt, hY⟩ := hAε.exists_klBer_le_eintegral_log hε0 hε hθ hi hstop
  refine hY.trans ((hseq.eintegral_log_le_designRate_mul_lintegral (Λ := task.ν '' task.alt i)
    (by rintro _ ⟨θ', -, rfl⟩; infer_instance) (h_alt.image _) A.measurableSet_stopSet hYm hYalt
    hτ).trans_eq ?_)
  rw [Set.image_image, expectedStoppingTime_def, IdentAlg.stoppingTime_def]

/-- **Lower bound on the sample complexity with the rate of the designs, for algorithms
`δ`-correct when they stop**, in `ℝ≥0∞` [DS26, Corollary 6.8]. Let `A` be `δ`-correct when
it stops with `δ ≤ 1 / 2` and let `i` be the only correct answer of the admissible model `θ`. Then
`kl(δ, 1 - δ) / D* ≤ E_θ[τ]`, where `D*` is the rate of the designs of the laws of the arms at `θ`
against those at the alternatives to `i`. In contrast to
`IsDeltaCorrectOnStop.klBer_le_designRate_mul_expectedStoppingTime`, neither an alternative to `i`
nor almost sure stopping at `θ` is assumed: without an alternative, `D* = ∞` and the bound is `0`,
and if `A` does not stop almost surely, then `E_θ[τ] = ∞`. -/
theorem IsDeltaCorrectOnStop.klBer_div_designRate_le_expectedStoppingTime
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ : δ ≤ 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) :
    klBer δ (1 - δ) / (designRate (fun a ↦ task.ν θ a)
        ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal ≤
      expectedStoppingTime A (Environment.bandit (task.ν θ)) := by
  rcases eq_or_ne (expectedStoppingTime A (Environment.bandit (task.ν θ))) ∞ with hE | hE
  · rw [hE]
    exact le_top
  have : Nonempty α := nonempty_of_isProbabilityMeasure (A.alg.policyZero ())
  rcases (task.alt i).eq_empty_or_nonempty with halt | halt
  · rw [halt, Set.image_empty, designRate_empty, EReal.toENNReal_top, ENNReal.div_top]
    exact zero_le
  have h := hA.klBer_le_designRate_mul_expectedStoppingTime hδ hθ hi halt
    (.of_expectedStoppingTime_ne_top hE)
  rw [← EReal.coe_toENNReal (designRate_nonneg _ _), ← EReal.coe_ennreal_mul,
    EReal.coe_ennreal_le_coe_ennreal_iff] at h
  exact ENNReal.div_le_of_le_mul' h

/-- **An algorithm `δ`-correct when it stops does not stop almost surely where `D* = 0`**
[EVR26, Note 49, remark after Theorem 3]. Let `A` be `δ`-correct when it stops with `δ < 1 / 2` and
let `i` be the only correct answer of the admissible model `θ`. If the rate of the designs `D*` of
the laws of the arms at `θ` against those at the alternatives to `i` is `0`, then `A` does not stop
almost surely at `θ`. -/
theorem IsDeltaCorrectOnStop.not_stopsAS_of_designRate_eq_zero
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ : δ < 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i})
    (h0 : designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) = 0) :
    ¬ StopsAS A (Environment.bandit (task.ν θ)) := by
  intro hstop
  have : Nonempty α := nonempty_of_isProbabilityMeasure (A.alg.policyZero ())
  have halt : (task.alt i).Nonempty := by
    refine Set.ne_empty_iff_nonempty.1 fun h ↦ ?_
    rw [h, Set.image_empty, designRate_empty] at h0
    exact EReal.top_ne_zero h0
  have h := hA.klBer_le_designRate_mul_expectedStoppingTime hδ.le hθ hi halt hstop
  rw [h0, zero_mul, ← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff,
    nonpos_iff_eq_zero] at h
  by_cases hδ0 : δ ∈ Set.Ioo 0 1
  · have := (klBer_eq_zero_iff ⟨hδ0.1.le, hδ0.2.le⟩ ⟨by linarith [hδ0.2], by linarith [hδ0.1]⟩).1 h
    linarith
  · exact ENNReal.top_ne_zero ((klBer_one_sub_right_eq_top hδ0).symm.trans h)

open Filter Topology in
/-- **Asymptotic lower bound on the sample complexity with the rate of the designs, for algorithms
`δ`-correct when they stop**, a consequence of [DS26, Corollary 6.8]. Let `A δ` be
`δ`-correct when it stops for all small enough `δ > 0`, let `i` be the only correct answer of the
admissible model `θ`, and let `D*` be the rate of the designs of the laws of the arms at `θ`
against those at the alternatives to `i`. Then for every `c < 1 / D*`,
`c log (1 / δ) ≤ E_θ[τ_δ]` for all small enough `δ > 0`. -/
theorem eventually_mul_ofReal_log_le_expectedStoppingTime_of_isDeltaCorrectOnStop
    {A : ℝ → IdentAlg Unit α 𝓨 ℐ} (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ)
    (hθ : θ ∈ task.M) (hi : task.correct θ = {i}) {c : ℝ≥0}
    (hc : c < (designRate (fun a ↦ task.ν θ a)
      ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹) :
    ∀ᶠ δ in 𝓝[>] 0, c * ENNReal.ofReal (Real.log (1 / δ)) ≤
      expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) := by
  obtain ⟨c', hcc', hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hcc : (c : ℝ) < c' := by exact_mod_cast hcc'
  filter_upwards [hA, self_mem_nhdsWithin, Real.tendsto_log_one_div_nhdsGT_zero.eventually_ge_atTop
    (c' * Real.log 2.4 / (c' - c))] with δ hAδ hδ0 hLδ
  rw [Set.mem_Ioi] at hδ0
  -- `c log (1 / δ) ≤ c' (log (1 / δ) - log 2.4)` for small `δ`
  have hlog : (c : ℝ) * Real.log (1 / δ) ≤ c' * Real.log (1 / (2.4 * δ)) := by
    rw [div_le_iff₀ (sub_pos.2 hcc)] at hLδ
    rw [mul_comm 2.4, ← div_div, Real.log_div (one_div_pos.2 hδ0).ne' (by norm_num)]
    linarith
  calc (c : ℝ≥0∞) * ENNReal.ofReal (Real.log (1 / δ))
  _ ≤ c' * ENNReal.ofReal (Real.log (1 / (2.4 * δ))) := by
    simp only [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    exact ENNReal.ofReal_le_ofReal hlog
  _ ≤ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) :=
    mul_ofReal_log_le_of_mul_klBer_le le_rfl fun hδ ↦ (mul_le_mul_left hc'.le _).trans
      ((mul_comm _ _).trans_le (hAδ.klBer_div_designRate_le_expectedStoppingTime hδ hθ hi))

open Filter Topology in
/-- **Asymptotic lower bound on the sample complexity with the rate of the designs, for algorithms
`δ`-correct when they stop**, as a limit inferior; a consequence of [DS26, Corollary 6.8].
Let `A δ` be `δ`-correct when it stops for all small enough `δ > 0`, let `i` be the only correct
answer of the admissible model `θ`, and let `D*` be the rate of the designs of the laws of the arms
at `θ` against those at the alternatives to `i`. Then
`1 / D* ≤ liminf_{δ → 0} E_θ[τ_δ] / log (1 / δ)` in `ℝ≥0∞`, with `1 / 0 = ∞` and `1 / ∞ = 0`. -/
theorem inv_toENNReal_designRate_le_liminf_expectedStoppingTime_div_log
    {A : ℝ → IdentAlg Unit α 𝓨 ℐ} (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ)
    (hθ : θ ∈ task.M) (hi : task.correct θ = {i}) :
    (designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹ ≤
      liminf (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
        ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) :=
  le_liminf_expectedStoppingTime_div_log fun _ hc ↦
    eventually_mul_ofReal_log_le_expectedStoppingTime_of_isDeltaCorrectOnStop hA hθ hi hc

open Filter Topology in
/-- **The rate of the designs from algorithms that attain a constant** [EVR26, Note 41]. Let `A δ`
be `δ`-correct when it stops for all small enough `δ > 0`, let `i` be the only correct answer of the
admissible model `θ`, and let `D*` be the rate of the designs of the laws of the arms at `θ` against
those at the alternatives to `i`. If for every `c' > c`, `E_θ[τ_δ] ≤ c' log (1 / δ)` for
arbitrarily small `δ > 0`, then `1 / c ≤ D*`, with `1 / 0 = ∞` and `1 / ∞ = 0`. -/
theorem inv_le_designRate_of_forall_frequently_expectedStoppingTime_le
    {A : ℝ → IdentAlg Unit α 𝓨 ℐ} (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ)
    (hθ : θ ∈ task.M) (hi : task.correct θ = {i}) {c : ℝ≥0∞}
    (hc : ∀ c' : ℝ≥0, c < c' → ∃ᶠ δ in 𝓝[>] 0,
      expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) ≤
        c' * ENNReal.ofReal (Real.log (1 / δ))) :
    ((c⁻¹ : ℝ≥0∞) : EReal) ≤
      designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) := by
  rw [← EReal.coe_toENNReal (designRate_nonneg _ _), EReal.coe_ennreal_le_coe_ennreal_iff,
    ENNReal.inv_le_iff_inv_le]
  exact (inv_toENNReal_designRate_le_liminf_expectedStoppingTime_div_log hA hθ hi).trans
    (liminf_expectedStoppingTime_div_log_le hc)

/-- **Lower bound on the expected numbers of pulls with the growth of the designs, for algorithms
`δ`-correct when they stop** [DS26, Corollary 6.8]. Let `A` be `δ`-correct when it stops
with `δ ≤ 1 / 2`, let `i` be the only correct answer of the admissible model `θ`, and suppose that
the stopping time `τ` of `A` has a finite mean on `θ`. Then `kl(δ, 1 - δ) ≤ G (E_θ[N τ])`, where
`N_a τ` is the number of pulls of the arm `a` before `τ` and `G` is the growth of the designs
(`ProbabilityTheory.designGrowth`, written D-bar in [EVR26]) of the laws of the arms at `θ`
against those at the alternatives to `i`.

The expected numbers of pulls, which are at most `E_θ[τ] < ∞`, enter `G` through
`ENNReal.toNNReal`. When `i` has an alternative, `G x ≤ D* ∑ a, x a`
(`ProbabilityTheory.designGrowth_le_designRate_mul`), so that this bound is sharper than
`IdentTask.IsDeltaCorrectOnStop.klBer_le_designRate_mul_expectedStoppingTime`, which assumes only
that `A` stops almost surely on `θ`. -/
theorem IsDeltaCorrectOnStop.klBer_le_designGrowth [DecidableEq α]
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ : δ ≤ 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i})
    (hτ : expectedStoppingTime A (Environment.bandit (task.ν θ)) ≠ ∞) :
    (klBer δ (1 - δ) : EReal) ≤
      designGrowth (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) fun a ↦
        (∫⁻ ω, (pullCount IT.action a
          (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
            ∂trajMeasure A.alg (Environment.bandit (task.ν θ))).toNNReal := by
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg (Environment.bandit (task.ν θ))
  have hstop := StopsAS.of_expectedStoppingTime_ne_top hτ
  have hτae := hstop.ae_stoppingTime_ne_top hseq
  rw [expectedStoppingTime_def, IdentAlg.stoppingTime_def] at hτ
  refine hA.klBer_le_of_forall_pos (fun ε hε0 hε hAε ↦ ?_) hδ
  obtain ⟨Y, hYm, hYalt, hY⟩ := hAε.exists_klBer_le_eintegral_log hε0 hε hθ hi hstop
  refine hY.trans ((hseq.eintegral_log_le_designGrowth (Λ := task.ν '' task.alt i)
    (by rintro _ ⟨θ', -, rfl⟩; infer_instance) A.measurableSet_stopSet hYm hYalt hτ).trans_eq ?_)
  rw [Set.image_image]
  -- the numbers of pulls before the stopping time agree where it is finite, almost surely
  congr 1
  funext a
  congr 1
  refine lintegral_congr_ae (hτae.mono fun ω hω ↦ ?_)
  obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast_of_ne_top hω
  simp only [← IdentAlg.stoppingTime_def, ht, WithTop.untopA_natCast]
  -- `ENat.toNat_natCast` is stated for the cast into `ℕ∞`, which is defined as `WithTop ℕ`
  exact congrArg (fun n : ℕ ↦ (pullCount IT.action a n ω : ℝ≥0∞)) (ENat.toNat_natCast t).symm

end LMLExplore.Identification.IdentTask
