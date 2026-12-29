/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.Bandits.ArrayModel.AlgEnvSeq
import LMLExplore.Bandits.ArrayModel.Stopping
import LMLExplore.Data.ENat.Basic
import LMLExplore.EValues.BipolarRate.Design.Table.Bet
import LMLExplore.EValues.TestBet
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import TauCeti.Probability.Process.StoppedValue

/-!
# Experts from identification algorithms that attain `D*`

For an identification task, write `D*(θ, ¬i)` for the rate of the designs of the laws of the arms
at the model `θ` against the laws of the arms at the alternatives to the answer `i`
(`ProbabilityTheory.designRate`). Let `A δ` be identification algorithms that are `δ`-correct when
they stop (`LMLExplore.Identification.IdentTask.IsDeltaCorrectOnStop`) for all small `δ > 0`, and
let `M'` be a set of admissible models such that
`limsup_{δ → 0} E_θ[τ_δ] / log (1 / δ) ≤ 1 / D*(θ, ¬i)`, with `1 / ∞ = 0`, at every `θ ∈ M'` with
the single correct answer `i`. If the task has countably many answers, one sequence of experts
determines `D*` at every model of `M'` with a single correct answer, for that answer
(`LMLExplore.Identification.IdentTask.DeterminesDesignRate`): this is one direction of
[DS26, Theorem 6.17]. The other direction is that the algorithm that runs a sequence of
experts on fresh blocks attains `D*` wherever its experts determine it [DS26, Theorem 6.10];
together, they characterize the classes of models on which one family of algorithms attains `D*`.

The experts are built from the runs of the algorithms, as in the proof of the Wald inequality with
a design [DS26, Theorem 6.3]. For an answer `j` and a level `δ`, the run of `A δ` stopped at
`min τ k` pays the bet on the event that it has stopped by the time `k` and answers `j`
(`ProbabilityTheory.testBet`): `(1 - δ) / δ` on that event and `δ / (1 - δ)` off it, averaged over
the randomized answer. It is an e-variable for the alternatives to `j`, at which `A δ` stops and
answers `j` with probability at most `δ`. The bet on `m` such runs restarted on the entries not yet
read, within the table of a design `n`, with the seeds of the runs integrated out
(`ProbabilityTheory.restartTableBet`), is a function of the table of `n` with values in
`[1/2, (1 + ((1 - δ) / δ) ^ m) / 2]` that does not depend on the model, and its logarithm is an
expert of the answer `j`.

At a model `θ` whose only correct answer is `j`, with `E_θ[τ] < ∞`, the stopped run reads at most
`E_θ[τ]` observations in expectation, and its payoff has expected logarithm at least
`kl(δ, 1 - δ) - 2 P_θ(τ > k) log ((1 - δ) / δ)`. For every `t ≥ 0` with
`t E_θ[τ] < kl(δ, 1 - δ)` and `k` large, this exceeds `t` times the expected number of observations
of the stopped run, and the value of one of these experts exceeds `t`
(`ProbabilityTheory.exists_mul_lt_eintegral_log_restartTableBet`). The hypothesis on the algorithms
gives such levels `δ` for every `t < D*(θ, ¬i)`, since `kl(δ, 1 - δ) / log (1 / δ) → 1` as `δ → 0`.

## Main statements

* `IdentTask.exists_isExpert_determinesDesignRate_of_isDeltaCorrectOnStop`, in the namespace
  `LMLExplore.Identification`: algorithms `δ`-correct when they stop whose expected stopping times
  are asymptotically at most `log (1 / δ) / D*` on `M'` give a sequence of experts that determines
  `D*` on `M'` [DS26, one direction of Theorem 6.17].

## Implementation notes

[EVR26, Note 55] restarts the runs stopped at `τ`. The bets on the tables of the designs
(`LMLExplore.EValues.BipolarRate.Design.Table.Bet`) are for rounds that read a bounded number of
observations, hence the runs stopped at `min τ k`, at the cost `2 P_θ(τ > k) log ((1 - δ) / δ)`.
The levels are `δ = 1 / (r + 3)` for `r : ℕ`, so that the experts are countably many, and the zero
experts `(j, 1, 0)` give the values below `0`. The algorithms run in LML's array model
(`Bandits.ArrayModel`), which draws their actions from uniform seeds and needs a standard Borel
space of arms; a finite space of arms in which singletons are measurable is one.

The statements and proofs are adapted from `EValuesResearch/Results/DesignExpertsIff.lean` and
`EValuesResearch/Results/DesignExpertsIffAux.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 41, *The lower bound at the bipolar rate, with several arms*,
  Theorem 1, and Note 55, *Classes that are not dominated: attaining the rate and `D*` with one
  procedure*, Theorems 5 and 7.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Bandits.ArrayModel
open ENNReal (truncLog)
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {mℐ : MeasurableSpace ℐ}

/-! ### The run of an identification algorithm stopped at `min τ k` -/

section Round

variable [DecidableEq α] [Nonempty α] [StandardBorelSpace α] {task : IdentTask α Θ ℐ 𝓨}
  {A : IdentAlg Unit α 𝓨 ℐ} {i : ℐ} {δ : ℝ} {k : ℕ} {θ : Θ}

/-- The stopping time of the identification algorithm `A` in the array model. -/
private noncomputable abbrev arrayStop (A : IdentAlg Unit α 𝓨 ℐ) : ProbSpace α 𝓨 → WithTop ℕ :=
  A.stoppingTime (noObs _) (action A.alg) (reward A.alg)

/-- The history of the identification algorithm `A` at its stopping time, in the array model. -/
private noncomputable abbrev arrayStoppedHist (A : IdentAlg Unit α 𝓨 ℐ) :
    ProbSpace α 𝓨 → Σ n, Hist Unit α 𝓨 n :=
  A.stoppedHist (noObs _) (action A.alg) (reward A.alg)

/-- In the array model, the probability that `A` has stopped by the time `k` and answers `i`,
given the seeds and the table of observations. -/
private noncomputable def stopAnswerProb (A : IdentAlg Unit α 𝓨 ℐ) (i : ℐ) (k : ℕ) :
    ProbSpace α 𝓨 → ℝ≥0∞ :=
  {ω | arrayStop A ω ≤ k}.indicator fun ω ↦
    A.stopSet.indicator (fun h ↦ A.output h {i}) (arrayStoppedHist A ω)

/-- The payoff of the run of `A` stopped at `min τ k`: the bet, at the level `δ`, on the event that
`A` has stopped by the time `k` and answers `i`. -/
private noncomputable def roundBet (A : IdentAlg Unit α 𝓨 ℐ) (i : ℐ) (δ : ℝ) (k : ℕ) :
    ProbSpace α 𝓨 → ℝ≥0∞ :=
  testBet δ (1 - δ) (stopAnswerProb A i k)

/-- The process of the histories of `A` in the array model is adapted to the filtration of the
run. -/
private lemma adapted_sigmaHistory_seedRule [Countable α] (A : IdentAlg Unit α 𝓨 ℐ) :
    Adapted (seedRule A.alg).runFiltration
      (sigmaHistory (noObs (ProbSpace α 𝓨)) (action A.alg) (reward A.alg)) := by
  simpa using (seedRule A.alg).adapted_sigmaHistory_runFiltration

/-- The stopping time of `A` in the array model is a stopping time of the filtration of the run. -/
private lemma isStoppingTime_arrayStop [Countable α] (A : IdentAlg Unit α 𝓨 ℐ) :
    IsStoppingTime (seedRule A.alg).runFiltration (arrayStop A) := by
  unfold arrayStop
  rw [IdentAlg.stoppingTime_def]
  exact (adapted_sigmaHistory_seedRule A).isStoppingTime_hittingAfter
    A.measurableSet_stopSet

/-- The stopping time of `A` in the array model is measurable. -/
private lemma measurable_arrayStop [Countable α] : Measurable (arrayStop A) :=
  (isStoppingTime_arrayStop A).measurable'

/-- In the array model, the history of `A` at its stopping time is known at that time. -/
private lemma measurable_arrayStoppedHist [Countable α] (A : IdentAlg Unit α 𝓨 ℐ) :
    Measurable[(isStoppingTime_arrayStop A).measurableSpace] (arrayStoppedHist A) := by
  unfold arrayStoppedHist
  rw [IdentAlg.stoppedHist_def]
  exact (adapted_sigmaHistory_seedRule A).measurable_stoppedValue
    (isStoppingTime_arrayStop A)

/-- The probability that the run has stopped by the time `k` and answers `i` is measurable. -/
private lemma measurable_stopAnswerProb [Countable α] [MeasurableSingletonClass ℐ] :
    Measurable (stopAnswerProb A i k) := by
  rw [stopAnswerProb]
  exact ((A.measurable_indicator_output (measurableSet_singleton i)).comp (A.measurable_stoppedHist
    (fun _ ↦ measurable_const) (measurable_action A.alg) (measurable_reward A.alg))).indicator
    (measurableSet_le measurable_arrayStop measurable_const)

/-- The probability that the run has stopped by the time `k` and answers `i` is at most `1`. -/
private lemma stopAnswerProb_le_one (ω : ProbSpace α 𝓨) : stopAnswerProb A i k ω ≤ 1 := by
  rw [stopAnswerProb]
  exact Set.indicator_apply_le' (fun _ ↦ A.indicator_output_le_one {i} _) fun _ ↦ zero_le_one

/-- The entries read by the run stopped at `min τ k` are determined by these entries. -/
private lemma dependsOnBelow_stoppedShape [Countable α] :
    DependsOnBelow ((seedRule A.alg).stoppedShape (arrayStop A) k)
      ((seedRule A.alg).stoppedShape (arrayStop A) k) :=
  (isStoppingTime_arrayStop A).dependsOnBelow_stoppedShape k

/-- The payoff of the run stopped at `min τ k` is determined by the entries that it reads. -/
private lemma dependsOnBelow_roundBet [Countable α] [MeasurableSingletonClass ℐ] :
    DependsOnBelow ((seedRule A.alg).stoppedShape (arrayStop A) k) (roundBet A i δ k) := by
  have h := (isStoppingTime_arrayStop A).dependsOnBelow_indicator
    ((A.measurable_indicator_output (measurableSet_singleton i)).comp
      (measurable_arrayStoppedHist A)) k
  refine dependsOnBelow_iff.2 fun ω ω' hag ↦ ?_
  have h' : stopAnswerProb A i k ω' = stopAnswerProb A i k ω := by
    rw [stopAnswerProb]
    exact h.eq_of_agreeBelow hag
  rw [roundBet, testBet_apply, testBet_apply, h']

/-- For `δ ∈ (0, 1/2]`, the payoff of the stopped run lies in `[δ / (1 - δ), (1 - δ) / δ]`. -/
private lemma roundBet_mem_Icc (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (ω : ProbSpace α 𝓨) :
    roundBet A i δ k ω ∈
      Set.Icc (ENNReal.ofReal (δ / (1 - δ))) (ENNReal.ofReal ((1 - δ) / δ)) := by
  simpa only [roundBet, sub_sub_cancel] using testBet_mem_Icc (q := 1 - δ) ⟨hδ0, by linarith⟩
    (by linarith) (by linarith) (stopAnswerProb_le_one (A := A) (i := i) (k := k) ω)

/-- The expectation of a function of the stopped history in the array model is its expectation
under the law of the stopped history. -/
private lemma lintegral_comp_arrayStoppedHist [Countable α] (ν : Kernel α 𝓨) [IsMarkovKernel ν]
    {f : (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (arrayStoppedHist A ω) ∂arrayMeasure ν =
      ∫⁻ h, f h ∂stoppedHistMeasure A.alg (Environment.bandit ν) A.stopSet := by
  unfold arrayStoppedHist
  rw [IdentAlg.stoppedHist_def, IdentAlg.stoppingTime_def]
  exact ((LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit A.alg
    ν).hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).lintegral_comp hf.aemeasurable

/-- **The payoff of the stopped run is an e-variable for the alternatives.** If `A` is
`δ`-correct when it stops, with `δ ∈ (0, 1/2)`, the payoff of the run stopped at `min τ k` has
expectation at most `1` at every alternative to `i`. -/
private lemma lintegral_roundBet_le_one [Countable α] [MeasurableSingletonClass ℐ]
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) {θ' : Θ}
    (hθ' : θ' ∈ task.alt i) :
    ∫⁻ ω, roundBet A i δ k ω ∂arrayLaw volume (fun a ↦ task.ν θ' a) ≤ 1 := by
  refine lintegral_testBet_le_one measurable_stopAnswerProb stopAnswerProb_le_one
    ⟨hδ0, by linarith⟩ (by linarith) (by linarith) prob_le_one ?_
  rw [← arrayMeasure_eq_arrayLaw]
  calc ∫⁻ ω, stopAnswerProb A i k ω ∂arrayMeasure (task.ν θ')
  _ ≤ ∫⁻ ω, A.stopSet.indicator (fun h ↦ A.output h {i}) (arrayStoppedHist A ω)
      ∂arrayMeasure (task.ν θ') := by
    rw [stopAnswerProb]
    exact lintegral_mono fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) ω
  _ = ∫⁻ h, A.stopSet.indicator (fun h ↦ A.output h {i}) h
      ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ')) A.stopSet :=
    lintegral_comp_arrayStoppedHist _ (A.measurable_indicator_output (measurableSet_singleton i))
  _ ≤ ENNReal.ofReal δ := hA.lintegral_indicator_output_le hθ'

/-- At an admissible model whose only correct answer is `i`, at which it stops almost surely, an
algorithm `δ`-correct when it stops has stopped by the time `k` and answers `i` with probability at
least `1 - δ - P(τ > k)`. -/
private lemma ofReal_le_lintegral_stopAnswerProb [Countable α] [MeasurableSingletonClass ℐ]
    (hA : task.IsDeltaCorrectOnStop A δ) (hθ : θ ∈ task.M) (hi : task.correct θ = {i})
    (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    ENNReal.ofReal (1 - δ - (arrayMeasure (task.ν θ)).real {ω | (k : WithTop ℕ) < arrayStop A ω})
      ≤ ∫⁻ ω, stopAnswerProb A i k ω ∂arrayMeasure (task.ν θ) := by
  set P := arrayMeasure (task.ν θ)
  set f : (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞ := A.stopSet.indicator fun h ↦ A.output h {i}
  have hτk : MeasurableSet {ω | (k : WithTop ℕ) < arrayStop A ω} :=
    measurableSet_lt measurable_const measurable_arrayStop
  -- the algorithm stops and answers `i` with probability at least `1 - δ`
  have h1 : ENNReal.ofReal (1 - δ) ≤ ∫⁻ ω, f (arrayStoppedHist A ω) ∂P :=
    (hA.ofReal_one_sub_le_lintegral_indicator_output hθ hi hstop).trans_eq
      (lintegral_comp_arrayStoppedHist _
        (A.measurable_indicator_output (measurableSet_singleton i))).symm
  -- and it does so after the time `k` with probability at most `P(τ > k)`
  have h2 : ∫⁻ ω, f (arrayStoppedHist A ω) ∂P ≤
      ∫⁻ ω, stopAnswerProb A i k ω ∂P + P {ω | (k : WithTop ℕ) < arrayStop A ω} := by
    rw [← lintegral_indicator_one hτk, ← lintegral_add_left measurable_stopAnswerProb]
    refine lintegral_mono fun ω ↦ ?_
    rw [stopAnswerProb]
    by_cases hω : arrayStop A ω ≤ k
    · rw [Set.indicator_of_mem (s := {ω | arrayStop A ω ≤ k}) hω]
      exact le_self_add
    · rw [Set.indicator_of_mem (s := {ω | (k : WithTop ℕ) < arrayStop A ω}) (not_le.1 hω)]
      exact (A.indicator_output_le_one {i} _).trans le_add_self
  rw [ENNReal.ofReal_sub _ measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _),
    tsub_le_iff_right]
  exact h1.trans h2

/-- **The expected logarithm of the payoff of the stopped run.** At an admissible model whose only
correct answer is `i`, at which it stops almost surely, the payoff of the run stopped at `min τ k`
of an algorithm `δ`-correct when it stops, with `δ ∈ (0, 1/2)`, has expected logarithm at least
`kl(δ, 1 - δ) - 2 P(τ > k) log ((1 - δ) / δ)`. -/
private lemma le_integral_truncLog_roundBet [Countable α] [MeasurableSingletonClass ℐ]
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    InformationTheory.klBerReal δ (1 - δ) - 2 * (arrayMeasure (task.ν θ)).real
        {ω | (k : WithTop ℕ) < arrayStop A ω} * Real.log ((1 - δ) / δ) ≤
      ∫ ω, truncLog (Real.log ((1 - δ) / δ)) (roundBet A i δ k ω) ∂arrayMeasure (task.ν θ) := by
  set c := Real.log ((1 - δ) / δ)
  have h1δ : 0 < 1 - δ := by linarith
  have hV (ω : ProbSpace α 𝓨) := roundBet_mem_Icc (A := A) (i := i) (k := k) hδ0 hδ.le ω
  have hV0 (ω : ProbSpace α 𝓨) : roundBet A i δ k ω ≠ 0 :=
    ((ENNReal.ofReal_pos.2 (div_pos hδ0 h1δ)).trans_le (hV ω).1).ne'
  -- the bet on a test of power at least `1 - δ - P(τ > k)`
  have h := mul_log_add_mul_log_le_eintegral_log_testBet (Q := arrayMeasure (task.ν θ))
    (q := 1 - δ) measurable_stopAnswerProb stopAnswerProb_le_one hδ0 (by linarith) (by linarith)
    (ofReal_le_lintegral_stopAnswerProb (k := k) hA hθ hi hstop)
  -- its logarithm is at most `c`, so it is its logarithm truncated at `c`
  have htrunc (ω : ProbSpace α 𝓨) :
      ENNReal.log (roundBet A i δ k ω) = truncLog c (roundBet A i δ k ω) := by
    rw [ENNReal.coe_truncLog (hV0 ω), min_eq_left]
    calc ENNReal.log (roundBet A i δ k ω) ≤ ENNReal.log (ENNReal.ofReal ((1 - δ) / δ)) :=
          ENNReal.log_monotone (hV ω).2
    _ = c := ENNReal.log_ofReal_of_pos (div_pos h1δ hδ0)
  have hint : Integrable (fun ω ↦ truncLog c (roundBet A i δ k ω)) (arrayMeasure (task.ν θ)) :=
    ENNReal.integrable_truncLog_comp (div_pos hδ0 h1δ) measurable_stopAnswerProb.testBet
      fun ω ↦ (hV ω).1
  have hbet (ω : ProbSpace α 𝓨) :
      testBet δ (1 - δ) (stopAnswerProb A i k) ω = roundBet A i δ k ω := by
    rw [roundBet]
  rw [sub_sub_cancel] at h
  simp only [hbet, htrunc] at h
  rw [eintegral_eq_integral hint, EReal.coe_le_coe_iff] at h
  refine le_trans (le_of_eq ?_) h
  rw [klBerReal_one_sub_right, ← inv_div (1 - δ) δ, Real.log_inv]
  ring

/-! ### The experts of one algorithm -/

/-- The expert of the answer `i` built from `m` runs of `A` stopped at `min τ k`, at the level `δ`,
restarted within the table of the design `n`: the logarithm of the bet
`ProbabilityTheory.restartTableBet` on these runs, a function of the table completed by `x₀`. -/
private noncomputable def roundExpert (A : IdentAlg Unit α 𝓨 ℐ) (i : ℐ) (δ : ℝ) (k m : ℕ)
    (n : α → ℕ) (x₀ : ℕ → α → 𝓨) (y : (Σ a, Fin (n a)) → 𝓨) : ℝ :=
  (ENNReal.log (restartTableBet (volume : Measure unitInterval)
    ((seedRule A.alg).stoppedShape (arrayStop A) k) (roundBet A i δ k) m n x₀ y)).toReal

/-- **The experts of one algorithm.** If `A` is `δ`-correct when it stops, with `δ ∈ (0, 1/2)`,
then for every design `n ≠ 0` the logarithm of the bet on `m` restarted runs of `A` stopped at
`min τ k`, with the seeds integrated out, is an expert of the answer `i`. -/
private lemma isExpert_roundExpert [Fintype α] [MeasurableSingletonClass ℐ]
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) {m : ℕ} {n : α → ℕ}
    (hn : n ≠ 0) (x₀ : ℕ → α → 𝓨) :
    task.IsExpert i n (roundExpert A i δ k m n x₀) := by
  -- the bet on the table is an e-variable for the alternatives to `i`
  have hX := isEVar_restartTableBet volume (task.isProbabilityMeasure_of_mem_image (task.alt i))
    ((seedRule A.alg).measurable_stoppedShape (measurable_arrayStop (A := A)) k)
    dependsOnBelow_stoppedShape measurable_stopAnswerProb.testBet
    (dependsOnBelow_roundBet (i := i) (δ := δ))
    (by
      rintro _ ⟨θ', hθ', rfl⟩
      exact lintegral_roundBet_le_one hA hδ0 hδ hθ') m n x₀
  -- and `roundExpert` is its logarithm, by definition
  exact isExpert_toReal_log hn hX (by simp) (by simp [ENNReal.mul_ne_top])
    inv_two_le_restartTableBet (restartTableBet_le fun ω ↦ (roundBet_mem_Icc hδ0 hδ.le ω).2)

/-- The expected numbers of observations of each arm read by the run stopped at `min τ k` sum to
at most `E_θ[τ]`, if `E_θ[τ] < ∞`. -/
private lemma sum_integral_stoppedShape_le [Fintype α]
    (hT : expectedStoppingTime A (Environment.bandit (task.ν θ)) ≠ ∞) :
    ∑ a, ∫ ω, (((seedRule A.alg).stoppedShape (arrayStop A) k ω).2 a : ℝ) ∂arrayMeasure (task.ν θ) ≤
      (expectedStoppingTime A (Environment.bandit (task.ν θ))).toReal := by
  have hτm := measurable_arrayStop (A := A)
  rw [← integral_finsetSum _ fun a _ ↦ integrable_shape_snd_apply
    ((seedRule A.alg).measurable_stoppedShape hτm k)
    fun ω ↦ (seedRule A.alg).stoppedShape_snd_le _ k ω a]
  -- the run stopped at `min τ k` reads `min τ k ≤ τ` observations
  have hle (ω : ProbSpace α 𝓨) : ∑ a, (((seedRule A.alg).stoppedShape (arrayStop A) k ω).2 a : ℝ) =
      ((min (arrayStop A ω) k).untopA : ℝ) := by
    rw [← Nat.cast_sum, (seedRule A.alg).sum_stoppedShape_snd]
  simp_rw [hle]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    (measurable_from_nat.comp (hτm.min measurable_const).untopA).aestronglyMeasurable]
  refine ENNReal.toReal_mono hT ((lintegral_mono fun ω ↦ ?_).trans_eq
    (IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime
      (LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit A.alg _)))
  rw [ENNReal.ofReal_natCast]
  exact (WithTop.natCast_untopA_le_toENNReal _).trans (ENat.toENNReal_le.2 (min_le_left _ _))

/-- **An expert above `t`.** Let `A` be `δ`-correct when it stops, with `δ ∈ (0, 1/2)`, and let
`θ` be an admissible model whose only correct answer is `i`, with `E_θ[τ] < ∞`. For every `t ≥ 0`
with `t E_θ[τ] < kl(δ, 1 - δ)`, the expert built from `m` restarted runs of `A` stopped at
`min τ k`, for some `k`, `m` and design `n ≠ 0`, has value above `t` at `θ`. -/
private lemma exists_lt_expertValue_roundExpert [Fintype α] [MeasurableSingletonClass ℐ]
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (x₀ : ℕ → α → 𝓨) {t : ℝ} (ht : 0 ≤ t)
    (hT : expectedStoppingTime A (Environment.bandit (task.ν θ)) ≠ ∞)
    (htT : t * (expectedStoppingTime A (Environment.bandit (task.ν θ))).toReal <
      InformationTheory.klBerReal δ (1 - δ)) :
    ∃ (k m : ℕ) (n : α → ℕ), n ≠ 0 ∧ t < task.expertValue n (roundExpert A i δ k m n x₀) θ := by
  set P := arrayMeasure (task.ν θ)
  set c := Real.log ((1 - δ) / δ)
  have hτm := measurable_arrayStop (A := A)
  -- Step 1: a time `k` with `2 P(τ > k) c < kl(δ, 1 - δ) - t E[τ]`: the tail probabilities of `τ`
  -- sum to `E[τ]`
  have h_tail : Tendsto (fun k : ℕ ↦ 2 * P.real {ω | (k : WithTop ℕ) < arrayStop A ω} * c) atTop
      (𝓝 0) := by
    have hPT : ∫⁻ ω, ENat.toENNReal (arrayStop A ω) ∂P ≠ ∞ :=
      (IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime
        (LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit A.alg _)).trans_ne hT
    rw [lintegral_toENNReal_eq_tsum_measure_lt hτm.aemeasurable] at hPT
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hPT)
    simpa [measureReal_def] using (h.const_mul 2).mul_const c
  obtain ⟨k, hk⟩ := (h_tail.eventually (gt_mem_nhds (sub_pos.2 htT))).exists
  -- Step 2: the expected logarithm of the payoff of the run stopped at `min τ k` is greater than
  -- `t` times its expected number of observations
  have hV : t * ∑ a, ∫ ω, (((seedRule A.alg).stoppedShape (arrayStop A) k ω).2 a : ℝ) ∂P <
      ∫ ω, truncLog c (roundBet A i δ k ω) ∂P := by
    have h1 := mul_le_mul_of_nonneg_left (sum_integral_stoppedShape_le (k := k) hT) ht
    have h2 := le_integral_truncLog_roundBet (k := k) hA hδ0 hδ hθ hi
      (StopsAS.of_expectedStoppingTime_ne_top hT)
    linarith
  -- Step 3: so is the expected logarithm of the bet on `m` restarted runs in the table of a design
  simp only [P, arrayMeasure_eq_arrayLaw] at hV
  have hVm : Measurable (roundBet A i δ k) := measurable_stopAnswerProb.testBet
  have hσm := (seedRule A.alg).measurable_stoppedShape hτm k
  obtain ⟨m, n, hn, h⟩ := exists_mul_lt_eintegral_log_restartTableBet volume (fun a ↦ task.ν θ a)
    hσm dependsOnBelow_stoppedShape hVm dependsOnBelow_roundBet
    (fun ω a ↦ (seedRule A.alg).stoppedShape_snd_le _ k ω a) (div_pos hδ0 (by linarith : 0 < 1 - δ))
    (fun ω ↦ (roundBet_mem_Icc hδ0 hδ.le ω).1) c hV x₀
  refine ⟨k, m, n, hn, ?_⟩
  rw [expertValue_def, lt_div_iff₀ (by exact_mod_cast Fintype.sum_pos (pos_iff_ne_zero.2 hn))]
  -- this bet is bounded, so its expected logarithm is the integral of a real function
  rw [eintegral_eq_integral_toReal (measurable_restartTableBet hσm hVm).ennreal_log.aemeasurable
    (ne_bot_of_gt h) (eintegral_lt_top_of_le (ae_of_all _ fun y ↦
      ENNReal.log_monotone (restartTableBet_le (fun ω ↦ (roundBet_mem_Icc hδ0 hδ.le ω).2) y))
      (by simp [ENNReal.mul_ne_top])).ne, EReal.coe_lt_coe_iff] at h
  simpa only [roundExpert] using h

end Round

/-! ### Experts from algorithms at the rate -/

/-- If `E[τ_δ] ≤ c log (1 / δ)` for all small `δ > 0` and every `c > 1 / D`, with `1 / ∞ = 0`, then
for every `t ∈ [0, D)`, `E[τ_δ] < ∞` and `t E[τ_δ] < kl(δ, 1 - δ)` for all small `δ > 0`. -/
private lemma eventually_mul_toReal_lt_klBerReal {A : ℝ → IdentAlg Unit α 𝓨 ℐ}
    {env : Environment Unit α 𝓨} {D : EReal}
    (h_rate : ∀ c : ℝ≥0, D.toENNReal⁻¹ < c → ∀ᶠ δ in 𝓝[>] 0,
      expectedStoppingTime (A δ) env ≤ c * ENNReal.ofReal (Real.log (1 / δ)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : EReal) < D) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (A δ) env ≠ ∞ ∧
      t * (expectedStoppingTime (A δ) env).toReal < InformationTheory.klBerReal δ (1 - δ) := by
  -- a real `t₁` with `t < t₁ < D`, so that `1 / D < 1 / t₁`
  obtain ⟨t₁, htt₁, ht₁⟩ := EReal.lt_iff_exists_real_btwn.1 ht
  rw [EReal.coe_lt_coe_iff] at htt₁
  have ht₁0 : 0 < t₁ := ht0.trans_lt htt₁
  have hc : D.toENNReal⁻¹ < (t₁⁻¹.toNNReal : ℝ≥0∞) := by
    rw [ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_inv_of_pos ht₁0, ENNReal.inv_lt_inv,
      ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_lt_toENNReal (EReal.coe_nonneg.2 ht₁0.le) ht₁
  filter_upwards [h_rate _ hc, eventually_mul_log_one_div_lt_klBerReal ((div_lt_one ht₁0).2 htt₁),
    Ioo_mem_nhdsGT one_pos] with δ hE hkl hδ
  have hL : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hfin : (t₁⁻¹.toNNReal : ℝ≥0∞) * ENNReal.ofReal (Real.log (1 / δ)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  have hE' := ENNReal.toReal_mono hfin hE
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (inv_pos.2 ht₁0).le] at hE'
  refine ⟨ne_top_of_le_ne_top hfin hE, ?_⟩
  calc t * (expectedStoppingTime (A δ) env).toReal ≤ t * (t₁⁻¹ * Real.log (1 / δ)) := by gcongr
  _ = t / t₁ * Real.log (1 / δ) := by ring
  _ < _ := hkl

/-- **Algorithms at the rate give experts that determine `D*`** [DS26, one direction of Theorem
6.17]. Let the task have finitely many arms with measurable singletons and countably many answers
with measurable singletons, and let `A δ` be identification algorithms that are `δ`-correct when
they stop for all small enough `δ > 0`. Let `M'` be a set of admissible models such that, at every
`θ ∈ M'` with the single correct answer `i`, for every `c > 1 / D*(θ, ¬i)`, with `1 / ∞ = 0`,
`E_θ[τ_δ] ≤ c log (1 / δ)` for all small enough `δ > 0`, the eventual form of
`limsup_{δ → 0} E_θ[τ_δ] / log (1 / δ) ≤ 1 / D*(θ, ¬i)`. Then some sequence of experts determines
`D*` at every model of `M'` with a single correct answer, for that answer. The observation space is
any measurable space. -/ theorem exists_isExpert_determinesDesignRate_of_isDeltaCorrectOnStop
[Fintype α]
    [MeasurableSingletonClass α] [Countable ℐ] [MeasurableSingletonClass ℐ]
    (task : IdentTask α Θ ℐ 𝓨) {M' : Set Θ} (hM' : M' ⊆ task.M) (A : ℝ → IdentAlg Unit α 𝓨 ℐ)
    (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ)
    (h_rate : ∀ θ ∈ M', ∀ i, task.correct θ = {i} → ∀ c : ℝ≥0,
      (designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹ <
        c → ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) ≤
          c * ENNReal.ofReal (Real.log (1 / δ))) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧
        ∀ θ ∈ M', ∀ i, task.correct θ = {i} → task.DeterminesDesignRate j S g θ i := by
  classical
  have : Nonempty α := nonempty_of_isProbabilityMeasure ((A 0).alg.policyZero ())
  have : Nonempty ℐ := nonempty_of_isProbabilityMeasure ((A 0).output ⟨0, fun j ↦ j.elim0⟩)
  rcases isEmpty_or_nonempty 𝓨 with h𝓨 | h𝓨
  · -- without observations there is no model, the laws of the arms being probability measures
    obtain ⟨j, S, g, hg, -⟩ := exists_isExpert_range_eq_insert (task := task) (ι := Empty)
      (Classical.arbitrary ℐ) (jj := Empty.elim) (SS := Empty.elim) (gg := fun e ↦ e.elim)
      fun e ↦ e.elim
    exact ⟨j, S, g, hg, fun θ _ _ _ ↦ absurd (Measure.eq_zero_of_isEmpty
      (task.ν θ (Classical.arbitrary α))) (IsProbabilityMeasure.ne_zero _)⟩
  obtain ⟨y₀⟩ := h𝓨
  -- Step 1: the levels `δ r = 1 / (r + 3)`
  set δ : ℕ → ℝ := fun r ↦ 1 / ((r : ℝ) + 3) with hδ_def
  have hδ0 (r : ℕ) : 0 < δ r := by positivity
  have hδ2 (r : ℕ) : δ r < 1 / 2 := by
    rw [hδ_def, one_div_lt_one_div (by positivity) two_pos]
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hδ_tendsto : Tendsto δ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa only [hδ_def, one_div, Pi.inv_def] using
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop,
      .of_forall hδ0⟩
  -- Step 2: the experts, indexed by an answer `i` and either nothing, for the zero expert of `i`,
  -- or a level `δ r` at which `A (δ r)` is `δ r`-correct when it stops, a number `m` of runs, a
  -- design `n ≠ 0` and a time `k`
  set x₀ : ℕ → α → 𝓨 := fun _ _ ↦ y₀
  let ι := ℐ × Option ({r : ℕ // task.IsDeltaCorrectOnStop (A (δ r)) (δ r)} × ℕ ×
    {n : α → ℕ // n ≠ 0} × ℕ)
  let SS : ι → α → ℕ := fun e ↦ e.2.elim 1 fun p ↦ p.2.2.1.val
  let gg : (e : ι) → ((Σ a, Fin (SS e a)) → 𝓨) → ℝ := fun e ↦
    match e with
    | (_, none) => 0
    | (i, some (r, m, n, k)) => roundExpert (A (δ r)) i (δ r) k m n.val x₀
  have hgg (e : ι) : task.IsExpert e.1 (SS e) (gg e) := by
    rcases e with ⟨i, _ | ⟨r, m, n, k⟩⟩
    · exact isExpert_zero task i one_ne_zero
    · exact isExpert_roundExpert r.property (hδ0 r) (hδ2 r) n.property x₀
  obtain ⟨j, S, g, hg, hrange⟩ := exists_isExpert_range_eq_insert (Classical.arbitrary ℐ) hgg
  refine ⟨j, S, g, hg, fun θ hθ i hi ↦ (task.determinesDesignRate_iff_forall_lt hg).2
    fun t ht ↦ ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · -- Step 3: below `0`, the zero expert of the answer `i`
    obtain ⟨e, hje, he⟩ := exists_eq_expertValue_of_range_eq_insert hrange ((i, none) : ι)
    refine ⟨e, hje, ?_⟩
    rw [he]
    -- the function of the expert `(i, none)` is `0`
    exact (expertValue_zero task 1 θ).symm ▸ ht0
  -- Step 4: a level `δ r` at which `A (δ r)` is `δ r`-correct when it stops, `E_θ[τ] < ∞` and
  -- `t E_θ[τ] < kl(δ r, 1 - δ r)`
  obtain ⟨r, hr1, hEtop, htE⟩ := (hδ_tendsto.eventually (hA.and
    (eventually_mul_toReal_lt_klBerReal (h_rate θ hθ i hi) ht0 ht))).exists
  -- Step 5: the expert of the answer `i` at the level `δ r` above `t`
  obtain ⟨k, m, n, hn, hlt⟩ := exists_lt_expertValue_roundExpert hr1 (hδ0 r) (hδ2 r) (hM' hθ) hi
    x₀ ht0 hEtop htE
  obtain ⟨e, hje, he⟩ :=
    exists_eq_expertValue_of_range_eq_insert hrange ((i, some (⟨r, hr1⟩, m, ⟨n, hn⟩, k)) : ι)
  refine ⟨e, hje, ?_⟩
  rw [he]
  -- the function of the expert `(i, some (r, m, n, k))` is `roundExpert`
  exact hlt

end LMLExplore.Identification.IdentTask
