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
import LMLExplore.EValues.BipolarRate.Design.Round
import LMLExplore.EValues.TestBet
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat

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
[EVR26, Note 55, Theorem 7]. The other direction is that the algorithm that runs a sequence of
experts on fresh blocks attains `D*` wherever its experts determine it [EVR26, Note 55, Theorem 5];
together, they characterize the classes of models on which one family of algorithms attains `D*`.

The experts are built from the runs of the algorithms, as in the proof of the Wald inequality with
a design [EVR26, Note 41, Theorem 1]. For an answer `j` and a level `δ`, the run of `A δ` stopped at
`min τ k` pays the bet on the event that it has stopped by the time `k` and answers `j`
(`ProbabilityTheory.testBet`): `(1 - δ) / δ` on that event and `δ / (1 - δ)` off it, averaged over
the randomized answer. It is an e-variable for the alternatives to `j`, at which `A δ` stops and
answers `j` with probability at most `δ`. The bet on `m` such runs restarted on the entries not yet
read, within the table of a design `n` (`ProbabilityTheory.restartBet`), with the seeds of the runs
integrated out, is a function of the table of `n` with values in
`[1/2, (1 + ((1 - δ) / δ) ^ m) / 2]` that does not depend on the model, and its logarithm is an
expert of the answer `j`.

At a model `θ` whose only correct answer is `j`, with `E_θ[τ] < ∞`, the stopped run reads at most
`E_θ[τ]` observations in expectation, and its payoff has expected logarithm at least
`kl(δ, 1 - δ) - 2 P_θ(τ > k) log ((1 - δ) / δ)`. For `k` and `m` large and designs proportional to
the expected numbers of observations of the stopped run, the `m` restarted runs fit in the table of
the design with high probability, and the values of these experts exceed every `t ≥ 0` with
`t E_θ[τ] < kl(δ, 1 - δ)`. The hypothesis on the algorithms gives such levels `δ` for every
`t < D*(θ, ¬i)`, since `kl(δ, 1 - δ) / log (1 / δ) → 1` as `δ → 0`.

## Main statements

* `IdentTask.exists_isExpert_determinesDesignRate_of_isDeltaCorrectOnStop`, in the namespace
  `LMLExplore.Identification`: algorithms `δ`-correct when they stop whose expected stopping times
  are asymptotically at most `log (1 / δ) / D*` on `M'` give a sequence of experts that determines
  `D*` on `M'` [EVR26, Note 55, one direction of Theorem 7].

## Implementation notes

[EVR26, Note 55] restarts the runs stopped at `τ`. The bound on the restarted rounds,
`ProbabilityTheory.measureReal_not_restartShape_snd_le`, is for rounds that read a bounded number
of observations, hence the runs stopped at `min τ k`, at the cost `2 P_θ(τ > k) log ((1 - δ) / δ)`.
The levels are `δ = 1 / (r + 3)` for `r : ℕ`, so that the experts are countably many, and the zero
experts `(j, 1, 0)` give the values below `0`. The algorithms run in LML's array model
(`Bandits.ArrayModel`), which draws their actions from uniform seeds and needs a standard Borel
space of arms; a finite space of arms in which singletons are measurable is one.

The statements and proofs are adapted from `EValuesResearch/Results/DesignExpertsIff.lean` and
`EValuesResearch/Results/DesignExpertsIffAux.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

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

/-- In the array model, the stopping time of `A` and its stopped history form a stopped
variable. -/
private lemma isStoppedVar_arrayStoppedHist (A : IdentAlg Unit α 𝓨 ℐ) :
    IsStoppedVar A.alg (arrayStop A) (arrayStoppedHist A) := by
  unfold arrayStop arrayStoppedHist
  rw [IdentAlg.stoppedHist_def, IdentAlg.stoppingTime_def]
  exact isStoppedVar_hittingAfter A.alg A.stopSet

/-- The stopping time of `A` in the array model is measurable. -/
private lemma measurable_arrayStop [Countable α] : Measurable (arrayStop A) :=
  A.measurable_stoppingTime (fun _ ↦ measurable_const) (measurable_action A.alg)
    (measurable_reward A.alg)

/-- The probability that the run has stopped by the time `k` and answers `i` is measurable. -/
private lemma measurable_stopAnswerProb [Countable α] [MeasurableSingletonClass ℐ] :
    Measurable (stopAnswerProb A i k) := by
  rw [stopAnswerProb]
  exact ((A.measurable_indicator_output i).comp (A.measurable_stoppedHist
    (fun _ ↦ measurable_const) (measurable_action A.alg) (measurable_reward A.alg))).indicator
    (measurableSet_le measurable_arrayStop measurable_const)

/-- The probability that the run has stopped by the time `k` and answers `i` is at most `1`. -/
private lemma stopAnswerProb_le_one (ω : ProbSpace α 𝓨) : stopAnswerProb A i k ω ≤ 1 := by
  rw [stopAnswerProb]
  exact Set.indicator_apply_le' (fun _ ↦ A.indicator_output_le_one i _) fun _ ↦ zero_le_one

/-- The entries read by the run stopped at `min τ k` are determined by these entries. -/
private lemma dependsOnBelow_stoppedShape :
    DependsOnBelow (stoppedShape A.alg (arrayStop A) k) (stoppedShape A.alg (arrayStop A) k) :=
  (isStoppedVar_arrayStoppedHist A).dependsOnBelow_stoppedShape k

/-- The payoff of the run stopped at `min τ k` is determined by the entries that it reads. -/
private lemma dependsOnBelow_roundBet :
    DependsOnBelow (stoppedShape A.alg (arrayStop A) k) (roundBet A i δ k) := by
  have h := ((isStoppedVar_arrayStoppedHist A).comp
    (A.stopSet.indicator fun h ↦ A.output h {i})).dependsOnBelow_indicator k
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
    lintegral_comp_arrayStoppedHist _ (A.measurable_indicator_output i)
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
      (lintegral_comp_arrayStoppedHist _ (A.measurable_indicator_output i)).symm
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
      exact (A.indicator_output_le_one i _).trans le_add_self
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
restarted within the table of the design `n`: the logarithm of the mean over the seeds of the bet
on these runs, at the table completed by `x₀`. -/
private noncomputable def roundExpert (A : IdentAlg Unit α 𝓨 ℐ) (i : ℐ) (δ : ℝ) (k m : ℕ)
    (n : α → ℕ) (x₀ : ℕ → α → 𝓨) (y : (Σ a, Fin (n a)) → 𝓨) : ℝ :=
  Real.log (∫⁻ u, restartBet (stoppedShape A.alg (arrayStop A) k) (roundBet A i δ k) m n
    (u, arrayOfTable n x₀ y) ∂Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).toReal

/-- The bet on `m` restarted runs stopped at `min τ k` lies in `[1/2, 1/2 + a ^ m / 2]`, with
`a = (1 - δ) / δ` the larger payoff of a run. -/
private lemma restartBet_roundBet_mem_Icc (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (m : ℕ) (n : α → ℕ)
    (ω : ProbSpace α 𝓨) :
    restartBet (stoppedShape A.alg (arrayStop A) k) (roundBet A i δ k) m n ω ∈
      Set.Icc 2⁻¹ (2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m) :=
  ⟨inv_two_le_restartBet ω, restartBet_le (fun ω ↦ (roundBet_mem_Icc hδ0 hδ ω).2) ω⟩

/-- The upper bound `1/2 + a ^ m / 2` of the bets on `m` restarted runs, with `a = (1 - δ) / δ`,
is finite. -/
private lemma restartBound_ne_top (δ : ℝ) (m : ℕ) :
    2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m ≠ ∞ := by
  simp [ENNReal.mul_ne_top]

/-- A value `x` of `[1/2, B]`, with `B = 1/2 + a ^ m / 2` the upper bound of the bets on `m`
restarted runs and `a = (1 - δ) / δ`, has `1/2 ≤ x.toReal`. -/
private lemma inv_two_le_toReal_of_mem_Icc {m : ℕ} {x : ℝ≥0∞}
    (hx : x ∈ Set.Icc 2⁻¹ (2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m)) :
    (2⁻¹ : ℝ) ≤ x.toReal := by
  simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top (restartBound_ne_top δ m) hx.2) hx.1

/-- A value `x` of `[1/2, B]`, with `B = 1/2 + a ^ m / 2` the upper bound of the bets on `m`
restarted runs and `a = (1 - δ) / δ`, has its real logarithm in `[log (1/2), log B]`. -/
private lemma log_toReal_mem_Icc_of_mem_Icc {m : ℕ} {x : ℝ≥0∞}
    (hx : x ∈ Set.Icc 2⁻¹ (2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m)) :
    Real.log x.toReal ∈ Set.Icc (Real.log 2⁻¹)
      (Real.log (2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m).toReal) := by
  have h := inv_two_le_toReal_of_mem_Icc hx
  exact ⟨Real.log_le_log (by norm_num) h,
    Real.log_le_log (by linarith) (ENNReal.toReal_mono (restartBound_ne_top δ m) hx.2)⟩

/-- The mean over the seeds of the bet on `m` restarted runs stopped at `min τ k` lies in
`[1/2, 1/2 + a ^ m / 2]`, with `a = (1 - δ) / δ` the larger payoff of a run. -/
private lemma lintegral_restartBet_mem_Icc (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (m : ℕ) (n : α → ℕ)
    (x₀ : ℕ → α → 𝓨) (y : (Σ a, Fin (n a)) → 𝓨) :
    ∫⁻ u, restartBet (stoppedShape A.alg (arrayStop A) k) (roundBet A i δ k) m n
        (u, arrayOfTable n x₀ y) ∂Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval))
      ∈ Set.Icc 2⁻¹ (2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m) := by
  constructor
  · calc (2⁻¹ : ℝ≥0∞)
    _ = ∫⁻ _u, 2⁻¹ ∂Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval) := by simp
    _ ≤ _ := lintegral_mono fun u ↦ (restartBet_roundBet_mem_Icc hδ0 hδ m n _).1
  · calc _ ≤ ∫⁻ _u, 2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m
          ∂Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval) :=
          lintegral_mono fun u ↦ (restartBet_roundBet_mem_Icc hδ0 hδ m n _).2
    _ = _ := by simp

/-- **The experts of one algorithm.** If `A` is `δ`-correct when it stops, with `δ ∈ (0, 1/2)`,
then for every design `n ≠ 0` the logarithm of the bet on `m` restarted runs of `A` stopped at
`min τ k`, with the seeds integrated out, is an expert of the answer `i`. -/
private lemma isExpert_roundExpert [Fintype α] [MeasurableSingletonClass ℐ]
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) {m : ℕ} {n : α → ℕ}
    (hn : n ≠ 0) (x₀ : ℕ → α → 𝓨) :
    task.IsExpert i n (roundExpert A i δ k m n x₀) := by
  set Pu := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
  set R := restartBet (stoppedShape A.alg (arrayStop A) k) (roundBet A i δ k) m n
  set B := 2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m
  have hB : B ≠ ∞ := restartBound_ne_top δ m
  have hσm := measurable_stoppedShape A.alg (measurable_arrayStop (A := A)) k
  have hRm : Measurable R := measurable_restartBet hσm measurable_stopAnswerProb.testBet
  have hX (y : (Σ a, Fin (n a)) → 𝓨) := lintegral_restartBet_mem_Icc (A := A) (i := i) (k := k)
    hδ0 hδ.le m n x₀ y
  have hXtop (y : (Σ a, Fin (n a)) → 𝓨) : ∫⁻ u, R (u, arrayOfTable n x₀ y) ∂Pu ≠ ∞ :=
    ne_top_of_le_ne_top hB (hX y).2
  refine ⟨hn, ?_, ⟨max |Real.log 2⁻¹| |Real.log B.toReal|, fun y ↦ ?_⟩, fun θ' hθ' ↦ ?_⟩
  · have hF : Measurable fun q : ((Σ a, Fin (n a)) → 𝓨) × (ℕ → unitInterval) ↦
        R (q.2, arrayOfTable n x₀ q.1) := hRm.comp (by fun_prop)
    exact hF.lintegral_prod_right'.ennreal_toReal.log
  · rw [roundExpert]
    exact abs_le_max_abs_abs (log_toReal_mem_Icc_of_mem_Icc (hX y)).1
      (log_toReal_mem_Icc_of_mem_Icc (hX y)).2
  -- the bet on the table is an e-variable for the alternatives to `i`
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (roundExpert A i δ k m n x₀ y))
      ∂designLaw (fun a ↦ task.ν θ' a) n
  _ = ∫⁻ y, ∫⁻ u, R (u, arrayOfTable n x₀ y) ∂Pu ∂designLaw (fun a ↦ task.ν θ' a) n := by
    refine lintegral_congr fun y ↦ ?_
    rw [roundExpert, Real.exp_log (by linarith [inv_two_le_toReal_of_mem_Icc (hX y)]),
      ENNReal.ofReal_toReal (hXtop y)]
  _ = ∫⁻ ω, R ω ∂arrayLaw volume (fun a ↦ task.ν θ' a) :=
    (lintegral_arrayLaw_eq_lintegral_designLaw _ _ x₀ hRm
      (restartBet_congr dependsOnBelow_stoppedShape dependsOnBelow_roundBet)).symm
  _ ≤ 1 := lintegral_restartBet_le_one _ _ hσm dependsOnBelow_stoppedShape
    measurable_stopAnswerProb.testBet dependsOnBelow_roundBet
    (lintegral_roundBet_le_one hA hδ0 hδ hθ') m n

/-- **The value of the experts of one algorithm.** At an admissible model `θ` whose only correct
answer is `i`, at which `A` stops almost surely, the expert built from `m` restarted runs of `A`
stopped at `min τ k`, with `A` `δ`-correct when it stops and `δ ∈ (0, 1/2)`, has mean at least
`m (kl(δ, 1 - δ) - 2 P(τ > k) c) - log 2 - m c P(the runs do not fit in the table of n)` under the
law of the table of `n` at `θ`, with `c = log ((1 - δ) / δ)`. -/
private lemma le_integral_roundExpert [Fintype α] [MeasurableSingletonClass ℐ]
    (hA : task.IsDeltaCorrectOnStop A δ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hθ : θ ∈ task.M)
    (hi : task.correct θ = {i}) (hstop : StopsAS A (Environment.bandit (task.ν θ))) (m : ℕ)
    (n : α → ℕ) (x₀ : ℕ → α → 𝓨) :
    m * (InformationTheory.klBerReal δ (1 - δ) - 2 * (arrayMeasure (task.ν θ)).real
        {ω | (k : WithTop ℕ) < arrayStop A ω} * Real.log ((1 - δ) / δ)) - Real.log 2 -
      m * Real.log ((1 - δ) / δ) * (arrayMeasure (task.ν θ)).real
        {ω | ¬ (restartShape (stoppedShape A.alg (arrayStop A) k) m ω).2 ≤ n} ≤
      ∫ y, roundExpert A i δ k m n x₀ y ∂designLaw (fun a ↦ task.ν θ a) n := by
  set P := arrayMeasure (task.ν θ)
  set c := Real.log ((1 - δ) / δ)
  set V := roundBet A i δ k
  set R := restartBet (stoppedShape A.alg (arrayStop A) k) V m n
  set B := 2⁻¹ + 2⁻¹ * ENNReal.ofReal ((1 - δ) / δ) ^ m
  have h1δ : 0 < 1 - δ := by linarith
  have hB : B ≠ ∞ := restartBound_ne_top δ m
  have hσm := measurable_stoppedShape A.alg (measurable_arrayStop (A := A)) k
  have hVm : Measurable V := measurable_stopAnswerProb.testBet
  have hV (ω : ProbSpace α 𝓨) := roundBet_mem_Icc (A := A) (i := i) (k := k) hδ0 hδ.le ω
  have hR (ω : ProbSpace α 𝓨) : R ω ∈ Set.Icc 2⁻¹ B :=
    restartBet_roundBet_mem_Icc hδ0 hδ.le m n ω
  have hRtop (ω : ProbSpace α 𝓨) : R ω ≠ ∞ := ne_top_of_le_ne_top hB (hR ω).2
  -- the expected logarithm of the bet on the restarted runs
  have hc0 : 0 ≤ c := Real.log_nonneg ((one_le_div hδ0).2 (by linarith))
  have hc : max |Real.log (δ / (1 - δ))| |c| = c := by
    rw [← inv_div, Real.log_inv, abs_neg, max_self]
    exact abs_of_nonneg hc0
  have hle := le_eintegral_log_restartBet volume (fun a ↦ task.ν θ a) hσm
    dependsOnBelow_stoppedShape hVm (div_pos hδ0 h1δ) (fun ω ↦ (hV ω).1) c m n
  rw [hc, ← arrayMeasure_eq_arrayLaw] at hle
  -- it is the integral of a bounded real function
  have hlog : Integrable (fun ω ↦ Real.log (R ω).toReal) P :=
    Integrable.of_mem_Icc (Real.log 2⁻¹) (Real.log B.toReal)
      (measurable_restartBet hσm hVm).ennreal_toReal.log.aemeasurable
      (ae_of_all _ fun ω ↦ log_toReal_mem_Icc_of_mem_Icc (hR ω))
  have heq : ∫ᵉ ω, ENNReal.log (R ω) ∂P = ((∫ ω, Real.log (R ω).toReal ∂P : ℝ) : EReal) := by
    rw [← eintegral_eq_integral hlog]
    exact eintegral_congr fun ω ↦ ENNReal.log_pos_real
      ((ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).trans_le (hR ω).1).ne' (hRtop ω)
  rw [heq, EReal.coe_le_coe_iff] at hle
  -- Jensen's inequality over the seeds
  have hJ := integral_log_le_integral_log_lintegral_arrayOfTable volume (fun a ↦ task.ν θ a) x₀
    (measurable_restartBet hσm hVm) (restartBet_congr dependsOnBelow_stoppedShape
      dependsOnBelow_roundBet) (b := 2⁻¹) (B := B.toReal) (by norm_num)
    (fun ω ↦ by simpa [ENNReal.ofReal_inv_of_pos] using (hR ω).1)
    (fun ω ↦ by rw [ENNReal.ofReal_toReal hB]; exact (hR ω).2)
  rw [← arrayMeasure_eq_arrayLaw] at hJ
  have hL := le_integral_truncLog_roundBet (k := k) hA hδ0 hδ hθ hi hstop
  -- `m` times the bound on one run, the bound on the restarted runs, then Jensen's inequality
  simp only [roundExpert]
  calc _ ≤ m * ∫ ω, truncLog c (V ω) ∂P - Real.log 2 -
        m * c * P.real {ω | ¬ (restartShape (stoppedShape A.alg (arrayStop A) k) m ω).2 ≤ n} :=
      sub_le_sub_right (sub_le_sub_right (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg m)) _) _
  _ ≤ ∫ ω, Real.log (R ω).toReal ∂P := hle
  _ ≤ _ := hJ

/-- The expected numbers of observations of each arm read by the run stopped at `min τ k` sum to
at most `E_θ[τ]`, if `E_θ[τ] < ∞`. -/
private lemma sum_integral_stoppedShape_le [Fintype α]
    (hT : expectedStoppingTime A (Environment.bandit (task.ν θ)) ≠ ∞) :
    ∑ a, ∫ ω, ((stoppedShape A.alg (arrayStop A) k ω).2 a : ℝ) ∂arrayMeasure (task.ν θ) ≤
      (expectedStoppingTime A (Environment.bandit (task.ν θ))).toReal := by
  have hτm := measurable_arrayStop (A := A)
  rw [← integral_finsetSum _ fun a _ ↦ integrable_shape_snd_apply
    (measurable_stoppedShape A.alg hτm k) fun ω ↦ stoppedShape_snd_le A.alg _ k ω a]
  -- the run stopped at `min τ k` reads `min τ k ≤ τ` observations
  have hle (ω : ProbSpace α 𝓨) : ∑ a, ((stoppedShape A.alg (arrayStop A) k ω).2 a : ℝ) =
      ((min (arrayStop A ω) k).untopA : ℝ) := by
    rw [← Nat.cast_sum, sum_stoppedShape_snd]
  simp_rw [hle]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    (measurable_from_nat.comp (hτm.min measurable_const).untopA).aestronglyMeasurable]
  refine ENNReal.toReal_mono hT ((lintegral_mono fun ω ↦ ?_).trans_eq
    (IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime
      (LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit A.alg _)))
  rw [ENNReal.ofReal_natCast, ← ENat.toENNReal_coe]
  exact ENat.toENNReal_le.2 ((WithTop.natCast_untopA (WithTop.ne_top_of_le_natCast
    (min_le_right _ _))).trans_le (min_le_left _ _))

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
  set E := expectedStoppingTime A (Environment.bandit (task.ν θ))
  set T := E.toReal
  set c := Real.log ((1 - δ) / δ)
  set κ := InformationTheory.klBerReal δ (1 - δ)
  set N : ℝ := (Fintype.card α : ℝ)
  set Δ := κ - t * T with hΔ_def
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  have hc : 0 < c := Real.log_pos ((one_lt_div hδ0).2 (by linarith))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hΔ : 0 < Δ := sub_pos.2 htT
  have hτm := measurable_arrayStop (A := A)
  have hPT : ∫⁻ ω, ENat.toENNReal (arrayStop A ω) ∂P = E :=
    IdentAlg.lintegral_stoppingTime_eq_expectedStoppingTime
      (LMLExplore.Bandits.ArrayModel.isAlgEnvSeq_bandit A.alg _)
  -- Step 1: a time `k` with `2 c P(τ > k) < Δ / 3`: the tail probabilities of `τ` sum to `E[τ]`;
  -- the identity map reads the `WithTop ℕ`-valued `τ` as `ℕ∞`-valued, which typechecks because
  -- `ℕ∞` is defined as `WithTop ℕ`, and for the same reason the tail sets of `τ` in `ℕ∞` are its
  -- tail sets in `WithTop ℕ`
  have h_tsum : ∑' k : ℕ, P {ω | (k : ℕ∞) < arrayStop A ω} ≠ ∞ :=
    ((lintegral_toENNReal_eq_tsum_measure_lt ((measurable_of_countable (β := ℕ∞)
      fun t : WithTop ℕ ↦ t).comp hτm).aemeasurable).symm.trans hPT).trans_ne hT
  have h_set : (fun k : ℕ ↦ P {ω | (k : ℕ∞) < arrayStop A ω}) =
      fun k : ℕ ↦ P {ω | (k : WithTop ℕ) < arrayStop A ω} := rfl
  have h_tail : Tendsto (fun k : ℕ ↦ P {ω | (k : WithTop ℕ) < arrayStop A ω}) atTop (𝓝 0) := by
    rw [← h_set]
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top h_tsum
  obtain ⟨k, hk⟩ := (h_tail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2
    (by positivity : 0 < Δ / (6 * c))))).exists
  have hk' : 2 * c * P.real {ω | (k : WithTop ℕ) < arrayStop A ω} < Δ / 3 := by
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hk
    rw [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at h
    calc 2 * c * P.real {ω | (k : WithTop ℕ) < arrayStop A ω}
    _ < 2 * c * (Δ / (6 * c)) := by gcongr
    _ = Δ / 3 := by field_simp; ring
  -- Step 2: the margin `ε` of the design and the number `m` of runs
  set ε : ℝ := Δ / (3 * (t * N + 1)) with hε_def
  have hε : 0 < ε := by positivity
  have htε : t * ε * N ≤ Δ / 3 := by
    have h : t * ε * N = Δ / 3 * (t * N / (t * N + 1)) := by rw [hε_def]; field_simp
    rw [h]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * (Real.log 2 + c * N * k ^ 2 / ε ^ 2 + t * N) / Δ)
  rw [div_lt_iff₀ hΔ] at hm
  have hmr : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) ((div_lt_iff₀ hΔ).2 hm)
  -- Step 3: the design proportional to the expected numbers of observations of the stopped run
  set σ := stoppedShape A.alg (arrayStop A) k
  have hσm : Measurable σ := measurable_stoppedShape A.alg hτm k
  set x : α → ℝ := fun a ↦ ∫ ω, ((σ ω).2 a : ℝ) ∂P
  set n : α → ℕ := fun a ↦ ⌈(m : ℝ) * (x a + ε)⌉₊
  have hx0 (a : α) : 0 ≤ x a := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hn0 : n ≠ 0 := fun h ↦ by
    have h1 := Nat.le_ceil ((m : ℝ) * (x (Classical.arbitrary α) + ε))
    rw [show ⌈(m : ℝ) * (x (Classical.arbitrary α) + ε)⌉₊ = 0 from congr_fun h _,
      Nat.cast_zero] at h1
    nlinarith [hx0 (Classical.arbitrary α)]
  have hsum : ∑ a, x a ≤ T := sum_integral_stoppedShape_le hT
  have hnsum : ((∑ a, n a : ℕ) : ℝ) ≤ m * T + m * ε * N + N := by
    calc ((∑ a, n a : ℕ) : ℝ) = ∑ a, (n a : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ a, ((m : ℝ) * (x a + ε) + 1) := Finset.sum_le_sum fun a _ ↦
      (Nat.ceil_lt_add_one (mul_nonneg hmr.le (add_nonneg (hx0 a) hε.le))).le
    _ = m * ∑ a, x a + m * ε * N + N := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, N]
      ring
    _ ≤ m * T + m * ε * N + N := by gcongr
  -- Step 4: the `m` restarted runs fit in the table of `n` with probability at least
  -- `1 - N k² / (m ε²)`
  have hfit := measureReal_not_restartShape_snd_le volume (fun a ↦ task.ν θ a) hσm
    dependsOnBelow_stoppedShape (fun ω a ↦ stoppedShape_snd_le A.alg _ k ω a)
    (Nat.cast_pos.1 hmr) hε (n := n) fun a _ ↦ by
      rw [← arrayMeasure_eq_arrayLaw]
      exact Nat.le_ceil _
  rw [← arrayMeasure_eq_arrayLaw] at hfit
  have hfit' : m * c * P.real {ω | ¬ (restartShape σ m ω).2 ≤ n} ≤ c * N * k ^ 2 / ε ^ 2 := by
    calc m * c * P.real {ω | ¬ (restartShape σ m ω).2 ≤ n}
    _ ≤ m * c * (N * k ^ 2 / (m * ε ^ 2)) := by gcongr
    _ = c * N * k ^ 2 / ε ^ 2 := by field_simp
  -- Step 5: the value of the expert exceeds `t`
  have hval := le_integral_roundExpert (k := k) hA hδ0 hδ hθ hi
    (StopsAS.of_expectedStoppingTime_ne_top hT) m n x₀
  refine ⟨k, m, n, hn0, ?_⟩
  rw [expertValue_def, lt_div_iff₀ (by exact_mod_cast Fintype.sum_pos (pos_iff_ne_zero.2 hn0))]
  have h2 : m * (2 * (arrayMeasure (task.ν θ)).real {ω | (k : WithTop ℕ) < arrayStop A ω} * c) ≤
      m * (Δ / 3) := by
    gcongr
    linarith
  have h3 : t * ((∑ a, n a : ℕ) : ℝ) ≤ t * (m * T + m * ε * N + N) := by gcongr
  have h4 : m * (t * ε * N) ≤ m * (Δ / 3) := by gcongr
  have h5 : m * Δ = m * κ - m * (t * T) := by rw [hΔ_def]; ring
  linarith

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

/-- **Algorithms at the rate give experts that determine `D*`** [EVR26, Note 55, one direction of
Theorem 7]. Let the task have finitely many arms with measurable singletons and countably many
answers with measurable singletons, and let `A δ` be identification algorithms that are
`δ`-correct when they stop for all small enough `δ > 0`. Let `M'` be a set of admissible models
such that, at every `θ ∈ M'` with the single correct answer `i`, for every `c > 1 / D*(θ, ¬i)`,
with `1 / ∞ = 0`, `E_θ[τ_δ] ≤ c log (1 / δ)` for all small enough `δ > 0`, the eventual form of
`limsup_{δ → 0} E_θ[τ_δ] / log (1 / δ) ≤ 1 / D*(θ, ¬i)`. Then some sequence of experts determines
`D*` at every model of `M'` with a single correct answer, for that answer. The observation space is
any measurable space. -/
theorem exists_isExpert_determinesDesignRate_of_isDeltaCorrectOnStop [Fintype α]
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
