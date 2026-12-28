/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Comap
public import LMLExplore.SequentialLearning.Environments.SeededBandit

/-!
# Identification in a stochastic bandit with seeds

An identification algorithm in the bandit with seeds `Learning.Environment.seededBandit π ν` sees a
fresh seed of law `π` at the start of every round. It can randomize its stopping rule and its
output, and use its earlier randomization. This file compares it with the identification algorithms
of the bandit without seeds, `Learning.Environment.bandit`.

* **Algorithms that use the seed of a round only after its action.** Let `A` be an algorithm of the
  bandit whose feedbacks are the pairs of a feedback and a seed, of law `ν a ⊗ π` for the action
  `a`. Then `A.comapDelayObs` is an algorithm with seeds, with the same stopping time and the same
  output: the expected stopping times and the laws of the outputs agree [EVR26, Note 59].
* **Algorithms that ignore the seeds.** An algorithm `A` of the bandit without seeds is, by
  `A.comapObs fun _ ↦ ()`, an algorithm with seeds, with the same expected stopping time and the
  same law of the output. So a lower bound on the expected stopping time of the algorithms with
  seeds holds for the algorithms without seeds.

The guarantees transfer in the same way. For instance, if `A` is `δ`-correct when it stops for the
bandits `ν θ ×ₖ Kernel.const 𝓐 π`, then `A.comapDelayObs` is `δ`-correct when it stops for the
bandits `ν θ` with seeds of law `π`, by `LMLExplore.Identification.IsDeltaCorrectOnStop.comap` and
`LMLExplore.Identification.map_histOutputMeasure_comapDelayObs_seededBandit`.

## Main statements

* `Learning.IdentAlg.IsRun.bandit_of_comapDelayObs`: a run of `A.comapDelayObs` in the bandit with
  seeds is a run of `A`, with the same output, in the bandit of the pairs of a feedback and a seed.
* `LMLExplore.Identification.expectedStoppingTime_comapDelayObs_seededBandit`,
  `LMLExplore.Identification.map_histOutputMeasure_comapDelayObs_seededBandit`,
  `LMLExplore.Identification.outputMeasure_comapDelayObs_seededBandit`: the expected stopping times,
  the joint laws of the stopped history and of the output, and the laws of the output agree.
* `Learning.IdentAlg.IsRun.bandit_of_comapObs`,
  `LMLExplore.Identification.expectedStoppingTime_comapObs_seededBandit`,
  `LMLExplore.Identification.map_histOutputMeasure_comapObs_seededBandit`,
  `LMLExplore.Identification.outputMeasure_comapObs_seededBandit`: the same for an algorithm that
  ignores the seeds.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/Identification/SeededBandit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 59, *Identification with several correct answers*.
-/

public section

open MeasureTheory ProbabilityTheory Learning

variable {𝓢 𝓐 𝓨 𝓓 Ω : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓} {mΩ : MeasurableSpace Ω} {π : Measure 𝓢}
  [IsProbabilityMeasure π] {ν : Kernel 𝓐 𝓨} [IsMarkovKernel ν]

/-! ### Runs -/

namespace Learning.IdentAlg.IsRun

variable {P : Measure Ω} [SFinite P] {O : ℕ → Ω → 𝓢} {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {out : Ω → 𝓓}

/-- **Algorithms that ignore the seeds.** A run in the bandit with seeds of an identification
algorithm that ignores them is a run in the bandit without seeds. -/
theorem bandit_of_comapObs {A : IdentAlg Unit 𝓐 𝓨 𝓓}
    (h : (A.comapObs fun _ ↦ ()).IsRun (Environment.seededBandit π ν) O X Y out P) :
    A.IsRun (Environment.bandit ν) (noObs Ω) X Y out P := by
  have h_seq := h.isAlgEnvSeq
  rw [alg_comapObs] at h_seq
  exact h.of_comap h_seq.bandit_of_comapObs (Hist.mapObs_unit_history O X Y)

/-- **Seeds seen after the action.** A run in the bandit with seeds of an identification algorithm
that uses the seed of a round only after the action of this round is a run, with the same output, in
the bandit without seeds whose feedbacks are the pairs of a feedback and a seed. -/
theorem bandit_of_comapDelayObs {A : IdentAlg Unit 𝓐 (𝓨 × 𝓢) 𝓓}
    (h : A.comapDelayObs.IsRun (Environment.seededBandit π ν) O X Y out P) :
    A.IsRun (Environment.bandit (ν ×ₖ Kernel.const 𝓐 π)) (noObs Ω) X (fun n ω ↦ (Y n ω, O n ω)) out
      P := by
  have h_seq := h.isAlgEnvSeq
  rw [alg_comapDelayObs] at h_seq
  exact h.of_comap h_seq.bandit_of_comapDelayObs (Hist.delayObs_history O X Y)

end Learning.IdentAlg.IsRun

/-! ### Expected stopping times and laws of the outputs -/

namespace LMLExplore.Identification

section IgnoreSeeds

variable (π ν) (A : IdentAlg Unit 𝓐 𝓨 𝓓)

/-- The expected stopping time in the bandit with seeds of the algorithm that ignores the seeds and
applies `A` is that of `A` in the bandit without seeds. -/
theorem expectedStoppingTime_comapObs_seededBandit :
    expectedStoppingTime (A.comapObs fun _ ↦ ()) (Environment.seededBandit π ν) =
      expectedStoppingTime A (Environment.bandit ν) :=
  have h := isRun_runMeasure (A.comapObs fun _ ↦ ()) (Environment.seededBandit π ν)
  expectedStoppingTime_comap h.isAlgEnvSeq h.bandit_of_comapObs.isAlgEnvSeq
    (Hist.mapObs_unit_history _ _ _)

/-- The joint law of the stopped history and of the output of `A` in the bandit without seeds is the
image, by the map that forgets the seeds, of that of the algorithm that ignores the seeds and
applies `A` in the bandit with seeds. -/
theorem map_histOutputMeasure_comapObs_seededBandit :
    (histOutputMeasure (A.comapObs fun _ ↦ ()) (Environment.seededBandit π ν)).map
        (Prod.map (Sigma.map id fun _ ↦ Hist.mapObs fun _ ↦ ()) id) =
      histOutputMeasure A (Environment.bandit ν) :=
  have h := isRun_runMeasure (A.comapObs fun _ ↦ ()) (Environment.seededBandit π ν)
  h.map_histOutputMeasure_comap h.bandit_of_comapObs.isAlgEnvSeq
    (Hist.mapObs_unit_history _ _ _)

/-- The law of the output in the bandit with seeds of the algorithm that ignores the seeds and
applies `A` is that of `A` in the bandit without seeds. -/
theorem outputMeasure_comapObs_seededBandit :
    (A.comapObs fun _ ↦ ()).outputMeasure (Environment.seededBandit π ν) =
      A.outputMeasure (Environment.bandit ν) :=
  outputMeasure_comap (map_histOutputMeasure_comapObs_seededBandit π ν A)

end IgnoreSeeds

section SeedsAfterAction

variable (π ν) (A : IdentAlg Unit 𝓐 (𝓨 × 𝓢) 𝓓)

/-- **The same expected stopping time.** The expected stopping time in the bandit with seeds of
`A.comapDelayObs`, which uses the seed of a round only after the action of this round, is that of
`A` in the bandit whose feedbacks are the pairs of a feedback and a seed. -/
theorem expectedStoppingTime_comapDelayObs_seededBandit :
    expectedStoppingTime A.comapDelayObs (Environment.seededBandit π ν) =
      expectedStoppingTime A (Environment.bandit (ν ×ₖ Kernel.const 𝓐 π)) :=
  have h := isRun_runMeasure A.comapDelayObs (Environment.seededBandit π ν)
  expectedStoppingTime_comap h.isAlgEnvSeq h.bandit_of_comapDelayObs.isAlgEnvSeq
    (Hist.delayObs_history _ _ _)

/-- The joint law of the stopped history and of the output of `A` in the bandit whose feedbacks are
the pairs of a feedback and a seed is the image, by the map that moves the seeds into the feedbacks,
of that of `A.comapDelayObs` in the bandit with seeds. -/
theorem map_histOutputMeasure_comapDelayObs_seededBandit :
    (histOutputMeasure A.comapDelayObs (Environment.seededBandit π ν)).map
        (Prod.map (Sigma.map id fun _ ↦ Hist.delayObs) id) =
      histOutputMeasure A (Environment.bandit (ν ×ₖ Kernel.const 𝓐 π)) :=
  have h := isRun_runMeasure A.comapDelayObs (Environment.seededBandit π ν)
  h.map_histOutputMeasure_comap h.bandit_of_comapDelayObs.isAlgEnvSeq
    (Hist.delayObs_history _ _ _)

/-- **The same law of the output.** The law of the output in the bandit with seeds of
`A.comapDelayObs`, which uses the seed of a round only after the action of this round, is that of
`A` in the bandit whose feedbacks are the pairs of a feedback and a seed. -/
theorem outputMeasure_comapDelayObs_seededBandit :
    A.comapDelayObs.outputMeasure (Environment.seededBandit π ν) =
      A.outputMeasure (Environment.bandit (ν ×ₖ Kernel.const 𝓐 π)) :=
  outputMeasure_comap (map_histOutputMeasure_comapDelayObs_seededBandit π ν A)

end SeedsAfterAction

end LMLExplore.Identification
