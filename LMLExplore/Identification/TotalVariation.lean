/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Basic
public import LMLExplore.SequentialLearning.Environments.SeededBandit
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import LMLExplore.Identification.OutputWithin
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.SequentialLearning.TotalVariation

/-!
# Identification in two environments that are close in total variation

An identification algorithm that stops within `n` rounds only sees the first `n` rounds. So the
probabilities that it stops within `n` rounds with an output in a given set, in two environments,
differ by at most half the total variation distance between the laws of the first `n` rounds. In two
bandits whose arms have laws at distance at most `ε`, they differ by at most `n * ε / 2`.

This bounds from below the number of rounds that an algorithm needs to separate two bandits that
differ with a small probability only, also when the relative entropy of one with respect to the
other is infinite.

## Main statements

* `Learning.IdentAlg.IsRun.abs_measureReal_stoppingTime_le_and_mem_sub_le`: the comparison of the
  runs of an algorithm in two environments.
* `Learning.IdentAlg.IsRun.abs_measureReal_stoppingTime_le_and_mem_sub_le_of_seededBandit`: the case
  of two bandits, with or without seeds.

## Implementation notes

This file is adapted from `EValuesResearch/ForLMLExplore/Identification/SeededBandit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Learning.IdentAlg

variable {𝓞 𝓐 𝓨 𝓓 Ω Ω' : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓} {mΩ : MeasurableSpace Ω}
  {mΩ' : MeasurableSpace Ω'} {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {P : Measure Ω} {P' : Measure Ω'}
  {O : ℕ → Ω → 𝓞} {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {out : Ω → 𝓓}
  {O' : ℕ → Ω' → 𝓞} {X' : ℕ → Ω' → 𝓐} {Y' : ℕ → Ω' → 𝓨} {out' : Ω' → 𝓓}

/-- **The answers of an identification algorithm in two environments.** The probabilities that an
identification algorithm stops within `n` rounds with an output in `C`, in two environments, differ
by at most half the total variation distance between the laws of the first `n` rounds. -/
theorem IsRun.abs_measureReal_stoppingTime_le_and_mem_sub_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {env env' : Environment 𝓞 𝓐 𝓨} (h : A.IsRun env O X Y out P)
    (h' : A.IsRun env' O' X' Y' out' P') (n : ℕ) {C : Set 𝓓} (hC : MeasurableSet C) :
    |P.real {ω | A.stoppingTime O X Y ω ≤ n ∧ out ω ∈ C} -
        P'.real {ω | A.stoppingTime O' X' Y' ω ≤ n ∧ out' ω ∈ C}| ≤
      tvDist (P.map (history O X Y n)) (P'.map (history O' X' Y' n)) / 2 := by
  rw [h.measureReal_stoppingTime_le_and_mem_eq_integral_outputWithin n hC,
    h'.measureReal_stoppingTime_le_and_mem_eq_integral_outputWithin n hC]
  have hm : Measurable fun x ↦ (A.outputWithin n x).real C :=
    ((A.outputWithin n).measurable_coe hC).ennreal_toReal
  have hmem (x : Hist 𝓞 𝓐 𝓨 n) : (A.outputWithin n x).real C ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using A.outputWithin_apply_le_one x C)⟩
  refine (abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc (by simp) hm.aestronglyMeasurable
    hm.aestronglyMeasurable (ae_of_all _ hmem) (ae_of_all _ hmem)).trans_eq ?_
  ring

/-- **The answers of an identification algorithm in two bandits that are close in total variation**
[EVR26, Note 59, proof of Example 22]. If the laws of every arm in two stochastic bandits with seeds
differ by at most `ε` in total variation, then the probabilities that an identification algorithm
stops within `n` rounds with an output in `C` differ by at most `n * ε / 2`. -/
theorem IsRun.abs_measureReal_stoppingTime_le_and_mem_sub_le_of_seededBandit
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {π : Measure 𝓞} [IsProbabilityMeasure π]
    {ν ν' : Kernel 𝓐 𝓨} [IsMarkovKernel ν] [IsMarkovKernel ν']
    (h : A.IsRun (Environment.seededBandit π ν) O X Y out P)
    (h' : A.IsRun (Environment.seededBandit π ν') O' X' Y' out' P') {ε : ℝ}
    (hε : ∀ a, tvDist (ν a) (ν' a) ≤ ε) (n : ℕ) {C : Set 𝓓} (hC : MeasurableSet C) :
    |P.real {ω | A.stoppingTime O X Y ω ≤ n ∧ out ω ∈ C} -
        P'.real {ω | A.stoppingTime O' X' Y' ω ≤ n ∧ out' ω ∈ C}| ≤ n * ε / 2 := by
  refine (h.abs_measureReal_stoppingTime_le_and_mem_sub_le h' n hC).trans ?_
  gcongr
  exact h.isAlgEnvSeq.tvDist_map_history_seededBandit_le_mul h'.isAlgEnvSeq hε n

end Learning.IdentAlg
