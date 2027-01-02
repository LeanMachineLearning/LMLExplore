/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Correctness.Basic
public import LMLExplore.SequentialLearning.StopRound

/-!
# The conditional law of the output given the first rounds

Let `A` be an identification algorithm, with stopping time `τ`. This file defines the kernel
`Learning.IdentAlg.outputWithin A n`: at a history of `n` rounds, it is the output rule at the
prefix of this history at which `A` stops, and `0` if `A` does not stop along the history. It is
given by `A` alone and not by the environment.

Let `out` be an output of `A` that is independent of the first `n` rounds given the stopped
history. Then, on the event `{τ ≤ n}` that `A` stops within `n` rounds, the kernel is the
conditional law of `out` given the history of the first `n` rounds. A run in the sense of
`Learning.IdentAlg.IsRun` does not always satisfy this assumption: it only prescribes the law of
the output given the stopped history, and the output may depend on the rounds after the stop. The
canonical run satisfies it. Along every run, without this assumption, the probability of
`{τ ≤ n, out ∈ C}` is the mean of the mass that the kernel gives to `C`.

The kernel turns statements about the output of an algorithm into statements about functions of `n`
rounds, for example tests.

## Main definitions

* `Learning.IdentAlg.outputWithin A n`: the output rule at the prefix at which `A` stops along a
  history of `n` rounds, and `0` if `A` does not stop along it.

## Main statements

* `Learning.IdentAlg.outputWithin_history`: along a sequence of rounds, the kernel is the output
  rule at the stopped history if `τ ≤ n`, and `0` otherwise.
* `Learning.IdentAlg.outputWithin_congr`: it only depends on the rounds before the stop.
* `Learning.IdentAlg.map_restrict_stoppingTime_le_eq_compProd_outputWithin`: the **conditional law
  of the output** on `{τ ≤ n}` given the first `n` rounds, for an output drawn from the output rule
  independently of the first `n` rounds given the stopped history.
* `LMLExplore.Identification.map_restrict_runMeasure_eq_compProd_outputWithin`: the case of the
  canonical run of `A` in an environment.
* `Learning.IdentAlg.lintegral_outputWithin_history_eq_histOutputMeasure`: along every
  algorithm-environment sequence of the sampling rule of `A` in `env`, the mean of the mass that the
  kernel gives to a measurable set is the mass that the joint law `histOutputMeasure A env` of the
  stopped history and of the output gives to the event that `A` stops within `n` rounds with an
  output in this set.
* `Learning.IdentAlg.IsRun.measure_stoppingTime_le_and_mem_eq_lintegral_outputWithin`: along every
  run, the mean of the kernel is the probability that `A` stops within `n` rounds with an output in
  a given set, and
  `Learning.IdentAlg.IsRun.measureReal_stoppingTime_le_and_mem_eq_integral_outputWithin` its form
  with real values and the law of the history.

## Implementation notes

This file is adapted from
`EValuesResearch/ForLMLExplore/Identification/Correctness/OutputBefore.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and the mean of the kernel along an
algorithm-environment sequence from the same file at commit `d64e10e`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open LMLExplore.Identification
open scoped ENNReal

namespace Learning.IdentAlg

variable {𝓞 𝓐 𝓨 𝓓 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓} {mΩ : MeasurableSpace Ω}
  {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {O : ℕ → Ω → 𝓞} {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {out : Ω → 𝓓}
  {P : Measure Ω} {n : ℕ}

/-! ### The kernel -/

open scoped Classical in
/-- The output rule of `A` at the prefix at which `A` stops along a history of `n` rounds, and the
measure `0` if `A` does not stop along the history. For an output drawn from the output rule given
the stopped history and the first `n` rounds, it is the conditional law of the output given the
first `n` rounds, on the event that `A` stops within `n` rounds
(`map_restrict_stoppingTime_le_eq_compProd_outputWithin`). -/
noncomputable def outputWithin (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (n : ℕ) : Kernel (Hist 𝓞 𝓐 𝓨 n) 𝓓 :=
  Kernel.piecewise (Hist.measurable_stopped A.measurableSet_stopSet A.measurableSet_stopSet)
    (A.output.comap (Hist.stopped A.stopSet) (Hist.measurable_stopped A.measurableSet_stopSet)) 0

open scoped Classical in
lemma outputWithin_apply (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (h : Hist 𝓞 𝓐 𝓨 n) :
    A.outputWithin n h =
      if h.stopped A.stopSet ∈ A.stopSet then A.output (h.stopped A.stopSet) else 0 := by
  simp only [outputWithin, Kernel.piecewise_apply, mem_preimage, Kernel.comap_apply, zero_apply]

/-- If `A` stops along `h`, the kernel is the output rule at the prefix at which `A` stops. -/
@[simp]
lemma outputWithin_of_mem {h : Hist 𝓞 𝓐 𝓨 n} (hA : h.stopped A.stopSet ∈ A.stopSet) :
    A.outputWithin n h = A.output (h.stopped A.stopSet) := by
  classical
  rw [outputWithin_apply, ite_eq_left hA]

/-- If `A` does not stop along `h`, the kernel is `0`. -/
@[simp]
lemma outputWithin_of_notMem {h : Hist 𝓞 𝓐 𝓨 n} (hA : h.stopped A.stopSet ∉ A.stopSet) :
    A.outputWithin n h = 0 := by
  classical
  rw [outputWithin_apply, ite_eq_right hA]

/-- The masses of the kernel `A.outputWithin n` are at most one. -/
lemma outputWithin_apply_le_one (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (h : Hist 𝓞 𝓐 𝓨 n) (C : Set 𝓓) :
    A.outputWithin n h C ≤ 1 := by
  rw [outputWithin_apply]
  split_ifs
  · exact prob_le_one
  · simp

instance (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (n : ℕ) : IsFiniteKernel (A.outputWithin n) :=
  ⟨1, ENNReal.one_lt_top, fun h ↦ A.outputWithin_apply_le_one h univ⟩

/-- The kernel `A.outputWithin n` only depends on the rounds before the stop: it is the same at a
history `h'` that agrees with `h` until the round at which `A` stops along `h`. -/
lemma outputWithin_congr (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) {h h' : Hist 𝓞 𝓐 𝓨 n}
    (heq : truncHist (h.stopRound A.stopSet) ⟨n, h'⟩ = h.stopped A.stopSet) :
    A.outputWithin n h' = A.outputWithin n h := by
  rw [outputWithin_apply, outputWithin_apply, Hist.stopped_congr heq]

/-! ### Along a sequence of rounds -/

open scoped Classical in
/-- **The output given the first rounds of a sequence.** The kernel `A.outputWithin n`, at the
history of the first `n` rounds of a sequence, is the output rule at the stopped history if `A`
stops within `n` rounds, and `0` otherwise. -/
lemma outputWithin_history (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (O : ℕ → Ω → 𝓞) (X : ℕ → Ω → 𝓐)
    (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    A.outputWithin n (history O X Y n ω) =
      if A.stoppingTime O X Y ω ≤ n then A.output (A.stoppedHist O X Y ω) else 0 := by
  rw [outputWithin_apply]
  simp only [Hist.stopped_history_mem_iff, ← stoppingTime_apply]
  split_ifs with h
  · rw [Hist.stopped_history, ← stoppingTime_def, stoppedProcess_eq_of_ge (i := n) (by exact h),
      stoppedHist_def, stoppedValue]
  · simp

/-- The mean of the kernel `A.outputWithin n` on an event `D` of the first `n` rounds, as a mean of
the output rule at the stopped history on `D ∩ {τ ≤ n}`. -/
private lemma setLIntegral_outputWithin_history (hO : ∀ n, Measurable (O n))
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (D : Set Ω) (C : Set 𝓓) :
    ∫⁻ ω in D, A.outputWithin n (history O X Y n ω) C ∂P =
      ∫⁻ ω in {ω | A.stoppingTime O X Y ω ≤ n} ∩ D, A.output (A.stoppedHist O X Y ω) C ∂P := by
  classical
  have hτ : MeasurableSet {ω | A.stoppingTime O X Y ω ≤ n} :=
    A.measurable_stoppingTime hO hX hY measurableSet_Iic
  rw [← setLIntegral_indicator hτ]
  refine lintegral_congr fun ω ↦ ?_
  rw [outputWithin_history, indicator_apply]
  simp only [mem_ofPred_eq]
  split_ifs <;> simp

/-- **The conditional law of the output given the first `n` rounds.** Let the output `out` have the
conditional distribution `A.output` at the stopped history, given the stopped history and the first
`n` rounds. Then, on the event that `A` stops within `n` rounds, the conditional law of `out` given
the history of the first `n` rounds is the kernel `A.outputWithin n`: it does not depend on the law
`P` of the rounds. -/
theorem map_restrict_stoppingTime_le_eq_compProd_outputWithin [IsFiniteMeasure P]
    (hO : ∀ n, Measurable (O n)) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hout : HasCondDistrib out (fun ω ↦ (A.stoppedHist O X Y ω, history O X Y n ω))
      (A.output.prodMkRight (Hist 𝓞 𝓐 𝓨 n)) P) :
    (P.restrict {ω | A.stoppingTime O X Y ω ≤ n}).map (fun ω ↦ (history O X Y n ω, out ω)) =
      P.map (history O X Y n) ⊗ₘ A.outputWithin n := by
  have hhist : Measurable (history O X Y n) := measurable_history hO hX hY n
  have hstop : MeasurableSet {h : Hist 𝓞 𝓐 𝓨 n | h.stopped A.stopSet ∈ A.stopSet} :=
    Hist.measurable_stopped A.measurableSet_stopSet A.measurableSet_stopSet
  have hτ : {ω | A.stoppingTime O X Y ω ≤ n} =
      history O X Y n ⁻¹' {h | h.stopped A.stopSet ∈ A.stopSet} := by
    ext ω
    rw [mem_ofPred_eq, mem_preimage, mem_ofPred_eq, Hist.stopped_history_mem_iff, stoppingTime_def]
  refine Measure.ext_prod fun {D C} hD hC ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hhist.aemeasurable.prodMk hout.aemeasurable_snd.restrict)
      (hD.prod hC), Measure.compProd_apply_prod hD hC, setLIntegral_map hD
      ((A.outputWithin n).measurable_coe hC) hhist, setLIntegral_outputWithin_history hO hX hY]
  have h := hout.measure_preimage_inter_eq_setLIntegral
    (MeasurableSet.univ.prod (hstop.inter hD)) hC
  rw [mk_preimage_prod, preimage_univ, univ_inter, preimage_inter, ← hτ] at h
  rw [Measure.restrict_apply' (hτ ▸ hhist hstop), mk_preimage_prod, inter_comm, ← inter_assoc, h]
  simp only [Kernel.prodMkRight_apply]

/-- **The mean of the kernel `A.outputWithin n`** at the history of the first `n` rounds, along
every algorithm-environment sequence of the sampling rule of `A` in `env`, is the mass that
`histOutputMeasure A env` gives to the event that `A` stops within `n` rounds with an output in the
measurable set `C`. -/
theorem lintegral_outputWithin_history_eq_histOutputMeasure [IsProbabilityMeasure P]
    {env : Environment 𝓞 𝓐 𝓨} (h : IsAlgEnvSeq O X Y A.alg env P) (n : ℕ) {C : Set 𝓓}
    (hC : MeasurableSet C) :
    ∫⁻ ω, A.outputWithin n (history O X Y n ω) C ∂P =
      histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ n ∧ p.2 ∈ C} := by
  have hE : MeasurableSet (A.stopSet ∩ {x | x.1 ≤ n}) :=
    A.measurableSet_stopSet.inter (measurableSet_sigma_fst_le n)
  have hτ : {ω | A.stoppingTime O X Y ω ≤ n} =
      A.stoppedHist O X Y ⁻¹' (A.stopSet ∩ {x | x.1 ≤ n}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, stoppedHist_mem_stopSet_and_fst_le_iff]
  have hprod : {p : (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × 𝓓 | p.1 ∈ A.stopSet ∧ p.1.1 ≤ n ∧ p.2 ∈ C} =
      (A.stopSet ∩ {x | x.1 ≤ n}) ×ˢ C := by
    ext p
    simp only [mem_ofPred_eq, mem_prod, mem_inter_iff, and_assoc]
  have hlaw : P.map (A.stoppedHist O X Y) = stoppedHistMeasure A.alg env A.stopSet := by
    rw [stoppedHist_def, stoppingTime_def]
    exact (h.hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).map_eq
  rw [← setLIntegral_univ, setLIntegral_outputWithin_history h.measurable_obs h.measurable_action
    h.measurable_feedback, inter_univ, hτ, hprod, histOutputMeasure_def,
    Measure.compProd_apply_prod hE hC, ← hlaw, setLIntegral_map hE (A.output.measurable_coe hC)
      (A.measurable_stoppedHist h.measurable_obs h.measurable_action h.measurable_feedback)]

/-- **The probability to stop within `n` rounds with an output in `C`** is the mean of the kernel
`A.outputWithin n` at the history of the first `n` rounds, along every run of `A`. -/
theorem IsRun.measure_stoppingTime_le_and_mem_eq_lintegral_outputWithin [IsProbabilityMeasure P]
    {env : Environment 𝓞 𝓐 𝓨} (h : A.IsRun env O X Y out P) (n : ℕ) {C : Set 𝓓}
    (hC : MeasurableSet C) :
    P {ω | A.stoppingTime O X Y ω ≤ n ∧ out ω ∈ C} =
      ∫⁻ ω, A.outputWithin n (history O X Y n ω) C ∂P := by
  have hE : MeasurableSet {p : (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × 𝓓 |
      p.1 ∈ A.stopSet ∧ p.1.1 ≤ n ∧ p.2 ∈ C} :=
    (measurable_fst A.measurableSet_stopSet).inter
      ((measurable_fst (measurableSet_sigma_fst_le n)).inter (measurable_snd hC))
  rw [lintegral_outputWithin_history_eq_histOutputMeasure h.isAlgEnvSeq n hC,
    ← h.hasLaw_stoppedHist_output.measure_eq hE]
  refine congrArg P (Set.ext fun ω ↦ ?_)
  simp only [mem_ofPred_eq, ← and_assoc, stoppedHist_mem_stopSet_and_fst_le_iff]

/-- The probability to stop within `n` rounds with an output in `C`, as the integral of the kernel
`A.outputWithin n` with respect to the law of the history of the first `n` rounds. -/
theorem IsRun.measureReal_stoppingTime_le_and_mem_eq_integral_outputWithin [IsProbabilityMeasure P]
    {env : Environment 𝓞 𝓐 𝓨} (h : A.IsRun env O X Y out P) (n : ℕ) {C : Set 𝓓}
    (hC : MeasurableSet C) :
    P.real {ω | A.stoppingTime O X Y ω ≤ n ∧ out ω ∈ C} =
      ∫ x, (A.outputWithin n x).real C ∂P.map (history O X Y n) := by
  have hH := h.isAlgEnvSeq.measurable_history n
  have hm : Measurable fun x ↦ A.outputWithin n x C := (A.outputWithin n).measurable_coe hC
  simp only [measureReal_def]
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun x ↦ measure_lt_top _ _),
    lintegral_map hm hH, h.measure_stoppingTime_le_and_mem_eq_lintegral_outputWithin n hC]

end Learning.IdentAlg

namespace LMLExplore.Identification

open Learning

variable {𝓞 𝓐 𝓨 𝓓 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓}

/-- **The conditional law of the output given the first `n` rounds, in the canonical run.** On the
event that `A` stops within `n` rounds, the conditional law of the output given the history of the
first `n` rounds is the kernel `A.outputWithin n`, in every environment. -/
theorem map_restrict_runMeasure_eq_compProd_outputWithin (A : IdentAlg 𝓞 𝓐 𝓨 𝓓)
    (env : Environment 𝓞 𝓐 𝓨) (n : ℕ) :
    ((runMeasure A env).restrict
        {p | A.stoppingTime IT.obs IT.action IT.feedback p.1 ≤ n}).map
        (fun p ↦ (IT.hist n p.1, p.2)) =
      (trajMeasure A.alg env).map (IT.hist n) ⊗ₘ A.outputWithin n := by
  have hout : HasCondDistrib Prod.snd (fun p : (ℕ → Round 𝓞 𝓐 𝓨) × 𝓓 ↦
      (A.stoppedHist IT.obs IT.action IT.feedback p.1, IT.hist n p.1))
      (A.output.prodMkRight (Hist 𝓞 𝓐 𝓨 n)) (runMeasure A env) := by
    have hstop := A.measurable_stoppedHist IT.measurable_obs IT.measurable_action
      IT.measurable_feedback
    -- The output rule does not use the first `n` rounds, which can be added to the conditioning.
    have hker : A.output.comap (A.stoppedHist IT.obs IT.action IT.feedback) hstop =
        (A.output.prodMkRight (Hist 𝓞 𝓐 𝓨 n)).comap
          (fun ω ↦ (A.stoppedHist IT.obs IT.action IT.feedback ω, IT.hist n ω))
          (hstop.prodMk (IT.measurable_hist n)) := by
      ext ω : 1
      simp only [Kernel.comap_apply, Kernel.prodMkRight_apply]
    rw [runMeasure_def, hker]
    exact hasCondDistrib_snd_compProd_comap (trajMeasure A.alg env)
      (A.output.prodMkRight (Hist 𝓞 𝓐 𝓨 n)) (hstop.prodMk (IT.measurable_hist n))
      fun _ ↦ inferInstance
  rw [← fst_runMeasure A env, Measure.fst, Measure.map_map (IT.measurable_hist n) measurable_fst]
  -- By definition, `IT.hist` is the history of the canonical processes, and the history, the
  -- stopping time and the stopped history of these processes composed with `Prod.fst` are, at `p`,
  -- those of the canonical processes at `p.1`.
  exact IdentAlg.map_restrict_stoppingTime_le_eq_compProd_outputWithin
    (O := fun n (p : (ℕ → Round 𝓞 𝓐 𝓨) × 𝓓) ↦ IT.obs n p.1) (X := fun n p ↦ IT.action n p.1)
    (Y := fun n p ↦ IT.feedback n p.1) (fun n ↦ (IT.measurable_obs n).comp measurable_fst)
    (fun n ↦ (IT.measurable_action n).comp measurable_fst)
    (fun n ↦ (IT.measurable_feedback n).comp measurable_fst) hout

end LMLExplore.Identification
