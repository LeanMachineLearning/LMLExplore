/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Basic
public import LMLExplore.SequentialLearning.StopRound
import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.Process.HittingTime

/-!
# The conditional law of the output given the first rounds

Let `A` be an identification algorithm, with stopping time `τ`, and let `out` be its output. On the
event `{τ ≤ n}` that `A` stops within `n` rounds, the output has a conditional law given the history
of the first `n` rounds: it is the law of the output rule at the prefix of this history at which `A`
stops. This law is a function of the history, given by `A` alone and not by the environment. It is
the kernel `Learning.IdentAlg.outputBefore`, with the value `0` at the histories along which `A`
does not stop. It turns statements about the output of an algorithm into statements about functions
of `n` rounds, for example tests.

## Main definitions

* `Learning.IdentAlg.outputBefore A n`: the conditional law of the output given the history of the
  first `n` rounds, on the event that `A` stops within `n` rounds, and `0` elsewhere.

## Main statements

* `Learning.IdentAlg.outputBefore_history`: along a sequence of rounds, the kernel is the output
  rule at the stopped history if `τ ≤ n`, and `0` otherwise.
* `Learning.IdentAlg.outputBefore_congr`: it only depends on the rounds before the stop.
* `Learning.IdentAlg.map_restrict_stoppingTime_le_eq_compProd_outputBefore`: the **conditional law
  of the output** on `{τ ≤ n}` given the first `n` rounds, for an output drawn from the output rule
  independently of the first `n` rounds given the stopped history.
* `LMLExplore.Identification.map_restrict_runMeasure_eq_compProd_outputBefore`: the case of the
  canonical run of `A` in an environment.
* `Learning.IdentAlg.IsRun.measure_stoppingTime_le_and_mem_eq_lintegral_outputBefore`: along every
  run, the mean of the kernel is the probability that `A` stops within `n` rounds with an output in
  a given set.

## Implementation notes

This file is adapted from
`EValuesResearch/ForLMLExplore/Identification/Correctness/OutputBefore.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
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
/-- The conditional law of the output of `A` given the history of the first `n` rounds, on the event
that `A` stops within `n` rounds: the output rule at the prefix of the history at which `A` stops,
and the measure `0` if `A` does not stop along the history. -/
noncomputable def outputBefore (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (n : ℕ) : Kernel (Hist 𝓞 𝓐 𝓨 n) 𝓓 :=
  Kernel.piecewise (Hist.measurable_stopped A.measurableSet_stopSet A.measurableSet_stopSet)
    (A.output.comap (Hist.stopped A.stopSet) (Hist.measurable_stopped A.measurableSet_stopSet)) 0

open scoped Classical in
lemma outputBefore_apply (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (h : Hist 𝓞 𝓐 𝓨 n) :
    A.outputBefore n h =
      if h.stopped A.stopSet ∈ A.stopSet then A.output (h.stopped A.stopSet) else 0 := by
  rw [outputBefore, Kernel.piecewise_apply]
  rfl

/-- The masses of the kernel `A.outputBefore n` are at most one. -/
lemma outputBefore_apply_le_one (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (h : Hist 𝓞 𝓐 𝓨 n) (C : Set 𝓓) :
    A.outputBefore n h C ≤ 1 := by
  rw [outputBefore_apply]
  split_ifs
  · exact prob_le_one
  · simp

instance (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (n : ℕ) : IsFiniteKernel (A.outputBefore n) :=
  ⟨1, ENNReal.one_lt_top, fun h ↦ A.outputBefore_apply_le_one h univ⟩

/-- The conditional law of the output given the first `n` rounds only depends on the rounds before
the stop: it is the same at a history `h'` that agrees with `h` until the round at which `A` stops
along `h`. -/
lemma outputBefore_congr (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) {h h' : Hist 𝓞 𝓐 𝓨 n}
    (heq : truncHist (h.stopRound A.stopSet) ⟨n, h'⟩ = h.stopped A.stopSet) :
    A.outputBefore n h' = A.outputBefore n h := by
  rw [outputBefore_apply, outputBefore_apply, Hist.stopped_congr heq]

/-! ### Along a sequence of rounds -/

/-- Along the first `n` rounds of a sequence, `A` stops if and only if its stopping time is at most
`n`. -/
lemma stopped_history_mem_stopSet_iff {ω : Ω} :
    (history O X Y n ω).stopped A.stopSet ∈ A.stopSet ↔ A.stoppingTime O X Y ω ≤ n := by
  rw [Hist.stopped_history, ← stoppingTime_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hlt
    rw [stoppedProcess_eq_of_le (i := n) hlt.le] at h
    exact hlt.not_ge (stoppingTime_le_of_mem_stopSet h)
  · rw [stoppedProcess_eq_of_ge (i := n) h]
    exact stoppedHist_mem_stopSet_iff.2 (ne_top_of_le_ne_top WithTop.coe_ne_top h)

open scoped Classical in
/-- **The output given the first rounds of a sequence.** The kernel `A.outputBefore n`, at the
history of the first `n` rounds of a sequence, is the output rule at the stopped history if `A`
stops within `n` rounds, and `0` otherwise. -/
lemma outputBefore_history (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (O : ℕ → Ω → 𝓞) (X : ℕ → Ω → 𝓐)
    (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    A.outputBefore n (history O X Y n ω) =
      if A.stoppingTime O X Y ω ≤ n then A.output (A.stoppedHist O X Y ω) else 0 := by
  rw [outputBefore_apply]
  simp only [stopped_history_mem_stopSet_iff]
  split_ifs with h
  · rw [Hist.stopped_history, ← stoppingTime_def, stoppedProcess_eq_of_ge (i := n) h]
    rfl
  · rfl

/-- The mean of the kernel `A.outputBefore n` on an event `D` of the first `n` rounds, as a mean of
the output rule at the stopped history on `D ∩ {τ ≤ n}`. -/
private lemma setLIntegral_outputBefore_history (hO : ∀ n, Measurable (O n))
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (D : Set Ω) (C : Set 𝓓) :
    ∫⁻ ω in D, A.outputBefore n (history O X Y n ω) C ∂P =
      ∫⁻ ω in {ω | A.stoppingTime O X Y ω ≤ n} ∩ D, A.output (A.stoppedHist O X Y ω) C ∂P := by
  classical
  have hτ : MeasurableSet {ω | A.stoppingTime O X Y ω ≤ n} :=
    A.measurable_stoppingTime hO hX hY measurableSet_Iic
  rw [← setLIntegral_indicator hτ]
  refine lintegral_congr fun ω ↦ ?_
  rw [outputBefore_history, indicator_apply]
  simp only [mem_ofPred_eq]
  split_ifs <;> rfl

/-- **The conditional law of the output given the first `n` rounds.** Let the output `out` have the
conditional distribution `A.output` at the stopped history, given the stopped history and the first
`n` rounds. Then, on the event that `A` stops within `n` rounds, the conditional law of `out` given
the history of the first `n` rounds is the kernel `A.outputBefore n`: it does not depend on the law
`P` of the rounds. -/
theorem map_restrict_stoppingTime_le_eq_compProd_outputBefore [IsFiniteMeasure P]
    (hO : ∀ n, Measurable (O n)) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hout : HasCondDistrib out (fun ω ↦ (A.stoppedHist O X Y ω, history O X Y n ω))
      (A.output.prodMkRight (Hist 𝓞 𝓐 𝓨 n)) P) :
    (P.restrict {ω | A.stoppingTime O X Y ω ≤ n}).map (fun ω ↦ (history O X Y n ω, out ω)) =
      P.map (history O X Y n) ⊗ₘ A.outputBefore n := by
  have hhist : Measurable (history O X Y n) := measurable_history hO hX hY n
  have hstop : MeasurableSet {h : Hist 𝓞 𝓐 𝓨 n | h.stopped A.stopSet ∈ A.stopSet} :=
    Hist.measurable_stopped A.measurableSet_stopSet A.measurableSet_stopSet
  have hτ : {ω | A.stoppingTime O X Y ω ≤ n} =
      history O X Y n ⁻¹' {h | h.stopped A.stopSet ∈ A.stopSet} := by
    ext ω
    exact stopped_history_mem_stopSet_iff.symm
  refine Measure.ext_prod fun {D C} hD hC ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hhist.aemeasurable.prodMk hout.aemeasurable_snd.restrict)
      (hD.prod hC), Measure.compProd_apply_prod hD hC, setLIntegral_map hD
      ((A.outputBefore n).measurable_coe hC) hhist, setLIntegral_outputBefore_history hO hX hY]
  have h := hout.measure_preimage_inter_eq_setLIntegral
    (MeasurableSet.univ.prod (hstop.inter hD)) hC
  rw [mk_preimage_prod, preimage_univ, univ_inter, preimage_inter, ← hτ] at h
  rw [Measure.restrict_apply' (hτ ▸ hhist hstop), mk_preimage_prod, inter_comm, ← inter_assoc, h]
  rfl

/-- **The probability to stop within `n` rounds with an output in `C`** is the mean of the kernel
`A.outputBefore n` at the history of the first `n` rounds, along every run of `A`. -/
theorem IsRun.measure_stoppingTime_le_and_mem_eq_lintegral_outputBefore [IsProbabilityMeasure P]
    {env : Environment 𝓞 𝓐 𝓨} (h : A.IsRun env O X Y out P) (n : ℕ) {C : Set 𝓓}
    (hC : MeasurableSet C) :
    P {ω | A.stoppingTime O X Y ω ≤ n ∧ out ω ∈ C} =
      ∫⁻ ω, A.outputBefore n (history O X Y n ω) C ∂P := by
  have hseq := h.isAlgEnvSeq
  have hE : MeasurableSet (A.stopSet ∩ {x | x.1 ≤ n}) :=
    A.measurableSet_stopSet.inter (measurableSet_sigma_fst_le n)
  have hτ : {ω | A.stoppingTime O X Y ω ≤ n} =
      A.stoppedHist O X Y ⁻¹' (A.stopSet ∩ {x | x.1 ≤ n}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, stoppedHist_mem_stopSet_iff,
      fst_stoppedHist]
    refine ⟨fun hle ↦ ?_, fun ⟨hne, hle⟩ ↦ ?_⟩
    · have hne := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      exact ⟨hne, WithTop.coe_le_coe.1 ((WithTop.natCast_untopA hne).trans_le hle)⟩
    · exact (WithTop.natCast_untopA hne).symm.trans_le (WithTop.coe_le_coe.2 hle)
  rw [← setLIntegral_univ, setLIntegral_outputBefore_history hseq.measurable_obs
    hseq.measurable_action hseq.measurable_feedback, inter_univ, hτ,
    ← h.hasCondDistrib_output.measure_preimage_inter_eq_setLIntegral hE hC, ← hτ]
  rfl

end Learning.IdentAlg

namespace LMLExplore.Identification

open Learning

variable {𝓞 𝓐 𝓨 𝓓 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓}

/-- **The conditional law of the output given the first `n` rounds, in the canonical run.** On the
event that `A` stops within `n` rounds, the conditional law of the output given the history of the
first `n` rounds is the kernel `A.outputBefore n`, in every environment. -/
theorem map_restrict_runMeasure_eq_compProd_outputBefore (A : IdentAlg 𝓞 𝓐 𝓨 𝓓)
    (env : Environment 𝓞 𝓐 𝓨) (n : ℕ) :
    ((runMeasure A env).restrict
        {p | A.stoppingTime IT.obs IT.action IT.feedback p.1 ≤ n}).map
        (fun p ↦ (IT.hist n p.1, p.2)) =
      (trajMeasure A.alg env).map (IT.hist n) ⊗ₘ A.outputBefore n := by
  have hout : HasCondDistrib Prod.snd (fun p : (ℕ → Round 𝓞 𝓐 𝓨) × 𝓓 ↦
      (A.stoppedHist IT.obs IT.action IT.feedback p.1, IT.hist n p.1))
      (A.output.prodMkRight (Hist 𝓞 𝓐 𝓨 n)) (runMeasure A env) := by
    rw [runMeasure_def]
    exact hasCondDistrib_snd_compProd_comap (trajMeasure A.alg env)
      (A.output.prodMkRight (Hist 𝓞 𝓐 𝓨 n)) ((A.measurable_stoppedHist IT.measurable_obs
        IT.measurable_action IT.measurable_feedback).prodMk (IT.measurable_hist n))
      fun _ ↦ inferInstance
  rw [← fst_runMeasure A env, Measure.fst, Measure.map_map (IT.measurable_hist n) measurable_fst]
  exact IdentAlg.map_restrict_stoppingTime_le_eq_compProd_outputBefore
    (O := fun n (p : (ℕ → Round 𝓞 𝓐 𝓨) × 𝓓) ↦ IT.obs n p.1) (X := fun n p ↦ IT.action n p.1)
    (Y := fun n p ↦ IT.feedback n p.1) (fun n ↦ (IT.measurable_obs n).comp measurable_fst)
    (fun n ↦ (IT.measurable_action n).comp measurable_fst)
    (fun n ↦ (IT.measurable_feedback n).comp measurable_fst) hout

end LMLExplore.Identification
