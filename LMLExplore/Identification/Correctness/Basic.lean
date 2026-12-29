/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Basic

/-!
# Stopping almost surely, `δ`-PAC and `δ`-correct identification algorithms

Complements to the PAC property `Learning.IdentAlg.IsPAC` of LML's identification algorithms. As
for `IsPAC`, the properties are stated on the laws of the runs of the algorithm, which are
determined by the algorithm and the environment: the law `stoppedHistMeasure` of the history at
the stopping time and the joint law `histOutputMeasure` of that history and of the output. Each
property comes with a statement about every run of the algorithm (`Learning.IdentAlg.IsRun`).

## Main definitions

* `LMLExplore.Identification.histOutputMeasure A env`: the joint law of the history at the
  stopping time and of the output of `A` in the environment `env`.
* `LMLExplore.Identification.StopsAS A env`: `A` stops almost surely in `env`.
* `LMLExplore.Identification.IsDeltaPAC A env bad δ`: `A` is PAC at level `δ` for the family of
  environments `env` and the badness predicate `bad`, and stops almost surely in every `env θ`
  (the `δ`-PAC property of the fixed-confidence literature).
* `LMLExplore.Identification.IsDeltaCorrect A env bad δ`: for every `θ`, with probability at most
  `δ`, `A` does not stop in `env θ` or its output is `bad θ` (the `δ`-correctness of
  Degenne–Koolen 2019, which allows non-termination with probability at most `δ`).

## Main statements

* `Learning.IdentAlg.IsRun.hasLaw_stoppedHist_output`: the joint law of the stopped history and
  the output of every run of `A` in `env` is `histOutputMeasure A env`.
* `Learning.IdentAlg.measure_stoppedHist_eq_histOutputMeasure`,
  `Learning.IdentAlg.measure_stoppingTime_le_eq_histOutputMeasure`: the probabilities of the events
  of the stopped history, and in particular of stopping after at most `n` rounds, are given by
  `histOutputMeasure A env` along every algorithm-environment sequence of the sampling rule.
* `Learning.IdentAlg.IsRun.measureReal_stoppingTime_ne_top_and_notMem_eq`: along every run, the
  probability of stopping with an output outside `s` is given by `histOutputMeasure A env`.
* `LMLExplore.Identification.histOutputMeasure_eq_setLIntegral`: the probability of a measurable
  event `E` on which `A` has stopped is the expectation, under the law of the stopped history `h`,
  of the probability under the output rule that the output `d` satisfies `(h, d) ∈ E`.
* `Learning.IdentAlg.measurable_indicator_output`, `Learning.IdentAlg.indicator_output_le_one`:
  the probability of an output in `s` after a history, set to `0` outside the stopping rule, is
  measurable in the history if `s` is measurable, and at most `1`.
* `LMLExplore.Identification.lintegral_indicator_output_eq_histOutputMeasure`,
  `LMLExplore.Identification.histOutputMeasure_mem_stopSet_and_mem_eq_lintegral`: for a measurable
  `s`, its expectation, under the law of the stopped history or along any algorithm-environment
  sequence of the sampling rule, is the probability of stopping with an output in `s`.
* `LMLExplore.Identification.measureReal_histOutputMeasure_ofStop_deterministic_le`: an algorithm
  built by `ofStop` with a deterministic output rule `rec` stops with an output outside `s` with
  probability at most that of the event `∃ n, stop n hₙ ∧ rec n hₙ ∉ s`, for a measurable set `s`.
  `LMLExplore.Identification.measureReal_histOutputMeasure_ofStop_deterministic_le_of_countable`
  is the same for any set `s` if the outputs `rec n h` lie in a countable set and the singletons of
  the output space are measurable, and
  `LMLExplore.Identification.measureReal_histOutputMeasure_ofStop_deterministic_notMem_or_le`
  bounds in the same way the probability that it does not stop or stops with an output outside a
  measurable set `s`.
* `LMLExplore.Identification.stopsAS_iff_ae_stoppingTime_ne_top`: `A` stops almost surely iff its
  stopping time is almost surely finite along any algorithm-environment sequence of its sampling
  rule.
* `LMLExplore.Identification.StopsAS.of_stopSet_subset`: if `A` stops almost surely, so does an
  algorithm with the same sampling rule that stops after more histories.
* `LMLExplore.Identification.StopsAS.measureReal_notMem_stopSet_or_eq`: if `A` stops almost
  surely, not stopping does not contribute to the probability of an event of the output.
* `LMLExplore.Identification.IsDeltaPAC.isDeltaCorrect`,
  `LMLExplore.Identification.IsDeltaCorrect.isPAC`: `δ`-PAC implies `δ`-correct, which implies PAC
  at level `δ`.
* `Learning.IdentAlg.IsPAC.of_forall_isRun`: conversely to LML's
  `IdentAlg.IsPAC.measureReal_bad_of_isRun`, a bound on the probability of a bad output for every
  run (in the universe of the canonical run `runMeasure`) implies the PAC property.
* `Learning.IdentAlg.IsPAC.one_sub_le_measureReal_of_isRun`,
  `LMLExplore.Identification.IsDeltaCorrect.measureReal_stoppingTime_eq_top_or_bad_of_isRun`,
  `LMLExplore.Identification.IsDeltaCorrect.one_sub_le_measureReal_of_isRun`: the properties for
  every run.
* Monotonicity in the level and in the badness predicate, and restriction to subfamilies of
  environments (`IsPAC.mono`, `IsPAC.mono_bad`, `IsPAC.comp`, and similarly for `IsDeltaPAC` and
  `IsDeltaCorrect`).

## References

* R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*, NeurIPS 2019.

Adapted from the LMLPapers project (same author).
-/

public section

open MeasureTheory ProbabilityTheory Learning

variable {𝓞 𝓐 𝓨 𝓓 Ω Θ Θ' : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓} {mΩ : MeasurableSpace Ω}
  {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {O : ℕ → Ω → 𝓞} {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {out : Ω → 𝓓}
  {P : Measure Ω}

/-! ### The joint law of the stopped history and the output -/

namespace Learning.IdentAlg

variable (A) in
/-- The event "the algorithm has stopped and the second variable is in `s`" of the stopped history
and of another variable, for example the output, is the product of the stopping rule and `s`. -/
lemma ofPred_mem_stopSet_and_mem_eq_prod {β : Type*} (s : Set β) :
    {p : (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × β | p.1 ∈ A.stopSet ∧ p.2 ∈ s} = A.stopSet ×ˢ s := by
  ext
  simp

end Learning.IdentAlg

namespace LMLExplore.Identification

/-- The joint law of the history at the stopping time and of the output of the identification
algorithm `A` in the environment `env`. -/
noncomputable def histOutputMeasure (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Environment 𝓞 𝓐 𝓨) :
    Measure ((Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × 𝓓) :=
  stoppedHistMeasure A.alg env A.stopSet ⊗ₘ A.output
deriving IsProbabilityMeasure

/-- The defining formula of `histOutputMeasure`. -/
lemma histOutputMeasure_def (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Environment 𝓞 𝓐 𝓨) :
    histOutputMeasure A env = stoppedHistMeasure A.alg env A.stopSet ⊗ₘ A.output := (rfl)

variable {env : Environment 𝓞 𝓐 𝓨}

@[simp]
lemma fst_histOutputMeasure :
    (histOutputMeasure A env).fst = stoppedHistMeasure A.alg env A.stopSet :=
  Measure.fst_compProd _ _

@[simp]
lemma snd_histOutputMeasure : (histOutputMeasure A env).snd = A.outputMeasure env :=
  Measure.snd_compProd _ _

/-- Let `E` be a measurable event of the stopped history and the output, on which `A` has stopped.
Its probability is the integral over the stopped histories `h` of the stopping rule, under the law
of the stopped history, of the probability under the output rule that the output `d` satisfies
`(h, d) ∈ E`. -/
lemma histOutputMeasure_eq_setLIntegral {E : Set ((Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × 𝓓)}
    (hE : MeasurableSet E) (hES : E ⊆ Prod.fst ⁻¹' A.stopSet) :
    histOutputMeasure A env E = ∫⁻ h in A.stopSet, A.output h (Prod.mk h ⁻¹' E)
      ∂stoppedHistMeasure A.alg env A.stopSet := by
  rw [histOutputMeasure_def, Measure.compProd_apply hE,
    ← lintegral_indicator A.measurableSet_stopSet]
  refine lintegral_congr fun h ↦ ?_
  by_cases hh : h ∈ A.stopSet
  · rw [Set.indicator_of_mem hh]
  · have hemp : Prod.mk h ⁻¹' E = ∅ := Set.eq_empty_of_forall_notMem fun d hd ↦ hh (hES hd)
    rw [Set.indicator_of_notMem hh, hemp, measure_empty]

variable (A env) in
/-- The probability that `A` stops with an output in the measurable set `s` is the expectation,
under the law of the stopped history `h`, of the probability of `s` under the output rule if `h` is
in the stopping rule (and `0` otherwise). -/
lemma lintegral_indicator_output_eq_histOutputMeasure {s : Set 𝓓} (hs : MeasurableSet s) :
    ∫⁻ h, A.stopSet.indicator (fun h ↦ A.output h s) h ∂stoppedHistMeasure A.alg env A.stopSet =
      histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s} := by
  rw [lintegral_indicator A.measurableSet_stopSet, A.ofPred_mem_stopSet_and_mem_eq_prod,
    histOutputMeasure_def, Measure.compProd_apply_prod A.measurableSet_stopSet hs]

end LMLExplore.Identification

namespace Learning.IdentAlg

open LMLExplore.Identification

/-- The joint law of the history at the stopping time and of the output of any run of `A` in
`env` is `histOutputMeasure A env`. -/
lemma IsRun.hasLaw_stoppedHist_output {env : Environment 𝓞 𝓐 𝓨} [IsProbabilityMeasure P]
    (h : A.IsRun env O X Y out P) :
    HasLaw (fun ω ↦ (A.stoppedHist O X Y ω, out ω)) (histOutputMeasure A env) P :=
  h.hasLaw_stoppedHist.prodMk_of_hasCondDistrib h.hasCondDistrib_output

/-- Along any algorithm-environment sequence of the sampling rule of `A` in `env`, the probability
that the history at the stopping time satisfies `p` is the mass that `histOutputMeasure A env` gives
to this event. -/
lemma measure_stoppedHist_eq_histOutputMeasure {env : Environment 𝓞 𝓐 𝓨} [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O X Y A.alg env P) {p : (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) → Prop}
    (hp : MeasurableSet {x | p x}) :
    P {ω | p (A.stoppedHist O X Y ω)} = histOutputMeasure A env {q | p q.1} := by
  rw [stoppedHist_def, stoppingTime_def,
    (h.hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).measure_eq hp,
    ← fst_histOutputMeasure, Measure.fst_apply hp, Set.preimage_ofPred_eq]

/-- Along any algorithm-environment sequence of the sampling rule of `A` in `env`, the probability
that `A` stops after at most `n` rounds is the mass that `histOutputMeasure A env` gives to this
event. -/
lemma measure_stoppingTime_le_eq_histOutputMeasure {env : Environment 𝓞 𝓐 𝓨}
    [IsProbabilityMeasure P] (h : IsAlgEnvSeq O X Y A.alg env P) (n : ℕ) :
    P {ω | A.stoppingTime O X Y ω ≤ n} =
      histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ n} := by
  simp_rw [← stoppedHist_mem_stopSet_and_fst_le_iff]
  exact measure_stoppedHist_eq_histOutputMeasure (p := fun x ↦ x ∈ A.stopSet ∧ x.1 ≤ n) h
    (A.measurableSet_stopSet.inter (measurableSet_sigma_fst_le n))

variable (A) in
/-- The event "the algorithm has stopped and its output is `d`" of the stopped history and the
output is measurable. -/
lemma measurableSet_mem_stopSet_and_eq [MeasurableSingletonClass 𝓓] (d : 𝓓) :
    MeasurableSet {p : (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × 𝓓 | p.1 ∈ A.stopSet ∧ p.2 = d} :=
  (measurable_fst A.measurableSet_stopSet).inter (measurable_snd (measurableSet_singleton d))

variable (A) in
/-- The event "the algorithm has stopped and its output is not in `s`" of the stopped history and
the output is measurable. -/
lemma measurableSet_mem_stopSet_and_notMem {s : Set 𝓓} (hs : MeasurableSet s) :
    MeasurableSet {p : (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × 𝓓 | p.1 ∈ A.stopSet ∧ p.2 ∉ s} :=
  (measurable_fst A.measurableSet_stopSet).inter (measurable_snd hs.compl)

variable (A) in
/-- The probability `A.output h s` that the output of the algorithm after the history `h` is in the
measurable set `s`, set to `0` outside the stopping rule, is measurable in `h`. -/
lemma measurable_indicator_output {s : Set 𝓓} (hs : MeasurableSet s) :
    Measurable (A.stopSet.indicator fun h ↦ A.output h s) :=
  (A.output.measurable_coe hs).indicator A.measurableSet_stopSet

variable (A) in
/-- The probability `A.output h s` that the output of the algorithm after the history `h` is in `s`,
set to `0` outside the stopping rule, is at most `1`. -/
lemma indicator_output_le_one (s : Set 𝓓) (h : Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) :
    A.stopSet.indicator (fun h ↦ A.output h s) h ≤ 1 :=
  Set.indicator_apply_le' (fun _ ↦ prob_le_one) fun _ ↦ zero_le_one

/-- Along every run of `A` in `env`, the probability that `A` stops with an output outside `s` is
the mass that `histOutputMeasure A env` gives to this event. -/
lemma IsRun.measureReal_stoppingTime_ne_top_and_notMem_eq {env : Environment 𝓞 𝓐 𝓨}
    [IsProbabilityMeasure P] (h : A.IsRun env O X Y out P) {s : Set 𝓓} (hs : MeasurableSet s) :
    P.real {ω | A.stoppingTime O X Y ω ≠ ⊤ ∧ out ω ∉ s} =
      (histOutputMeasure A env).real {p | p.1 ∈ A.stopSet ∧ p.2 ∉ s} := by
  have h_eq := h.hasLaw_stoppedHist_output.measureReal_eq
    (A.measurableSet_mem_stopSet_and_notMem hs)
  simp only [IdentAlg.stoppedHist_mem_stopSet_iff] at h_eq
  exact h_eq

end Learning.IdentAlg

namespace LMLExplore.Identification

/-- The probability that `A` stops with an output in the measurable set `s`, as an expectation along
any algorithm-environment sequence of its sampling rule. -/
lemma histOutputMeasure_mem_stopSet_and_mem_eq_lintegral [IsProbabilityMeasure P]
    {env : Environment 𝓞 𝓐 𝓨} (h : IsAlgEnvSeq O X Y A.alg env P) {s : Set 𝓓}
    (hs : MeasurableSet s) :
    histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s} =
      ∫⁻ ω, A.stopSet.indicator (fun h ↦ A.output h s) (A.stoppedHist O X Y ω) ∂P := by
  rw [← lintegral_indicator_output_eq_histOutputMeasure A env hs]
  exact ((h.hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).lintegral_comp
    (A.measurable_indicator_output hs).aemeasurable).symm

/-! ### Algorithms with a deterministic output rule -/

section Deterministic

variable [IsProbabilityMeasure P] {alg : Algorithm 𝓞 𝓐 𝓨} {stop : (n : ℕ) → Hist 𝓞 𝓐 𝓨 n → Prop}
  {hstop : ∀ n, MeasurableSet {h | stop n h}} {rec : (n : ℕ) → Hist 𝓞 𝓐 𝓨 n → 𝓓}
  {hrec : ∀ n, Measurable (rec n)} {env : Environment 𝓞 𝓐 𝓨}

/-- **The joint law for a deterministic output rule.** Let an algorithm stop after `n` rounds with
history `h` if `stop n h` holds, and then output `rec n h`. Along any algorithm-environment
sequence of its sampling rule, the joint law of the stopped history `h` and the output gives to a
measurable set `S` the probability that `(h, rec h) ∈ S`. -/
lemma measureReal_histOutputMeasure_ofStop_deterministic_eq
    (hseq : IsAlgEnvSeq O X Y alg env P)
    {S : Set ((Σ n, Hist 𝓞 𝓐 𝓨 n) × 𝓓)} (hS : MeasurableSet S) :
    (histOutputMeasure (ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n))
        env).real S =
      P.real {ω | ((ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n)).stoppedHist
          O X Y ω, rec _ ((ofStop alg stop hstop fun n ↦
            Kernel.deterministic (rec n) (hrec n)).stoppedHist O X Y ω).2) ∈ S} := by
  set A := ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n)
  have hg : Measurable fun h : Σ n, Hist 𝓞 𝓐 𝓨 n ↦ (h, rec h.1 h.2) :=
    measurable_id.prodMk (measurable_sigma hrec)
  have h_alg : A.alg = alg := alg_ofStop _ _ _ _
  have h_law : HasLaw (A.stoppedHist O X Y) (stoppedHistMeasure A.alg env A.stopSet) P :=
    (h_alg ▸ hseq).hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet
  rw [histOutputMeasure_def, output_ofStop_deterministic, Measure.compProd_deterministic,
    map_measureReal_apply hg hS, ← h_law.map_eq,
    map_measureReal_apply_of_aemeasurable h_law.aemeasurable (hg hS)]
  rfl

/-- **Stopping with a wrong deterministic output.** Let an algorithm stop after `n` rounds with
history `h` if `stop n h` holds, and then output `rec n h`. Along any algorithm-environment
sequence of its sampling rule, the probability that it stops with an output outside `s` is at most
the probability that at some round `n`, the stopping rule holds and `rec n hₙ ∉ s`. -/
theorem measureReal_histOutputMeasure_ofStop_deterministic_le (hseq : IsAlgEnvSeq O X Y alg env P)
    {s : Set 𝓓} (hs : MeasurableSet s) :
    (histOutputMeasure (ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n))
        env).real {p | p.1 ∈ (ofStop alg stop hstop fun n ↦
          Kernel.deterministic (rec n) (hrec n)).stopSet ∧ p.2 ∉ s} ≤
      P.real {ω | ∃ n, stop n (history O X Y n ω) ∧ rec n (history O X Y n ω) ∉ s} := by
  set A := ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n)
  rw [measureReal_histOutputMeasure_ofStop_deterministic_eq hseq
    (A.measurableSet_mem_stopSet_and_notMem hs)]
  -- The stopped history is the history of the first `n` rounds, for `n` the stopping time.
  refine measureReal_mono fun ω ⟨hω_stop, hω_wrong⟩ ↦ ?_
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (IdentAlg.stoppedHist_mem_stopSet_iff.1 hω_stop)
  rw [IdentAlg.stoppedHist_eq_of_stoppingTime_eq hn.symm] at hω_stop hω_wrong
  exact ⟨n, (mem_stopSet_ofStop _ _ _ _).1 hω_stop, hω_wrong⟩

/-- **Stopping with a wrong deterministic output, for outputs in a countable set.** Let the
singletons of the output space be measurable. Let an algorithm stop after `n` rounds with history
`h` if `stop n h` holds, and then output `rec n h`, an element of a countable set `r`. Along any
algorithm-environment sequence of its sampling rule, for every set `s`, measurable or not, the
probability that it stops with an output outside `s` is at most the probability that at some round
`n`, the stopping rule holds and `rec n hₙ ∉ s`. -/
theorem measureReal_histOutputMeasure_ofStop_deterministic_le_of_countable
    [MeasurableSingletonClass 𝓓] (hseq : IsAlgEnvSeq O X Y alg env P) {r : Set 𝓓}
    (hr : r.Countable) (hrec_mem : ∀ n h, rec n h ∈ r) (s : Set 𝓓) :
    (histOutputMeasure (ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n))
        env).real {p | p.1 ∈ (ofStop alg stop hstop fun n ↦
          Kernel.deterministic (rec n) (hrec n)).stopSet ∧ p.2 ∉ s} ≤
      P.real {ω | ∃ n, stop n (history O X Y n ω) ∧ rec n (history O X Y n ω) ∉ s} := by
  set A := ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n)
  -- the output is outside `r` with probability `0`, and the set `r \ s` is countable
  have hr0 : (histOutputMeasure A env).real {p | p.2 ∉ r} = 0 := by
    refine (measureReal_histOutputMeasure_ofStop_deterministic_eq hseq
      (measurable_snd hr.measurableSet.compl)).trans ?_
    exact (congrArg P.real (Set.eq_empty_of_forall_notMem fun _ ↦ not_not.2 (hrec_mem _ _))).trans
      measureReal_empty
  calc (histOutputMeasure A env).real {p | p.1 ∈ A.stopSet ∧ p.2 ∉ s}
  _ ≤ (histOutputMeasure A env).real
        ({p | p.1 ∈ A.stopSet ∧ p.2 ∉ (r \ s)ᶜ} ∪ {p | p.2 ∉ r}) := by
      refine measureReal_mono fun p hp ↦ ?_
      by_cases hpr : p.2 ∈ r
      · exact Or.inl ⟨hp.1, Set.notMem_compl_iff.2 ⟨hpr, hp.2⟩⟩
      · exact Or.inr hpr
  _ ≤ (histOutputMeasure A env).real {p | p.1 ∈ A.stopSet ∧ p.2 ∉ (r \ s)ᶜ} := by
      simpa only [hr0, add_zero] using measureReal_union_le (μ := histOutputMeasure A env)
        {p | p.1 ∈ A.stopSet ∧ p.2 ∉ (r \ s)ᶜ} {p | p.2 ∉ r}
  _ ≤ P.real {ω | ∃ n, stop n (history O X Y n ω) ∧ rec n (history O X Y n ω) ∉ (r \ s)ᶜ} :=
      measureReal_histOutputMeasure_ofStop_deterministic_le hseq
        (hr.mono Set.sdiff_subset).measurableSet.compl
  _ ≤ P.real {ω | ∃ n, stop n (history O X Y n ω) ∧ rec n (history O X Y n ω) ∉ s} :=
      measureReal_mono fun ω ⟨n, hn, hω⟩ ↦ ⟨n, hn, (Set.notMem_compl_iff.1 hω).2⟩

/-- **Not stopping, or stopping with a wrong deterministic output.** Let an algorithm stop after
`n` rounds with history `h` if `stop n h` holds, and then output `rec n h`. Along any
algorithm-environment sequence of its sampling rule, the probability that it does not stop or
stops with an output outside `s` is at most the probability that the stopping rule never holds or
that at some round `n`, the stopping rule holds and `rec n hₙ ∉ s`. -/
theorem measureReal_histOutputMeasure_ofStop_deterministic_notMem_or_le
    (hseq : IsAlgEnvSeq O X Y alg env P) {s : Set 𝓓} (hs : MeasurableSet s) :
    (histOutputMeasure (ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n))
        env).real {p | p.1 ∉ (ofStop alg stop hstop fun n ↦
          Kernel.deterministic (rec n) (hrec n)).stopSet ∨ p.2 ∉ s} ≤
      P.real {ω | (∀ n, ¬ stop n (history O X Y n ω)) ∨
        ∃ n, stop n (history O X Y n ω) ∧ rec n (history O X Y n ω) ∉ s} := by
  refine (measureReal_histOutputMeasure_ofStop_deterministic_eq hseq ?_).trans_le ?_
  · exact (measurable_fst (IdentAlg.measurableSet_stopSet _).compl).union (measurable_snd hs.compl)
  set A := ofStop alg stop hstop fun n ↦ Kernel.deterministic (rec n) (hrec n)
  refine measureReal_mono fun ω hω ↦ ?_
  have h_mem : ∀ h, h ∈ A.stopSet ↔ stop h.1 h.2 := fun _ ↦ mem_stopSet_ofStop _ _ _ _
  by_cases hτ : A.stoppingTime O X Y ω = ⊤
  · -- The stopping rule never holds.
    exact Or.inl fun n hn ↦ IdentAlg.stoppingTime_eq_top_iff.1 hτ n ((h_mem _).2 hn)
  · -- The stopped history is the history of the first `n` rounds, for `n` the stopping time.
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hτ
    have h_stop := IdentAlg.stoppedHist_mem_stopSet_iff.2 hτ
    simp only [Set.mem_ofPred_eq] at hω
    -- The output depends on the stopped history as a dependent pair: generalize before rewriting.
    generalize hH : A.stoppedHist O X Y ω = H at h_stop hω
    rw [IdentAlg.stoppedHist_eq_of_stoppingTime_eq hn.symm] at hH
    subst hH
    exact Or.inr ⟨n, (h_mem _).1 h_stop, hω.resolve_left (not_not.2 h_stop)⟩

end Deterministic

/-! ### Stopping almost surely -/

/-- The identification algorithm `A` *stops almost surely* in the environment `env`: almost
surely, the history at the stopping time belongs to the stopping rule, that is, the stopping time
is finite (`stopsAS_iff_ae_stoppingTime_ne_top`). -/
def StopsAS (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Environment 𝓞 𝓐 𝓨) : Prop :=
  ∀ᵐ h ∂(stoppedHistMeasure A.alg env A.stopSet), h ∈ A.stopSet

section StopsAS

variable {env : Environment 𝓞 𝓐 𝓨}

/-- The defining property of `StopsAS`, on the law of the stopped history. -/
lemma stopsAS_iff : StopsAS A env ↔ ∀ᵐ h ∂(stoppedHistMeasure A.alg env A.stopSet), h ∈ A.stopSet :=
  Iff.rfl

variable [IsProbabilityMeasure P]

/-- `A` stops almost surely in `env` iff its stopping time is almost surely finite along an
algorithm-environment sequence of its sampling rule in `env`. -/
lemma stopsAS_iff_ae_stoppingTime_ne_top (h : IsAlgEnvSeq O X Y A.alg env P) :
    StopsAS A env ↔ ∀ᵐ ω ∂P, A.stoppingTime O X Y ω ≠ ⊤ := by
  have h_law := (h.hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).ae_iff
    (p := (· ∈ A.stopSet)) (measurableSet_setOfPred.1 A.measurableSet_stopSet)
  rw [stopsAS_iff, ← h_law]
  exact Filter.eventually_congr (.of_forall fun _ ↦ IdentAlg.stoppedHist_mem_stopSet_iff)

/-- If `A` stops almost surely in `env`, its stopping time is almost surely finite along every
algorithm-environment sequence of its sampling rule in `env`. -/
lemma StopsAS.ae_stoppingTime_ne_top (hA : StopsAS A env) (h : IsAlgEnvSeq O X Y A.alg env P) :
    ∀ᵐ ω ∂P, A.stoppingTime O X Y ω ≠ ⊤ :=
  (stopsAS_iff_ae_stoppingTime_ne_top h).1 hA

omit [IsProbabilityMeasure P] in
/-- If `A` stops almost surely in `env`, so does every algorithm `A'` with the same sampling rule
that stops after every history after which `A` stops. -/
lemma StopsAS.of_stopSet_subset {A' : IdentAlg 𝓞 𝓐 𝓨 𝓓} (hA : StopsAS A env)
    (halg : A'.alg = A.alg) (hs : A.stopSet ⊆ A'.stopSet) : StopsAS A' env := by
  rw [stopsAS_iff_ae_stoppingTime_ne_top (IT.isAlgEnvSeq_trajMeasure A'.alg env), halg]
  filter_upwards [hA.ae_stoppingTime_ne_top (IT.isAlgEnvSeq_trajMeasure A.alg env)] with ω hω
  exact ne_top_of_le_ne_top hω (IdentAlg.stoppingTime_le_of_stopSet_subset hs)

/-- If `A` stops almost surely in `env`, its stopping time is finite with probability one along
every algorithm-environment sequence of its sampling rule in `env`. -/
lemma StopsAS.measureReal_stoppingTime_eq_top (hA : StopsAS A env)
    (h : IsAlgEnvSeq O X Y A.alg env P) :
    P.real {ω | A.stoppingTime O X Y ω = ⊤} = 0 := by
  have h_ae := hA.ae_stoppingTime_ne_top h
  rw [ae_iff] at h_ae
  simp only [ne_eq, not_not] at h_ae
  simp [measureReal_def, h_ae]

/-- If `A` stops almost surely in `env`, not stopping does not contribute to the probability of
an event of the output: the probability that `A` does not stop or its output satisfies `b` is the
probability that it stops with an output that satisfies `b`. -/
lemma StopsAS.measureReal_notMem_stopSet_or_eq (h : StopsAS A env) (b : 𝓓 → Prop) :
    (histOutputMeasure A env).real {p | p.1 ∉ A.stopSet ∨ b p.2} =
      (histOutputMeasure A env).real {p | p.1 ∈ A.stopSet ∧ b p.2} := by
  have h_ae : ∀ᵐ p ∂histOutputMeasure A env, p.1 ∈ A.stopSet :=
    ae_of_ae_map measurable_fst.aemeasurable <| by
      rw [← Measure.fst, fst_histOutputMeasure]
      exact stopsAS_iff.1 h
  exact measureReal_congr <| Filter.eventuallyEqSet_iff.2 <| h_ae.mono fun p hp ↦ by simp [hp]

end StopsAS

/-! ### `δ`-PAC and `δ`-correct algorithms -/

/-- `A` is *`δ`-PAC* for the family of environments `env : Θ → Environment 𝓞 𝓐 𝓨` and the
badness predicate `bad : Θ → 𝓓 → Prop`: it is PAC at level `δ` (for every `θ`, its output in
`env θ` is `bad θ` with probability at most `δ`) and it stops almost surely in every `env θ`. -/
def IsDeltaPAC (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Θ → Environment 𝓞 𝓐 𝓨) (bad : Θ → 𝓓 → Prop)
    (δ : ℝ) : Prop :=
  A.IsPAC env bad δ ∧ ∀ θ, StopsAS A (env θ)

/-- The defining property of `IsDeltaPAC`. -/
lemma isDeltaPAC_iff {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {env : Θ → Environment 𝓞 𝓐 𝓨} {bad : Θ → 𝓓 → Prop}
    {δ : ℝ} : IsDeltaPAC A env bad δ ↔ A.IsPAC env bad δ ∧ ∀ θ, StopsAS A (env θ) := Iff.rfl

/-- `A` is *`δ`-correct* for the family of environments `env : Θ → Environment 𝓞 𝓐 𝓨` and the
badness predicate `bad : Θ → 𝓓 → Prop`: for every `θ`, with probability at most `δ`, `A` does
not stop in `env θ` or its output is `bad θ` (the `δ`-correctness of Degenne–Koolen 2019, which
allows non-termination with probability at most `δ`).
See `IsDeltaCorrect.measureReal_stoppingTime_eq_top_or_bad_of_isRun` for the corresponding
statement about any run of `A`. -/
def IsDeltaCorrect (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (env : Θ → Environment 𝓞 𝓐 𝓨)
    (bad : Θ → 𝓓 → Prop) (δ : ℝ) : Prop :=
  ∀ θ, (histOutputMeasure A (env θ)).real {p | p.1 ∉ A.stopSet ∨ bad θ p.2} ≤ δ

/-- The defining property of `IsDeltaCorrect`. -/
lemma isDeltaCorrect_iff {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {env : Θ → Environment 𝓞 𝓐 𝓨}
    {bad : Θ → 𝓓 → Prop} {δ : ℝ} : IsDeltaCorrect A env bad δ ↔
      ∀ θ, (histOutputMeasure A (env θ)).real {p | p.1 ∉ A.stopSet ∨ bad θ p.2} ≤ δ := Iff.rfl

end LMLExplore.Identification

variable {env : Θ → Environment 𝓞 𝓐 𝓨} {bad bad' : Θ → 𝓓 → Prop} {δ δ' : ℝ}

namespace Learning.IdentAlg

open LMLExplore.Identification

/-! ### Monotonicity and runs of PAC algorithms -/

/-- The PAC property is monotone in the level. -/
lemma IsPAC.mono (h : A.IsPAC env bad δ) (hδ : δ ≤ δ') : A.IsPAC env bad δ' :=
  fun θ ↦ (h θ).trans hδ

/-- The PAC property is antitone in the badness predicate. -/
lemma IsPAC.mono_bad (h : A.IsPAC env bad δ) (hbad : ∀ θ d, bad' θ d → bad θ d) :
    A.IsPAC env bad' δ :=
  fun θ ↦ (measureReal_mono fun d hd ↦ hbad θ d hd).trans (h θ)

/-- The PAC property is inherited by subfamilies of environments. -/
lemma IsPAC.comp (h : A.IsPAC env bad δ) (f : Θ' → Θ) : A.IsPAC (env ∘ f) (bad ∘ f) δ :=
  fun θ ↦ h (f θ)

/-- For a PAC algorithm at level `δ`, the output of any run in `env θ` is not `bad θ` with
probability at least `1 - δ`. -/
lemma IsPAC.one_sub_le_measureReal_of_isRun [IsProbabilityMeasure P] (hA : A.IsPAC env bad δ)
    {θ : Θ} (hbad : MeasurableSet {d | bad θ d}) (h : A.IsRun (env θ) O X Y out P) :
    1 - δ ≤ P.real {ω | ¬ bad θ (out ω)} := by
  rw [h.hasLaw_output.measureReal_eq (p := fun d ↦ ¬ bad θ d) hbad.compl]
  have h_compl := probReal_compl_eq_one_sub (μ := A.outputMeasure (env θ)) hbad
  rw [Set.compl_ofPred] at h_compl
  rw [h_compl]
  linarith [hA θ]

/-- **PAC from a bound on every run.** To prove that `A` is PAC at level `δ` it suffices to
bound by `δ` the probability of a bad output for every run of `A` on a probability space in the
universe of the canonical run `runMeasure` (the converse, for runs in any universe, is
`IsPAC.measureReal_bad_of_isRun`). -/
lemma IsPAC.of_forall_isRun.{u, v, w, z} {𝓞 : Type u} {𝓐 : Type v} {𝓨 : Type w} {𝓓 : Type z}
    {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
    {m𝓓 : MeasurableSpace 𝓓} {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {env : Θ → Environment 𝓞 𝓐 𝓨}
    {bad : Θ → 𝓓 → Prop} {δ : ℝ} (hbad : ∀ θ, MeasurableSet {d | bad θ d})
    (h : ∀ θ, ∀ {Ω : Type (max u v w z)} {_mΩ : MeasurableSpace Ω} (P : Measure Ω)
      [IsProbabilityMeasure P] (O : ℕ → Ω → 𝓞) (X : ℕ → Ω → 𝓐) (Y : ℕ → Ω → 𝓨) (out : Ω → 𝓓),
      A.IsRun (env θ) O X Y out P → P.real {ω | bad θ (out ω)} ≤ δ) :
    A.IsPAC env bad δ := by
  intro θ
  have hrun := isRun_runMeasure A (env θ)
  rw [← hrun.hasLaw_output.measureReal_eq (hbad θ)]
  exact h θ _ _ _ _ _ hrun

end Learning.IdentAlg

namespace LMLExplore.Identification

/-! ### Properties of `δ`-PAC algorithms -/

section IsDeltaPAC

lemma IsDeltaPAC.isPAC (h : IsDeltaPAC A env bad δ) : A.IsPAC env bad δ := h.1

lemma IsDeltaPAC.stopsAS (h : IsDeltaPAC A env bad δ) (θ : Θ) : StopsAS A (env θ) := h.2 θ

/-- The `δ`-PAC property is monotone in the level. -/
lemma IsDeltaPAC.mono (h : IsDeltaPAC A env bad δ) (hδ : δ ≤ δ') : IsDeltaPAC A env bad δ' :=
  ⟨h.1.mono hδ, h.2⟩

/-- The `δ`-PAC property is antitone in the badness predicate. -/
lemma IsDeltaPAC.mono_bad (h : IsDeltaPAC A env bad δ) (hbad : ∀ θ d, bad' θ d → bad θ d) :
    IsDeltaPAC A env bad' δ :=
  ⟨h.1.mono_bad hbad, h.2⟩

/-- The `δ`-PAC property is inherited by subfamilies of environments. -/
lemma IsDeltaPAC.comp (h : IsDeltaPAC A env bad δ) (f : Θ' → Θ) :
    IsDeltaPAC A (env ∘ f) (bad ∘ f) δ :=
  ⟨h.1.comp f, fun θ ↦ h.2 (f θ)⟩

end IsDeltaPAC

/-! ### Properties of `δ`-correct algorithms -/

section IsDeltaCorrect

/-- The `δ`-correctness is monotone in the level. -/
lemma IsDeltaCorrect.mono (h : IsDeltaCorrect A env bad δ) (hδ : δ ≤ δ') :
    IsDeltaCorrect A env bad δ' :=
  fun θ ↦ (h θ).trans hδ

/-- The `δ`-correctness is antitone in the badness predicate. -/
lemma IsDeltaCorrect.mono_bad (h : IsDeltaCorrect A env bad δ)
    (hbad : ∀ θ d, bad' θ d → bad θ d) : IsDeltaCorrect A env bad' δ :=
  fun θ ↦ (measureReal_mono (Set.ofPred_subset_ofPred.2 fun _ hp ↦ hp.imp_right (hbad θ _))).trans
    (h θ)

/-- The `δ`-correctness is inherited by subfamilies of environments. -/
lemma IsDeltaCorrect.comp (h : IsDeltaCorrect A env bad δ) (f : Θ' → Θ) :
    IsDeltaCorrect A (env ∘ f) (bad ∘ f) δ :=
  fun θ ↦ h (f θ)

/-- A `δ`-correct algorithm is PAC at level `δ`. -/
lemma IsDeltaCorrect.isPAC (h : IsDeltaCorrect A env bad δ)
    (hbad : ∀ θ, MeasurableSet {d | bad θ d}) : A.IsPAC env bad δ := by
  intro θ
  refine le_trans ?_ (h θ)
  rw [← snd_histOutputMeasure, measureReal_def, Measure.snd_apply (hbad θ), ← measureReal_def]
  exact measureReal_mono fun _ hp ↦ Or.inr hp

/-- A `δ`-PAC algorithm (PAC at level `δ` and stopping almost surely) is `δ`-correct. -/
lemma IsDeltaPAC.isDeltaCorrect (h : IsDeltaPAC A env bad δ) : IsDeltaCorrect A env bad δ := by
  intro θ
  set μ := histOutputMeasure A (env θ)
  have h_stop : μ.real (Prod.fst ⁻¹' A.stopSetᶜ) = 0 := by
    have h_ae := h.2 θ
    rw [stopsAS_iff, ae_iff] at h_ae
    rw [measureReal_def, ← Measure.fst_apply A.measurableSet_stopSet.compl, fst_histOutputMeasure]
    simp [Set.compl_def, h_ae]
  have h_bad : μ.real (Prod.snd ⁻¹' {d | bad θ d})
      ≤ (A.outputMeasure (env θ)).real {d | bad θ d} := by
    rw [← snd_histOutputMeasure]
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_map_apply measurable_snd.aemeasurable _)
  calc μ.real {p | p.1 ∉ A.stopSet ∨ bad θ p.2}
  _ ≤ μ.real (Prod.fst ⁻¹' A.stopSetᶜ) + μ.real (Prod.snd ⁻¹' {d | bad θ d}) :=
    (measureReal_mono fun _ hp ↦ by simpa using hp).trans (measureReal_union_le _ _)
  _ ≤ δ := by linarith [h.1 θ]

variable [IsProbabilityMeasure P] {θ : Θ}

/-- The event "the algorithm has not stopped or the output satisfies `b`" is measurable. -/
private lemma measurableSet_notMem_stopSet_or {b : 𝓓 → Prop} (hb : MeasurableSet {d | b d}) :
    MeasurableSet {p : (Σ n : ℕ, Hist 𝓞 𝓐 𝓨 n) × 𝓓 | p.1 ∉ A.stopSet ∨ b p.2} :=
  (measurable_fst A.measurableSet_stopSet.compl).union (measurable_snd hb)

/-- For a `δ`-correct algorithm, in any run in `env θ`, with probability at most `δ` the algorithm
does not stop or its output is `bad θ`. -/
lemma IsDeltaCorrect.measureReal_stoppingTime_eq_top_or_bad_of_isRun
    (hA : IsDeltaCorrect A env bad δ) (hbad : MeasurableSet {d | bad θ d})
    (h : A.IsRun (env θ) O X Y out P) :
    P.real {ω | A.stoppingTime O X Y ω = ⊤ ∨ bad θ (out ω)} ≤ δ := by
  have h_eq := h.hasLaw_stoppedHist_output.measureReal_eq
    (measurableSet_notMem_stopSet_or (A := A) hbad)
  simp only [IdentAlg.stoppedHist_mem_stopSet_iff, not_not] at h_eq
  exact h_eq ▸ hA θ

/-- For a `δ`-correct algorithm, in any run in `env θ`, with probability at least `1 - δ` the
algorithm stops and its output is not `bad θ`. -/
lemma IsDeltaCorrect.one_sub_le_measureReal_of_isRun (hA : IsDeltaCorrect A env bad δ)
    (hbad : MeasurableSet {d | bad θ d}) (h : A.IsRun (env θ) O X Y out P) :
    1 - δ ≤ P.real {ω | A.stoppingTime O X Y ω ≠ ⊤ ∧ ¬ bad θ (out ω)} := by
  have hS := measurableSet_notMem_stopSet_or (A := A) hbad
  have h_eq := h.hasLaw_stoppedHist_output.measureReal_eq
    (p := fun q ↦ ¬ (q.1 ∉ A.stopSet ∨ bad θ q.2)) hS.compl
  have h_compl := probReal_compl_eq_one_sub (μ := histOutputMeasure A (env θ)) hS
  rw [Set.compl_ofPred] at h_compl
  rw [h_compl] at h_eq
  calc 1 - δ
  _ ≤ 1 - (histOutputMeasure A (env θ)).real {p | p.1 ∉ A.stopSet ∨ bad θ p.2} := by
    linarith [hA θ]
  _ = P.real {ω | A.stoppingTime O X Y ω ≠ ⊤ ∧ ¬ bad θ (out ω)} := by
    rw [← h_eq]
    simp only [not_or, not_not, IdentAlg.stoppedHist_mem_stopSet_iff]

end IsDeltaCorrect

end LMLExplore.Identification
