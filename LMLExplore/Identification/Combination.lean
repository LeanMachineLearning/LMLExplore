/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Correctness.OnStop
public import LMLExplore.Identification.SampleComplexity
import LMLExplore.Probability.HasCondDistrib

/-!
# Combinations of identification algorithms

This file defines two ways to build an identification algorithm from others.

* **A random function of the output.** For an identification algorithm `A` and a Markov kernel `κ`
  on the outputs, `A.mapOutput κ` samples and stops as `A` does, and replaces the output `d` of `A`
  by a draw from `κ d`.
* **The first of two algorithms to stop.** For two identification algorithms `A` and `B` with the
  same sampling rule, `A.firstToStop B` stops as soon as one of them stops, and gives the output of
  that algorithm, the one of `A` if they stop together. It combines for example an algorithm that is
  fast in some environments with another one that stops almost surely in every environment.

## Main definitions

* `Learning.IdentAlg.mapOutput A κ`: the algorithm `A` followed by the kernel `κ`.
* `Learning.IdentAlg.firstToStop A B`: the first of `A` and `B` to stop.

## Main statements

For `A.mapOutput κ`:
* `Learning.IdentAlg.IsRun.mapOutput`: a run of `A` followed by a draw from `κ` is a run of
  `A.mapOutput κ`.
* `Learning.IdentAlg.outputMeasure_mapOutput`, `Learning.IdentAlg.histOutputMeasure_mapOutput`: the
  law of the output, and its joint law with the stopped history.
* `Learning.IdentAlg.expectedStoppingTime_mapOutput`: the expected stopping time is that of `A`.
* `LMLExplore.Identification.IsDeltaCorrectOnStop.mapOutput`: if `A` is `δ`-correct when it stops
  and `κ` sends the good outputs of `A` to a bad output with probability at most `ε`, with
  measurable sets of bad outputs after `κ`, then `A.mapOutput κ` is `(δ + ε)`-correct when it stops.

For `A.firstToStop B`:
* `Learning.IdentAlg.stoppingTime_firstToStop`: its stopping time is the minimum of those of `A` and
  `B`.
* `LMLExplore.Identification.expectedStoppingTime_firstToStop_le_min`: its expected stopping time is
  at most those of `A` and `B`, if the sampling rules are the same.
* `LMLExplore.Identification.StopsAS.firstToStop_left`,
  `LMLExplore.Identification.StopsAS.firstToStop_right`: it stops almost surely if `A` does,
  and if `B` does when the sampling rules are the same.
* `LMLExplore.Identification.IsDeltaCorrectOnStop.firstToStop`: if the sampling rules are the same,
  `A` is `δ₁`-correct when it stops and `B` is `δ₂`-correct when it stops, with measurable sets of
  bad outputs, then `A.firstToStop B` is `(δ₁ + δ₂)`-correct when it stops.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/Identification/MapOutput.lean` and
`EValuesResearch/ForLMLExplore/Identification/FirstToStop.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open MeasureTheory ProbabilityTheory LMLExplore.Identification
open scoped ENNReal

variable {𝓞 𝓐 𝓨 𝓓 𝓓' Θ Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓} {m𝓓' : MeasurableSpace 𝓓'}
  {mΩ : MeasurableSpace Ω} {O : ℕ → Ω → 𝓞} {X : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {out : Ω → 𝓓}
  {P : Measure Ω} {ω : Ω}

namespace Learning.IdentAlg

/-! ### A random function of the output -/

section MapOutput

/-- The identification algorithm that samples and stops as `A` does, and then draws its output from
`κ d`, where `d` is the output of `A`. -/
noncomputable def mapOutput (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (κ : Kernel 𝓓 𝓓') [IsMarkovKernel κ] :
    IdentAlg 𝓞 𝓐 𝓨 𝓓' where
  alg := A.alg
  stopSet := A.stopSet
  measurableSet_stopSet := A.measurableSet_stopSet
  output := κ ∘ₖ A.output

variable (A : IdentAlg 𝓞 𝓐 𝓨 𝓓) (κ : Kernel 𝓓 𝓓') [IsMarkovKernel κ] (env : Environment 𝓞 𝓐 𝓨)

@[simp]
lemma alg_mapOutput : (A.mapOutput κ).alg = A.alg := (rfl)

@[simp]
lemma stopSet_mapOutput : (A.mapOutput κ).stopSet = A.stopSet := (rfl)

@[simp]
lemma output_mapOutput : (A.mapOutput κ).output = κ ∘ₖ A.output := (rfl)

@[simp]
lemma stoppingTime_mapOutput : (A.mapOutput κ).stoppingTime O X Y = A.stoppingTime O X Y := by
  rw [stoppingTime_def, stoppingTime_def, stopSet_mapOutput]

@[simp]
lemma stoppedHist_mapOutput : (A.mapOutput κ).stoppedHist O X Y = A.stoppedHist O X Y := by
  rw [stoppedHist_def, stoppedHist_def, stoppingTime_mapOutput]

/-- A run of `A` followed by a draw `out'` from `κ`, given the output of `A` and the stopped
history, is a run of `A.mapOutput κ`. -/
theorem IsRun.mapOutput {A : IdentAlg 𝓞 𝓐 𝓨 𝓓} {κ : Kernel 𝓓 𝓓'} [IsMarkovKernel κ]
    {env : Environment 𝓞 𝓐 𝓨} [IsProbabilityMeasure P] {out' : Ω → 𝓓'}
    (h : A.IsRun env O X Y out P)
    (hout' : HasCondDistrib out' (fun ω ↦ (A.stoppedHist O X Y ω, out ω)) (κ.prodMkLeft _) P) :
    (A.mapOutput κ).IsRun env O X Y out' P where
  isAlgEnvSeq := by simpa using h.isAlgEnvSeq
  hasCondDistrib_output := by
    have h' := (h.hasCondDistrib_output.compProd hout').snd
    rwa [Kernel.snd_compProd_prodMkLeft, ← output_mapOutput, ← stoppedHist_mapOutput A κ] at h'

/-- The law of the output of `A.mapOutput κ` is the image by `κ` of the law of the output of `A`. -/
@[simp]
lemma outputMeasure_mapOutput :
    (A.mapOutput κ).outputMeasure env = κ ∘ₘ A.outputMeasure env := by
  simp only [outputMeasure, alg_mapOutput, stopSet_mapOutput, output_mapOutput, Measure.comp_assoc]

/-- The expected stopping time of `A.mapOutput κ` is that of `A`. -/
@[simp]
lemma expectedStoppingTime_mapOutput :
    expectedStoppingTime (A.mapOutput κ) env = expectedStoppingTime A env := by
  simp only [expectedStoppingTime_def, stoppingTime_mapOutput, alg_mapOutput]

/-- `A.mapOutput κ` stops almost surely iff `A` does. -/
@[simp]
lemma stopsAS_mapOutput_iff : StopsAS (A.mapOutput κ) env ↔ StopsAS A env := by
  simp only [stopsAS_iff, alg_mapOutput, stopSet_mapOutput]

/-- The law of the stopped history and of the output of `A.mapOutput κ` is the image, by a draw from
`κ` at the output, of the law of the stopped history and of the output of `A`. -/
lemma histOutputMeasure_mapOutput :
    histOutputMeasure (A.mapOutput κ) env =
      (Kernel.id ∥ₖ κ) ∘ₘ histOutputMeasure A env := by
  simp only [histOutputMeasure_def, alg_mapOutput, stopSet_mapOutput, output_mapOutput,
    Measure.parallelComp_comp_compProd]

/-- The probability that `A.mapOutput κ` stops with an output in `s` is the mean of `κ d s`, for `d`
the output of `A`, on the event that `A` stops. -/
lemma histOutputMeasure_mapOutput_mem_stopSet_and_mem {s : Set 𝓓'} (hs : MeasurableSet s) :
    histOutputMeasure (A.mapOutput κ) env {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s} =
      ∫⁻ p in {p | p.1 ∈ A.stopSet}, κ p.2 s ∂histOutputMeasure A env := by
  have hE' : MeasurableSet {p : (Σ n, Hist 𝓞 𝓐 𝓨 n) × 𝓓 | p.1 ∈ A.stopSet} :=
    measurable_fst A.measurableSet_stopSet
  rw [histOutputMeasure_mapOutput, A.ofPred_mem_stopSet_and_mem_eq_prod,
    Measure.bind_apply (A.measurableSet_stopSet.prod hs) (Kernel.aemeasurable _),
    ← lintegral_indicator hE']
  refine lintegral_congr fun p ↦ ?_
  rw [Kernel.parallelComp_apply_prod, Kernel.id_apply,
    Measure.dirac_apply' _ A.measurableSet_stopSet]
  by_cases hp : p.1 ∈ A.stopSet <;> simp [hp]

/-- If `κ d` gives probability at most `ε` to `s` for every `d` that is not in `B`, the probability
that `A.mapOutput κ` stops with an output in `s` is at most the probability that `A` stops with an
output in `B`, plus `ε`. -/
theorem histOutputMeasure_mapOutput_le {B : Set 𝓓} {s : Set 𝓓'} (hs : MeasurableSet s) {ε : ℝ≥0∞}
    (h : ∀ d ∉ B, κ d s ≤ ε) :
    histOutputMeasure (A.mapOutput κ) env {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s} ≤
      histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.2 ∈ B} + ε := by
  set E : Set ((Σ n, Hist 𝓞 𝓐 𝓨 n) × 𝓓) := {p | p.1 ∈ A.stopSet}
  have hE : MeasurableSet E := measurable_fst A.measurableSet_stopSet
  set B' := toMeasurable ((histOutputMeasure A env).restrict E) (Prod.snd ⁻¹' B)
  rw [histOutputMeasure_mapOutput_mem_stopSet_and_mem _ _ _ hs]
  calc ∫⁻ p in E, κ p.2 s ∂histOutputMeasure A env
  _ ≤ ∫⁻ p in E, (B'.indicator 1 p + ε) ∂histOutputMeasure A env := by
    refine lintegral_mono fun p ↦ ?_
    by_cases hp : p ∈ B'
    · rw [Set.indicator_of_mem hp, Pi.one_apply]
      exact prob_le_one.trans le_self_add
    · exact (h p.2 fun hB ↦ hp (subset_toMeasurable _ _ hB)).trans le_add_self
  _ = (histOutputMeasure A env).restrict E B' +
      ε * (histOutputMeasure A env).restrict E Set.univ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const,
      lintegral_indicator_one (measurableSet_toMeasurable _ _)]
  _ ≤ histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.2 ∈ B} + ε := by
    refine add_le_add ?_ ?_
    · rw [measure_toMeasurable, Measure.restrict_apply' hE]
      exact measure_mono fun p hp ↦ ⟨hp.2, hp.1⟩
    · exact mul_le_of_le_one_right' ((Measure.restrict_apply_univ E).trans_le prob_le_one)

end MapOutput

/-! ### The first of two algorithms to stop -/

section FirstToStop

open Classical in
/-- The first of the algorithms `A` and `B` to stop: the algorithm with the sampling rule of `A`
which stops as soon as `A` or `B` stops, with the output of `A` if `A` stops and that of `B`
otherwise. It is meant for two algorithms with the same sampling rule. -/
noncomputable def firstToStop (A B : IdentAlg 𝓞 𝓐 𝓨 𝓓) : IdentAlg 𝓞 𝓐 𝓨 𝓓 where
  alg := A.alg
  stopSet := A.stopSet ∪ B.stopSet
  measurableSet_stopSet := A.measurableSet_stopSet.union B.measurableSet_stopSet
  output := Kernel.piecewise A.measurableSet_stopSet A.output B.output

variable (A B : IdentAlg 𝓞 𝓐 𝓨 𝓓)

/-- The sampling rule of `A.firstToStop B` is that of `A`. -/
@[simp]
lemma alg_firstToStop : (A.firstToStop B).alg = A.alg := (rfl)

/-- `A.firstToStop B` stops after a history if `A` or `B` stops. -/
@[simp]
lemma stopSet_firstToStop : (A.firstToStop B).stopSet = A.stopSet ∪ B.stopSet := (rfl)

/-- The output of `A.firstToStop B` is that of `A` if `A` stops. -/
@[simp]
lemma output_firstToStop_of_mem {h : Σ n, Hist 𝓞 𝓐 𝓨 n} (hA : h ∈ A.stopSet) :
    (A.firstToStop B).output h = A.output h := by
  classical
  exact (Kernel.piecewise_apply (hs := A.measurableSet_stopSet) h).trans (ite_eq_left hA)

/-- The output of `A.firstToStop B` is that of `B` if `A` does not stop. -/
@[simp]
lemma output_firstToStop_of_notMem {h : Σ n, Hist 𝓞 𝓐 𝓨 n} (hA : h ∉ A.stopSet) :
    (A.firstToStop B).output h = B.output h := by
  classical
  exact (Kernel.piecewise_apply (hs := A.measurableSet_stopSet) h).trans (ite_eq_right hA)

/-- The stopping time of `A.firstToStop B` is the minimum of those of `A` and `B`. -/
@[simp]
theorem stoppingTime_firstToStop :
    (A.firstToStop B).stoppingTime O X Y ω =
      min (A.stoppingTime O X Y ω) (B.stoppingTime O X Y ω) := by
  refine le_antisymm (le_min (stoppingTime_le_of_stopSet_subset (by simp))
    (stoppingTime_le_of_stopSet_subset (by simp))) ?_
  by_cases htop : (A.firstToStop B).stoppingTime O X Y ω = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
  rw [← hn]
  have hmem := (stoppingTime_eq_coe_iff.1 hn.symm).1
  rw [stopSet_firstToStop, Set.mem_union] at hmem
  rcases hmem with hA | hB
  · exact min_le_of_left_le (stoppingTime_le_of_mem_stopSet hA)
  · exact min_le_of_right_le (stoppingTime_le_of_mem_stopSet hB)

variable {A B}

/-- If `A` does not stop after `B`, the stopped history of `A.firstToStop B` is that of `A`. -/
lemma stoppedHist_firstToStop_of_le (h : A.stoppingTime O X Y ω ≤ B.stoppingTime O X Y ω) :
    (A.firstToStop B).stoppedHist O X Y ω = A.stoppedHist O X Y ω := by
  simp only [stoppedHist_def, stoppedValue, stoppingTime_firstToStop, min_eq_left h]

/-- If `B` does not stop after `A`, the stopped history of `A.firstToStop B` is that of `B`. -/
lemma stoppedHist_firstToStop_of_ge (h : B.stoppingTime O X Y ω ≤ A.stoppingTime O X Y ω) :
    (A.firstToStop B).stoppedHist O X Y ω = B.stoppedHist O X Y ω := by
  simp only [stoppedHist_def, stoppedValue, stoppingTime_firstToStop, min_eq_right h]

end FirstToStop

end Learning.IdentAlg

namespace LMLExplore.Identification

open Learning Learning.IdentAlg

variable {A B : IdentAlg 𝓞 𝓐 𝓨 𝓓} {env : Environment 𝓞 𝓐 𝓨}

/-- If `A` is `δ`-correct when it stops and `κ` sends every output of `A` that is not bad to a bad
output with probability at most `ε ≥ 0`, for a measurable set of bad outputs of `A.mapOutput κ`,
then `A.mapOutput κ` is `(δ + ε)`-correct when it stops. -/
theorem IsDeltaCorrectOnStop.mapOutput {env : Θ → Environment 𝓞 𝓐 𝓨} {bad : Θ → 𝓓 → Prop}
    {bad' : Θ → 𝓓' → Prop} {δ ε : ℝ} {κ : Kernel 𝓓 𝓓'} [IsMarkovKernel κ]
    (hA : IsDeltaCorrectOnStop A env bad δ) (hbad' : ∀ θ, MeasurableSet {d | bad' θ d})
    (hε : 0 ≤ ε) (h : ∀ θ d, ¬ bad θ d → (κ d).real {d' | bad' θ d'} ≤ ε) :
    IsDeltaCorrectOnStop (A.mapOutput κ) env bad' (δ + ε) := by
  refine isDeltaCorrectOnStop_iff.2 fun θ ↦ ?_
  rw [stopSet_mapOutput]
  have h1 := histOutputMeasure_mapOutput_le A κ (env θ) (B := {d | bad θ d}) (hbad' θ)
    (ε := ENNReal.ofReal ε) fun d hd ↦ by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (h θ d hd)
  simp only [Set.mem_ofPred_eq] at h1
  refine le_trans ?_ (add_le_add (isDeltaCorrectOnStop_iff.1 hA θ) (ENNReal.toReal_ofReal hε).le)
  exact ENNReal.toReal_le_add h1 (measure_ne_top _ _) ENNReal.ofReal_ne_top

/-- The expected stopping time of `A.firstToStop B` is at most those of `A` and `B`, if the sampling
rules are the same. -/
theorem expectedStoppingTime_firstToStop_le_min (h : B.alg = A.alg) :
    expectedStoppingTime (A.firstToStop B) env ≤
      min (expectedStoppingTime A env) (expectedStoppingTime B env) :=
  le_min
    (expectedStoppingTime_le_of_stopSet_subset (alg_firstToStop A B) (by simp))
    (expectedStoppingTime_le_of_stopSet_subset ((alg_firstToStop A B).trans h.symm) (by simp))

/-- `A.firstToStop B` stops almost surely if `A` does. -/
lemma StopsAS.firstToStop_left (hA : StopsAS A env) (B : IdentAlg 𝓞 𝓐 𝓨 𝓓) :
    StopsAS (A.firstToStop B) env :=
  hA.of_stopSet_subset (alg_firstToStop A B) (by simp)

/-- `A.firstToStop B` stops almost surely if `B` does and the sampling rules are the same. -/
lemma StopsAS.firstToStop_right (hB : StopsAS B env) (h : B.alg = A.alg) :
    StopsAS (A.firstToStop B) env :=
  hB.of_stopSet_subset ((alg_firstToStop A B).trans h.symm) (by simp)

/-- **The error of the first algorithm to stop**: if `A` and `B` have the same sampling rule, the
probability that `A.firstToStop B` stops with an output in the measurable set `s` is at most the sum
of those of `A` and `B`. -/
theorem histOutputMeasure_firstToStop_le (h : B.alg = A.alg) {s : Set 𝓓} (hs : MeasurableSet s) :
    histOutputMeasure (A.firstToStop B) env {p | p.1 ∈ (A.firstToStop B).stopSet ∧ p.2 ∈ s} ≤
      histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s} +
        histOutputMeasure B env {p | p.1 ∈ B.stopSet ∧ p.2 ∈ s} := by
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg env
  have hseqB : IsAlgEnvSeq IT.obs IT.action IT.feedback B.alg env (trajMeasure A.alg env) := by
    rw [h]
    exact hseq
  have hmA : Measurable fun ω ↦ A.stopSet.indicator (fun h ↦ A.output h s)
      (A.stoppedHist (IT.obs (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨)) IT.action IT.feedback ω) :=
    (A.measurable_indicator_output hs).comp
      (A.measurable_stoppedHist IT.measurable_obs IT.measurable_action IT.measurable_feedback)
  rw [histOutputMeasure_mem_stopSet_and_mem_eq_lintegral (A := A.firstToStop B)
      (by rwa [alg_firstToStop]) hs,
    histOutputMeasure_mem_stopSet_and_mem_eq_lintegral hseq hs,
    histOutputMeasure_mem_stopSet_and_mem_eq_lintegral hseqB hs,
    ← lintegral_add_left hmA]
  refine lintegral_mono fun ω ↦ ?_
  by_cases hτ : (A.firstToStop B).stoppingTime IT.obs IT.action IT.feedback ω = ⊤
  · rw [Set.indicator_of_notMem fun hmem ↦ stoppedHist_mem_stopSet_iff.1 hmem hτ]
    exact zero_le
  rw [Set.indicator_of_mem (stoppedHist_mem_stopSet_iff.2 hτ)]
  rw [stoppingTime_firstToStop] at hτ
  rcases le_or_gt (A.stoppingTime IT.obs IT.action IT.feedback ω)
    (B.stoppingTime IT.obs IT.action IT.feedback ω) with hle | hlt
  · rw [min_eq_left hle] at hτ
    have hmem := stoppedHist_mem_stopSet_iff.2 hτ
    rw [stoppedHist_firstToStop_of_le hle, output_firstToStop_of_mem _ _ hmem,
      Set.indicator_of_mem hmem]
    exact le_self_add
  · rw [stoppedHist_firstToStop_of_ge hlt.le,
      output_firstToStop_of_notMem _ _ (stoppedHist_notMem_stopSet_of_lt hlt),
      Set.indicator_of_mem (stoppedHist_mem_stopSet_iff.2 hlt.ne_top) (f := fun h ↦ B.output h s)]
    exact le_add_self

/-- **The first of two correct algorithms to stop is correct**: if `A` and `B` have the same
sampling rule, `A` is `δ₁`-correct when it stops and `B` is `δ₂`-correct when it stops, for a
measurable set of bad outputs, then `A.firstToStop B` is `(δ₁ + δ₂)`-correct when it stops. -/
theorem IsDeltaCorrectOnStop.firstToStop {env : Θ → Environment 𝓞 𝓐 𝓨} {bad : Θ → 𝓓 → Prop}
    {δ₁ δ₂ : ℝ} (hA : IsDeltaCorrectOnStop A env bad δ₁) (hB : IsDeltaCorrectOnStop B env bad δ₂)
    (h : B.alg = A.alg) (hbad : ∀ θ, MeasurableSet {d | bad θ d}) :
    IsDeltaCorrectOnStop (A.firstToStop B) env bad (δ₁ + δ₂) := by
  refine isDeltaCorrectOnStop_iff.2 fun θ ↦ le_trans ?_
    (add_le_add (isDeltaCorrectOnStop_iff.1 hA θ) (isDeltaCorrectOnStop_iff.1 hB θ))
  have h1 := histOutputMeasure_firstToStop_le (env := env θ) h (hbad θ)
  simp only [Set.mem_ofPred_eq] at h1
  exact ENNReal.toReal_le_add h1 (measure_ne_top _ _) (measure_ne_top _ _)

end LMLExplore.Identification
