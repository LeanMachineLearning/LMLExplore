/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Certificate
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import LMLExplore.SequentialLearning.StoppedHistory

/-!
# Stopping when an evidence is large

Let `E i ⟨n, h⟩ ∈ [0, ∞]` be an *evidence* for the answer `i` of an identification task after `n`
rounds with history `h`, a measurable function of the history that is large when the data rule out
the alternatives to `i`. The *evidence stopping rule* with threshold `c` runs any sampling rule,
stops as soon as the evidence for some answer is at least `c`, and then answers the `i` with the
largest evidence. The set of answers is finite. In contrast with the generalized likelihood ratio
rules (`LMLExplore/Identification/GLR.lean`), whose thresholds may depend on the history, the
threshold is constant, and the error probability is bounded with Ville's inequality.

If the rule stops with an answer that is not correct for the model `θ`, then the evidence for an
answer that is not correct for `θ` has reached `c`. The rule is `δ`-correct when it stops, whatever
the sampling rule, in the following two cases.

* The evidences for all the answers that are not correct for `θ` are at most one process `R θ`, a
  function of the history with expectation at most `1` at every stopping time under `θ`, and
  `c = 1 / δ`. This is the case, for arms in exponential families, when the evidence for `i` is the
  mixture of the likelihoods under a prior over the largest likelihood of an alternative to `i`
  (`LMLExplore.mixLikelihoodRatio`): it is at most the mixture of the likelihood ratios against
  `θ`, whatever the answer `i`.
* The evidences are a certificate system (`LMLExplore.Identification.IdentTask.IsCertificate`): the
  evidence for `i` is an e-process for the alternatives to `i`. Then there may be no process `R θ`,
  and `c = (J - 1) / δ` for `J` answers, by a union bound.

## Main definitions

* `LMLExplore.Identification.evidenceAlg alg E hE c`: the evidence stopping rule with sampling rule
  `alg`, evidences `E` and threshold `c`.

## Main statements

In the namespace `LMLExplore.Identification`:

* `stoppingTime_evidenceAlg_le`: the rule has stopped after `n` rounds if some evidence is then at
  least the threshold.
* `measureReal_histOutputMeasure_evidenceAlg_le`: for every sampling rule and every environment, the
  probability that the rule stops with an answer outside a measurable set `s` is at most the
  probability that the evidence for some answer outside `s` ever reaches the threshold.
* `IdentTask.isDeltaCorrectOnStop_evidenceAlg`: the rule with threshold `1 / δ` is `δ`-correct when
  the evidences are at most a process `R θ` as above, for measurable sets of correct answers.
* `IdentTask.IsCertificate.isDeltaCorrectOnStop_evidenceAlg`: the rule with threshold `(J - 1) / δ`
  is `δ`-correct for a certificate system, when moreover every admissible model has a correct
  answer.
* `IdentTask.isDeltaCorrectOnStop_evidenceAlg_mixLikelihoodRatio`: the rule with threshold `1 / δ`
  is `δ`-correct for the mixtures of likelihood ratios, for countably many arms in exponential
  families with measurable statistics in second-countable spaces and s-finite reference measures,
  measurable sets of correct answers, and an s-finite prior of mass at most `1` whose coordinates
  are almost surely natural parameters of the families.

## Implementation notes

The vector of natural parameters is any function of the model: the models may be the vectors
themselves, or parametrize a set of vectors, as in structured bandits. The families are not asked to
be regular or minimal.

The definition is adapted from `EValuesResearch/Results/SecondOrderIdentification/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and the correctness of the mixtures from
`EValuesResearch/Results/SecondOrderIdentification/ExpFamilyEvidence.lean` in the same project,
which treats regular minimal families with the vectors of natural parameters as models.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*, Section 8, and Note 39, Theorem 1 (3).
-/

public section

open MeasureTheory ProbabilityTheory Learning TauCeti

open scoped ENNReal

namespace LMLExplore.Identification

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}

/-- The set of the histories of `n` rounds at which one of countably many measurable evidences is at
least `c` is measurable. -/
lemma measurableSet_setOf_exists_le_evidence [Countable ℐ]
    {E : ℐ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) (c : ℝ≥0∞) (n : ℕ) :
    MeasurableSet {h : Hist Unit α 𝓨 n | ∃ i, c ≤ E i ⟨n, h⟩} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦
    measurableSet_le measurable_const ((hE i).comp (measurable_sigmaMk n))

variable [MeasurableSpace ℐ] [Fintype ℐ] [Nonempty ℐ]

/-- The answer with the largest evidence after `n` rounds is a measurable function of the history,
for finitely many measurable evidences. -/
lemma measurable_argmax_evidence {E : ℐ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞}
    (hE : ∀ i, Measurable (E i)) (n : ℕ) :
    Measurable fun h : Hist Unit α 𝓨 n ↦ argmax fun i ↦ E i ⟨n, h⟩ :=
  measurable_argmax.comp (Measurable.of_eval fun i ↦ (hE i).comp (measurable_sigmaMk n))

section Definition

variable (alg : Algorithm Unit α 𝓨) (E : ℐ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞)
  (hE : ∀ i, Measurable (E i)) (c : ℝ≥0∞)

/-- The *evidence stopping rule* with sampling rule `alg`, evidences `E` and threshold `c`: after
`n` rounds with history `h`, it stops if the evidence `E i ⟨n, h⟩` for some answer `i` is at least
`c`, and then answers the `i` with the largest evidence (ties broken by LML's `argmax`). -/
noncomputable def evidenceAlg : IdentAlg Unit α 𝓨 ℐ :=
  ofStop alg (fun n h ↦ ∃ i, c ≤ E i ⟨n, h⟩) (measurableSet_setOf_exists_le_evidence hE c)
    fun n ↦ Kernel.deterministic _ (measurable_argmax_evidence hE n)

lemma evidenceAlg_def : evidenceAlg alg E hE c = ofStop alg (fun n h ↦ ∃ i, c ≤ E i ⟨n, h⟩)
    (measurableSet_setOf_exists_le_evidence hE c)
    (fun n ↦ Kernel.deterministic _ (measurable_argmax_evidence hE n)) := (rfl)

@[simp]
lemma alg_evidenceAlg : (evidenceAlg alg E hE c).alg = alg := by
  rw [evidenceAlg_def, alg_ofStop]

@[simp]
lemma mem_stopSet_evidenceAlg {x : Σ n, Hist Unit α 𝓨 n} :
    x ∈ (evidenceAlg alg E hE c).stopSet ↔ ∃ i, c ≤ E i x := by
  rw [evidenceAlg_def, mem_stopSet_ofStop]

@[simp]
lemma output_evidenceAlg (x : Σ n, Hist Unit α 𝓨 n) :
    (evidenceAlg alg E hE c).output x = Measure.dirac (argmax fun i ↦ E i x) := by
  rw [evidenceAlg_def, output_ofStop, Kernel.sigma_apply, Kernel.deterministic_apply]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- The evidence stopping rule has stopped after `n` rounds if some evidence is then at least the
threshold. -/
lemma stoppingTime_evidenceAlg_le {n : ℕ} {ω : Ω} {i : ℐ} (hn : c ≤ E i ⟨n, history O X Y n ω⟩) :
    (evidenceAlg alg E hE c).stoppingTime O X Y ω ≤ n :=
  IdentAlg.stoppingTime_le_of_mem_stopSet ((mem_stopSet_evidenceAlg alg E hE c).2 ⟨i, hn⟩)

/-- **Error probability of the evidence stopping rule**, for every sampling rule. The probability
that it stops with an answer outside a measurable set `s` is at most the probability that the
evidence for some answer outside `s` ever reaches the threshold. -/
theorem measureReal_histOutputMeasure_evidenceAlg_le {env : Environment Unit α 𝓨}
    (hseq : IsAlgEnvSeq O X Y alg env P) {s : Set ℐ} (hs : MeasurableSet s) :
    (histOutputMeasure (evidenceAlg alg E hE c) env).real
        {p | p.1 ∈ (evidenceAlg alg E hE c).stopSet ∧ p.2 ∉ s} ≤
      P.real {ω | ∃ n, ∃ i ∉ s, c ≤ E i ⟨n, history O X Y n ω⟩} := by
  rw [evidenceAlg_def]
  refine (measureReal_histOutputMeasure_ofStop_deterministic_le hseq hs).trans
    (measureReal_mono fun ω ⟨n, ⟨i, hi⟩, hn⟩ ↦ ⟨n, _, hn, hi.trans ?_⟩)
  exact isMaxOn_univ_iff.1 (isMaxOn_argmax fun i ↦ E i ⟨n, history O X Y n ω⟩) i

end Definition

namespace IdentTask

variable {task : IdentTask α Θ ℐ 𝓨} {alg : Algorithm Unit α 𝓨}
  {E : ℐ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞} {δ : ℝ}

/-- **Stopping when an evidence reaches `1 / δ` is `δ`-correct.** Suppose that, for every admissible
model `θ`, the evidences for all the answers that are not correct for `θ` are at most one measurable
function `R θ` of the history, whose expectation at the history stopped by any rule `S`, on the
event that `S` stops, is at most `1` under `θ`. Then the evidence stopping rule with threshold
`1 / δ` is `δ`-correct when it stops. -/
theorem isDeltaCorrectOnStop_evidenceAlg (hE : ∀ i, Measurable (E i))
    (hc : ∀ θ ∈ task.M, MeasurableSet (task.correct θ)) {R : Θ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞}
    (hR : ∀ θ ∈ task.M, Measurable (R θ))
    (hR1 : ∀ θ ∈ task.M, ∀ S : Set (Σ n, Hist Unit α 𝓨 n), MeasurableSet S →
      ∫⁻ x in S, R θ x ∂stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S ≤ 1)
    (hER : ∀ θ ∈ task.M, ∀ i ∉ task.correct θ, ∀ x, E i x ≤ R θ x) (hδ : 0 ≤ δ) :
    task.IsDeltaCorrectOnStop (evidenceAlg alg E hE (ENNReal.ofReal δ)⁻¹) δ := by
  refine isDeltaCorrectOnStop_iff.2 fun θ hθ ↦ ?_
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (task.ν θ))
  refine (measureReal_histOutputMeasure_evidenceAlg_le alg E hE _ hseq (hc θ hθ)).trans
    (ENNReal.toReal_le_of_le_ofReal hδ ((measure_mono ?_).trans
      (hseq.measure_exists_inv_le_le (hR θ hθ) (hR1 θ hθ _
        (measurableSet_le measurable_const (hR θ hθ))))))
  rintro ω ⟨n, i, hi, hn⟩
  exact ⟨n, hn.trans (hER θ hθ i hi _)⟩

/-- **Stopping when an e-process of a certificate system reaches `(J - 1) / δ` is `δ`-correct**
[EVR26, Note 39, Theorem 1 (3)], for a task with `J` answers in which every admissible model has a
correct answer. The e-processes of the answers that are not correct for a model need not be bounded
by a single e-process, as they are in `isDeltaCorrectOnStop_evidenceAlg`, at the price of the factor
`J - 1`. -/
theorem IsCertificate.isDeltaCorrectOnStop_evidenceAlg (hE : task.IsCertificate alg E)
    (hc : ∀ θ ∈ task.M, MeasurableSet (task.correct θ))
    (hne : ∀ θ ∈ task.M, (task.correct θ).Nonempty) (hδ : 0 ≤ δ) :
    task.IsDeltaCorrectOnStop (evidenceAlg alg E (fun i ↦ (isCertificate_iff.1 hE i).measurable)
      (((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) / ENNReal.ofReal δ)) δ := by
  refine isDeltaCorrectOnStop_iff.2 fun θ hθ ↦ ?_
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (task.ν θ))
  exact (measureReal_histOutputMeasure_evidenceAlg_le alg E _ _ hseq (hc θ hθ)).trans
    (ENNReal.toReal_le_of_le_ofReal hδ (hE.measure_exists_le_le hθ (hne θ hθ) hseq _))

/-- **Stopping when a mixture of likelihood ratios reaches `1 / δ` is `δ`-correct**
[EVR26, Note 67, a step of the proof of Theorem 10], with every sampling rule. Let the arms of the
admissible models have their laws in exponential families, with the vector `η θ` of natural
parameters at the model `θ`, and let `π` be a prior of mass at most `1` on the vectors of natural
parameters whose coordinates are almost surely natural parameters of the families. Take for the
evidence for the answer `i` the mixture likelihood under `π` over the maximum likelihood on a set
`C i` that contains the vectors `η θ` of the alternatives `θ` to `i`. Then the evidence stopping
rule with threshold `1 / δ` is `δ`-correct when it stops. -/
theorem isDeltaCorrectOnStop_evidenceAlg_mixLikelihoodRatio [Countable α]
    [MeasurableSingletonClass α] {F : α → Type*} [∀ a, NormedAddCommGroup (F a)]
    [∀ a, InnerProductSpace ℝ (F a)] [∀ a, MeasurableSpace (F a)] [∀ a, OpensMeasurableSpace (F a)]
    [∀ a, SecondCountableTopology (F a)] {ρ : α → Measure 𝓨} [∀ a, SFinite (ρ a)]
    {T : (a : α) → 𝓨 → F a} (hT : ∀ a, Measurable (T a)) {η : Θ → (a : α) → F a}
    (hν : ∀ θ ∈ task.M, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hc : ∀ θ ∈ task.M, MeasurableSet (task.correct θ)) {C : ℐ → Set ((a : α) → F a)}
    (hC : ∀ i, ∀ θ ∈ task.alt i, η θ ∈ C i) {π : Measure ((a : α) → F a)} [SFinite π]
    (hπ1 : π Set.univ ≤ 1) (hπ : ∀ᵐ φ ∂π, ∀ a, φ a ∈ naturalParameterSpace (ρ a) (T a))
    (alg : Algorithm Unit α 𝓨) {δ : ℝ} (hδ : 0 ≤ δ) :
    task.IsDeltaCorrectOnStop (evidenceAlg alg (fun i ↦ mixLikelihoodRatio ρ T π (C i))
      (fun i ↦ measurable_mixLikelihoodRatio hT π (C i)) (ENNReal.ofReal δ)⁻¹) δ :=
  isDeltaCorrectOnStop_evidenceAlg _ hc (R := fun θ ↦ mixLikelihoodRatio ρ T π {η θ})
    (fun _ _ ↦ measurable_mixLikelihoodRatio hT π _)
    (fun _ hθ _ hS ↦ (setLIntegral_stoppedHistMeasure_mixLikelihoodRatio_le hT (hν _ hθ)
      (Set.mem_singleton _) hπ hS).trans hπ1)
    (fun _ hθ i hi x ↦ mixLikelihoodRatio_anti
      (Set.singleton_subset_iff.2 (hC i _ (task.mem_alt_iff.2 ⟨hθ, hi⟩))) x) hδ

end IdentTask

end LMLExplore.Identification
