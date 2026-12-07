/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.TransportationCost
public import LMLExplore.SequentialLearning.MixtureLikelihood
public import Statlib.EValues.EVariable
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.BipolarRate.Design.Algorithm
import LMLExplore.EValues.EVariable
import LMLExplore.Identification.Task.DesignRate.Basic
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.SequentialLearning.StoppedHistory

/-!
# Certificates for identification: validity, the converse, and mixture certificates

In a bandit identification task, a *certificate system* attaches to each answer `i` an e-process
`E^i` for the alternatives to `i`, the admissible models for which `i` is not a correct answer
[EVR26, Note 39]. An identification algorithm stops whenever it likes, recommends an answer `î`,
and reports the level `δ̂ = min(1, (J - 1) / E^î)` read off the e-process of its recommendation at
the stopped history, with `J` the number of answers.

Here the sampling rule `alg` is fixed, a process is a function of the history
`E : (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞` (its value after `n` rounds at the history `h` is
`E ⟨n, h⟩`), and `E` is an *e-process for the alternatives to `i` along `alg`* if it is measurable
and, at every stopping rule `S` (a measurable set of histories, the algorithm stopping at the
first history in `S`), its expectation on the event that the rule stops is at most `1` under the
law of the stopped history at every alternative to `i`: `E` is an e-variable
(`ProbabilityTheory.IsEVar`) for these laws, restricted to the event that the rule stops
(`LMLExplore.Identification.IdentTask.IsAltEProcess`).

* **Validity.** Whatever the stopping rule and the output rule, on every admissible model with a
  correct answer, the expectation of `E^î` on the event of stopping with a wrong answer is at most
  `J - 1`. Hence the probability of stopping with a wrong answer and a reported level at most `δ`
  is at most `δ`, for every `δ` at once, and the probability that some e-process of a wrong
  answer ever reaches `(J - 1) / δ` is at most `δ` (Ville's inequality). The level is valid
  post hoc: at every stopping time, for all levels simultaneously.
* **The converse in expectation.** No sampling rule makes an e-process grow faster than the
  pure exploration game allows: when the answer `i` has an alternative, at a stopping rule that
  stops almost surely at the model `θ`, `E_θ[log E] ≤ D(θ, ¬i) E_θ[τ]`, where `D(θ, ¬i)` is the
  value of the game of the answer `i`, at most `1 / T*(θ)` when `i` is correct. So, with at least
  two answers, the reported level satisfies `E_θ[log (1 / δ̂)] ≤ E_θ[τ] / T*(θ) + log 2 + 1` at an
  admissible model with the single correct answer `j`, which has an alternative:
  in expected logarithm, the level certified at the budget `T` is not smaller than
  `exp (-T / T*(θ))` up to a constant factor, the rate of fixed-confidence identification.
* **Certificates for exponential families.** When the arms of the alternatives to `i` have laws in
  exponential families, with vectors of natural parameters in a set `C`, the mixture likelihood
  under a prior over the maximum likelihood on `C` (`LMLExplore.mixLikRatio`) is an e-process for
  the alternatives to `i`, whatever the sampling rule.

## Main definitions

In the namespace `LMLExplore.Identification`:

* `IdentTask.IsAltEProcess task alg i E`: `E` is an e-process for the alternatives to `i` along
  the sampling rule `alg`.
* `IdentTask.IsCertificate task alg E`: `E` is a certificate system, each `E i` an e-process for
  the alternatives to `i` along `alg`.
* `certLevel E x i`: the level `min(1, (J - 1) / E i x)` reported with the answer `i` at the
  history `x`.

## Main statements

* `IdentTask.isAltEProcess_mixLikRatio`: [EVR26, Note 39, Theorem 4 (1)] when the laws of the arms
  at the alternatives to `i` lie in exponential families, with vectors of natural parameters in a
  set `C`, the mixture likelihood under a prior over the maximum likelihood on `C` is an e-process
  for the alternatives to `i` along every sampling rule.
* `IdentTask.IsAltEProcess.eintegral_log_le_answerValue_mul`: [EVR26, Note 39, Theorem 2] for an
  e-process `E` for the alternatives to an answer `i` that has an alternative, and an
  identification algorithm that stops almost surely at `θ`, `E_θ[log E] ≤ D(θ, ¬i) E_θ[τ]` at the
  stopped history.
* `IdentTask.IsCertificate.setLIntegral_histOutputMeasure_le`: [EVR26, Note 39, Theorem 1 (1)]
  the expectation of `E^î` on the event of stopping with a wrong answer is at most `J - 1`.
* `IdentTask.IsCertificate.histOutputMeasure_certLevel_le`: [EVR26, Note 39, Theorem 1 (2)] the
  probability of stopping with a wrong answer and a reported level at most `δ` is at most `δ`.
* `IdentTask.IsCertificate.measure_exists_le_le`: [EVR26, Note 39, Theorem 1 (3)] along every run
  of the sampling rule, the probability that the e-process of some wrong answer ever reaches
  `(J - 1) / δ` is at most `δ`.
* `IdentTask.IsCertificate.eintegral_log_inv_certLevel_le`: [EVR26, Note 39, Corollary 2.1] with
  at least two answers, at an admissible model with the single correct answer `j`, which has an
  alternative, at which the algorithm stops almost surely,
  `E_θ[log (1 / δ̂)] ≤ E_θ[τ] / T*(θ) + log 2 + 1`.

## Implementation notes

The e-processes are functions of the history, which the stopping rules of LML's `IdentAlg` see,
and their validity is asked at every stopping rule, on the event that it stops; this is the
validity at every stopping time with the value `0` where the time is infinite. The output rule of
the algorithm is a kernel, so the recommendation may be randomized given the history. The bound in
expectation holds at every stopping rule that stops almost surely, a fixed budget `T` being the
case `E_θ[τ] = T`; it is the Wald inequality with a design
(`Learning.IsAlgEnvSeq.eintegral_log_le_designRate_mul_lintegral`) for the alternatives to `i`,
with the rate of the designs at most the value of the game
(`LMLExplore.Identification.IdentTask.designRate_le_answerValue`). The models of [EVR26, Note 39]
have a single correct answer; here a model may have several, and validity concerns the answers
that are not correct.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents. Note 39, `results/39-certified-fixed-budget-identification.md`,
  Theorems 1 and 2, Corollary 2.1 and Theorem 4 (1).
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace LMLExplore.Identification

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}

namespace IdentTask

variable (task : IdentTask α Θ ℐ 𝓨) (alg : Algorithm Unit α 𝓨)

/-! ### E-processes for the alternatives -/

/-- `E` is an **e-process for the alternatives to the answer `i`** along the sampling rule `alg`:
`E` is a function of the history (its value after `n` rounds at the history `h` is `E ⟨n, h⟩`)
and an e-variable for the laws of the history stopped by a stopping rule `S` under the bandit of
an alternative `θ` to `i`, restricted to the event that `S` stops. -/
def IsAltEProcess (i : ℐ) (E : (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞) : Prop :=
  IsEVar E {P | ∃ θ ∈ task.alt i, ∃ S, MeasurableSet S ∧
    (stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S).restrict S = P}

variable {task alg} {i : ℐ} {E : (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞}

lemma isAltEProcess_iff : task.IsAltEProcess alg i E ↔ IsEVar E {P | ∃ θ ∈ task.alt i, ∃ S,
    MeasurableSet S ∧ (stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S).restrict S = P} :=
  Iff.rfl

lemma IsAltEProcess.measurable (hE : task.IsAltEProcess alg i E) : Measurable E :=
  (isAltEProcess_iff.1 hE).measurable

/-- An e-process for the alternatives to `i` is an e-variable for the law of the history stopped
by a stopping rule `S` under the bandit of an alternative `θ` to `i`, restricted to the event that
`S` stops. -/
lemma IsAltEProcess.isEVar_restrict (hE : task.IsAltEProcess alg i E) {θ : Θ}
    (hθ : θ ∈ task.alt i) {S : Set (Σ n, Hist Unit α 𝓨 n)} (hS : MeasurableSet S) :
    IsEVar E {(stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S).restrict S} := by
  refine (isAltEProcess_iff.1 hE).anti_set ?_
  exact Set.singleton_subset_iff.2 ⟨θ, hθ, S, hS, rfl⟩

/-- For an e-process for the alternatives to `i`, every stopping rule `S` and every alternative `θ`
to `i`, the expectation of `E` at the history stopped by `S`, on the event that `S` stops, is at
most `1` under the bandit of `θ`. -/
lemma IsAltEProcess.setLIntegral_le_one (hE : task.IsAltEProcess alg i E) {θ : Θ}
    (hθ : θ ∈ task.alt i) {S : Set (Σ n, Hist Unit α 𝓨 n)} (hS : MeasurableSet S) :
    ∫⁻ x in S, E x ∂stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S ≤ 1 :=
  (hE.isEVar_restrict hθ hS).lintegral_le_one (Set.mem_singleton _)

/-- The constant `1` is an e-process for the alternatives to every answer. -/
lemma isAltEProcess_one : task.IsAltEProcess alg i 1 := by
  refine isAltEProcess_iff.2 (isEVar_one ?_)
  rintro _ ⟨θ, -, S, -, rfl⟩
  rw [Measure.restrict_apply_univ]
  exact prob_le_one

/-- **Mixture likelihood over maximum likelihood is an e-process for the alternatives**
[EVR26, Note 39, Theorem 4 (1)]. Let the arm `a` of every alternative to `i` have its law in the
exponential family of `ρ a` and `T a`, with a vector of natural parameters in the set `C`, and let
`π` be a prior of mass at most `1` on the vectors of natural parameters whose coordinates are almost
surely natural parameters of the families. Then the mixture likelihood under `π` over the maximum
likelihood on `C` is an e-process for the alternatives to `i` along every sampling rule. -/
theorem isAltEProcess_mixLikRatio [Countable α] [MeasurableSingletonClass α]
    {ρ : α → Measure 𝓨} [∀ a, SFinite (ρ a)] {T : α → 𝓨 → ℝ} (hT : ∀ a, Measurable (T a))
    {C : Set (α → ℝ)}
    (hν : ∀ θ ∈ task.alt i, ∃ η ∈ C, ∀ a, task.ν θ a = (ρ a).expFamily (T a) (η a))
    {π : Measure (α → ℝ)} (hπ1 : π Set.univ ≤ 1)
    (hπ : ∀ᵐ φ ∂π, ∀ a, φ a ∈ integrableExpSet (T a) (ρ a)) :
    task.IsAltEProcess alg i (mixLikRatio ρ T π C) := by
  have : IsFiniteMeasure π := ⟨hπ1.trans_lt ENNReal.one_lt_top⟩
  refine isAltEProcess_iff.2 ⟨measurable_mixLikRatio hT π C, ?_⟩
  rintro _ ⟨θ, hθ, S, hS, rfl⟩
  obtain ⟨η, hηC, hνη⟩ := hν θ hθ
  exact (setLIntegral_stoppedHistMeasure_mixLikRatio_le hT hνη hηC hπ hS).trans hπ1

section ConverseInExpectation

variable [Fintype α] [MeasurableSingletonClass α] {𝓓 : Type*} {m𝓓 : MeasurableSpace 𝓓}
  {A : IdentAlg Unit α 𝓨 𝓓} {θ : Θ}

/-- **The converse in expectation** [EVR26, Note 39, Theorem 2]. Let `E` be an e-process for the
alternatives to the answer `i` along the sampling rule of the identification algorithm `A`,
suppose that `i` has an alternative and that `A` stops almost surely at the model `θ`. Then the
expected logarithm of `E` at the stopped history is at most `D(θ, ¬i) E_θ[τ]`, with `D(θ, ¬i)`
the value of the pure exploration game of the answer `i` at `θ`. For a correct answer `i` of `θ`,
`D(θ, ¬i) ≤ 1 / T*(θ)` (`IdentTask.answerValue_le_gameValue`). The expected logarithm is Statlib's
extended integral, and the product is in `EReal`, with `0 * ⊤ = 0`. -/
theorem IsAltEProcess.eintegral_log_le_answerValue_mul (hE : task.IsAltEProcess A.alg i E)
    (h_alt : (task.alt i).Nonempty) (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    ∫ᵉ x, ENNReal.log (E x)
        ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet ≤
      task.answerValue θ i * (expectedStoppingTime A (Environment.bandit (task.ν θ)) : EReal) := by
  have : Nonempty α := nonempty_of_isProbabilityMeasure (A.alg.policyZero ())
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg (Environment.bandit (task.ν θ))
  have hτ := hstop.ae_stoppingTime_ne_top hseq
  rw [IdentAlg.stoppingTime_def] at hτ
  have h := hseq.eintegral_log_le_designRate_mul_lintegral (Λ := task.ν '' task.alt i)
    (by rintro _ ⟨θ', -, rfl⟩; infer_instance) (h_alt.image _) A.measurableSet_stopSet
    hE.measurable (fun ν _ hν ↦ by
      obtain ⟨θ', hθ', rfl⟩ := hν
      exact hE.setLIntegral_le_one hθ' A.measurableSet_stopSet) hτ
  rw [(hseq.hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).eintegral_comp
    (f := fun x ↦ ENNReal.log (E x)) (ENNReal.measurable_log.comp hE.measurable).aemeasurable,
    Set.image_image] at h
  rw [expectedStoppingTime_def, IdentAlg.stoppingTime_def]
  exact h.trans (mul_le_mul_of_nonneg_right (task.designRate_le_answerValue θ i)
    (EReal.coe_ennreal_nonneg _))

/-- For an e-process `E` for the alternatives to `i`, `E_θ[log (1 + E)] ≤ D(θ, ¬i) E_θ[τ] + log 2`,
from the converse in expectation for the e-process `(1 + E) / 2`. -/
private lemma IsAltEProcess.eintegral_log_one_add_le (hE : task.IsAltEProcess A.alg i E)
    (h_alt : (task.alt i).Nonempty) (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    ∫ᵉ x, ENNReal.log (1 + E x)
        ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet ≤
      task.answerValue θ i * (expectedStoppingTime A (Environment.bandit (task.ν θ)) : EReal) +
        Real.log 2 := by
  -- `(1 + E) / 2` is an e-process for the alternatives to `i`, a convex combination of `1` and `E`
  have hF : task.IsAltEProcess A.alg i fun x ↦ (1 + E x) / 2 := by
    have h_eq : (fun x ↦ (1 + E x) / 2) = (2⁻¹ : ℝ≥0∞) • 1 + (2⁻¹ : ℝ≥0∞) • E := by
      ext x
      simp [ENNReal.div_eq_inv_mul, mul_add]
    rw [h_eq]
    exact convex_isEVar _ isAltEProcess_one hE zero_le zero_le ENNReal.inv_two_add_inv_two
  -- `E_θ[log (1 + E)] = E_θ[log ((1 + E) / 2)] + log 2`
  have h_eq : ∫ᵉ x, ENNReal.log (1 + E x)
      ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet =
      ∫ᵉ x, ENNReal.log (2 * ((1 + E x) / 2))
        ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet := by
    simp_rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have h2 : ENNReal.log 2 = Real.log 2 := by
    rw [← ENNReal.log_ofReal_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h_eq, eintegral_log_const_mul two_ne_zero ENNReal.ofNat_ne_top hF.measurable.aemeasurable, h2]
  gcongr
  exact hF.eintegral_log_le_answerValue_mul h_alt hstop

end ConverseInExpectation

/-! ### Certificate systems -/

variable (task alg) in
/-- A **certificate system** for the task along the sampling rule `alg` [EVR26, Note 39]: for
every answer `i`, `E i` is an e-process for the alternatives to `i` along `alg`. -/
def IsCertificate (E : ℐ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞) : Prop :=
  ∀ i, task.IsAltEProcess alg i (E i)

variable {E : ℐ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞} {θ : Θ}

lemma isCertificate_iff : task.IsCertificate alg E ↔ ∀ i, task.IsAltEProcess alg i (E i) :=
  Iff.rfl

/-- At an admissible model `θ`, the e-processes of a certificate system for answers that are not
correct for `θ` have, together, expectation at most their number on the event that a stopping rule
stops. -/
theorem IsCertificate.setLIntegral_sum_le (hE : task.IsCertificate alg E) (hθ : θ ∈ task.M)
    {s : Finset ℐ} (hs : ∀ i ∈ s, i ∉ task.correct θ) {S : Set (Σ n, Hist Unit α 𝓨 n)}
    (hS : MeasurableSet S) :
    ∫⁻ x in S, ∑ i ∈ s, E i x ∂stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S ≤ #s := by
  rw [lintegral_finsetSum s fun i _ ↦ (hE i).measurable]
  calc ∑ i ∈ s, ∫⁻ x in S, E i x ∂stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S
      ≤ ∑ _i ∈ s, (1 : ℝ≥0∞) :=
        sum_le_sum fun i hi ↦ (hE i).setLIntegral_le_one (task.mem_alt_iff.2 ⟨hθ, hs i hi⟩) hS
  _ = #s := by rw [sum_const, nsmul_one]

end IdentTask

/-! ### The reported level -/

variable [Fintype ℐ] {E : ℐ → (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞} {x : Σ n, Hist Unit α 𝓨 n} {i : ℐ}

variable (E) in
/-- The **level reported with the answer `i`** at the history `x` by the certificate system `E`
[EVR26, Note 39]: `min(1, (J - 1) / E i x)`, with `J` the number of answers. -/
noncomputable def certLevel (x : Σ n, Hist Unit α 𝓨 n) (i : ℐ) : ℝ≥0∞ :=
  min 1 (((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) / E i x)

variable (E) in
lemma certLevel_def (x : Σ n, Hist Unit α 𝓨 n) (i : ℐ) :
    certLevel E x i = min 1 (((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) / E i x) := (rfl)

lemma certLevel_le_one : certLevel E x i ≤ 1 := by
  rw [certLevel_def]
  exact min_le_left _ _

/-- The reported level is a measurable function of the history when the e-process of the answer
is. -/
lemma measurable_certLevel (hE : Measurable (E i)) : Measurable fun x ↦ certLevel E x i := by
  simp_rw [certLevel_def]
  exact measurable_const.min (measurable_const.div hE)

/-- For a level `δ ∈ (0, 1)`, the reported level is at most `δ` exactly when the e-process of the
answer is at least `(J - 1) / δ`, in the form `J - 1 ≤ δ E i x`. -/
lemma certLevel_le_iff {δ : ℝ≥0∞} (hδ0 : δ ≠ 0) (hδ1 : δ < 1) :
    certLevel E x i ≤ δ ↔ ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) ≤ δ * E i x := by
  rw [certLevel_def, min_le_iff, or_iff_right hδ1.not_ge,
    ENNReal.div_le_iff_le_mul (.inr hδ1.ne_top) (.inr hδ0)]

/-- If there are at least two answers, the inverse of the level reported with any answer is at
most `(1 + E j x) (1 + s)`, where `s` is the sum of the e-processes of the other answers divided
by `J - 1`. -/
private lemma inv_certLevel_le (hJ : 2 ≤ Fintype.card ℐ) [DecidableEq ℐ] (j : ℐ) :
    (certLevel E x i)⁻¹ ≤ (1 + E j x) *
      (1 + (∑ i' ∈ univ.erase j, E i' x) / ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)) := by
  set c : ℝ≥0∞ := ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)
  have hc1 : 1 ≤ c := Nat.one_le_cast.2 (by omega)
  have hc0 : c ≠ 0 := (zero_lt_one.trans_le hc1).ne'
  -- `(min 1 (c / e))⁻¹ = max 1 (e / c) ≤ 1 + e / c`
  have h_inv : (certLevel E x i)⁻¹ ≤ 1 + E i x / c := by
    rw [ENNReal.inv_le_iff_inv_le, certLevel_def]
    exact le_min (ENNReal.inv_le_one.2 le_self_add) ((ENNReal.inv_le_inv.2 le_add_self).trans_eq
      (ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inl hc0)))
  refine h_inv.trans ?_
  by_cases hij : i = j
  · subst hij
    calc 1 + E i x / c ≤ 1 + E i x := by
          gcongr
          exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hc1)
    _ ≤ (1 + E i x) * (1 + (∑ i' ∈ univ.erase i, E i' x) / c) :=
          le_mul_of_one_le_right' le_self_add
  · calc 1 + E i x / c ≤ 1 + (∑ i' ∈ univ.erase j, E i' x) / c := by
          gcongr
          exact single_le_sum (f := fun i' ↦ E i' x) (fun _ _ ↦ zero_le)
            (mem_erase.2 ⟨hij, mem_univ i⟩)
    _ ≤ (1 + E j x) * (1 + (∑ i' ∈ univ.erase j, E i' x) / c) :=
          le_mul_of_one_le_left' le_self_add

namespace IdentTask

/-- The answers that are not correct for a model with a correct answer are at most `J - 1`. -/
private lemma card_filter_notMem_correct_le {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}
    (hne : (task.correct θ).Nonempty) [DecidablePred (· ∉ task.correct θ)] :
    #{i | i ∉ task.correct θ} ≤ Fintype.card ℐ - 1 := by
  obtain ⟨j, hj⟩ := hne
  rw [← card_univ]
  exact Nat.le_sub_one_of_lt (card_lt_card (filter_ssubset.2 ⟨j, mem_univ j, not_not.2 hj⟩))

/-- If there is a single answer, it is correct for every model with a correct answer. -/
private lemma mem_correct_of_card_sub_one_eq_zero {task : IdentTask α Θ ℐ 𝓨} {θ : Θ}
    (hne : (task.correct θ).Nonempty) (hc : ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) = 0) (i : ℐ) :
    i ∈ task.correct θ := by
  obtain ⟨j, hj⟩ := hne
  have : Subsingleton ℐ := Fintype.card_le_one_iff_subsingleton.1 (by
    rw [Nat.cast_eq_zero] at hc
    omega)
  rwa [Subsingleton.elim i j]

variable {mℐ : MeasurableSpace ℐ} {task : IdentTask α Θ ℐ 𝓨} {A : IdentAlg Unit α 𝓨 ℐ} {θ : Θ}

/-- **The value of the certificate of a wrong answer** [EVR26, Note 39, Theorem 1 (1)]. Let `E`
be a certificate system along the sampling rule of the identification algorithm `A`, and let
`θ` be an admissible model with a correct answer. The expectation of the e-process `E^î` of the
output `î` at the stopped history, on the event that `A` stops with an answer that is not
correct for `θ`, is at most `J - 1`, with `J` the number of answers. -/
theorem IsCertificate.setLIntegral_histOutputMeasure_le (hE : task.IsCertificate A.alg E)
    (hθ : θ ∈ task.M) (hne : (task.correct θ).Nonempty) :
    ∫⁻ p in {p | p.1 ∈ A.stopSet ∧ p.2 ∉ task.correct θ}, E p.2 p.1
        ∂histOutputMeasure A (Environment.bandit (task.ν θ)) ≤
      ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) := by
  classical
  set s : Finset ℐ := {i | i ∉ task.correct θ}
  have hs (i : ℐ) (hi : i ∈ s) : i ∉ task.correct θ := (mem_filter.1 hi).2
  have hsum : Measurable fun x ↦ ∑ i ∈ s, E i x :=
    Finset.measurable_sum s fun i _ ↦ (hE i).measurable
  -- on the event, `E^î ≤ ∑ i ∈ s, E i`, a function of the stopped history
  calc ∫⁻ p in {p | p.1 ∈ A.stopSet ∧ p.2 ∉ task.correct θ}, E p.2 p.1
        ∂histOutputMeasure A (Environment.bandit (task.ν θ))
      ≤ ∫⁻ p in Prod.fst ⁻¹' A.stopSet, ∑ i ∈ s, E i p.1
        ∂histOutputMeasure A (Environment.bandit (task.ν θ)) := by
        refine (setLIntegral_mono (hsum.comp measurable_fst) fun p hp ↦ ?_).trans
          (lintegral_mono_set fun p hp ↦ hp.1)
        exact single_le_sum (f := fun i ↦ E i p.1) (fun _ _ ↦ zero_le) (mem_filter.2 ⟨mem_univ _,
          hp.2⟩)
  _ = ∫⁻ x in A.stopSet, ∑ i ∈ s, E i x
        ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet := by
        rw [← fst_histOutputMeasure, Measure.fst, setLIntegral_map A.measurableSet_stopSet hsum
          measurable_fst]
  _ ≤ #s := hE.setLIntegral_sum_le hθ hs A.measurableSet_stopSet
  _ ≤ ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (card_filter_notMem_correct_le hne)

/-- **Validity of the reported level** [EVR26, Note 39, Theorem 1 (2)]. Let `E` be a certificate
system along the sampling rule of the identification algorithm `A`, and let `θ` be an admissible
model with a correct answer. For every level `δ`, the probability that `A` stops with an answer
that is not correct for `θ` and reports a level at most `δ` is at most `δ`: the reported level is
valid for all levels at once. -/
theorem IsCertificate.histOutputMeasure_certLevel_le [MeasurableSingletonClass ℐ]
    (hE : task.IsCertificate A.alg E) (hθ : θ ∈ task.M) (hne : (task.correct θ).Nonempty)
    (δ : ℝ≥0∞) :
    histOutputMeasure A (Environment.bandit (task.ν θ))
      {p | p.1 ∈ A.stopSet ∧ p.2 ∉ task.correct θ ∧ certLevel E p.1 p.2 ≤ δ} ≤ δ := by
  set μ := histOutputMeasure A (Environment.bandit (task.ν θ))
  set c : ℝ≥0∞ := ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)
  set T : ℝ≥0∞ → Set ((Σ n, Hist Unit α 𝓨 n) × ℐ) := fun δ ↦
    {p | p.1 ∈ A.stopSet ∧ p.2 ∉ task.correct θ ∧ certLevel E p.1 p.2 ≤ δ}
  -- Markov's inequality for `δ ∈ (0, 1)`
  have hpos (δ : ℝ≥0∞) (hδ0 : δ ≠ 0) (hδ1 : δ < 1) : μ (T δ) ≤ δ := by
    rcases eq_or_ne c 0 with hc | hc
    · -- with a single answer, it is correct
      have hT : T δ = ∅ := Set.eq_empty_of_forall_notMem fun p hp ↦
        hp.2.1 (mem_correct_of_card_sub_one_eq_zero hne hc p.2)
      rw [hT, measure_empty]
      exact zero_le
    have hmeas : Measurable fun p : (Σ n, Hist Unit α 𝓨 n) × ℐ ↦ E p.2 p.1 :=
      measurable_from_prod_countable_left fun i ↦ (hE i).measurable
    set W : Set ((Σ n, Hist Unit α 𝓨 n) × ℐ) := {p | p.1 ∈ A.stopSet ∧ p.2 ∉ task.correct θ}
    -- on `T δ`, which is contained in `W`, the e-process of the output is at least `c / δ`
    calc μ (T δ) ≤ μ.restrict W {p | c / δ ≤ E p.2 p.1} :=
          (measure_mono (t := {p | c / δ ≤ E p.2 p.1} ∩ W) fun p (hp : p ∈ T δ) ↦
            ⟨ENNReal.div_le_of_le_mul' ((certLevel_le_iff hδ0 hδ1).1 hp.2.2), hp.1, hp.2.1⟩).trans
            (Measure.le_restrict_apply _ _)
    _ ≤ (∫⁻ p, E p.2 p.1 ∂μ.restrict W) / (c / δ) :=
          meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.div_pos hc hδ1.ne_top).ne'
            (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hδ0)
    _ ≤ c / (c / δ) := by
          gcongr
          exact hE.setLIntegral_histOutputMeasure_le hθ hne
    _ = δ := ENNReal.div_div_cancel hc (ENNReal.natCast_ne_top _)
  rcases eq_or_ne δ 0 with rfl | hδ0
  · -- the event at level `0` is contained in the events at all small positive levels
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : min (ε : ℝ≥0∞) 2⁻¹ ≠ 0 := (lt_min (ENNReal.coe_pos.2 hε) (by norm_num)).ne'
    calc μ (T 0) ≤ μ (T (min (ε : ℝ≥0∞) 2⁻¹)) :=
          measure_mono fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans zero_le⟩
    _ ≤ min (ε : ℝ≥0∞) 2⁻¹ := hpos _ hε' ((min_le_right _ _).trans_lt (by norm_num))
    _ ≤ 0 + ε := by rw [zero_add]; exact min_le_left _ _
  rcases lt_or_ge δ 1 with hδ1 | hδ1
  · exact hpos δ hδ0 hδ1
  · exact prob_le_one.trans hδ1

/-- **Ville's inequality for a certificate system** [EVR26, Note 39, Theorem 1 (3)]. Let `E` be a
certificate system along the sampling rule `alg`, and let `θ` be an admissible model with a
correct answer. Along every algorithm-environment sequence of `alg` against the bandit of `θ`, the
probability that the e-process of some answer that is not correct for `θ` reaches `(J - 1) / δ`
at some round is at most `δ`, for every `δ`. -/
theorem IsCertificate.measure_exists_le_le {alg : Algorithm Unit α 𝓨}
    (hE : task.IsCertificate alg E) (hθ : θ ∈ task.M) (hne : (task.correct θ).Nonempty)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O X Y alg (Environment.bandit (task.ν θ)) P) (δ : ℝ≥0∞) :
    P {ω | ∃ n, ∃ i ∉ task.correct θ,
      ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞) / δ ≤ E i ⟨n, history O X Y n ω⟩} ≤ δ := by
  classical
  set c : ℝ≥0∞ := ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)
  set s : Finset ℐ := {i | i ∉ task.correct θ}
  have hs (i : ℐ) (hi : i ∈ s) : i ∉ task.correct θ := (mem_filter.1 hi).2
  -- the stopping rule `S` of the histories at which an e-process of a wrong answer is large
  set S : Set (Σ n, Hist Unit α 𝓨 n) := {x | ∃ i ∉ task.correct θ, c / δ ≤ E i x}
  have hS_eq : S = ⋃ i ∈ s, {x | c / δ ≤ E i x} := by
    ext x
    simp [S, s]
  have hS : MeasurableSet S := by
    rw [hS_eq]
    exact Finset.measurableSet_biUnion s fun i _ ↦
      measurableSet_le measurable_const (hE i).measurable
  -- the event is that `S` stops
  have h_event : {ω | ∃ n, ∃ i ∉ task.correct θ, c / δ ≤ E i ⟨n, history O X Y n ω⟩} =
      {ω | hittingAfter (sigmaHistory O X Y) S 0 ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ← lt_top_iff_ne_top, hittingAfter_lt_top_iff, zero_le,
      true_and, sigmaHistory_apply, S]
  have h_law : P {ω | hittingAfter (sigmaHistory O X Y) S 0 ω ≠ ⊤} =
      stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S S := by
    rw [← setLIntegral_one, ← setLIntegral_one,
      ← h.setLIntegral_comp_stoppedValue_sigmaHistory hS measurable_const]
  rw [h_event, h_law]
  rcases eq_or_ne c 0 with hc | hc
  · -- with a single answer, it is correct
    have hS_empty : S = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨i, hi, _⟩ ↦
      hi (mem_correct_of_card_sub_one_eq_zero hne hc i)
    rw [hS_empty, measure_empty]
    exact zero_le
  have hc_top : c ≠ ⊤ := ENNReal.natCast_ne_top _
  -- the average `∑ i ∈ s, E i / c` of the e-processes of the wrong answers is an e-variable for
  -- the law of the history stopped by `S`, restricted to the event that `S` stops
  set ρ := (stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S).restrict S
  have hF : IsEVar (fun x ↦ ∑ i ∈ s, c⁻¹ * E i x) {ρ} := by
    refine isEVar_finsetSum_mul s
      (fun i hi ↦ (hE i).isEVar_restrict (task.mem_alt_iff.2 ⟨hθ, hs i hi⟩) hS) ?_
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by
      rw [one_mul]
      exact Nat.cast_le.2 (card_filter_notMem_correct_le hne))
  -- Markov's inequality: on `S`, the average is at least `1 / δ`
  calc stoppedHistMeasure alg (Environment.bandit (task.ν θ)) S S = ρ S :=
        (Measure.restrict_apply_self _ _).symm
  _ ≤ ρ {x | δ⁻¹ ≤ ∑ i ∈ s, c⁻¹ * E i x} := by
        refine measure_mono fun x ⟨i, hi, hix⟩ ↦ ?_
        calc δ⁻¹ = c⁻¹ * (c / δ) := by
              rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hc hc_top, one_mul]
        _ ≤ c⁻¹ * E i x := by gcongr
        _ ≤ ∑ i ∈ s, c⁻¹ * E i x := single_le_sum (f := fun i ↦ c⁻¹ * E i x)
              (fun _ _ ↦ zero_le) (mem_filter.2 ⟨mem_univ _, hi⟩)
  _ ≤ δ := hF.measure_inv_le_le (Set.mem_singleton ρ) δ

/-- At a model with the single correct answer `j` at which `A` stops almost surely, the sum of the
e-processes of the other answers, divided by `J - 1`, has expectation at most `1` at the stopped
history. -/
private lemma IsCertificate.lintegral_sum_erase_div_le_one [DecidableEq ℐ]
    (hE : task.IsCertificate A.alg E) (hθ : θ ∈ task.M) {j : ℐ} (hj : task.correct θ = {j})
    (hJ : 2 ≤ Fintype.card ℐ) (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    ∫⁻ x, (∑ i ∈ univ.erase j, E i x) / ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)
      ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet ≤ 1 := by
  have hwrong (i : ℐ) (hi : i ∈ univ.erase j) : i ∉ task.correct θ := by
    rw [hj, Set.mem_singleton_iff]
    exact (mem_erase.1 hi).1
  rw [← Measure.restrict_eq_self_of_ae_mem (stopsAS_iff.1 hstop)]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_sum _ fun i _ ↦ (hE i).measurable)]
  calc (∫⁻ x in A.stopSet, ∑ i ∈ univ.erase j, E i x
        ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet) *
        ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)⁻¹
      ≤ #(univ.erase j) * ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        gcongr
        exact hE.setLIntegral_sum_le hθ hwrong A.measurableSet_stopSet
  _ = 1 := by
        rw [card_erase_of_mem (mem_univ j), card_univ]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (by omega)) (ENNReal.natCast_ne_top _)

/-- **The reported level decays at most at the fixed-confidence rate** [EVR26, Note 39,
Corollary 2.1]. Let `E` be a certificate system along the sampling rule of the identification
algorithm `A`, with at least two answers, and let `θ` be an admissible model with the single
correct answer `j`, which has an alternative, at which `A` stops almost surely. Then the expected
logarithm of the inverse of the reported level is at most `E_θ[τ] / T*(θ) + log 2 + 1`. For a
fixed budget `T`, `E_θ[τ] = T`: in expected logarithm, the certified level is not smaller than
`exp (-T / T*(θ))` up to a constant factor. The expected logarithm is Statlib's extended
integral, and the product is in `EReal`, with `0 * ⊤ = 0`. -/
theorem IsCertificate.eintegral_log_inv_certLevel_le [Fintype α] [MeasurableSingletonClass α]
    (hE : task.IsCertificate A.alg E) (hθ : θ ∈ task.M) {j : ℐ} (hj : task.correct θ = {j})
    (h_alt : (task.alt j).Nonempty) (hJ : 2 ≤ Fintype.card ℐ)
    (hstop : StopsAS A (Environment.bandit (task.ν θ))) :
    ∫ᵉ p, ENNReal.log (certLevel E p.1 p.2)⁻¹ ∂histOutputMeasure A (Environment.bandit (task.ν θ)) ≤
      ((task.charTime θ)⁻¹ : ℝ≥0∞) *
        (expectedStoppingTime A (Environment.bandit (task.ν θ)) : EReal) + Real.log 2 + 1 := by
  classical
  set μ := stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet
  set c : ℝ≥0∞ := ((Fintype.card ℐ - 1 : ℕ) : ℝ≥0∞)
  -- the sum `s` of the e-processes of the wrong answers, divided by `J - 1`
  set s : (Σ n, Hist Unit α 𝓨 n) → ℝ≥0∞ := fun x ↦ (∑ i ∈ univ.erase j, E i x) / c
  have hs_meas : Measurable s :=
    (Finset.measurable_sum _ fun i _ ↦ (hE i).measurable).div_const c
  have hs : ∫⁻ x, s x ∂μ ≤ 1 := hE.lintegral_sum_erase_div_le_one hθ hj hJ hstop
  -- Step 1: `log (1 / δ̂) ≤ log (1 + E j) + s`, a function of the stopped history
  have h_pt (p : (Σ n, Hist Unit α 𝓨 n) × ℐ) :
      ENNReal.log (certLevel E p.1 p.2)⁻¹ ≤ ENNReal.log (1 + E j p.1) + s p.1 :=
    calc ENNReal.log (certLevel E p.1 p.2)⁻¹ ≤ ENNReal.log ((1 + E j p.1) * (1 + s p.1)) :=
          ENNReal.log_le_log (inv_certLevel_le hJ j)
    _ = ENNReal.log (1 + E j p.1) + ENNReal.log (1 + s p.1) := ENNReal.log_mul_add
    _ ≤ ENNReal.log (1 + E j p.1) + s p.1 := add_le_add_right (ENNReal.log_one_add_le _) _
  have hlog_meas : Measurable fun x ↦ ENNReal.log (1 + E j x) :=
    ENNReal.measurable_log.comp (measurable_const.add (hE j).measurable)
  -- Step 2: the converse in expectation for the e-process `(1 + E j) / 2`
  have hlog_F := (hE j).eintegral_log_one_add_le h_alt hstop
  -- Step 3: combine
  calc ∫ᵉ p, ENNReal.log (certLevel E p.1 p.2)⁻¹
        ∂histOutputMeasure A (Environment.bandit (task.ν θ))
      ≤ ∫ᵉ p, (ENNReal.log (1 + E j p.1) + s p.1)
        ∂histOutputMeasure A (Environment.bandit (task.ν θ)) := eintegral_mono h_pt
  _ = ∫ᵉ x, (ENNReal.log (1 + E j x) + s x) ∂μ := by
        have hfst : (histOutputMeasure A (Environment.bandit (task.ν θ))).fst = μ :=
          fst_histOutputMeasure
        rw [← hfst, Measure.fst]
        exact (eintegral_map (f := fun x ↦ ENNReal.log (1 + E j x) + s x)
          (hlog_meas.add (measurable_coe_ennreal_ereal.comp hs_meas)) measurable_fst).symm
  _ = ∫ᵉ x, ENNReal.log (1 + E j x) ∂μ + ∫ᵉ x, (s x : EReal) ∂μ :=
        eintegral_add_of_nonneg hlog_meas.aemeasurable
          (fun x ↦ ENNReal.zero_le_log_iff.2 le_self_add) fun x ↦ EReal.coe_ennreal_nonneg _
  _ ≤ task.answerValue θ j * (expectedStoppingTime A (Environment.bandit (task.ν θ)) : EReal) +
        Real.log 2 + 1 := by
        gcongr
        rw [eintegral_coe_ennreal, ← EReal.coe_ennreal_one]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hs
  _ = ((task.charTime θ)⁻¹ : ℝ≥0∞) *
        (expectedStoppingTime A (Environment.bandit (task.ν θ)) : EReal) + Real.log 2 + 1 := by
        rw [charTime_def, inv_inv, gameValue_eq_answerValue _ hj]

end IdentTask

end LMLExplore.Identification
