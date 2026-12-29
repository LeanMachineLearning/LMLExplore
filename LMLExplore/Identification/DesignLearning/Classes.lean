/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Identification.Task.Expert.Basic
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable
import LMLExplore.Identification.DesignLearning.Guarantees
import LMLExplore.Identification.DesignRateLowerBound
import LMLExplore.Identification.Task.Expert.Countable
import LMLExplore.Identification.Task.Expert.Dominated
import LMLExplore.Identification.Task.Expert.OfAlgorithm
import LMLExplore.Identification.Task.Expert.Separable

/-!
# The classes of models on which one family of algorithms attains `D*`

For an identification task, write `D*(θ, ¬i)` for the rate of the designs of the laws of the arms
at the model `θ` against the laws of the arms at the alternatives to the answer `i`
(`ProbabilityTheory.designRate`). Throughout, there are finitely many arms, the answers have
measurable singletons, and `D*` is attained, or bounds the expected stopping times, at admissible
models `θ` with a single correct answer `i`, for that answer: there `D*` is `D*(θ, ¬i)`.

For a sequence of experts, the algorithm that learns the design
(`LMLExplore.Identification.designLearning`), with integer bounds of the experts and weights of the
answers of sum at most `1` chosen once and for all, positive for the answers of the experts, is
`δ`-correct when it stops for every `δ ≥ 0`, and attains `D*` at every admissible model with a
single correct answer at which the experts determine `D*` [DS26, Theorem 6.10]:
`E_θ[τ_δ] / log (1/δ) → 1 / D*` as `δ → 0`, and it stops almost surely for every `δ > 0` if
`D* > 0`.

For a task with at least one arm and one answer, the known sequences of experts give families of
algorithms, each with one sampling rule and `δ`-correct when they stop for every `δ ≥ 0`, that
attain `D*` at the admissible models with a single correct answer of the following sets:

* a set of models such that, for every arm, the laws of the arm at these models form a set separable
  in total variation (`MeasureTheory.IsTVSeparable`), on any observation space, with the experts of
  `IdentTask.exists_isExpert_determinesDesignRate_of_isTVSeparable`;
* the models `θ` with `task.ν θ a ≪ ρ a` for every arm `a`, for s-finite measures `ρ a` on a
  countably generated observation space [DS26, Corollary 6.12, Theorem 6.10 (2)];
* a countable set of models, on any observation space [EVR26, Note 55, Section 2].

For the first two sets, the task is assumed to have countably many answers, since the experts of one
sequence only have countably many. The second and the third are then cases of the first. No family
of algorithms `δ`-correct when they stop does better: for a task with at least one arm, at every
admissible model `θ` with a single correct answer, `1 / D*` is the smallest
`limsup_{δ → 0} E_θ[τ_δ] / log (1/δ)` of such a family [EVR26, Note 55, Section 2].

Conversely, for a task with countably many answers, let `M'` be a set of admissible models and `A δ`
algorithms, `δ`-correct when they stop for every small `δ > 0`, such that at every model of `M'`
with a single correct answer, `E_θ[τ_δ]` is asymptotically at most `log (1/δ) / D*`. Then some
sequence of experts determines `D*` at these models
(`IdentTask.exists_isExpert_determinesDesignRate_of_isDeltaCorrectOnStop`). So for every set `M'` of
admissible models, some algorithms `δ`-correct when they stop for every `δ ∈ (0, 1/2)` have an
expected stopping time asymptotically at most `log (1/δ) / D*` at the models of `M'` with a single
correct answer, if and only if some sequence of experts determines `D*` at these models
[DS26, Theorem 6.17].

## Main definitions

* `LMLExplore.Identification.IdentTask.AttainsDesignRate`: a family of algorithms attains `D*` at a
  model for an answer.

## Main statements

In the namespace `LMLExplore.Identification.IdentTask`:

* `exists_identAlg_attainsDesignRate`: for every sequence of experts, one family of algorithms,
  `δ`-correct when they stop for every `δ ≥ 0`, attains `D*` at every admissible model with a single
  correct answer at which the experts determine it.
* `exists_identAlg_attainsDesignRate_of_isTVSeparable`: for a task with at least one arm and a
  nonempty countable set of answers and a set `M'` of models such that, for every arm, the laws of
  the arm at the models of `M'` form a set separable in total variation, one family of algorithms,
  `δ`-correct when they stop for every `δ ≥ 0`, attains `D*` at every admissible model of `M'` with
  a single correct answer.
* `exists_identAlg_attainsDesignRate_of_absolutelyContinuous`: the same for the models `θ` with
  `task.ν θ a ≪ ρ a` for every arm `a`, for s-finite measures `ρ a` on a countably generated
  observation space.
* `exists_identAlg_attainsDesignRate_of_countable`: for a task with at least one arm and one answer,
  countable or not, the same at `θ` for `i`, for the pairs `(θ, i)` of a countable set with `θ`
  admissible and `i` its single correct answer.
* `isLeast_limsup_expectedStoppingTime_div_log`: for a task with at least one arm, `1 / D*` is the
  smallest `limsup_{δ → 0} E_θ[τ_δ] / log (1/δ)` of a family of algorithms `δ`-correct when they
  stop for every `δ ∈ (0, 1)`.
* `exists_isExpert_determinesDesignRate_iff_exists_identAlg`: for a task with countably many answers
  and a set `M'` of admissible models, some sequence of experts determines `D*` at every model of
  `M'` with a single correct answer if and only if, for some algorithms `δ`-correct when they stop
  for every `δ ∈ (0, 1/2)`, the expected stopping time is asymptotically at most `log (1/δ) / D*` at
  every such model.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearning.lean` and
`EValuesResearch/Results/DesignLearningCorollaries.lean` (commit `ac37ef5`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 49, *Learning the design*, Theorem 3, and Note 55, *Classes that are
  not dominated: attaining the rate and `D*` with one procedure*, Section 2, Lemma 6, Theorems 5
  and 7.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter LMLExplore.Identification.DesignLearning
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification.IdentTask

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨}
  [MeasurableSpace ℐ] (task : IdentTask α Θ ℐ 𝓨)

/-- The identification algorithms `A δ` *attain `D*` at the model `θ` for the answer `i`*, where
`D*` is the rate of the designs of the laws of the arms at `θ` against the laws of the arms at the
alternatives to `i`: `E_θ[τ_δ] / log (1/δ) → 1 / D*` as `δ → 0⁺`, in `ℝ≥0∞` with `1/∞ = 0` and
`1/0 = ∞`, and if `D* > 0`, `A δ` stops almost surely at `θ` for every `δ > 0`. -/
structure AttainsDesignRate (A : ℝ → IdentAlg Unit α 𝓨 ℐ) (θ : Θ) (i : ℐ) : Prop where
  /-- If `D* > 0`, the algorithms stop almost surely. -/
  stopsAS : 0 < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) →
    ∀ δ, 0 < δ → StopsAS (A δ) (Environment.bandit (task.ν θ))
  /-- The expected stopping times satisfy `E_θ[τ_δ] / log (1/δ) → 1 / D*` as `δ → 0⁺`. -/
  tendsto : Tendsto (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
      ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0)
    (𝓝 (designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹)

variable {task} in
/-- If the algorithms `A δ` attain `D*` at `θ` for `i`, then for every `c > 1 / D*`,
`E_θ[τ_δ] ≤ c log (1/δ)` for all small enough `δ > 0`. -/
lemma AttainsDesignRate.eventually_expectedStoppingTime_le {A : ℝ → IdentAlg Unit α 𝓨 ℐ} {θ : Θ}
    {i : ℐ} (hA : task.AttainsDesignRate A θ i) {c : ℝ≥0}
    (hc : (designRate (fun a ↦ task.ν θ a)
      ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹ < c) :
    ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) ≤
      c * ENNReal.ofReal (Real.log (1 / δ)) := by
  filter_upwards [hA.tendsto.eventually_lt_const hc, Ioo_mem_nhdsGT one_pos] with δ hδc hδ
  have hL : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top).1 hδc.le

variable [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ]

/-- **One family of algorithms attains `D*` wherever a sequence of experts determines it**
[DS26, Theorem 6.10]. For every sequence of experts of an identification task, there are one
sampling rule `alg` and identification algorithms `A δ` with that sampling rule, `δ`-correct when
they stop for every `δ ≥ 0`, which attain `D*` at every admissible model with a single correct
answer, for that answer, if the experts determine `D*` there. The answers form any measurable space
with measurable singletons, countable or not. -/
theorem exists_identAlg_attainsDesignRate {j : ℕ → ℐ} {S : ℕ → α → ℕ}
    {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ} (hj : ∀ e, task.IsExpert (j e) (S e) (g e)) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ θ ∈ task.M, ∀ i, task.correct θ = {i} → task.DeterminesDesignRate j S g θ i →
        task.AttainsDesignRate A θ i := by
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 (hj 0).shape_ne_zero
  rcases isEmpty_or_nonempty 𝓨 with h𝓨 | h𝓨
  · -- without observations there is no model: the laws of the arms are probability measures
    have hΘ : IsEmpty Θ :=
      ⟨fun θ ↦ not_isEmpty_iff.2 (nonempty_of_isProbabilityMeasure (task.ν θ a₀)) h𝓨⟩
    exact ⟨.deterministic (fun _ _ ↦ a₀) fun _ ↦ measurable_const, fun _ ↦
      ofStop _ (fun _ _ ↦ False) (fun _ ↦ .const _) fun _ ↦
        Kernel.deterministic (fun _ ↦ j 0) measurable_const, fun _ ↦ alg_ofStop ..,
      fun _ _ ↦ isDeltaCorrectOnStop_iff.2 fun θ ↦ isEmptyElim θ, fun θ ↦ isEmptyElim θ⟩
  -- integer bounds of the experts, and weights of the answers, positive for those of the experts
  choose c₀ hc₀ using fun e ↦ (hj e).bounded
  have hc (e : ℕ) (y : (Σ a, Fin (S e a)) → 𝓨) : |g e y| ≤ ⌈c₀ e⌉₊ :=
    (hc₀ e y).trans (Nat.le_ceil _)
  have : Countable (Set.range j) := (Set.countable_range j).to_subtype
  obtain ⟨w₀, hw₀, hw₀'⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero (Set.range j)
  set w : ℐ → ℝ≥0∞ := Function.extend Subtype.val w₀ 0
  have hw : ∑' i, w i ≤ 1 := (tsum_extend_zero Subtype.val_injective w₀).trans_le hw₀'.le
  have hw0 {i : ℐ} (hi : i ∈ Set.range j) : w i ≠ 0 :=
    (Subtype.val_injective.extend_apply w₀ 0 ⟨i, hi⟩).trans_ne (hw₀ ⟨i, hi⟩).ne'
  have hg (e : ℕ) : Measurable (g e) := (hj e).measurable
  exact ⟨samplingRule S (fun e ↦ ⌈c₀ e⌉₊) _ (isDecisionRule_sel hg) a₀,
    fun δ ↦ designLearning S (fun e ↦ ⌈c₀ e⌉₊) g hg a₀ j w δ, fun δ ↦ alg_designLearning ..,
    fun δ hδ ↦ isDeltaCorrectOnStop_designLearning task
      (fun e θ' hθ' ↦ (hj e).lintegral_exp_le_one θ' hθ') hw hδ,
    fun θ hθ i hi hdet ↦
      { stopsAS hpos δ hδ := stopsAS_designLearning hj hc (hw0 hdet.mem_range) hθ hi hdet hpos hδ
        tendsto := tendsto_expectedStoppingTime_designLearning_div_log hj hc hw (hw0 hdet.mem_range)
          hθ hi hdet }⟩

/-- **One family of algorithms attains `D*` at the models whose laws are separable in total
variation**, a consequence of [DS26, Theorem 6.10] for the experts of [Ram26,
Proposition 3.25(a), for one stream]. For a task with at least one arm and a nonempty countable set
of answers, let `M'` be a set of models such that, for every arm `a`, the laws of the arm `a` at the
models of `M'` form a set separable in total variation. There are one sampling rule `alg` and
identification algorithms `A δ` with that sampling rule, `δ`-correct when they stop for every
`δ ≥ 0`, which attain `D*` at every admissible model of `M'` with a single correct answer, for that
answer. The observation space is any measurable space. -/
theorem exists_identAlg_attainsDesignRate_of_isTVSeparable [Countable ℐ] [Nonempty α] [Nonempty ℐ]
    {M' : Set Θ} (hM' : ∀ a, IsTVSeparable ((fun θ ↦ task.ν θ a) '' M')) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ θ ∈ M', θ ∈ task.M → ∀ i, task.correct θ = {i} → task.AttainsDesignRate A θ i := by
  obtain ⟨j, S, g, hj, hdet⟩ := task.exists_isExpert_determinesDesignRate_of_isTVSeparable hM'
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate hj
  exact ⟨alg, A, hA, hcorrect, fun θ hθ hθM i hi ↦ h θ hθM i hi (hdet θ hθ i)⟩

/-- **One family of algorithms attains `D*` at every dominated model** [DS26, Corollary 6.13]. On a
countably generated observation space, for a task with at least one arm and a nonempty countable set
of answers, and an s-finite measure `ρ a` for each arm, there are one sampling rule `alg` and
identification algorithms `A δ` with that sampling rule, `δ`-correct when they stop for every
`δ ≥ 0`, which attain `D*` at every admissible model `θ` with `task.ν θ a ≪ ρ a` for every arm and a
single correct answer, for that answer. -/
theorem exists_identAlg_attainsDesignRate_of_absolutelyContinuous [Countable ℐ] [Nonempty α]
    [Nonempty ℐ] [MeasurableSpace.CountablyGenerated 𝓨] (ρ : α → Measure 𝓨) [∀ a, SFinite (ρ a)] :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ θ ∈ task.M, (∀ a, task.ν θ a ≪ ρ a) → ∀ i, task.correct θ = {i} →
        task.AttainsDesignRate A θ i := by
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate_of_isTVSeparable
    (task.isTVSeparable_image_setOf_absolutelyContinuous ρ)
  exact ⟨alg, A, hA, hcorrect, fun θ hθ hρ ↦ h θ (Set.mem_ofPred.2 hρ) hθ⟩

/-- **One family of algorithms attains `D*` at the models of a countable set** [EVR26, Note 55,
Section 2]. For a task with at least one arm and at least one answer, and a countable set `T` of
pairs of a model and an answer, there are one sampling rule `alg` and identification algorithms
`A δ` with that sampling rule, `δ`-correct when they stop for every `δ ≥ 0`, which attain `D*` at
`θ` for `i` for every `(θ, i) ∈ T` with `θ` admissible and `i` its single correct answer. -/
theorem exists_identAlg_attainsDesignRate_of_countable [Nonempty α] [Nonempty ℐ]
    {T : Set (Θ × ℐ)} (hT : T.Countable) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ p ∈ T, p.1 ∈ task.M → task.correct p.1 = {p.2} → task.AttainsDesignRate A p.1 p.2 := by
  obtain ⟨j, S, g, hj, hdet⟩ := task.exists_isExpert_determinesDesignRate_of_countable hT
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate hj
  exact ⟨alg, A, hA, hcorrect, fun p hp hθ hi ↦ h p.1 hθ p.2 hi (hdet p hp)⟩

/-- **`1 / D*` is the smallest asymptotic expected stopping time** [EVR26, Note 55, Section 2]. For
a task with at least one arm, let `θ` be an admissible model with the single correct answer `i`, and
let `D*` be the rate of the designs of the laws of the arms at `θ` against the laws of the arms at
the alternatives to `i`. Then `1 / D*`, in `ℝ≥0∞` with `1/∞ = 0` and `1/0 = ∞`, is the smallest
`limsup_{δ → 0} E_θ[τ_δ] / log (1/δ)` of a family of algorithms `δ`-correct when they stop for every
`δ ∈ (0, 1)`. The observation space is any measurable space. -/
theorem isLeast_limsup_expectedStoppingTime_div_log [Nonempty α] {θ : Θ} {i : ℐ}
    (hθ : θ ∈ task.M) (hi : task.correct θ = {i}) :
    IsLeast {x | ∃ A : ℝ → IdentAlg Unit α 𝓨 ℐ,
        (∀ δ ∈ Set.Ioo (0 : ℝ) 1, task.IsDeltaCorrectOnStop (A δ) δ) ∧
        limsup (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
          ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) = x}
      (designRate (fun a ↦ task.ν θ a)
        ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹ := by
  have : Nonempty ℐ := ⟨i⟩
  constructor
  · obtain ⟨-, A, -, hA, h⟩ :=
      task.exists_identAlg_attainsDesignRate_of_countable (Set.countable_singleton (θ, i))
    exact ⟨A, fun δ hδ ↦ hA δ hδ.1.le, (h (θ, i) rfl hθ hi).tendsto.limsup_eq⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (inv_toENNReal_designRate_le_liminf_expectedStoppingTime_div_log (by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ using hA δ hδ) hθ hi).trans
      liminf_le_limsup

/-- **The classes of models on which one family of algorithms attains `D*`** [DS26, Theorem 6.17].
For a set `M'` of admissible models of a task with countably many answers, the following are
equivalent:

* some sequence of experts determines `D*` at every model of `M'` with a single correct answer, for
  that answer;
* there are identification algorithms `A δ`, `δ`-correct when they stop for every `δ ∈ (0, 1/2)`,
  such that at every model `θ ∈ M'` with a single correct answer and for every `c > 1 / D*`,
  `E_θ[τ_δ] ≤ c log (1/δ)` for all small enough `δ > 0`, with `1/∞ = 0` and `1/0 = ∞`.

There is no real `c > 1 / D*` where `D* = 0`, and the second statement asks nothing there. -/
theorem exists_isExpert_determinesDesignRate_iff_exists_identAlg [Countable ℐ] {M' : Set Θ}
    (hM' : M' ⊆ task.M) :
    (∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
        (∀ e, task.IsExpert (j e) (S e) (g e)) ∧
          ∀ θ ∈ M', ∀ i, task.correct θ = {i} → task.DeterminesDesignRate j S g θ i) ↔
      ∃ A : ℝ → IdentAlg Unit α 𝓨 ℐ,
        (∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), task.IsDeltaCorrectOnStop (A δ) δ) ∧
        ∀ θ ∈ M', ∀ i, task.correct θ = {i} → ∀ c : ℝ≥0,
          (designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)).toENNReal⁻¹ <
            c → ∀ᶠ δ in 𝓝[>] 0, expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) ≤
              c * ENNReal.ofReal (Real.log (1 / δ)) := by
  refine ⟨fun ⟨j, S, g, hj, hdet⟩ ↦ ?_, fun ⟨A, hA, hrate⟩ ↦ ?_⟩
  · obtain ⟨-, A, -, hA, h⟩ := task.exists_identAlg_attainsDesignRate hj
    exact ⟨A, fun δ hδ ↦ hA δ hδ.1.le, fun θ hθ i hi c hc ↦
      (h θ (hM' hθ) i hi (hdet θ hθ i hi)).eventually_expectedStoppingTime_le hc⟩
  · refine task.exists_isExpert_determinesDesignRate_of_isDeltaCorrectOnStop hM' A ?_ hrate
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ using hA δ hδ

end LMLExplore.Identification.IdentTask
