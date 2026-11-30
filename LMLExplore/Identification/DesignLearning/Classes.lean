/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.Identification.DesignLearning.Guarantees
import LMLExplore.Identification.Task.Expert.Countable
import LMLExplore.Identification.Task.Expert.Dominated
import LMLExplore.Identification.Task.Expert.OfAlgorithm

/-!
# The classes of models on which one family of algorithms attains `D*`

For an identification task with countably many answers, write `D*(θ, ¬i)` for the rate of the
designs of the laws of the arms at the model `θ` against the laws of the arms at the alternatives
to the answer `i` (`ProbabilityTheory.designRate`). For a sequence of experts, the algorithm that
learns the design (`LMLExplore.Identification.designLearning`), with integer bounds of the experts
and positive weights of the answers of sum at most `1` chosen once and for all, attains `D*(θ, ¬i)`
at every admissible model `θ` with the single correct answer `i` at which the experts determine it
[EVR26, Note 55, Theorem 5]: `E_θ[τ_δ] / log (1/δ) → 1 / D*(θ, ¬i)` as `δ → 0`. With the experts
that determine `D*` at the dominated models
(`IdentTask.exists_isExpert_determinesDesignRate_of_absolutelyContinuous`) and at the pairs of a
countable set (`IdentTask.exists_isExpert_determinesDesignRate_of_countable`), one family of
algorithms with one sampling rule attains `D*` at every dominated model [EVR26, Note 55, Lemma 6;
Note 49, Theorem 3], and one attains it at all the models of any countable set [EVR26, Note 55,
Section 2].

Conversely, algorithms `δ`-correct when they stop that attain `D*` on a set of models give experts
that determine it there (`IdentTask.exists_isExpert_determinesDesignRate_of_isDeltaCorrectOnStop`).
So the sets of models on which some algorithms attain `D*` are those on which some sequence of
experts determines it [EVR26, Note 55, Theorem 7].

## Main definitions

* `LMLExplore.Identification.IdentTask.AttainsDesignRate`: a family of algorithms attains `D*` at a
  model for an answer.

## Main statements

In the namespace `LMLExplore.Identification.IdentTask`:

* `exists_identAlg_attainsDesignRate`: one family of algorithms attains `D*` wherever a given
  sequence of experts determines it.
* `exists_identAlg_attainsDesignRate_of_absolutelyContinuous`: one family of algorithms attains
  `D*` at every dominated model.
* `exists_identAlg_attainsDesignRate_of_countable`: one family of algorithms attains `D*` at the
  models of a countable set.
* `exists_isExpert_determinesDesignRate_iff_exists_identAlg`: some sequence of experts determines
  `D*` on a set of models if and only if, for some algorithms `δ`-correct when they stop, the
  expected stopping time is asymptotically at most `log (1/δ) / D*` there.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignLearning.lean` and
`EValuesResearch/Results/DesignLearningCorollaries.lean` (commit `ac37ef5`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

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

variable [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] [Countable ℐ]

/-- **One family of algorithms attains `D*` wherever a sequence of experts determines it**
[EVR26, Note 55, Theorem 5; Note 49, Theorems 2 and 3]. For every sequence of experts of an
identification task with countably many answers, there are one sampling rule `alg` and
identification algorithms `A δ` with that sampling rule, `δ`-correct when they stop for every
`δ ≥ 0`, which attain `D*` at every admissible model with a single correct answer, for that answer,
if the experts determine `D*` there. -/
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
  -- integer bounds of the experts and weights of the answers
  choose c₀ hc₀ using fun e ↦ (hj e).bounded
  have hc (e : ℕ) (y : (Σ a, Fin (S e a)) → 𝓨) : |g e y| ≤ ⌈c₀ e⌉₊ :=
    (hc₀ e y).trans (Nat.le_ceil _)
  obtain ⟨w, hw0, hw⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℐ
  have hg (e : ℕ) : Measurable (g e) := (hj e).measurable
  exact ⟨samplingRule S (fun e ↦ ⌈c₀ e⌉₊) g hg a₀,
    fun δ ↦ designLearning S (fun e ↦ ⌈c₀ e⌉₊) g hg a₀ j w δ, fun δ ↦ alg_designLearning ..,
    fun δ hδ ↦ isDeltaCorrectOnStop_designLearning task
      (fun e θ' hθ' ↦ (hj e).lintegral_exp_le_one θ' hθ') hw.le hδ,
    fun θ hθ i hi hdet ↦
      { stopsAS hpos δ hδ := stopsAS_designLearning hj hc (hw0 i).ne' hθ hi hdet hpos hδ
        tendsto := tendsto_expectedStoppingTime_designLearning_div_log hj hc hw.le (hw0 i).ne' hθ hi
          hdet }⟩

/-- **One family of algorithms attains `D*` at every dominated model** [EVR26, Note 55, Lemma 6 and
Theorem 5; Note 49, Theorem 3]. On a countably generated observation space, for a task with at
least one arm and a nonempty countable set of answers, and an s-finite measure `ρ a` for each arm,
there are one sampling rule `alg` and identification algorithms `A δ` with that sampling rule,
`δ`-correct when they stop for every `δ ≥ 0`, which attain `D*` at every admissible model `θ` with
`task.ν θ a ≪ ρ a` for every arm and a single correct answer, for that answer. -/
theorem exists_identAlg_attainsDesignRate_of_absolutelyContinuous [Nonempty α] [Nonempty ℐ]
    [MeasurableSpace.CountablyGenerated 𝓨] (ρ : α → Measure 𝓨) [∀ a, SFinite (ρ a)] :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ θ ∈ task.M, (∀ a, task.ν θ a ≪ ρ a) → ∀ i, task.correct θ = {i} →
        task.AttainsDesignRate A θ i := by
  obtain ⟨j, S, g, hj, hdet⟩ := task.exists_isExpert_determinesDesignRate_of_absolutelyContinuous ρ
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate hj
  exact ⟨alg, A, hA, hcorrect, fun θ hθ hρ i hi ↦ h θ hθ i hi (hdet θ hρ i)⟩

/-- **One family of algorithms attains `D*` at the models of a countable set** [EVR26, Note 55,
Section 2]. For a task with at least one arm and a nonempty countable set of answers, and a
countable set `T` of pairs of a model and an answer, there are one sampling rule `alg` and
identification algorithms `A δ` with that sampling rule, `δ`-correct when they stop for every
`δ ≥ 0`, which attain `D*` at `θ` for `i` for every `(θ, i) ∈ T` with `θ` admissible and `i` its
single correct answer. -/
theorem exists_identAlg_attainsDesignRate_of_countable [Nonempty α] [Nonempty ℐ]
    {T : Set (Θ × ℐ)} (hT : T.Countable) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ p ∈ T, p.1 ∈ task.M → task.correct p.1 = {p.2} → task.AttainsDesignRate A p.1 p.2 := by
  obtain ⟨j, S, g, hj, hdet⟩ := task.exists_isExpert_determinesDesignRate_of_countable hT
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate hj
  exact ⟨alg, A, hA, hcorrect, fun p hp hθ hi ↦ h p.1 hθ p.2 hi (hdet p hp)⟩

/-- **The classes of models on which one family of algorithms attains `D*`** [EVR26, Note 55,
Theorem 7]. For a set `M'` of admissible models of a task with countably many answers, the following
are equivalent:

* some sequence of experts determines `D*` at every model of `M'` with a single correct answer, for
  that answer;
* there are identification algorithms `A δ`, `δ`-correct when they stop for every `δ ∈ (0, 1/2)`,
  such that at every model `θ ∈ M'` with a single correct answer and for every `c > 1 / D*`,
  `E_θ[τ_δ] ≤ c log (1/δ)` for all small enough `δ > 0`, with `1/∞ = 0` and `1/0 = ∞`.

There is no real `c > 1 / D*` where `D* = 0`, and the second statement asks nothing there. -/
theorem exists_isExpert_determinesDesignRate_iff_exists_identAlg {M' : Set Θ}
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
