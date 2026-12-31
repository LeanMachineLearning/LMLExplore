/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.Instances
public import LMLExplore.Identification.DesignLearning.Classes
public import LMLExplore.Identification.Task.RealLaws
public import LMLExplore.Identification.Task.TransportationCost
public import LMLExplore.Probability.Distributions.ExponentialFamily.Mean
public import TauCeti.Statistics.ExponentialFamily.Basic
import LMLExplore.Identification.Task.BestArm.Basic
import LMLExplore.Identification.Task.BestArm.DesignRate
import LMLExplore.Identification.Task.BestArm.RealLaws
import LMLExplore.Identification.Task.DesignRate.ExpFamily
import LMLExplore.Identification.Task.DesignRate.VecExpFamily
import LMLExplore.Identification.Task.Expert.ExpFamily
import LMLExplore.Identification.Task.Expert.VecExpFamily
import LMLExplore.Identification.Task.GaussianUnknownVariance.BestArm
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Gaussian

/-!
# Algorithms that attain the characteristic time

For an identification task, write `T*(θ)` for the characteristic time of the model `θ` and
`D*(θ, ¬i)` for the rate of the designs of the laws of the arms at `θ` against the laws of the arms
at the alternatives to the answer `i` (`ProbabilityTheory.designRate`). Let `θ` be an admissible
model with the single correct answer `i`. Algorithms `δ`-correct when they stop need at least
`log (1/δ) / D*(θ, ¬i)` observations to first order, and `D*(θ, ¬i) ≤ 1 / T*(θ)`. So where
`D*(θ, ¬i) = 1 / T*(θ)`, algorithms that attain `D*` attain the characteristic time:
`E_θ[τ_δ] / log (1/δ) → T*(θ)` as `δ → 0`.

The algorithm that learns the design attains `D*` wherever a sequence of experts determines it
(`IdentTask.exists_identAlg_attainsDesignRate`). With the experts that are known to determine it,
one family of algorithms with one sampling rule, `δ`-correct when they stop, attains the
characteristic time in the following tasks, with countably many answers, at least one, and finitely
many arms, at least one:

* tasks on per-arm exponential families, at every admissible vector of means with a single correct
  answer at which the costs of the alternatives are lower semicontinuous, hence at all the
  admissible vectors of means with a single correct answer if the divergences of the families are
  unbounded, and at all the vectors of means with a unique best arm for best arm identification in
  one family [DS26, Corollary 6.21]. Nothing is assumed of the optimal allocations;
* tasks whose arms are in exponential families with measurable vector statistics, with natural
  parameters in the interior, at every admissible model with a single correct answer, and best arm
  identification among Gaussian arms with unknown means and unknown positive variances, at every
  model. In the latter the algorithms are `δ`-PAC for every `δ > 0` [EVR26, Note 71];
* best arm identification on a class of real laws with finite means that is convex, and compact for
  the topology of convergence in distribution, and on which the mean is continuous, such as the laws
  on `[0, 1]`, at all the models [DS26, Corollary 6.19]. There the characteristic time is
  finite and the algorithms are `δ`-PAC for every `δ > 0`: the lower bound `T*(θ) kl(δ, 1 - δ)` on
  the expected stopping time is attained to first order on a nonparametric class.

## Main definitions

* `LMLExplore.Identification.IdentTask.AttainsCharTime`: a family of algorithms attains the
  characteristic time at a model.

## Main statements

In the namespace `LMLExplore.Identification`:

* `IdentTask.attainsDesignRate_iff_attainsCharTime`: where `D*(θ, ¬i) = 1 / T*(θ)`, attaining `D*`
  and attaining the characteristic time are the same.
* `IdentTask.exists_identAlg_attainsCharTime_expFamily`,
  `IdentTask.exists_identAlg_attainsCharTime_expFamily_of_unbounded`,
  `exists_identAlg_attainsCharTime_baiTask_restrict`: one family of algorithms attains the
  characteristic time on exponential families, in the three cases above.
* `IdentTask.exists_identAlg_attainsCharTime_exponentialFamilyMeasure`: one family of algorithms
  attains the characteristic time on exponential families with vector statistics.
* `exists_identAlg_isDeltaPAC_attainsCharTime_baiTask_gaussianMeanVarBandit_restrict`: one family of
  algorithms, `δ`-PAC for every `δ > 0`, attains the characteristic time at every model of best arm
  identification among Gaussian arms with unknown positive variances.
* `exists_identAlg_isDeltaPAC_attainsCharTime_baiTask_lawBandit_restrict`,
  `exists_identAlg_isDeltaPAC_attainsCharTime_baiTask_unitIntervalLaws`: one family of algorithms,
  `δ`-PAC for every `δ > 0`, attains the characteristic time at every model of best arm
  identification on a class of real laws as above, and on the laws on `[0, 1]`.

## Implementation notes

The statements on real laws are adapted from
`EValuesResearch/Results/DesignLearningCorollaries.lean` (commit `ac37ef5`) in the paper project
`RemyDegenne/evalues_research`, which treats the laws on `[0, 1]`, and those on exponential families
from `EValuesResearch/Results/DesignExpFamily.lean` (commit `cb8238f`) in the same project, which
has the experts only, for best arm identification in one family.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter TauCeti
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

namespace IdentTask

section AttainsCharTime

variable {α Θ 𝓨 ℐ : Type*} [Fintype α] [MeasurableSpace α] {m𝓨 : MeasurableSpace 𝓨}
  [MeasurableSpace ℐ] (task : IdentTask α Θ ℐ 𝓨)

/-- The identification algorithms `A δ` *attain the characteristic time at the model `θ`*:
`E_θ[τ_δ] / log (1/δ) → T*(θ)` as `δ → 0⁺`, in `ℝ≥0∞`, and if `T*(θ) < ∞`, `A δ` stops almost surely
at `θ` for every `δ > 0`. -/
structure AttainsCharTime (A : ℝ → IdentAlg Unit α 𝓨 ℐ) (θ : Θ) : Prop where
  /-- If `T*(θ) < ∞`, the algorithms stop almost surely. -/
  stopsAS : task.charTime θ ≠ ∞ → ∀ δ, 0 < δ → StopsAS (A δ) (Environment.bandit (task.ν θ))
  /-- The expected stopping times satisfy `E_θ[τ_δ] / log (1/δ) → T*(θ)` as `δ → 0⁺`. -/
  tendsto : Tendsto (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
    ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) (𝓝 (task.charTime θ))

variable {task} in
/-- Where the rate of the designs against the alternatives to `i` is `1 / T*(θ)`, algorithms attain
it at `θ` for `i` if and only if they attain the characteristic time at `θ`. -/
theorem attainsDesignRate_iff_attainsCharTime {A : ℝ → IdentAlg Unit α 𝓨 ℐ} {θ : Θ} {i : ℐ}
    (h : designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      ((task.charTime θ)⁻¹ : ℝ≥0∞)) :
    task.AttainsDesignRate A θ i ↔ task.AttainsCharTime A θ := by
  constructor <;> intro hA <;> constructor
  · simpa [h] using hA.stopsAS
  · simpa [h] using hA.tendsto
  · simpa [h] using hA.stopsAS
  · simpa [h] using hA.tendsto

end AttainsCharTime

/-! ### Exponential families -/

section ExpFamily

variable {α ℐ 𝓨 : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Countable ℐ] [Nonempty ℐ] [MeasurableSpace ℐ]
  [MeasurableSingletonClass ℐ] (task : IdentTask α (α → ℝ) ℐ 𝓨) {ρ : α → Measure 𝓨}
  {T : α → 𝓨 → ℝ} {S : α → Set ℝ}

/-- **One family of algorithms attains the characteristic time in exponential families**,
generalizing a consequence of [DS26, Theorem 6.10, Corollary 6.21] to every task. For a task
with at least one arm and a nonempty countable set of answers on per-arm exponential families with
measurable statistics, let the alternatives to every answer be in `∏ a, S a`. There are one sampling
rule `alg` and identification algorithms `A δ` with that sampling rule, `δ`-correct when they stop
for every `δ ≥ 0`, which attain the characteristic time at every admissible vector of means `θ` with
a single correct answer `i` such that `S a` is a neighbourhood of `θ a` for every arm `a` and
`θ' ↦ D(θ', w, ¬i)` is lower semicontinuous at `θ` on `∏ a, S a` for every allocation `w` with
rational coordinates. -/
theorem exists_identAlg_attainsCharTime_expFamily (hT : ∀ a, Measurable (T a))
    (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ j, ∀ θ ∈ task.alt j, ∀ a, θ a ∈ S a) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ θ ∈ task.M, ∀ i, task.correct θ = {i} → (∀ a, S a ∈ 𝓝 (θ a)) →
        (∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
          LowerSemicontinuousWithinAt (fun θ' ↦ task.altCost θ' w i) (Set.univ.pi S) θ) →
        task.AttainsCharTime A θ := by
  obtain ⟨j, N, g, hj, hdet⟩ :=
    task.exists_isExpert_determinesDesignRate_expFamily hT hS hν h_alt
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate hj
  exact ⟨alg, A, hA, hcorrect, fun θ hθ i hi hSθ hlsc ↦ (attainsDesignRate_iff_attainsCharTime
    (designRate_eq_inv_charTime_expFamily hi hT hS hν (h_alt i) hSθ hlsc)).1
    (h θ hθ i hi (hdet θ i hSθ hlsc))⟩

/-- **One family of algorithms attains the characteristic time in exponential families with
unbounded divergences.** For a task with at least one arm and a nonempty countable set of answers on
per-arm exponential families with measurable statistics whose divergences `d_a(y, z)` are unbounded
as `z` moves away from `y` on either side within the means, let the alternatives to every answer be
vectors of means. There are one sampling rule `alg` and identification algorithms `A δ` with that
sampling rule, `δ`-correct when they stop for every `δ ≥ 0`, which attain the characteristic time at
every admissible vector of means with a single correct answer. -/
theorem exists_identAlg_attainsCharTime_expFamily_of_unbounded (hT : ∀ a, Measurable (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_lt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), z < y ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_gt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), y < z ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_alt : ∀ j, ∀ θ ∈ task.alt j, ∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ θ ∈ task.M, (∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) → ∀ i, task.correct θ = {i} →
        task.AttainsCharTime A θ := by
  obtain ⟨j, N, g, hj, hdet⟩ :=
    task.exists_isExpert_determinesDesignRate_expFamily_of_unbounded hT hν h_lt h_gt h_alt
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate hj
  exact ⟨alg, A, hA, hcorrect, fun θ hθ hθS i hi ↦ (attainsDesignRate_iff_attainsCharTime
    (designRate_eq_inv_charTime_expFamily_of_unbounded hi hT hν h_lt h_gt (h_alt i) hθS)).1
    (h θ hθ i hi (hdet θ hθS i))⟩

end ExpFamily

section VecExpFamily

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} [Countable ℐ] [Nonempty ℐ] [MeasurableSpace ℐ]
  [MeasurableSingletonClass ℐ] {E : α → Type*} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)] [∀ a, MeasurableSpace (E a)]
  [∀ a, BorelSpace (E a)] (task : IdentTask α Θ ℐ 𝓨) {ρ : α → Measure 𝓨} {T : (a : α) → 𝓨 → E a}
  {η : Θ → (a : α) → E a} {S : Set Θ}

/-- **One family of algorithms attains the characteristic time for arms with vector statistics**
[EVR26, Note 71]. For a task with at least one arm and a nonempty countable set of answers, whose
arms are at the models of `S` in exponential families with measurable vector statistics, with
natural parameters in the interior, let the alternatives to every answer be in `S`. There are one
sampling rule `alg` and identification algorithms `A δ` with that sampling rule, `δ`-correct when
they stop for every `δ ≥ 0`, which attain the characteristic time at every admissible model of `S`
with a single correct answer. -/
theorem exists_identAlg_attainsCharTime_exponentialFamilyMeasure (hT : ∀ a, Measurable (T a))
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (h_alt : ∀ j, task.alt j ⊆ S) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 ℐ), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → task.IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ θ ∈ task.M, θ ∈ S → ∀ i, task.correct θ = {i} → task.AttainsCharTime A θ := by
  obtain ⟨j, N, g, hj, hdet⟩ :=
    task.exists_isExpert_determinesDesignRate_exponentialFamilyMeasure hT hν hη h_alt
  obtain ⟨alg, A, hA, hcorrect, h⟩ := task.exists_identAlg_attainsDesignRate hj
  exact ⟨alg, A, hA, hcorrect, fun θ hθ hθS i hi ↦ (attainsDesignRate_iff_attainsCharTime
    (designRate_eq_inv_charTime_exponentialFamilyMeasure hi hT hν hη (h_alt i) hθS)).1
    (h θ hθ i hi (hdet θ hθS i))⟩

end VecExpFamily

end IdentTask

/-! ### Best arm identification -/

section BestArm

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **One family of algorithms attains the characteristic time of best arm identification in an
exponential family**, a consequence of [DS26, Theorem 6.10, Corollary 6.21]. In best arm
identification, with at least one arm, on the vectors of means of the exponential family of `ρ` and
a measurable statistic `T` that is not `ρ`-almost everywhere constant, there are one sampling rule
`alg` and identification algorithms `A δ` with that sampling rule, `δ`-correct when they stop for
every `δ ≥ 0`, which attain the characteristic time at every vector of means of the family with a
unique best arm. -/
theorem exists_identAlg_attainsCharTime_baiTask_restrict {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    {ρ : Measure 𝓨} {T : 𝓨 → ℝ} (ν : (α → ℝ) → Kernel α 𝓨) [∀ μ, IsMarkovKernel (ν μ)]
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hTm : Measurable T)
    (hν : ∀ μ : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) →
      ∀ c, ν μ c = ρ.expFamily T (ρ.natParam T (μ c))) :
    ∃ (alg : Algorithm Unit α 𝓨) (A : ℝ → IdentAlg Unit α 𝓨 α), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 ≤ δ → ((baiTask ν id).restrict
        {μ | ∀ c, μ c ∈ ρ.expFamilyMeans T}).IsDeltaCorrectOnStop (A δ) δ) ∧
      ∀ (μ : α → ℝ) (a : α), (∀ c, μ c ∈ ρ.expFamilyMeans T) → (∀ b ≠ a, μ b < μ a) →
        ((baiTask ν id).restrict {μ | ∀ c, μ c ∈ ρ.expFamilyMeans T}).AttainsCharTime A μ := by
  obtain ⟨j, N, g, hj, hdet⟩ :=
    exists_isExpert_determinesDesignRate_baiTask_restrict ν hT hTm hν
  obtain ⟨alg, A, hA, hcorrect, h⟩ := IdentTask.exists_identAlg_attainsDesignRate _ hj
  refine ⟨alg, A, hA, hcorrect, fun μ a hμ ha ↦
    (IdentTask.attainsDesignRate_iff_attainsCharTime ?_).1 (h μ ?_ a ?_ (hdet μ a hμ ha))⟩
  · simpa using designRate_baiTask_restrict_eq_inv_charTime ν hT hTm hν hμ ha
  · rw [IdentTask.M_restrict]
    exact ⟨IdentTask.answerSet_subset_M _ a ((mem_answerSet_baiTask_iff ν id).2 ha), hμ⟩
  · rw [IdentTask.correct_restrict]
    exact (correct_baiTask_eq_singleton_iff ν id).2 ha

/-- **One family of algorithms attains the characteristic time of best arm identification on a class
of real laws**, generalizing part of [DS26, Corollary 6.19]. Let `S` be a class of real laws
with finite means that is convex, and compact for the topology of convergence in distribution, and
on which the mean is continuous. In best arm identification on the laws of `S`, with at least one
arm, there are one sampling rule `alg` and identification algorithms `A δ` with that sampling rule,
`δ`-PAC for every `δ > 0`, which attain the characteristic time at every model. -/
theorem exists_identAlg_isDeltaPAC_attainsCharTime_baiTask_lawBandit_restrict
    {S : Set (ProbabilityMeasure ℝ)} (hS : IsCompact S)
    (hS_mean : ContinuousOn (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)[id]) S)
    (hS_conv : Convex ℝ≥0∞ (ProbabilityMeasure.toMeasure '' S))
    (hS_int : ∀ P ∈ S, Integrable id (P : Measure ℝ)) :
    ∃ (alg : Algorithm Unit α ℝ) (A : ℝ → IdentAlg Unit α ℝ α), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 < δ → ((baiTask (lawBandit (α := α)) lawMean).restrict
        (Set.univ.pi fun _ ↦ S)).IsDeltaPAC (A δ) δ) ∧
      ∀ θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict (Set.univ.pi fun _ ↦ S)).M,
        ((baiTask (lawBandit (α := α)) lawMean).restrict
          (Set.univ.pi fun _ ↦ S)).AttainsCharTime A θ := by
  obtain ⟨j, N, g, hj, hdet⟩ := exists_isExpert_determinesDesignRate_baiTask_lawBandit_restrict
    (α := α) hS hS_mean hS_conv hS_int
  obtain ⟨alg, A, hA, hcorrect, h⟩ := IdentTask.exists_identAlg_attainsDesignRate _ hj
  -- every model has a single correct answer, at which `D* = 1 / T*`
  have hT (θ) (hθ : θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict
      (Set.univ.pi fun _ ↦ S)).M) : ((baiTask (lawBandit (α := α)) lawMean).restrict
        (Set.univ.pi fun _ ↦ S)).AttainsCharTime A θ ∧
      ((baiTask (lawBandit (α := α)) lawMean).restrict (Set.univ.pi fun _ ↦ S)).charTime θ ≠ ∞ := by
    obtain ⟨i, hi⟩ := (IdentTask.isSingleAnswer_iff _).1
      ((isSingleAnswer_baiTask (lawBandit (α := α)) lawMean).restrict _) θ hθ
    have hθi := (IdentTask.mem_answerSet_iff _).2 ⟨hθ, hi.symm.subset (Set.mem_singleton i)⟩
    refine ⟨(IdentTask.attainsDesignRate_iff_attainsCharTime ?_).1 (h θ hθ i hi (hdet θ i hθi)), ?_⟩
    · simpa using designRate_baiTask_lawBandit_restrict_eq_inv_charTime hS hS_mean hS_conv hS_int
        hθi
    · rw [IdentTask.charTime_eq_inv_answerValue _ hi, ENNReal.inv_ne_top]
      exact (answerValue_baiTask_lawBandit_restrict_pos hS hS_mean hθi).ne'
  exact ⟨alg, A, hA, fun δ hδ ↦ (hcorrect δ hδ.le).isDeltaPAC
    (fun _ _ ↦ (Set.to_countable _).measurableSet) fun θ hθ ↦ (hT θ hθ).1.stopsAS (hT θ hθ).2 δ hδ,
    fun θ hθ ↦ (hT θ hθ).1⟩

/-- **One family of algorithms attains the characteristic time of best arm identification among the
laws on `[0, 1]`**, part of [DS26, Corollary 6.19]. In best arm identification on the laws on
`[0, 1]`, with at least one arm, there are one sampling rule `alg` and identification algorithms
`A δ` with that sampling rule, `δ`-PAC for every `δ > 0`, which attain the characteristic time at
every model. -/
theorem exists_identAlg_isDeltaPAC_attainsCharTime_baiTask_unitIntervalLaws :
    ∃ (alg : Algorithm Unit α ℝ) (A : ℝ → IdentAlg Unit α ℝ α), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 < δ → ((baiTask (lawBandit (α := α)) lawMean).restrict
        (Set.univ.pi fun _ ↦ unitIntervalLaws)).IsDeltaPAC (A δ) δ) ∧
      ∀ θ ∈ ((baiTask (lawBandit (α := α)) lawMean).restrict
        (Set.univ.pi fun _ ↦ unitIntervalLaws)).M,
        ((baiTask (lawBandit (α := α)) lawMean).restrict
          (Set.univ.pi fun _ ↦ unitIntervalLaws)).AttainsCharTime A θ :=
  exists_identAlg_isDeltaPAC_attainsCharTime_baiTask_lawBandit_restrict isCompact_unitIntervalLaws
    continuousOn_integral_id_unitIntervalLaws convex_image_toMeasure_unitIntervalLaws
    fun _ ↦ integrable_id_of_mem_unitIntervalLaws

/-- **One family of algorithms attains the characteristic time of best arm identification among
Gaussian arms with unknown variances** [EVR26, Note 71]. In best arm identification, with at least
one arm, on a set `S` of models of Gaussian arms with unknown means and variances, with positive
variances, there are one sampling rule `alg` and identification algorithms `A δ` with that sampling
rule, `δ`-PAC for every `δ > 0`, which attain the characteristic time at every model. -/
theorem exists_identAlg_isDeltaPAC_attainsCharTime_baiTask_gaussianMeanVarBandit_restrict
    {S : Set (α → ℝ × ℝ≥0)} (hS : ∀ θ ∈ S, ∀ a, (θ a).2 ≠ 0) :
    ∃ (alg : Algorithm Unit α ℝ) (A : ℝ → IdentAlg Unit α ℝ α), (∀ δ, (A δ).alg = alg) ∧
      (∀ δ, 0 < δ → ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict
        S).IsDeltaPAC (A δ) δ) ∧
      ∀ θ ∈ ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict S).M,
        ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict
          S).AttainsCharTime A θ := by
  obtain ⟨alg, A, hA, hcorrect, h⟩ :=
    IdentTask.exists_identAlg_attainsCharTime_exponentialFamilyMeasure
    ((baiTask (Bandits.gaussianMeanVarBandit (α := α)) fun θ a ↦ (θ a).1).restrict S) (S := S)
    (ρ := fun _ ↦ gaussianReal 0 1) (T := fun _ ↦ gaussianMeanVarStat)
    (η := fun θ a ↦ gaussianMeanVarNatParam (θ a).1 (θ a).2)
    (fun _ ↦ measurable_gaussianMeanVarStat)
    (fun θ hθ a ↦ by simp [exponentialFamilyMeasure_gaussianMeanVarNatParam _ (hS θ hθ a)])
    (fun θ hθ a ↦ gaussianMeanVarNatParam_mem_interior_naturalParameterSpace _ (hS θ hθ a))
    fun j ↦ by rw [IdentTask.alt_restrict]; exact Set.inter_subset_right
  -- every model has a unique best arm, hence a finite characteristic time
  have h_best (θ) (hθ : θ ∈ ((baiTask Bandits.gaussianMeanVarBandit
      fun (θ : α → ℝ × ℝ≥0) a ↦ (θ a).1).restrict S).M) :
      θ ∈ S ∧ ∃ i, ∀ b ≠ i, (θ b).1 < (θ i).1 := by
    rw [IdentTask.M_restrict, M_baiTask] at hθ
    exact ⟨hθ.2, hθ.1⟩
  have h_att (θ) (hθ : θ ∈ ((baiTask Bandits.gaussianMeanVarBandit
      fun (θ : α → ℝ × ℝ≥0) a ↦ (θ a).1).restrict S).M) :
      ((baiTask Bandits.gaussianMeanVarBandit fun θ a ↦ (θ a).1).restrict
        S).AttainsCharTime A θ := by
    obtain ⟨hθS, i, hi⟩ := h_best θ hθ
    exact h θ hθ hθS i (by rwa [IdentTask.correct_restrict, correct_baiTask_eq_singleton_iff])
  refine ⟨alg, A, hA, fun δ hδ ↦ (hcorrect δ hδ.le).isDeltaPAC
    (fun _ _ ↦ (Set.to_countable _).measurableSet) fun θ hθ ↦ ?_, h_att⟩
  obtain ⟨hθS, i, hi⟩ := h_best θ hθ
  exact (h_att θ hθ).stopsAS
    (charTime_baiTask_gaussianMeanVarBandit_restrict_ne_top hS (hS θ hθS) hi) δ hδ

end BestArm

end LMLExplore.Identification
