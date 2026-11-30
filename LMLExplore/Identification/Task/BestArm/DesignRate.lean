/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.Identification.Task.BestArm.Basic
public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.Identification.Task.DesignRate.ExpFamily
import LMLExplore.Identification.Task.Expert.ExpFamily
import LMLExplore.Identification.Task.ExpFamily

/-!
# The rate of the designs of best arm identification in an exponential family

In best arm identification with arms in the exponential family of a measure `ρ` and a measurable
statistic `T` that is not `ρ`-almost everywhere constant, on the vectors of means of the family
(`(baiTask ν id).restrict`, with `ν μ c` the member of mean `μ c`), the cost `D(μ', w, ¬a)` of the
alternatives is continuous in `μ'` at every vector of means `μ` with unique best arm `a`
(`LMLExplore.Identification.continuousWithinAt_altCost_baiTask_restrict`, from the closed form of
[GK16, Lemma 3]). Hence this task is a case of the results on the designs of the tasks on per-arm
exponential families (`LMLExplore/Identification/Task/DesignRate/ExpFamily.lean`,
`LMLExplore/Identification/Task/Expert/ExpFamily.lean`), with no assumption on the divergence `d` of
the family at the endpoints of the means [EVR26, Note 55, Corollary 10]: at `μ`, against the laws of
the arms at the alternatives to `a`, the growth of the designs proportional to `x` is
`⨅ λ ∈ ¬a, ∑ c, x c d(μ c, λ c)`, the rate of the designs is `D* = 1 / T*(μ)`, and one sequence of
experts determines `D*` at every vector of means with a unique best arm, for that arm. No algorithm
and no property of the optimal allocations are used.

## Main statements

In the namespace `LMLExplore.Identification`:

* `designGrowth_baiTask_restrict_eq_iInf_sum_mul_expFamilyDiv`: the growth of the designs.
* `designRate_baiTask_restrict_eq_inv_charTime`: `D* = 1 / T*(μ)`.
* `exists_isExpert_determinesDesignRate_baiTask_restrict`: one sequence of experts determines `D*`
  at every vector of means with a unique best arm, for that arm.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DesignExpFamily.lean` (commit `cb8238f`)
in the paper project `RemyDegenne/evalues_research`, rewritten on the API of LMLExplore as
corollaries of the results for every task on per-arm exponential families.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Corollary 10.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {ρ : Measure 𝓨} {T : 𝓨 → ℝ} (ν : (α → ℝ) → Kernel α 𝓨) [∀ μ, IsMarkovKernel (ν μ)]
  {μ : α → ℝ} {a : α}

/-- In best arm identification with arms in an exponential family, the cost of the alternatives to
the unique best arm `a` of a vector of means `μ` of the family is lower semicontinuous at `μ` on the
vectors of means of the family, for every vector of nonnegative weights. -/
private lemma lowerSemicontinuousWithinAt_altCost_baiTask_restrict
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hν : ∀ μ : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) →
      ∀ c, ν μ c = ρ.expFamily T (ρ.natParam T (μ c)))
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (ha : ∀ b ≠ a, μ b < μ a) {w : α → ℝ} (hw : 0 ≤ w) :
    LowerSemicontinuousWithinAt (fun μ' ↦
      ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).altCost μ' w a)
      (univ.pi fun _ ↦ ρ.expFamilyMeans T) μ := by
  refine IdentTask.lowerSemicontinuousWithinAt_altCost_of_forall_mem_simplex _ (fun v hv ↦ ?_) hw
  have hcont := continuousWithinAt_altCost_baiTask_restrict ν hT
    (fun μ μ' hμ hμ' ↦ klDiv_eq_ofReal_expFamilyDiv hν μ' hμ' μ hμ) hμ ha hv
  exact (hcont.comp (f := fun μ' ↦ (μ', v)) (Continuous.prodMk_left v).continuousWithinAt
    fun μ' _ ↦ ⟨mem_univ μ', hv⟩).lowerSemicontinuousWithinAt

/-- **The growth of the designs of best arm identification in an exponential family**, part of
[EVR26, Note 55, Corollary 10]. In best arm identification on the vectors of means of the
exponential family of `ρ` and a measurable statistic `T` that is not `ρ`-almost everywhere constant,
let `a` be the unique best arm of a vector of means `μ` of the family. Then the growth of the
designs proportional to `x`, at the laws of the arms at `μ` and against the laws of the arms at the
alternatives to `a`, is `⨅ λ ∈ ¬a, ∑ c, x c d(μ c, λ c)`, for every `x`. -/
theorem designGrowth_baiTask_restrict_eq_iInf_sum_mul_expFamilyDiv
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hTm : Measurable T)
    (hν : ∀ μ : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) →
      ∀ c, ν μ c = ρ.expFamily T (ρ.natParam T (μ c)))
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (ha : ∀ b ≠ a, μ b < μ a) (x : α → ℝ≥0) :
    designGrowth (fun c ↦ ν μ c) ((fun μ' c ↦ ν μ' c) ''
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).alt a) x =
      ((⨅ μ' ∈ ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).alt a,
        ∑ c, (x c : ℝ≥0∞) * ENNReal.ofReal (ρ.expFamilyDiv T (μ c) (μ' c)) : ℝ≥0∞) : EReal) := by
  have h := IdentTask.designGrowth_eq_iInf_sum_mul_expFamilyDiv
    (task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T})
    (S := fun _ ↦ ρ.expFamilyMeans T) (fun _ ↦ hTm) (fun _ ↦ subset_rfl) (by simpa using hν)
    (by simp) (fun c ↦ Measure.expFamilyMeans_mem_nhds hT (hμ c))
    (lowerSemicontinuousWithinAt_altCost_baiTask_restrict ν hT hν hμ ha
      fun c ↦ (x c).coe_nonneg)
  simpa only [IdentTask.ν_restrict, ν_baiTask] using h

/-- **`D* = 1 / T*` for best arm identification in an exponential family**, part of [EVR26, Note 55,
Corollary 10]. In best arm identification on the vectors of means of the exponential family of `ρ`
and a measurable statistic `T` that is not `ρ`-almost everywhere constant, let `a` be the unique
best arm of a vector of means `μ` of the family. Then the rate of the designs, at the laws of the
arms at `μ` and against the laws of the arms at the alternatives to `a`, is the inverse `1 / T*(μ)`
of the characteristic time [GK16]. -/
theorem designRate_baiTask_restrict_eq_inv_charTime (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hTm : Measurable T)
    (hν : ∀ μ : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) →
      ∀ c, ν μ c = ρ.expFamily T (ρ.natParam T (μ c)))
    (hμ : ∀ c, μ c ∈ ρ.expFamilyMeans T) (ha : ∀ b ≠ a, μ b < μ a) :
    designRate (fun c ↦ ν μ c) ((fun μ' c ↦ ν μ' c) ''
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).alt a) =
      ((((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).charTime μ)⁻¹ :
        ℝ≥0∞) := by
  have h := IdentTask.designRate_eq_inv_charTime_expFamily
    (task := (baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T})
    (S := fun _ ↦ ρ.expFamilyMeans T)
    (by rw [IdentTask.correct_restrict]; exact (correct_baiTask_eq_singleton_iff ν id).2 ha)
    (fun _ ↦ hTm) (fun _ ↦ subset_rfl) (by simpa using hν) (by simp)
    (fun c ↦ Measure.expFamilyMeans_mem_nhds hT (hμ c))
    fun w hw _ ↦ lowerSemicontinuousWithinAt_altCost_baiTask_restrict ν hT hν hμ ha
      (simplex_subset_nonneg hw)
  simpa only [IdentTask.ν_restrict, ν_baiTask] using h

/-- **Experts for best arm identification in an exponential family**, part of [EVR26, Note 55,
Corollary 10]. In best arm identification on the vectors of means of the exponential family of `ρ`
and a measurable statistic `T` that is not `ρ`-almost everywhere constant, some sequence of experts
determines `D*` at every vector of means of the family with a unique best arm, for that arm. -/
theorem exists_isExpert_determinesDesignRate_baiTask_restrict [Nonempty α]
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hTm : Measurable T)
    (hν : ∀ μ : α → ℝ, (∀ c, μ c ∈ ρ.expFamilyMeans T) →
      ∀ c, ν μ c = ρ.expFamily T (ρ.natParam T (μ c))) :
    ∃ (j : ℕ → α) (N : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ c, Fin (N e c)) → 𝓨) → ℝ),
      (∀ e, ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).IsExpert
        (j e) (N e) (g e)) ∧
      ∀ (μ : α → ℝ) (a : α), (∀ c, μ c ∈ ρ.expFamilyMeans T) → (∀ b ≠ a, μ b < μ a) →
        ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T}).DeterminesDesignRate
          j N g μ a := by
  obtain ⟨j, N, g, hg, h⟩ := IdentTask.exists_isExpert_determinesDesignRate_expFamily
    ((baiTask ν id).restrict {μ' | ∀ c, μ' c ∈ ρ.expFamilyMeans T})
    (S := fun _ ↦ ρ.expFamilyMeans T) (fun _ ↦ hTm) (fun _ ↦ subset_rfl) (by simpa using hν)
    (by simp)
  exact ⟨j, N, g, hg, fun μ a hμ ha ↦ h μ a (fun c ↦ Measure.expFamilyMeans_mem_nhds hT (hμ c))
    fun w hw _ ↦ lowerSemicontinuousWithinAt_altCost_baiTask_restrict ν hT hν hμ ha
      (simplex_subset_nonneg hw)⟩

end LMLExplore.Identification
