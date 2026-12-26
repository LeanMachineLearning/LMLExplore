/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Regularity
public import LMLExplore.Identification.Task.Threshold.Basic
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Mean

/-!
# Thresholding is regular at the vectors of means with no mean at the threshold

For thresholding on vectors of means (`thresholdingTask ν id γ`), the value of the pure exploration
game and the optimal allocation have closed forms in the divergences `d_a(μ a, γ)` of the arms from
the threshold (`LMLExplore/Identification/Task/Threshold/Basic.lean`). If these divergences are of
class `C²` in the mean, the task satisfies the regularity condition (R) of
`IdentTask.IsRegularAt` at every vector of means with no mean equal to `γ`. This includes the arms
in one-parameter exponential families, which can differ from one arm to the other, and the Gaussian
arms with known variances.

## Main statements

* `LMLExplore.Identification.isRegularAt_thresholdingTask_restrict`: the condition (R) for arms with
  divergences `d_a` on open sets of means.
* `LMLExplore.Identification.isRegularAt_thresholdingTask_restrict_expFamily`: the condition (R) for
  arms in one-parameter exponential families.
* `LMLExplore.Identification.isRegularAt_thresholdingTask_gaussianReal`: the condition (R) for
  Gaussian arms with known variances [EVR26, Note 67, Section 8].

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/ExpFamily.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the variances are `1` and the threshold is
`0`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 8.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter

open scoped NNReal Topology

namespace LMLExplore.Identification

variable {α 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {S : α → Set ℝ} {d : α → ℝ → ℝ → ℝ} {γ : ℝ} {μ : α → ℝ} {s : Finset α}

/-- If no mean of `μ` is equal to `γ`, then near `μ` no mean is equal to `γ` and the set of the arms
with mean above `γ` is constant. -/
lemma eventually_forall_ne_and_forall_mem_iff_lt [Finite α] (hμγ : ∀ a, μ a ≠ γ)
    (hs : ∀ a, a ∈ s ↔ γ < μ a) :
    ∀ᶠ μ' in 𝓝 μ, (∀ a, μ' a ≠ γ) ∧ ∀ a, a ∈ s ↔ γ < μ' a := by
  simp_rw [← forall_and]
  refine eventually_all.2 fun a ↦ ?_
  have h_cont := (continuous_apply (A := fun _ : α ↦ ℝ) a).continuousAt (x := μ)
  rcases (hμγ a).lt_or_gt with h | h
  · filter_upwards [h_cont.eventually_lt_const h] with μ' hμ'
    exact ⟨hμ'.ne, iff_of_false (fun has ↦ h.not_gt ((hs a).1 has)) hμ'.not_gt⟩
  · filter_upwards [h_cont.eventually_const_lt h] with μ' hμ'
    exact ⟨hμ'.ne', iff_of_true ((hs a).2 h) hμ'⟩

variable [Fintype α] [Nonempty α]

/-- **The condition (R) for thresholding.** Let each arm `a` have a divergence `d a` on an open set
`S a` of means which contains the threshold `γ`. Let `μ` be a vector of means in these sets with no
mean equal to `γ`, whose correct answer is the set `s` of the arms with mean above `γ`. If
`x ↦ d a x γ` is of class `C²` at `μ a` for every arm `a`, then thresholding on the vectors of means
in the sets `S a` satisfies (R) at `μ`. -/
theorem isRegularAt_thresholdingTask_restrict (ν : (α → ℝ) → Kernel α 𝓨)
    [∀ μ, IsMarkovKernel (ν μ)] (hd : ∀ a, IsDivergenceOn (d a) (S a)) (hγ : ∀ a, γ ∈ S a)
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ S c) → (∀ c, μ' c ∈ S c) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal (d c (μ c) (μ' c)))
    (hμ : ∀ a, μ a ∈ S a) (h_diff : ∀ a, ContDiffAt ℝ 2 (d a · γ) (μ a))
    (hμγ : ∀ a, μ a ≠ γ) (hs : ∀ a, a ∈ s ↔ γ < μ a) :
    ((thresholdingTask ν id γ).restrict {μ' | ∀ c, μ' c ∈ S c}).IsRegularAt μ s := by
  refine IdentTask.isRegularAt_of_altCost_eq_iInf (c := fun μ' a ↦ d a (μ' a) γ)
    (fun a ↦ ContDiffAt.comp μ (g := fun x ↦ d a x γ) (h_diff a)
      (contDiff_apply ℝ (fun _ ↦ ℝ) a).contDiffAt)
    (fun a ↦ (hd a).pos (hμ a) (hγ a) (hμγ a)) ?_
  filter_upwards [eventually_forall_ne_and_forall_mem_iff_lt hμγ hs, eventually_all.2 fun a ↦
    (continuous_apply a).continuousAt.eventually_mem ((hd a).isOpen.mem_nhds (hμ a))]
    with μ' ⟨h1, h2⟩ h3 w hw
  exact altCost_thresholdingTask_restrict ν hd hγ h3 (hν μ' · h3) h1 h2 (mem_simplex_iff.1 hw).1

/-- **The condition (R) for thresholding in exponential families.** Let the arm `a` belong to the
exponential family of `ρ a` with statistic `T a`, whose set of means contains the threshold `γ`. Let
`μ` be a vector of means of these families with no mean equal to `γ`, whose correct answer is the
set `s` of the arms with mean above `γ`. Then thresholding on the vectors of means of the families
satisfies (R) at `μ`. -/
theorem isRegularAt_thresholdingTask_restrict_expFamily (ν : (α → ℝ) → Kernel α 𝓨)
    [∀ μ, IsMarkovKernel (ν μ)] {ρ : α → Measure 𝓨} {T : α → 𝓨 → ℝ}
    (hγ : ∀ a, γ ∈ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ μ' : α → ℝ, (∀ c, μ c ∈ (ρ c).expFamilyMeans (T c)) →
      (∀ c, μ' c ∈ (ρ c).expFamilyMeans (T c)) →
      ∀ c, klDiv (ν μ c) (ν μ' c) = ENNReal.ofReal ((ρ c).expFamilyDiv (T c) (μ c) (μ' c)))
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) (hμγ : ∀ a, μ a ≠ γ)
    (hs : ∀ a, a ∈ s ↔ γ < μ a) :
    ((thresholdingTask ν id γ).restrict
      {μ' | ∀ c, μ' c ∈ (ρ c).expFamilyMeans (T c)}).IsRegularAt μ s := by
  have hT (a : α) := Measure.not_ae_eq_const_of_mem_expFamilyMeans (hμ a) (hγ a) (hμγ a)
  exact isRegularAt_thresholdingTask_restrict ν (fun a ↦ isDivergenceOn_expFamilyDiv (hT a)) hγ hν
    hμ (fun a ↦ (analyticAt_id.expFamilyDiv analyticAt_const (hT a) (hμ a) (hγ a)).contDiffAt) hμγ
    hs

/-- **The condition (R) for Gaussian thresholding** [EVR26, Note 67, Section 8]. For Gaussian arms
with variances `v a ≠ 0` and a vector of means `μ` with no mean equal to `γ`, whose correct answer
is the set `s` of the arms with mean above `γ`, thresholding satisfies (R) at `μ`. The value of the
game and the optimal allocation are `gameValue_thresholdingTask_gaussianReal` and
`optAlloc_thresholdingTask_gaussianReal`. -/
theorem isRegularAt_thresholdingTask_gaussianReal {ν : (α → ℝ) → Kernel α ℝ}
    [∀ μ, IsMarkovKernel (ν μ)] {v : α → ℝ≥0} (hv : ∀ a, v a ≠ 0)
    (hν : ∀ μ a, ν μ a = gaussianReal (μ a) (v a)) (hμγ : ∀ a, μ a ≠ γ)
    (hs : ∀ a, a ∈ s ↔ γ < μ a) :
    (thresholdingTask ν id γ).IsRegularAt μ s := by
  refine IdentTask.isRegularAt_of_altCost_eq_iInf (c := fun μ' a ↦ (μ' a - γ) ^ 2 / (2 * v a))
    (fun a ↦ by fun_prop) (fun a ↦ ?_) ?_
  · have := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv a))
    have := sub_ne_zero.2 (hμγ a)
    positivity
  · filter_upwards [eventually_forall_ne_and_forall_mem_iff_lt hμγ hs] with μ' ⟨h1, h2⟩ w hw
    simpa only [mul_div_assoc] using
      altCost_thresholdingTask_gaussianReal hv hν h1 h2 (mem_simplex_iff.1 hw).1

end LMLExplore.Identification
