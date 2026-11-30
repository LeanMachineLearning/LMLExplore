/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.Identification.Task.TransportationCost
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.EValues.BipolarRate.Design.WeakCompact
import LMLExplore.Identification.Task.DesignRate.Basic

/-!
# The rate of the designs of an identification task with alternatives in a weakly compact set

At a model `θ` of an identification task, the rate `D*` of the designs of the laws of the arms at
`θ` against the laws of the arms at the alternatives to an answer `i` is at most the value
`D(θ, ¬i)` of the pure exploration game, and at most `1 / T*(θ)` when `i` is correct
(`LMLExplore.Identification.IdentTask.designRate_le_answerValue`,
`LMLExplore.Identification.IdentTask.designRate_le_inv_charTime`). Let the observations live in a
pseudo-metrizable space `𝓨` with its Borel σ-algebra, and let the laws of the arms at the
alternatives to `i` lie in a set `K` of instances that is compact for the product of the
topologies of convergence in distribution. If, at the laws of the arms at `θ`, the costs
`Ψ_w = ⨅ λ, ∑ a, w a KL(ν_a(θ), λ a)` are the same for `λ` in `K` and for `λ` the laws at the
alternatives to `i`, for every allocation `w` with rational coordinates, then these bounds are
equalities, the second when `i` is the single correct answer of `θ` [EVR26, Note 55, Corollary 9].
Compact sets of alternatives are the case of `K` the set of their laws.

## Main statements

* `LMLExplore.Identification.IdentTask.designRate_eq_answerValue_of_isCompact`: where the
  alternatives to `i` lie in a weakly compact set with the same costs, the rate of the designs
  against them is `D(θ, ¬i)`.
* `LMLExplore.Identification.IdentTask.designRate_eq_inv_charTime_of_isCompact`: if moreover `i`
  is the single correct answer of `θ`, it is `1 / T*(θ)`.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the
paper project `RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Corollary 9.
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} [TopologicalSpace 𝓨]
  [PseudoMetrizableSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨] (task : IdentTask α Θ ℐ 𝓨)
  {θ : Θ} {i : ℐ} {K : Set (α → ProbabilityMeasure 𝓨)}

/-- **The rate of the designs is the value of the game where the alternatives lie in a weakly
compact set** [EVR26, Note 55, Corollary 9]. On a pseudo-metrizable observation space with its
Borel σ-algebra, let the laws of the arms at the alternatives to the answer `i` lie in a set `K`
of instances that is compact for the product of the topologies of convergence in distribution,
with `⨅ λ ∈ K, ∑ a, w a KL(ν_a(θ), λ a) = ⨅ λ ∈ ¬i, ∑ a, w a KL(ν_a(θ), ν_a(λ))` for every
allocation `w` with rational coordinates. Then, at the model `θ`, the rate of the designs against
the alternatives to `i` is the value `D(θ, ¬i)` of the pure exploration game. -/
theorem designRate_eq_answerValue_of_isCompact (hK : IsCompact K)
    (hΛK : (fun θ' a ↦ task.ν θ' a) '' task.alt i ⊆ (fun ν a ↦ (ν a : Measure 𝓨)) '' K)
    (hw : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
      weightedKLInf (fun a ↦ task.ν θ a) ((fun ν a ↦ (ν a : Measure 𝓨)) '' K)
          (fun a ↦ (w a).toNNReal) =
        weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal)) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      (task.answerValue θ i : EReal) := by
  rw [designRate_eq_iSup_weightedKLInf_of_isCompact hK hΛK hw,
    task.iSup_weightedKLInf_eq_answerValue θ i]

/-- **`D* = 1 / T*` where the alternatives lie in a weakly compact set** [EVR26, Note 55,
Corollary 9; GK16]. On a pseudo-metrizable observation space with its Borel σ-algebra, let the
laws of the arms at the alternatives to `i`, the single correct answer of the model `θ`, lie in a
set `K` of instances that is compact for the product of the topologies of convergence in
distribution, with
`⨅ λ ∈ K, ∑ a, w a KL(ν_a(θ), λ a) = ⨅ λ ∈ ¬i, ∑ a, w a KL(ν_a(θ), ν_a(λ))` for every allocation
`w` with rational coordinates. Then the rate of the designs against the alternatives to `i` is the
inverse `1 / T*(θ)` of the characteristic time. -/
theorem designRate_eq_inv_charTime_of_isCompact (hi : task.correct θ = {i}) (hK : IsCompact K)
    (hΛK : (fun θ' a ↦ task.ν θ' a) '' task.alt i ⊆ (fun ν a ↦ (ν a : Measure 𝓨)) '' K)
    (hw : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
      weightedKLInf (fun a ↦ task.ν θ a) ((fun ν a ↦ (ν a : Measure 𝓨)) '' K)
          (fun a ↦ (w a).toNNReal) =
        weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal)) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      ((task.charTime θ)⁻¹ : ℝ≥0∞) := by
  rw [task.designRate_eq_answerValue_of_isCompact hK hΛK hw,
    task.charTime_eq_inv_answerValue hi, inv_inv]

end LMLExplore.Identification.IdentTask
