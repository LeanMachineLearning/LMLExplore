/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.TestEnvelope
public import LMLExplore.Identification.Task.TransportationCost
import LMLExplore.Identification.Task.DesignRate.Basic

/-!
# The rate of the designs of an identification task from test functions

At a model `θ` of an identification task, the rate `D*` of the designs of the laws of the arms at
`θ` against the laws of the arms at the alternatives to an answer `i` is at most the value
`D(θ, ¬i)` of the pure exploration game, and at most `1 / T*(θ)` when `i` is correct
(`LMLExplore.Identification.IdentTask.designRate_le_answerValue`,
`LMLExplore.Identification.IdentTask.designRate_le_inv_charTime`). Let `G a` be a set of
measurable test functions of the arm `a`, integrable under the laws of the arm at the alternatives
to `i`. At the allocation `w`, `D(θ, w, ¬i)` is `Ψ_w = ⨅ λ ∈ ¬i, ∑ a, w a KL(ν_a(θ), ν_a(λ))`
at the laws of the arms at `θ`, and its envelope `Ψ^G_w` on the boxes of the test functions
around these laws is at most `Ψ_w` (`ProbabilityTheory.testEnvelope`). If `Ψ^G_w = Ψ_w` at the
allocations `w` with rational coordinates, a lower semicontinuity of the costs for the topology of
the test functions, the bounds are equalities, the second when `i` is the single correct answer
of `θ` [EVR26, Note 55, Proposition 8].

## Main statements

* `LMLExplore.Identification.IdentTask.designRate_eq_answerValue_of_testEnvelope_eq`: if
  `Ψ^G_w = Ψ_w` at the rational allocations, the rate of the designs against the alternatives to
  `i` is `D(θ, ¬i)`.
* `LMLExplore.Identification.IdentTask.designRate_eq_inv_charTime_of_testEnvelope_eq`: if
  moreover `i` is the single correct answer of `θ`, the rate of the designs against the
  alternatives to `i` is `1 / T*(θ)`.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DesignTestFunctions.lean` (commit
`cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, arXiv:1602.04589.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Proposition 8.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨) {θ : Θ} {i : ℐ} {G : α → Set (𝓨 → ℝ)}

/-- **The rate of the designs is the value of the game where the costs are semicontinuous for the
test functions** [EVR26, Note 55, Proposition 8]. Let the test functions `G a` be measurable and
integrable under the laws of the arms at the alternatives to the answer `i`. If, at the laws of the
arms at `θ` and against the laws of the arms at the alternatives to `i`, `Ψ^G_w = Ψ_w` for every
allocation `w` with rational coordinates, then the rate of the designs against the alternatives to
`i` is the value `D(θ, ¬i)` of the pure exploration game. -/
theorem designRate_eq_answerValue_of_testEnvelope_eq (hGm : ∀ a, ∀ g ∈ G a, Measurable g)
    (hGi : ∀ θ' ∈ task.alt i, ∀ a, ∀ g ∈ G a, Integrable g (task.ν θ' a))
    (h : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
      testEnvelope G (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal) =
        weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal)) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      (task.answerValue θ i : EReal) := by
  rw [designRate_eq_iSup_weightedKLInf_of_testEnvelope_eq (by
    rintro _ ⟨θ', -, rfl⟩ a
    infer_instance) hGm (by
    rintro _ ⟨θ', hθ', rfl⟩ a g hg
    exact hGi θ' hθ' a g hg) h, task.iSup_weightedKLInf_eq_answerValue θ i]

/-- **`D* = 1 / T*` where the costs are semicontinuous for the test functions**
[EVR26, Note 55, Proposition 8; GK16]. Let the test functions `G a` be measurable and integrable
under the laws of the arms at the alternatives to `i`, the single correct answer of the model `θ`.
If, at the laws of the arms at `θ` and against the laws of the arms at the alternatives to `i`,
`Ψ^G_w = Ψ_w` for every allocation `w` with rational coordinates, then the rate of the designs
against the alternatives to `i` is the inverse `1 / T*(θ)` of the characteristic time. -/
theorem designRate_eq_inv_charTime_of_testEnvelope_eq (hi : task.correct θ = {i})
    (hGm : ∀ a, ∀ g ∈ G a, Measurable g)
    (hGi : ∀ θ' ∈ task.alt i, ∀ a, ∀ g ∈ G a, Integrable g (task.ν θ' a))
    (h : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
      testEnvelope G (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal) =
        weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
          (fun a ↦ (w a).toNNReal)) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) =
      ((task.charTime θ)⁻¹ : ℝ≥0∞) := by
  rw [task.designRate_eq_answerValue_of_testEnvelope_eq hGm hGi h,
    task.charTime_eq_inv_answerValue hi, inv_inv]

end LMLExplore.Identification.IdentTask
