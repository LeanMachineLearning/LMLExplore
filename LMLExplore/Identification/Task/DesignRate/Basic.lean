/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.Identification.Task.TransportationCost

/-!
# The rate of the designs of an identification task

At a model `θ` of an identification task, the instances against which an answer `i` must be
defended are the laws of the arms at the alternatives to `i`. The rate of the designs
`ProbabilityTheory.designRate` of the laws of the arms at `θ` against those instances is the
constant `D*` of the Wald inequality with a design, which bounds the expected logarithm of an
e-variable at a stopping time of an algorithm that samples the arms adaptively [EVR26, Note 41].
This file compares it with the characteristic time `T*(θ)` of Garivier and Kaufmann:
`D* ≤ D(θ, ¬i) ≤ 1 / T*(θ)`, so that a lower bound on the sample complexity with the constant
`1 / D*` is at least the bound `T*(θ) kl(δ, 1 - δ)` [DS26, Corollary 6.8; GK16].

## Main statements

* `LMLExplore.Identification.IdentTask.weightedKLInf_toNNReal_eq_altCost`: `Ψ_w` at the laws of the
  arms at `θ`, against the laws of the arms at the alternatives to `i`, is the cost `D(θ, w, ¬i)` of
  the alternatives.
* `LMLExplore.Identification.IdentTask.iSup_weightedKLInf_eq_answerValue`: the entropy constant
  `⨆ w ∈ Δ, Ψ_w` at the laws of the arms at `θ`, against the laws of the arms at the alternatives
  to `i`, is the value `D(θ, ¬i)` of the pure exploration game.
* `LMLExplore.Identification.IdentTask.designRate_le_answerValue`: the rate of the designs against
  the alternatives to `i` is at most the value `D(θ, ¬i)` of the pure exploration game.
* `LMLExplore.Identification.IdentTask.designRate_le_inv_charTime`: for a correct answer `i` of
  `θ`, the rate of the designs against the alternatives to `i` is at most `1 / T*(θ)`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 41,
  `results/41-several-arms-bipolar-rate.md`, Section 3.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨) {θ : Θ} {i : ℐ}

/-- At the laws of the arms at the model `θ`, against the laws of the arms at the alternatives to
the answer `i`, `Ψ_w = ⨅ λ ∈ ¬i, ∑ a, w a KL(ν_a(θ), ν_a(λ))` is the cost `D(θ, w, ¬i)` of the
alternatives at `w`, a negative weight counting as `0`. -/
theorem weightedKLInf_toNNReal_eq_altCost (θ : Θ) (w : α → ℝ) (i : ℐ) :
    weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
      (fun a ↦ (w a).toNNReal) = task.altCost θ w i := by
  rw [weightedKLInf_def, iInf_image, altCost_def]
  simp_rw [cost_def, ENNReal.ofNNReal_toNNReal]

/-- At the laws of the arms at the model `θ`, against the laws of the arms at the alternatives to
the answer `i`, the supremum over the simplex of `Ψ_w = ⨅ λ ∈ ¬i, ∑ a, w a KL(ν_a(θ), ν_a(λ))` is
the value `D(θ, ¬i)` of the pure exploration game. -/
theorem iSup_weightedKLInf_eq_answerValue (θ : Θ) (i : ℐ) :
    ⨆ w ∈ LMLExplore.simplex α, weightedKLInf (fun a ↦ task.ν θ a)
      ((fun θ' a ↦ task.ν θ' a) '' task.alt i) (fun a ↦ (w a).toNNReal) = task.answerValue θ i := by
  simp_rw [weightedKLInf_toNNReal_eq_altCost, answerValue_def]

/-- **The rate of the designs is at most the value of the game.** At the model `θ`, the rate of
the designs against the laws of the arms at the alternatives to the answer `i` is at most the
value `D(θ, ¬i) = sup_w inf_{λ ∈ ¬i} ∑ a, w a KL(ν_a(θ), ν_a(λ))` of the pure exploration game.
-/
theorem designRate_le_answerValue (θ : Θ) (i : ℐ) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) ≤
      (task.answerValue θ i : EReal) := by
  rw [← task.iSup_weightedKLInf_eq_answerValue θ i]
  exact designRate_le_iSup_weightedKLInf (task.isProbabilityMeasure_of_mem_image _)

/-- **The rate of the designs is at most the inverse of the characteristic time.** For a correct
answer `i` of the model `θ`, the rate of the designs against the laws of the arms at the
alternatives to `i` is at most `1 / T*(θ)`. -/
theorem designRate_le_inv_charTime (hi : i ∈ task.correct θ) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) ≤
      ((task.charTime θ)⁻¹ : ℝ≥0∞) := by
  rw [charTime_def, inv_inv]
  exact (task.designRate_le_answerValue θ i).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (task.answerValue_le_gameValue hi))

end LMLExplore.Identification.IdentTask
