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

A model can have several correct answers. The rate `D*_i(θ)` of the answer `i` is the constant `D*`
against the alternatives to `i`, and `D_max(θ) = ⨆ i, D*_i(θ)` is the largest of these rates
[EVR26, Note 59]. At an admissible model with a single correct answer, `D_max = D*`.

## Main definitions

* `LMLExplore.Identification.IdentTask.answerRate task θ i`: the rate `D*_i(θ)` of the answer `i`.
* `LMLExplore.Identification.IdentTask.maxRate task θ`: the largest rate `D_max(θ)` of an answer.

## Main statements

* `LMLExplore.Identification.IdentTask.weightedKLInf_toNNReal_eq_altCost`: `Ψ_w` at the laws of the
  arms at `θ`, against the laws of the arms at the alternatives to `i`, is the cost `D(θ, w, ¬i)` of
  the alternatives.
* `LMLExplore.Identification.IdentTask.iSup_weightedKLInf_eq_answerValue`: the entropy constant
  `⨆ w ∈ Δ, Ψ_w` at the laws of the arms at `θ`, against the laws of the arms at the alternatives
  to `i`, is the value `D(θ, ¬i)` of the pure exploration game.
* `LMLExplore.Identification.IdentTask.answerRate_le_answerValue`: the rate `D*_i(θ)` of the designs
  against the alternatives to `i` is at most the value `D(θ, ¬i)` of the pure exploration game.
* `LMLExplore.Identification.IdentTask.designRate_le_inv_charTime`: for a correct answer `i` of
  `θ`, the rate of the designs against the alternatives to `i` is at most `1 / T*(θ)`.
* `LMLExplore.Identification.IdentTask.maxRate_eq_iSup_correct`,
  `LMLExplore.Identification.IdentTask.maxRate_eq_answerRate`: at an admissible model, only the
  correct answers contribute to the largest rate, which is `D*` if there is a single one.
* `LMLExplore.Identification.IdentTask.maxRate_le_gameValue`: at an admissible model,
  `D_max(θ) ≤ D(θ) = 1 / T*(θ)`.
* `LMLExplore.Identification.IdentTask.answerRate_le_answerRate_comap`,
  `LMLExplore.Identification.IdentTask.maxRate_le_maxRate_comap`: the rates of a pullback
  `task.comap f` are at least those of the task at the image, with equality if the range of `f`
  contains the alternatives (`IdentTask.answerRate_comap_of_alt_subset_range`,
  `IdentTask.maxRate_comap_of_alt_subset_range`).

## Implementation notes

The definitions of `D*_i` and `D_max` are adapted from
`EValuesResearch/Results/SeveralAnswers/Basic.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 41,
  `results/41-several-arms-bipolar-rate.md`, Section 3, and Note 59,
  `results/59-several-correct-answers.md`, Section 1.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨) {θ : Θ} {i j : ℐ}

/-! ### The rate of an answer and the largest rate -/

/-- The rate `D*_i(θ) = D*(θ, ¬i)` of the answer `i` at the model `θ`: the rate of the designs of
the laws of the arms at `θ` against the laws of the arms at the alternatives to `i`
[EVR26, Note 59, Section 1]. It vanishes if `θ` is an alternative to `i`
(`answerRate_eq_zero_of_mem_alt`), and is `⊤` if `i` has no alternatives and there is an arm
(`answerRate_eq_top_of_alt_eq_empty`). -/
noncomputable def answerRate (θ : Θ) (i : ℐ) : EReal :=
  designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)

/-- The largest rate `D_max(θ) = ⨆ i, D*_i(θ)` of an answer at the model `θ`
[EVR26, Note 59, Section 1]. At an admissible model that has a correct answer, it is the
supremum of the rates of the correct answers (`maxRate_eq_iSup_correct`). -/
noncomputable def maxRate (θ : Θ) : EReal := ⨆ i, task.answerRate θ i

lemma answerRate_def (θ : Θ) (i : ℐ) : task.answerRate θ i =
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) := (rfl)

lemma maxRate_def (θ : Θ) : task.maxRate θ = ⨆ i, task.answerRate θ i := (rfl)

lemma answerRate_nonneg (θ : Θ) (i : ℐ) : 0 ≤ task.answerRate θ i := designRate_nonneg _ _

/-- The rate of an answer without alternatives is `⊤`. -/
lemma answerRate_eq_top_of_alt_eq_empty [Nonempty α] (h : task.alt i = ∅) (θ : Θ) :
    task.answerRate θ i = ⊤ := by
  rw [answerRate_def, h, Set.image_empty, designRate_empty]

/-- An answer with fewer alternatives has a larger rate. -/
lemma answerRate_le_answerRate_of_alt_subset (h : task.alt i ⊆ task.alt j) (θ : Θ) :
    task.answerRate θ j ≤ task.answerRate θ i :=
  designRate_anti (Set.image_mono h)

lemma answerRate_le_maxRate (θ : Θ) (i : ℐ) : task.answerRate θ i ≤ task.maxRate θ :=
  le_iSup (task.answerRate θ) i

lemma maxRate_le_iff {c : EReal} : task.maxRate θ ≤ c ↔ ∀ i, task.answerRate θ i ≤ c :=
  iSup_le_iff

lemma maxRate_nonneg [Nonempty ℐ] (θ : Θ) : 0 ≤ task.maxRate θ :=
  (task.answerRate_nonneg θ (Classical.arbitrary ℐ)).trans (task.answerRate_le_maxRate θ _)

/-- Restricting the admissible models can only increase the rate of an answer. -/
lemma answerRate_le_answerRate_restrict (S : Set Θ) (θ : Θ) (i : ℐ) :
    task.answerRate θ i ≤ (task.restrict S).answerRate θ i := by
  rw [answerRate_def, answerRate_def, alt_restrict, ν_restrict]
  exact designRate_anti (Set.image_mono Set.inter_subset_left)

/-- Restricting the admissible models can only increase the largest rate. -/
lemma maxRate_le_maxRate_restrict (S : Set Θ) (θ : Θ) :
    task.maxRate θ ≤ (task.restrict S).maxRate θ :=
  iSup_mono fun i ↦ task.answerRate_le_answerRate_restrict S θ i

section Comap

variable {Θ' : Type*} {f : Θ' → Θ}

/-- The alternatives of a pullback are mapped into the alternatives of the task, so the rate of an
answer at `θ` is at least its rate in the task at `f θ`. -/
lemma answerRate_le_answerRate_comap (θ : Θ') (i : ℐ) :
    task.answerRate (f θ) i ≤ (task.comap f).answerRate θ i := by
  simp only [answerRate_def, alt_comap, ν_comap]
  exact designRate_anti (Set.image_subset_iff.2 fun θ' hθ' ↦ ⟨f θ', hθ', rfl⟩)

/-- If every alternative to `i` is the image of a model under `f`, the rate of `i` in the pullback
is its rate in the task at the image. -/
lemma answerRate_comap_of_alt_subset_range (h : task.alt i ⊆ Set.range f) (θ : Θ') :
    (task.comap f).answerRate θ i = task.answerRate (f θ) i := by
  simp only [answerRate_def, alt_comap, ν_comap]
  rw [← Set.image_image (fun θ' a ↦ task.ν θ' a) f, Set.image_preimage_eq_of_subset h]

/-- The largest rate in a pullback is at least the largest rate in the task at the image. -/
lemma maxRate_le_maxRate_comap (θ : Θ') : task.maxRate (f θ) ≤ (task.comap f).maxRate θ :=
  iSup_mono fun i ↦ task.answerRate_le_answerRate_comap θ i

/-- If every alternative to an answer is the image of a model under `f`, the largest rate in the
pullback is the largest rate in the task at the image. -/
lemma maxRate_comap_of_alt_subset_range (h : ∀ i, task.alt i ⊆ Set.range f) (θ : Θ') :
    (task.comap f).maxRate θ = task.maxRate (f θ) :=
  iSup_congr fun i ↦ task.answerRate_comap_of_alt_subset_range (h i) θ

end Comap

/-! ### Comparison with the pure exploration game -/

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

/-- **The rate of the designs is at most the value of the game.** At the model `θ`, the rate
`D*_i(θ)` of the designs against the laws of the arms at the alternatives to the answer `i` is at
most the value `D(θ, ¬i) = sup_w inf_{λ ∈ ¬i} ∑ a, w a KL(ν_a(θ), ν_a(λ))` of the pure exploration
game. -/
theorem answerRate_le_answerValue (θ : Θ) (i : ℐ) :
    task.answerRate θ i ≤ (task.answerValue θ i : EReal) := by
  rw [answerRate_def, ← task.iSup_weightedKLInf_eq_answerValue θ i]
  exact designRate_le_iSup_weightedKLInf (task.isProbabilityMeasure_of_mem_image _)

/-- **The rate of the designs is at most the inverse of the characteristic time.** For a correct
answer `i` of the model `θ`, the rate of the designs against the laws of the arms at the
alternatives to `i` is at most `1 / T*(θ)`. -/
theorem designRate_le_inv_charTime (hi : i ∈ task.correct θ) :
    designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i) ≤
      ((task.charTime θ)⁻¹ : ℝ≥0∞) := by
  rw [charTime_def, inv_inv, ← answerRate_def]
  exact (task.answerRate_le_answerValue θ i).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (task.answerValue_le_gameValue hi))

/-- The rate of an answer vanishes at its alternatives. -/
lemma answerRate_eq_zero_of_mem_alt (hθ : θ ∈ task.alt i) : task.answerRate θ i = 0 :=
  ((task.answerRate_le_answerValue θ i).trans_eq
    (by simp [task.answerValue_eq_zero_of_mem_alt hθ])).antisymm (task.answerRate_nonneg θ i)

/-- **Only the correct answers contribute to the largest rate.** At an admissible model that has a
correct answer, `D_max(θ)` is the supremum of the rates of the correct answers. -/
theorem maxRate_eq_iSup_correct (hθ : θ ∈ task.M) (h : (task.correct θ).Nonempty) :
    task.maxRate θ = ⨆ i ∈ task.correct θ, task.answerRate θ i := by
  refine le_antisymm (task.maxRate_le_iff.2 fun i ↦ ?_)
    (iSup₂_le fun i _ ↦ task.answerRate_le_maxRate θ i)
  by_cases hi : i ∈ task.correct θ
  · exact le_iSup₂ (f := fun i (_ : i ∈ task.correct θ) ↦ task.answerRate θ i) i hi
  obtain ⟨j, hj⟩ := h
  rw [task.answerRate_eq_zero_of_mem_alt (task.mem_alt_iff.2 ⟨hθ, hi⟩)]
  exact (task.answerRate_nonneg θ j).trans
    (le_iSup₂ (f := fun i (_ : i ∈ task.correct θ) ↦ task.answerRate θ i) j hj)

/-- At an admissible model with the single correct answer `i`, the largest rate is the rate `D*` of
the designs against the alternatives to `i`. -/
theorem maxRate_eq_answerRate (hθ : θ ∈ task.M) (h : task.correct θ = {i}) :
    task.maxRate θ = task.answerRate θ i := by
  rw [task.maxRate_eq_iSup_correct hθ (h ▸ Set.singleton_nonempty i), h, iSup_singleton]

/-- At an admissible model, the largest rate `D_max(θ)` is at most the value `D(θ) = 1 / T*(θ)` of
the pure exploration game. -/
theorem maxRate_le_gameValue (hθ : θ ∈ task.M) : task.maxRate θ ≤ (task.gameValue θ : EReal) :=
  task.maxRate_le_iff.2 fun i ↦ (task.answerRate_le_answerValue θ i).trans <| by
    rw [task.gameValue_eq_iSup_answerValue hθ, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact le_iSup (task.answerValue θ) i

end LMLExplore.Identification.IdentTask
