/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Continuity
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.MeasureTheory.MeasurableSpace.Selection
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Measurable selection of the optimal allocations

The plug-in sampling rules, such as Track-and-Stop (`Identification/TrackAndStop.lean`), follow the
targets `w(θ̂)`, where `θ̂` is the current estimate of the model and `w(θ)` is an optimal allocation
of the answer `rec θ` at `θ`, a point of `w*(θ, ¬rec θ)`. These targets must be measurable functions
of the observations. When `w*(θ, ¬i)` has several points, a selection of them need not be
continuous, so that its measurability needs a proof.

This file shows that a measurable `w` exists as soon as the cost of the alternatives
`(θ, w) ↦ D(θ, w, ¬i)` is upper semicontinuous on `s ×ˢ simplex α`, for a set of models `s`, and
that the value `θ ↦ D(θ, ¬i)` of the game of the answer `i` is then measurable along the measurable
maps with values in `s` [EVR26, Note 67]. No measurability of `s` is needed. The upper
semicontinuity holds when `θ ↦ KL(ν_a(θ), ν_a(θ'))` is finite and continuous on `s` for every arm
`a` and every alternative `θ'` to `i` (`IdentTask.upperSemicontinuousOn_biInf_cost`).

## Main statements

* `IdentTask.measurable_answerValue_comp`: `x ↦ D(g x, ¬i)` is measurable, for a measurable map `g`
  with values in `s`.
* `IdentTask.exists_measurable_forall_mem_optAlloc`: for a nonempty set of arms, there is a
  measurable map `w` from the models to the allocations with `w θ ∈ w*(θ, ¬i)` for every `θ ∈ s`.
* `IdentTask.exists_measurable_forall_mem_optAlloc_rec`: the same for `w θ ∈ w*(θ, ¬rec θ)`, where
  `rec` is a measurable map from the models to countably many answers.

## Implementation notes

The target maps are defined on all the models, as `IdentTask.trackAndStop` and
`IdentTask.cTrackAndStop` need. If `est` is a measurable estimator with values in `s`, then
`w ∘ est` is a measurable selection of the optimal allocations at the estimates.

The selection is `IsClosed.exists_measurable_forall_mem_isMaxOn`, a consequence of the theorem of
Kuratowski and Ryll-Nardzewski, on the subtype `s`. Its extension to all the models is Mathlib's
`Measurable.exists_eq_measurable_comp`.

The statements are adapted from
`EValuesResearch/ForLMLExplore/Identification/Task/OptAllocSelection.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the choice is only proved to be optimal
where the optimal allocation is unique.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, and its Lean development.
-/

public section

open Set MeasureTheory

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨) {i : ℐ} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [OpensMeasurableSpace Θ]

/-- **Measurability of the value of an answer.** If the cost of the alternatives
`(θ, w) ↦ D(θ, w, ¬i)` is upper semicontinuous on `s ×ˢ simplex α`, then the value `D(g x, ¬i)` of
the game of the answer `i` is measurable in `x`, for every measurable map `g` with values in `s`. -/
theorem measurable_answerValue_comp {s : Set Θ}
    (h : UpperSemicontinuousOn (fun p : Θ × (α → ℝ) ↦ task.altCost p.1 p.2 i) (s ×ˢ simplex α))
    {γ : Type*} {mγ : MeasurableSpace γ} {g : γ → Θ} (hg : Measurable g) (hgs : ∀ x, g x ∈ s) :
    Measurable fun x ↦ task.answerValue (g x) i :=
  UpperSemicontinuousOn.measurable_comp (f := (task.answerValue · i))
    (fun θ hθ ↦ task.upperSemicontinuousWithinAt_answerValue fun w hw ↦ h (θ, w) ⟨hθ, hw⟩) hg hgs

variable [Nonempty α]

/-- **Measurable selection of the optimal allocations.** For a nonempty finite set of arms, if the
cost of the alternatives `(θ, w) ↦ D(θ, w, ¬i)` is upper semicontinuous on `s ×ˢ simplex α`, then
there is a measurable map `w` from the models to the allocations such that `w θ` is an optimal
allocation of the answer `i` at every model `θ` of `s`. The set `s` need not be measurable. Without
arms there is no allocation, hence no optimal one. -/
theorem exists_measurable_forall_mem_optAlloc {s : Set Θ}
    (h : UpperSemicontinuousOn (fun p : Θ × (α → ℝ) ↦ task.altCost p.1 p.2 i) (s ×ˢ simplex α)) :
    ∃ w : Θ → α → ℝ, Measurable w ∧ (∀ θ, w θ ∈ simplex α) ∧ ∀ θ ∈ s, w θ ∈ task.optAlloc θ i := by
  have : CompactSpace (simplex α) := isCompact_iff_compactSpace.1 (isCompact_simplex α)
  have : PolishSpace (simplex α) := (isClosed_simplex α).polishSpace
  have : Nonempty (simplex α) := (simplex_nonempty α).to_subtype
  have hopt (θ : Θ) (w : simplex α) :
      ↑w ∈ task.optAlloc θ i ↔ IsMaxOn (fun w : simplex α ↦ task.altCost θ w i) univ w := by
    simp [mem_optAlloc_iff_isMaxOn, -mem_optAlloc_iff, isMaxOn_iff]
  -- Select on the subtype `s` a maximizer of the cost over the simplex.
  obtain ⟨v, hv, -, hvs⟩ := isClosed_univ.exists_measurable_forall_mem_isMaxOn
    (f := fun (θ : s) (w : simplex α) ↦ task.altCost θ w i)
    (h.comp (g := fun p : s × simplex α ↦ (p.1.val, p.2.val)) (by fun_prop)
      fun p _ ↦ ⟨p.1.property, p.2.property⟩) measurable_id fun θ ↦ by
    obtain ⟨w, hw⟩ := task.optAlloc_nonempty (h.comp (g := fun w ↦ (θ.val, w)) (by fun_prop)
      fun w hw ↦ ⟨θ.property, hw⟩)
    exact ⟨⟨w, (task.mem_optAlloc_iff.1 hw).1⟩, mem_univ _, by simpa using (hopt θ _).1 hw⟩
  -- A measurable map from the subtype `s` to the simplex extends to a measurable map on `Θ`.
  obtain ⟨w, hw, rfl⟩ := hv.exists_eq_measurable_comp
  exact ⟨fun θ ↦ w θ, hw.subtypeVal, fun θ ↦ (w θ).property,
    fun θ hθ ↦ (hopt θ _).2 (by simpa using (hvs ⟨θ, hθ⟩).2)⟩

/-- **Measurable target maps for the plug-in rules.** Let the set of arms be finite and nonempty,
let `rec` be a measurable map from the models to countably many answers, and let the cost of the
alternatives `(θ, w) ↦ D(θ, w, ¬i)` be upper semicontinuous on `s i ×ˢ simplex α` for every answer
`i`. Then there is a measurable map `w` from the models to the allocations such that `w θ` is an
optimal allocation of the answer `rec θ` at every model `θ` of `s (rec θ)`. -/
theorem exists_measurable_forall_mem_optAlloc_rec [Countable ℐ] {mℐ : MeasurableSpace ℐ}
    [MeasurableSingletonClass ℐ] {rec : Θ → ℐ} (hrec : Measurable rec) {s : ℐ → Set Θ}
    (h : ∀ i, UpperSemicontinuousOn (fun p : Θ × (α → ℝ) ↦ task.altCost p.1 p.2 i)
      (s i ×ˢ simplex α)) :
    ∃ w : Θ → α → ℝ, Measurable w ∧ (∀ θ, w θ ∈ simplex α) ∧
      ∀ θ ∈ s (rec θ), w θ ∈ task.optAlloc θ (rec θ) := by
  choose w hw hws hwo using fun i ↦ task.exists_measurable_forall_mem_optAlloc (h i)
  have hwm : Measurable fun p : ℐ × Θ ↦ w p.1 p.2 := measurable_from_prod_countable_right hw
  exact ⟨fun θ ↦ w (rec θ) θ, hwm.comp (hrec.prodMk measurable_id), fun θ ↦ hws _ θ,
    fun θ hθ ↦ hwo _ θ hθ⟩

end LMLExplore.Identification.IdentTask
