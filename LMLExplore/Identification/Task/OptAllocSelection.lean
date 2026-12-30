/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Continuity
import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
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
* `IdentTask.exists_measurable_forall_answerValue_le`: for finitely many answers, at least one,
  there is a measurable `rec` such that `D(θ, ¬rec θ)` is the largest value `D(θ, ¬j)` of an answer
  for every `θ ∈ s`.
* `IdentTask.exists_measurable_forall_mem_optAlloc_of_answerValue_lt`: for finitely many answers and
  a nonempty set of arms, there is a measurable map `w` from the models to the allocations such that
  `w θ ∈ w*(θ, ¬i)` for every `θ ∈ s` at which `i` is the only answer with the largest value.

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
where the optimal allocation is unique. The choice of the answer is adapted in the same way
from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyPlugIn.lean`.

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
  -- Select on the subtype `s` a maximizer of the cost over the simplex.
  obtain ⟨v, hv, -, hvs⟩ := isClosed_univ.exists_measurable_forall_mem_isMaxOn
    (f := fun (θ : s) (w : simplex α) ↦ task.altCost θ w i)
    (h.comp (g := fun p : s × simplex α ↦ (p.1.val, p.2.val)) (by fun_prop)
      fun p _ ↦ ⟨p.1.property, p.2.property⟩) measurable_id fun θ ↦ by
    obtain ⟨w, hw⟩ := task.optAlloc_nonempty (h.comp (g := fun w ↦ (θ.val, w)) (by fun_prop)
      fun w hw ↦ ⟨θ.property, hw⟩)
    exact ⟨⟨w, (task.mem_optAlloc_iff.1 hw).1⟩, mem_univ _,
      task.coe_mem_optAlloc_iff_isMaxOn_univ.1 hw⟩
  -- A measurable map from the subtype `s` to the simplex extends to a measurable map on `Θ`.
  obtain ⟨w, hw, rfl⟩ := hv.exists_eq_measurable_comp
  exact ⟨fun θ ↦ w θ, hw.subtypeVal, fun θ ↦ (w θ).property,
    fun θ hθ ↦ task.coe_mem_optAlloc_iff_isMaxOn_univ.2 (by simpa using (hvs ⟨θ, hθ⟩).2)⟩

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

omit [Nonempty α] in
/-- **Measurable choice of an answer with the largest value.** For finitely many answers, at least
one, if the cost of the alternatives `(θ, w) ↦ D(θ, w, ¬i)` is upper semicontinuous on
`s ×ˢ simplex α` for every answer `i`, then there is a measurable map `rec` from the models to the
answers such that `D(θ, ¬j) ≤ D(θ, ¬rec θ)` for every model `θ` of `s` and every answer `j`. -/
theorem exists_measurable_forall_answerValue_le [Finite ℐ] [Nonempty ℐ] [MeasurableSpace ℐ]
    {s : Set Θ} (h : ∀ i, UpperSemicontinuousOn (fun p : Θ × (α → ℝ) ↦ task.altCost p.1 p.2 i)
      (s ×ˢ simplex α)) :
    ∃ rec : Θ → ℐ, Measurable rec ∧
      ∀ θ ∈ s, ∀ j, task.answerValue θ j ≤ task.answerValue θ (rec θ) := by
  have := Fintype.ofFinite ℐ
  -- the answer is selected on the subtype `s`, for the largest σ-algebra on the answers
  have hv : Measurable[_, ⊤] fun θ : s ↦ argmax (task.answerValue θ) :=
    letI : MeasurableSpace ℐ := ⊤
    measurable_argmax.comp (.of_eval fun i ↦
      task.measurable_answerValue_comp (h i) measurable_subtypeVal fun θ ↦ θ.property)
  obtain ⟨rec, hrec, hrec_eq⟩ : ∃ rec : Θ → ℐ, Measurable[_, ⊤] rec ∧
      (fun θ : s ↦ argmax (task.answerValue θ)) = rec ∘ Subtype.val :=
    letI : MeasurableSpace ℐ := ⊤
    hv.exists_eq_measurable_comp
  refine ⟨rec, hrec.mono le_rfl le_top, fun θ hθ j ↦ ?_⟩
  have := congrFun hrec_eq ⟨θ, hθ⟩
  simp only [Function.comp_apply] at this
  rw [← this]
  exact isMaxOn_argmax (task.answerValue θ) (mem_univ j)

/-- **Measurable plug-in targets.** For finitely many answers and a nonempty finite set of arms, if
the cost of the alternatives `(θ, w) ↦ D(θ, w, ¬i)` is upper semicontinuous on `s ×ˢ simplex α` for
every answer `i`, then there is a measurable map `w` from the models to the allocations such that
`w θ` is an optimal allocation of the answer `i` at every model `θ` of `s` at which the value
`D(θ, ¬i)` is larger than the values of the other answers. -/
theorem exists_measurable_forall_mem_optAlloc_of_answerValue_lt [Finite ℐ] {s : Set Θ}
    (h : ∀ i, UpperSemicontinuousOn (fun p : Θ × (α → ℝ) ↦ task.altCost p.1 p.2 i)
      (s ×ˢ simplex α)) :
    ∃ w : Θ → α → ℝ, Measurable w ∧ (∀ θ, w θ ∈ simplex α) ∧
      ∀ θ ∈ s, ∀ i, (∀ j ≠ i, task.answerValue θ j < task.answerValue θ i) →
        w θ ∈ task.optAlloc θ i := by
  rcases isEmpty_or_nonempty ℐ with hℐ | hℐ
  · obtain ⟨w, hw⟩ := simplex_nonempty α
    exact ⟨fun _ ↦ w, measurable_const, fun _ ↦ hw, fun _ _ i ↦ hℐ.elim i⟩
  let : MeasurableSpace ℐ := ⊤
  obtain ⟨rec, hrec, hrec_le⟩ := task.exists_measurable_forall_answerValue_le h
  obtain ⟨w, hw, hws, hwo⟩ := task.exists_measurable_forall_mem_optAlloc_rec hrec h
  refine ⟨w, hw, hws, fun θ hθ i hi ↦ ?_⟩
  obtain rfl : rec θ = i := by
    by_contra hne
    exact (hrec_le θ hθ i).not_gt (hi _ hne)
  exact hwo θ hθ

end LMLExplore.Identification.IdentTask
