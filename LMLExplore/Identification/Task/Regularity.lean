/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.TransportationCost
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Models at which the pure exploration game is regular

Let `θ` be a model with a single correct answer `i`, for an identification task. The expected number
of observations of a `δ`-correct algorithm is at least `log (1/δ) / D(θ, ¬i)` to the first order,
where `D(θ, ¬i)` is the value of the pure exploration game. The next term depends on how the
solution of the game varies with the model, since an algorithm that tracks the optimal allocation
computes it at an estimate of `θ`. This file defines the condition (R) of [EVR26, Note 67,
Section 8], under which that note bounds the second-order term of such algorithms, for any task
whose models are the points of a normed space:

* the value `D(θ, ¬i)` is positive and finite;
* near `θ`, the answer `i` has a single optimal allocation, which gives a positive weight to every
  arm and is a Lipschitz function of the model;
* near `θ`, the value `D(·, ¬i)` is a differentiable function of the model, with a Lipschitz
  derivative.

The value `D(θ', ¬i)` and the optimal allocations of `i` are defined at every model `θ'`, admissible
or not, so the neighbourhoods are in the whole space of models. The answer `i` is an argument of the
condition: it is the only correct answer of `θ` in the applications, and nothing is assumed about
the correct answers of the models near `θ`.

## Main definitions

* `IdentTask.IsRegularAt task θ i`: the condition (R) for the answer `i` at the model `θ`.

## Main statements

* `IdentTask.isRegularAt_of_contDiffAt`: the condition holds if near `θ` the optimal allocation is a
  unique `W θ'`, where `W` is of class `C¹` at `θ` with `W θ a > 0` for every arm `a`, and if the
  value of the game is of class `C²` at `θ` and is positive and finite there.
* `IdentTask.isRegularAt_of_altCost_eq_iInf`: the condition holds if near `θ` the cost of the
  alternatives to `i` is `min_a w a c_a(θ')`, for functions `c_a` of class `C²` and positive at `θ`.
* `IdentTask.IsRegularAt.contDiffAt_toReal_answerValue`,
  `IdentTask.IsRegularAt.eventually_answerValue_pos_and_ne_top`: at a model at which the condition
  holds, the value of the game is of class `C¹`, and it is positive and finite near this model.

The condition is proved for best arm identification with arms in a one-parameter exponential family
in `LMLExplore/Identification/Task/BestArm/Regularity.lean`, and for thresholding in
`LMLExplore/Identification/Task/Threshold/Regularity.lean`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyBasic.lean` and
`EValuesResearch/Results/SecondOrderIdentification/ExpFamilyRegularity.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the condition is stated on one open
neighbourhood of `θ`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 8.
-/

public section

open Filter

open scoped ENNReal Topology

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {task : IdentTask α Θ ℐ 𝓨} {θ : Θ} {i : ℐ}

/-- **The condition (R)** of [EVR26, Note 67, Section 8] for the answer `i` at the model `θ`: the
value `D(θ, ¬i)` of the pure exploration game is positive and finite, and near `θ` the answer `i`
has a single optimal allocation, with positive entries and Lipschitz in the model, and the value
`D(·, ¬i)` is differentiable with a Lipschitz derivative. In the applications, `i` is the only
correct answer of `θ`. -/
structure IsRegularAt (task : IdentTask α Θ ℐ 𝓨) (θ : Θ) (i : ℐ) : Prop where
  /-- The value of the game is positive. -/
  answerValue_pos : 0 < task.answerValue θ i
  /-- The value of the game is finite. -/
  answerValue_ne_top : task.answerValue θ i ≠ ∞
  /-- Near `θ`, the optimal allocation is unique, positive and Lipschitz. -/
  exists_optAlloc_eq_singleton : ∃ W : Θ → α → ℝ,
    (∀ᶠ θ' in 𝓝 θ, task.optAlloc θ' i = {W θ'} ∧ ∀ a, 0 < W θ' a) ∧
      ∃ K, ∃ s ∈ 𝓝 θ, LipschitzOnWith K W s
  /-- The value of the game is differentiable near `θ`. -/
  eventually_differentiableAt :
    ∀ᶠ θ' in 𝓝 θ, DifferentiableAt ℝ (fun θ' ↦ (task.answerValue θ' i).toReal) θ'
  /-- The derivative of the value of the game is Lipschitz near `θ`. -/
  exists_lipschitzOnWith_fderiv : ∃ K, ∃ s ∈ 𝓝 θ,
    LipschitzOnWith K (fderiv ℝ fun θ' ↦ (task.answerValue θ' i).toReal) s

/-- **A smooth optimal allocation and a smooth value give the condition (R).** If, near `θ`, the
allocation `W θ'` is the only optimal allocation of the answer `i`, where `W` is of class `C¹` at
`θ` and `W θ` has positive entries, and if the value `D(·, ¬i)` of the game is of class `C²` at `θ`,
and positive and finite there, then (R) holds for `i` at `θ`. -/
theorem isRegularAt_of_contDiffAt {W : Θ → α → ℝ} (hW : ContDiffAt ℝ 1 W θ) (hW0 : ∀ a, 0 < W θ a)
    (h_opt : ∀ᶠ θ' in 𝓝 θ, task.optAlloc θ' i = {W θ'})
    (hD : ContDiffAt ℝ 2 (fun θ' ↦ (task.answerValue θ' i).toReal) θ)
    (hD0 : task.answerValue θ i ≠ 0) (hD_top : task.answerValue θ i ≠ ∞) :
    task.IsRegularAt θ i where
  answerValue_pos := pos_iff_ne_zero.2 hD0
  answerValue_ne_top := hD_top
  exists_optAlloc_eq_singleton := by
    refine ⟨W, h_opt.and (eventually_all.2 fun a ↦ ?_), hW.exists_lipschitzOnWith⟩
    exact ((continuousAt_apply a _).comp hW.continuousAt).eventually_const_lt (hW0 a)
  eventually_differentiableAt :=
    (hD.eventually (by simp)).mono fun _ h ↦ h.differentiableAt two_ne_zero
  exists_lipschitzOnWith_fderiv :=
    (hD.fderiv_right (m := 1) one_add_one_eq_two.le).exists_lipschitzOnWith

/-- **The condition (R) for a weighted minimum.** If, near `θ`, the cost of the alternatives to `i`
is `D(θ', w, ¬i) = min_a w a c_a(θ')` on the simplex, where the functions `c_a` are of class `C²` at
`θ` and positive at `θ`, then (R) holds for `i` at `θ`. -/
theorem isRegularAt_of_altCost_eq_iInf [Nonempty α] {c : Θ → α → ℝ}
    (hc : ∀ a, ContDiffAt ℝ 2 (c · a) θ) (hc0 : ∀ a, 0 < c θ a)
    (h : ∀ᶠ θ' in 𝓝 θ, ∀ w ∈ simplex α,
      task.altCost θ' w i = ⨅ a, ENNReal.ofReal (w a * c θ' a)) :
    task.IsRegularAt θ i := by
  have h_pos : ∀ᶠ θ' in 𝓝 θ, ∀ a, 0 < c θ' a :=
    eventually_all.2 fun a ↦ (hc a).continuousAt.eventually_const_lt (hc0 a)
  have h_sum := sum_inv_pos hc0
  have h_inv (a : α) : ContDiffAt ℝ 2 (fun θ' ↦ (c θ' a)⁻¹) θ := (hc a).inv (hc0 a).ne'
  have h_sum_inv : ContDiffAt ℝ 2 (fun θ' ↦ ∑ a, (c θ' a)⁻¹) θ := .sum fun a _ ↦ h_inv a
  have h_val : ∀ᶠ θ' in 𝓝 θ, task.answerValue θ' i = ENNReal.ofReal (∑ a, (c θ' a)⁻¹)⁻¹ := by
    filter_upwards [h, h_pos] with θ' h1 h2 using task.answerValue_eq_of_altCost_eq_iInf h2 h1
  refine isRegularAt_of_contDiffAt (W := fun θ' a ↦ (c θ' a)⁻¹ / ∑ b, (c θ' b)⁻¹)
    (contDiffAt_pi.2 fun a ↦ ((h_inv a).div h_sum_inv h_sum.ne').of_le one_le_two)
    (fun a ↦ div_pos (inv_pos.2 (hc0 a)) h_sum) ?_ ?_ ?_ ?_
  · filter_upwards [h, h_pos] with θ' h1 h2 using task.optAlloc_eq_of_altCost_eq_iInf h2 h1
  · refine (h_sum_inv.fun_inv h_sum.ne').congr_of_eventuallyEq ?_
    filter_upwards [h_val, h_pos] with θ' h1 h2
    rw [h1, ENNReal.toReal_ofReal (inv_pos.2 (sum_inv_pos h2)).le]
  · rw [h_val.self_of_nhds]
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 h_sum)).ne'
  · rw [h_val.self_of_nhds]
    exact ENNReal.ofReal_ne_top

namespace IsRegularAt

/-- Under the condition (R) at `θ`, the value of the game is of class `C¹` at `θ`. In particular, it
is Lipschitz near `θ`. -/
theorem contDiffAt_toReal_answerValue (h : task.IsRegularAt θ i) :
    ContDiffAt ℝ 1 (fun θ' ↦ (task.answerValue θ' i).toReal) θ := by
  obtain ⟨K, s, hs, hK⟩ := h.exists_lipschitzOnWith_fderiv
  exact contDiffAt_one_iff.2 ⟨_, _, inter_mem hs h.eventually_differentiableAt,
    hK.continuousOn.mono Set.inter_subset_left, fun θ' hθ' ↦ hθ'.2.hasFDerivAt⟩

/-- Under the condition (R) at `θ`, the value of the game is positive and finite near `θ`. -/
theorem eventually_answerValue_pos_and_ne_top (h : task.IsRegularAt θ i) :
    ∀ᶠ θ' in 𝓝 θ, 0 < task.answerValue θ' i ∧ task.answerValue θ' i ≠ ∞ := by
  filter_upwards [h.contDiffAt_toReal_answerValue.continuousAt.eventually_const_lt
    (ENNReal.toReal_pos h.answerValue_pos.ne' h.answerValue_ne_top)] with θ' hθ'
  exact ⟨(ENNReal.toReal_pos_iff.1 hθ').1, (ENNReal.toReal_pos_iff.1 hθ').2.ne⟩

end IsRegularAt

end LMLExplore.Identification.IdentTask
