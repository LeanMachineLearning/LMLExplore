/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.AverageReward.Criteria
public import LMLExplore.MarkovDecisionProcess.Bellman
public import LMLExplore.MarkovDecisionProcess.Diameter
import LMLExplore.Analysis.FixedPoint.VanishingDiscount
import LMLExplore.MarkovDecisionProcess.AverageReward.Verification
import LMLExplore.MarkovDecisionProcess.Optimality

/-!
# The average-reward optimality equation of communicating MDPs

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards, mean reward `r` and transition kernel `P`, and
let `T h s = sup_a (r (s, a) + ∫ h dP (s, a))` be its undiscounted Bellman optimality operator
`M.bellman 1`. The average-reward optimality equation asks for a number `g`, the gain, and a
function `h`, a relative value function, with `T h = g + h`. This file proves that the equation has
a solution when `M` has finitely many states, countably many actions and a finite diameter `D(M)`
(`Learning.MDP.diameter`): for finitely many actions, when `M` is communicating
(`Learning.MDP.diameter_ne_top_iff`). The best long-run average reward is then `g` from every state.
Singletons of states are assumed to be measurable throughout.

A finite diameter bounds the span `sup h - inf h` of every bounded measurable relative value
function. To collect from `s` what can be collected from `s'`, it suffices to go first from `s` to
`s'`, which takes a mean time at most `D(M)`, up to an arbitrarily small error, and costs at most
`g - inf r` per step compared with the gain. Hence, for every bounded measurable solution `h`,
`h s' - h s ≤ (g - inf r) * D(M) ≤ (sup r - inf r) * D(M)`. In the same way, the optimal discounted
values satisfy `v*_γ s' - v*_γ s ≤ (sup r - inf r) * D(M)`, for every discount factor `γ < 1`. For
rewards in `[0, 1]`, these bounds are at most `D(M)`. Both hold on every measurable state space with
measurable singletons, the second for countably many actions.

As the bound on the optimal discounted values does not depend on `γ`, a solution of the
average-reward equation is obtained from them by letting `γ ↑ 1`, with the vanishing discount
theorem for topical maps (`LMLExplore.IsTopical.exists_map_eq_add_smul_of_orderUnitOsc_le`).

## Main statements

In the first three statements, the diameter is assumed to be finite, and `h` is bounded and
measurable.

* `Learning.MDP.sub_le_sub_mul_toReal_diameter_of_bellman_le`: if `T h ≤ g + h` and the mean rewards
  are at least `a`, then `h s' - h s ≤ (g - a) * D(M)`.
* `Learning.MDP.sub_le_mul_toReal_diameter_of_bellman_eq`: if `T h = g + h` and the mean rewards are
  in `[a, b]`, then `h s' - h s ≤ (b - a) * D(M)`.
* `Learning.MDP.optValue_sub_optValue_le_mul_toReal_diameter`: if the mean rewards are in `[a, b]`,
  then `v*_γ s' - v*_γ s ≤ (b - a) * D(M)` for every `γ < 1`, for countably many actions.
* `Learning.MDP.exists_bellman_one_eq_add_of_diameter_ne_top`: the average-reward optimality
  equation has a solution, for finitely many states, countably many actions and a finite diameter.
* `Learning.MDP.exists_forall_optLowerGain_eq_and_optUpperGain_eq`: under the same conditions, the
  optimal lower and upper gains are equal, and they do not depend on the initial state.

## References

* [T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, 2020][LS], §38.2, Theorem 38.2 and
  Lemma 38.3
-/

public section

open LMLExplore Learning MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  [MeasurableSingletonClass 𝓢] {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {h : 𝓢 → ℝ} {B C a b g : ℝ}

/-! ### The span of the relative value functions -/

/-- **The diameter bounds the span of the relative value functions**, with one inequality of the
optimality equation: let the rewards be bounded, with mean rewards at least `a`, and let the bounded
measurable `h` satisfy `T h ≤ g + h`, where `T` is the undiscounted optimality operator. If the
diameter is finite, then `h s' - h s ≤ (g - a) * D(M)` for all states `s` and `s'`. -/
theorem sub_le_sub_mul_toReal_diameter_of_bellman_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (ha : ∀ p, a ≤ meanReward M.R p) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (hle : ∀ s, M.bellman 1 h s ≤ g + h s) (hM : M.diameter ≠ ∞) (s s' : 𝓢) :
    h s' - h s ≤ (g - a) * M.diameter.toReal := by
  have : Nonempty 𝓢 := ⟨s⟩
  have : Nonempty 𝓐 := nonempty_action_of_diameter_ne_top hM
  have hstep (p : 𝓢 × 𝓐) : a + ∫ s, h s ∂(M.P p) ≤ g + h p.1 := by
    have := lookahead_le_of_bellman_le hR hhB hle p
    rw [lookahead_def, NNReal.coe_one, one_mul] at this
    linarith [ha p]
  refine sub_le_mul_toReal_diameter hh hhB (sub_nonneg.2 ?_) (fun p ↦ by linarith [hstep p]) hM s s'
  -- `a ≤ g`, by comparison with the infimum of `h`
  have hbdd : BddBelow (range h) := ⟨-B, forall_mem_range.2 fun s ↦ neg_le_of_abs_le (hhB s)⟩
  have hinf : a - g + ⨅ s, h s ≤ ⨅ s, h s := le_ciInf fun s ↦ by
    have hint : ⨅ s, h s ≤ ∫ s', h s' ∂(M.P (s, Classical.arbitrary 𝓐)) :=
      (convex_Ici _).integral_mem isClosed_Ici (ae_of_all _ (ciInf_le hbdd))
        (integrable_of_abs_le hh hhB _)
    linarith [hstep (s, Classical.arbitrary 𝓐)]
  linarith

/-- **The diameter bounds the span of the relative value functions** [LS, Lemma 38.3]: let the
rewards be bounded, with mean rewards in `[a, b]`, and let the bounded measurable `h` solve the
average-reward optimality equation `T h = g + h`. If the diameter is finite, then
`h s' - h s ≤ (b - a) * D(M)` for all states `s` and `s'`. For rewards in `[0, 1]`, the bound is
`D(M)`. -/
theorem sub_le_mul_toReal_diameter_of_bellman_eq (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : ∀ p, meanReward M.R p ∈ Icc a b) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (heq : ∀ s, M.bellman 1 h s = g + h s) (hM : M.diameter ≠ ∞) (s s' : 𝓢) :
    h s' - h s ≤ (b - a) * M.diameter.toReal := by
  have : Nonempty 𝓢 := ⟨s⟩
  have : Nonempty 𝓐 := nonempty_action_of_diameter_ne_top hM
  refine (sub_le_sub_mul_toReal_diameter_of_bellman_le hR (fun p ↦ (hr p).1) hh hhB
    (fun s ↦ (heq s).le) hM s s').trans ?_
  gcongr
  -- `g ≤ b`, by comparison with the supremum of `h`
  have hbdd : BddAbove (range h) := ⟨B, forall_mem_range.2 fun s ↦ le_of_abs_le (hhB s)⟩
  have hsup : ⨆ s, h s ≤ b - g + ⨆ s, h s := ciSup_le fun s ↦ by
    have hT : M.bellman 1 h s ≤ b + ⨆ s, h s := by
      refine (bellman_le_iff (bddAbove_range_lookahead hR hhB s)).2 fun a' ↦ ?_
      have hint : ∫ s', h s' ∂(M.P (s, a')) ≤ ⨆ s, h s :=
        (convex_Iic _).integral_mem isClosed_Iic (ae_of_all _ (le_ciSup hbdd))
          (integrable_of_abs_le hh hhB _)
      rw [lookahead_def, NNReal.coe_one, one_mul]
      linarith [(hr (s, a')).2]
    linarith [heq s]
  linarith

/-! ### The optimal discounted values and the optimality equation -/

variable [Countable 𝓐]

/-- **The diameter bounds the span of the optimal discounted values**: for countably many actions
and bounded rewards, with mean rewards in `[a, b]`, if the diameter is finite, then
`v*_γ s' - v*_γ s ≤ (b - a) * D(M)` for every `γ < 1` and all states `s` and `s'`. For rewards in
`[0, 1]`, the bound is `D(M)`. -/
theorem optValue_sub_optValue_le_mul_toReal_diameter [Nonempty 𝓢] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hr : ∀ p, meanReward M.R p ∈ Icc a b)
    (hM : M.diameter ≠ ∞) (s s' : 𝓢) :
    M.optValue γ s' - M.optValue γ s ≤ (b - a) * M.diameter.toReal := by
  have : Nonempty 𝓐 := nonempty_action_of_diameter_ne_top hM
  have hab : a ≤ b := nonempty_Icc.1 ⟨_, hr (s, Classical.arbitrary 𝓐)⟩
  refine sub_le_mul_toReal_diameter (measurable_optValue hγ hR) (abs_optValue_le hγ hR)
    (sub_nonneg.2 hab) (fun p ↦ ?_) hM s s'
  -- `r p + γ ∫ v* dP p ≤ v* p.1`, and `∫ v* dP p ≤ b / (1 - γ)`
  have h1 := optQValue_le_optValue hγ hR p.1 p.2
  have h2 : ∫ s, M.optValue γ s ∂(M.P p) ≤ b / (1 - γ) :=
    (convex_Iic _).integral_mem isClosed_Iic
      (ae_of_all _ (optValue_le_div_one_sub hγ hR fun p ↦ (hr p).2)) (integrable_optValue hγ hR _)
  rw [optQValue_def] at h1
  rw [le_div_iff₀ (one_sub_coe_pos hγ)] at h2
  linarith [(hr p).1]

variable [Finite 𝓢]

/-- **The average-reward optimality equation has a solution** [LS, Theorem 38.2 (a)]: for finitely
many states, countably many actions, bounded rewards and a finite diameter, there are a number `g`
and a function `h` of the states with `T h = g + h`, where `T` is the undiscounted optimality
operator. For finitely many actions, the diameter is finite if and only if the MDP is communicating
(`Learning.MDP.diameter_ne_top_iff`). -/
theorem exists_bellman_one_eq_add_of_diameter_ne_top (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hM : M.diameter ≠ ∞) : ∃ (g : ℝ) (h : 𝓢 → ℝ), ∀ s, M.bellman 1 h s = g + h s := by
  rcases isEmpty_or_nonempty 𝓢 with h𝓢 | h𝓢
  · exact ⟨0, 0, h𝓢.elim⟩
  have : Nonempty 𝓐 := nonempty_action_of_diameter_ne_top hM
  have := Fintype.ofFinite 𝓢
  have hr (p : 𝓢 × 𝓐) : meanReward M.R p ∈ Icc (-C) C := abs_le.1 (abs_meanReward_le hR p)
  have hspan (γ : ℝ≥0) (hγ : γ < 1) (s s' : 𝓢) :=
    optValue_sub_optValue_le_mul_toReal_diameter hγ hR hr hM s' s
  -- the optimal discounted values are fixed points of `v ↦ T (γ • v)`, of bounded span
  obtain ⟨g, h, hh, -⟩ := (isTopical_bellman_one hR).exists_map_eq_add_smul_of_orderUnitOsc_le
    orderUnitNorm_one_eq_norm (v := M.optValue)
    (fun γ hγ ↦ by rw [bellman_one_smul, bellman_optValue hγ hR])
    fun γ hγ ↦ orderUnitOsc_one_le_of_forall_sub_le
      (by simpa using hspan 0 zero_lt_one h𝓢.some h𝓢.some) (hspan γ hγ)
  exact ⟨g, h, fun s ↦ by simp [hh, add_comm]⟩

/-- **The optimal gain does not depend on the initial state**: for finitely many states, countably
many actions, bounded rewards and a finite diameter, there is a number `g` such that the optimal
lower and upper gains from every state are `g`. -/
theorem exists_forall_optLowerGain_eq_and_optUpperGain_eq [Nonempty 𝓢]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hM : M.diameter ≠ ∞) :
    ∃ g, ∀ s, M.optLowerGain s = g ∧ M.optUpperGain s = g := by
  have : Nonempty 𝓐 := nonempty_action_of_diameter_ne_top hM
  obtain ⟨g, h, hh⟩ := exists_bellman_one_eq_add_of_diameter_ne_top hR hM
  obtain ⟨B, hB⟩ := Finite.exists_le fun s ↦ |h s|
  exact ⟨g, fun s ↦ ⟨optLowerGain_eq_of_bellman_eq hR .of_discrete hB hh s,
    optUpperGain_eq_of_bellman_eq hR .of_discrete hB hh s⟩⟩

end Learning.MDP
