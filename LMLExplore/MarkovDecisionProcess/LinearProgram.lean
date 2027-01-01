/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.FlowPolytope
public import LMLExplore.MarkovDecisionProcess.Optimality

import LMLExplore.MarkovDecisionProcess.PerformanceDifference
import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import TauCeti.Probability.Kernel.Disintegration.Countable

/-!
# The linear programs of a discounted Markov decision process

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards, mean reward `r` and transition kernel `P`, let
`0 ≤ γ < 1`, and let `μ` be a finite measure on the states, a probability measure for the results on
occupancy measures. The optimal value `v*` and the optimal policies of `M` are the solutions of two
linear programs in duality.

* The primal program minimizes `∫ v dμ` over the bounded measurable functions `v` with
  `r (s, a) + γ * ∫ v dP (s, a) ≤ v s` for all `s` and `a` (`M.primalFeasible γ`). For countably
  many actions, these are the solutions of `T v ≤ v`, where `T` is the Bellman optimality operator.
* The dual program maximizes `(1 - γ)⁻¹ * ∫ r dx` (`M.dualObjective γ x`) over the flow polytope
  `M.flowPolytope γ μ`, that is, over the finite measures `x` on the state-action pairs with
  `x.fst = (1 - γ) • μ + γ • (P ∘ₘ x)`. At an occupancy measure, the dual objective is the
  discounted value of the algorithm.

The difference of the two objectives is `(1 - γ)⁻¹` times the integral of the slack of the primal
constraints against `x`. This gives weak duality and complementary slackness. For countably many
actions, both programs have the value `∫ v* dμ`. The primal minimum is attained at `v*`, and only
there if `μ` charges every state. The dual supremum is attained for finitely many actions. The
occupancy measure of a stationary policy is dual optimal if and only if the policy is optimal from
`μ`-almost every state. If `μ` charges every state, which makes the state space countable, the dual
optimal solutions are the occupancy measures of the optimal stationary policies, and these policies
do not depend on `μ`.

## Main definitions

* `Learning.MDP.primalFeasible M γ`: the feasible set of the primal program.
* `Learning.MDP.dualObjective M γ x`: the objective of the dual program.

## Main statements

Throughout, the rewards are bounded and `γ < 1`. The measure `μ` is finite in the statements on the
primal, weak duality and complementary slackness, and a probability measure from
`Learning.MDP.isLUB_dualObjective` on.

* `Learning.MDP.mem_primalFeasible_iff_bellman_le`: a bounded measurable `v` is feasible for the
  primal if and only if `T v ≤ v`.
* `Learning.MDP.dualObjective_add`, `Learning.MDP.dualObjective_smul`: the dual objective is linear
  on the finite measures.
* `Learning.MDP.dualObjective_le_integral`: weak duality.
* `Learning.MDP.dualObjective_eq_integral_iff`: complementary slackness.
* `Learning.MDP.isLeast_integral_primalFeasible`: for countably many actions, the minimum of the
  primal is `∫ v* dμ`.
* `Learning.MDP.isMinOn_primalFeasible_iff`, `Learning.MDP.isMinOn_primalFeasible_iff_eq_optValue`:
  for countably many actions, the primal optimal solutions are the feasible `v` with `v = v*` almost
  everywhere for `μ`; if `μ` charges every state, the only one is `v*`.
* `Learning.MDP.isLUB_dualObjective`, `Learning.MDP.isGreatest_dualObjective`: strong duality. The
  supremum of the dual is `∫ v* dμ` for countably many actions, and it is attained for finitely
  many.
* `Learning.MDP.isMaxOn_dualObjective_iff_ae`: for countably many actions, a flow measure `x` is
  dual optimal if and only if `Q* (s, a) = v* s` for `x`-almost every `(s, a)`.
* `Learning.MDP.isMaxOn_dualObjective_occupancy_iff`: for countably many actions, the occupancy
  measure of a stationary policy is dual optimal if and only if the value of the policy is `v*`
  almost everywhere for `μ`.
* `Learning.MDP.isMaxOn_dualObjective_occupancy_iff_value_eq_optValue`: for countably many
  actions, if `μ` charges every state, this holds if and only if the policy is optimal. Hence
  the dual optimal policies do not depend on `μ` [P, Proposition 6.9.5].
* `Learning.MDP.setOf_isMaxOn_dualObjective`: for a state space with measurable singletons, all
  charged by `μ`, and countably many actions, the dual optimal solutions are the occupancy measures
  of the optimal stationary policies [P, Theorem 6.9.4].
* `Learning.MDP.exists_mem_extremePoints_isMaxOn`: for finitely many actions with measurable
  singletons, some extreme point of the flow polytope is dual optimal.

## Implementation notes

The sources state the programs for finite spaces. The dual has the normalization of [AJKS, §1.5],
with the objective `(1 - γ)⁻¹ * ∫ r dx`. It is that of `Learning.MDP.occupancy`: for a probability
measure `μ`, the feasible solutions are probability measures. In [P, §6.9], the dual is written with
the measures `(1 - γ)⁻¹ • x`, of total mass `(1 - γ)⁻¹`, and its objective is the integral of `r`.

## References

* [P] M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  Wiley, 1994, §6.9.
* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, §1.5.
-/

public section

open MeasureTheory ProbabilityTheory Learning LMLExplore Set
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} {M : MDP 𝓢 𝓐 ℝ}
  {γ : ℝ≥0} {μ : Measure 𝓢} {x : Measure (𝓢 × 𝓐)} {v : 𝓢 → ℝ} {C : ℝ}

/-! ### The feasible solutions of the primal -/

variable (M γ) in
/-- The feasible solutions of the primal linear program of a discounted MDP: the bounded measurable
functions `v` of the state with `r (s, a) + γ * ∫ v dP (s, a) ≤ v s` for all `s` and `a`. -/
def primalFeasible : Set (𝓢 → ℝ) :=
  {v | Measurable v ∧ (∃ B, ∀ s, |v s| ≤ B) ∧ ∀ p, M.lookahead γ v p ≤ v p.1}

lemma mem_primalFeasible_iff :
    v ∈ M.primalFeasible γ ↔
      Measurable v ∧ (∃ B, ∀ s, |v s| ≤ B) ∧ ∀ p, M.lookahead γ v p ≤ v p.1 :=
  (Iff.rfl)

/-- On a finite state space with measurable singletons, the primal linear program has only the
constraints `r (s, a) + γ * ∫ v dP (s, a) ≤ v s`, one for each state-action pair. -/
lemma mem_primalFeasible_iff_of_finite [Finite 𝓢] [MeasurableSingletonClass 𝓢] :
    v ∈ M.primalFeasible γ ↔ ∀ p, M.lookahead γ v p ≤ v p.1 := by
  obtain ⟨B, hB⟩ := (finite_range fun s ↦ |v s|).bddAbove
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨.of_discrete, ⟨B, fun s ↦ hB ⟨s, rfl⟩⟩, h⟩⟩

/-- **The primal constraints are the optimality inequality**: with bounded rewards, a bounded
measurable function `v` is feasible for the primal linear program if and only if `T v ≤ v`, where
`T` is the Bellman optimality operator. -/
theorem mem_primalFeasible_iff_bellman_le [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    v ∈ M.primalFeasible γ ↔ Measurable v ∧ (∃ B, ∀ s, |v s| ≤ B) ∧ M.bellman γ v ≤ v := by
  refine mem_primalFeasible_iff.trans (and_congr_right fun _ ↦ and_congr_right ?_)
  rintro ⟨B, hvB⟩
  exact ⟨fun h s ↦ (bellman_le_iff (bddAbove_range_lookahead hR hvB s)).2 fun a ↦ h (s, a),
    lookahead_le_of_bellman_le hR hvB⟩

/-- With bounded rewards and `γ < 1`, every feasible solution of the primal linear program is at
least the optimal value. -/
theorem optValue_le_of_mem_primalFeasible [Nonempty 𝓢] [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : v ∈ M.primalFeasible γ) : M.optValue γ ≤ v := by
  obtain ⟨hv, ⟨B, hvB⟩, hle⟩ := mem_primalFeasible_iff.1 hv
  exact optValue_le_of_lookahead_le hγ hR hv hvB hle

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal value is feasible for the
primal linear program. -/
theorem optValue_mem_primalFeasible [Nonempty 𝓢] [Countable 𝓐] [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) : M.optValue γ ∈ M.primalFeasible γ :=
  (mem_primalFeasible_iff_bellman_le hR).2
    ⟨measurable_optValue hγ hR, ⟨_, abs_optValue_le hγ hR⟩, (bellman_optValue hγ hR).le⟩

/-! ### The objective of the dual -/

variable (M γ) in
/-- The objective of the dual linear program of a discounted MDP with mean reward `r`, at a measure
`x` on the state-action pairs: `(1 - γ)⁻¹ * ∫ r dx`. -/
noncomputable def dualObjective (x : Measure (𝓢 × 𝓐)) : ℝ :=
  (1 - γ : ℝ)⁻¹ * ∫ p, meanReward M.R p ∂x

lemma dualObjective_def (x : Measure (𝓢 × 𝓐)) :
    M.dualObjective γ x = (1 - γ : ℝ)⁻¹ * ∫ p, meanReward M.R p ∂x :=
  (rfl)

/-- With bounded rewards, the dual objective is additive on the finite measures. -/
lemma dualObjective_add (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (x y : Measure (𝓢 × 𝓐))
    [IsFiniteMeasure x] [IsFiniteMeasure y] :
    M.dualObjective γ (x + y) = M.dualObjective γ x + M.dualObjective γ y := by
  have h_int (z : Measure (𝓢 × 𝓐)) [IsFiniteMeasure z] : Integrable (meanReward M.R) z :=
    integrable_of_abs_le (measurable_meanReward M.R) (abs_meanReward_le hR) z
  simp only [dualObjective_def, integral_add_measure (h_int x) (h_int y), mul_add]

/-- The dual objective is homogeneous for the scalars in `ℝ≥0`. -/
@[simp]
lemma dualObjective_smul (c : ℝ≥0) (x : Measure (𝓢 × 𝓐)) :
    M.dualObjective γ (c • x) = c * M.dualObjective γ x := by
  simp only [dualObjective_def, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    mul_left_comm]

/-- With bounded rewards and `γ < 1`, the dual objective at the occupancy measure of an algorithm
from `μ` is the discounted value of the algorithm from `μ`. -/
theorem dualObjective_occupancy [Nonempty 𝓢] (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (alg : Algorithm 𝓢 𝓐 ℝ) (μ : Measure 𝓢) :
    M.dualObjective γ (M.occupancy γ alg μ) = M.runValue γ alg μ := by
  rw [dualObjective_def, runValue_eq_integral_occupancy hγ hR]

/-! ### Duality -/

section FiniteMeasure

variable [IsFiniteMeasure μ]

/-- **Weak duality**: with bounded rewards and `γ < 1`, the dual objective at a flow measure of the
finite measure `μ` is at most the primal objective `∫ v dμ` at a feasible `v`. -/
theorem dualObjective_le_integral (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hx : x ∈ M.flowPolytope γ μ) (hv : v ∈ M.primalFeasible γ) :
    M.dualObjective γ x ≤ ∫ s, v s ∂μ := by
  obtain ⟨hv, ⟨B, hvB⟩, hle⟩ := mem_primalFeasible_iff.1 hv
  rw [← sub_nonpos, dualObjective_def, inv_mul_integral_meanReward_sub_integral_eq hγ hR hv hvB hx]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (one_sub_coe_pos hγ).le)
    (integral_nonpos fun p ↦ sub_nonpos.2 (hle p))

/-- **Complementary slackness**: with bounded rewards and `γ < 1`, the dual objective at a flow
measure `x` of the finite measure `μ` is equal to the primal objective `∫ v dμ` at a feasible
`v` if and only if `r (s, a) + γ * ∫ v dP (s, a) = v s` for `x`-almost every `(s, a)`. -/
theorem dualObjective_eq_integral_iff (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hx : x ∈ M.flowPolytope γ μ) (hv : v ∈ M.primalFeasible γ) :
    M.dualObjective γ x = ∫ s, v s ∂μ ↔ ∀ᵐ p ∂x, M.lookahead γ v p = v p.1 := by
  have : IsFiniteMeasure x := (mem_flowPolytope_iff.1 hx).1
  obtain ⟨hv, ⟨B, hvB⟩, hle⟩ := mem_primalFeasible_iff.1 hv
  have h_look : Integrable (M.lookahead γ v) x :=
    integrable_of_abs_le (measurable_lookahead hv) (abs_lookahead_le hR hvB) x
  have h_fst : Integrable (fun p ↦ v p.1) x :=
    integrable_of_abs_le (by fun_prop) (fun p ↦ hvB p.1) x
  rw [← sub_eq_zero, dualObjective_def,
    inv_mul_integral_meanReward_sub_integral_eq hγ hR hv hvB hx, integral_sub h_look h_fst,
    mul_eq_zero_iff_left (inv_pos.2 (one_sub_coe_pos hγ)).ne', sub_eq_zero]
  exact integral_eq_iff_of_ae_le h_look h_fst (.of_forall hle)

variable [Nonempty 𝓢] [Countable 𝓐] [Nonempty 𝓐]

/-- **The value of the primal linear program** [AJKS, §1.5]: with countably many actions, bounded
rewards and `γ < 1`, the smallest value of `∫ v dμ` over the feasible solutions `v` is `∫ v* dμ`,
for the finite measure `μ`. -/
theorem isLeast_integral_primalFeasible (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsLeast ((fun v ↦ ∫ s, v s ∂μ) '' M.primalFeasible γ) (∫ s, M.optValue γ s ∂μ) := by
  refine ⟨mem_image_of_mem _ (optValue_mem_primalFeasible hγ hR), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hv', ⟨B, hvB⟩, -⟩ := mem_primalFeasible_iff.1 hv
  exact integral_mono (integrable_optValue hγ hR μ) (integrable_of_abs_le hv' hvB μ)
    (optValue_le_of_mem_primalFeasible hγ hR hv)

/-- **The optimal solutions of the primal linear program**: with countably many actions, bounded
rewards and `γ < 1`, a feasible solution `v` minimizes `∫ v dμ` if and only if it is equal to the
optimal value almost everywhere for the finite measure `μ`. -/
theorem isMinOn_primalFeasible_iff (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : v ∈ M.primalFeasible γ) :
    IsMinOn (fun v ↦ ∫ s, v s ∂μ) (M.primalFeasible γ) v ↔ v =ᵐ[μ] M.optValue γ := by
  have h_least := isLeast_integral_primalFeasible (μ := μ) hγ hR
  obtain ⟨hv', ⟨B, hvB⟩, -⟩ := mem_primalFeasible_iff.1 hv
  have h_iff := integral_eq_iff_of_ae_le (integrable_optValue hγ hR μ)
    (integrable_of_abs_le hv' hvB μ) (.of_forall (optValue_le_of_mem_primalFeasible hγ hR hv))
  rw [Filter.eventuallyEq_comm, ← h_iff, isMinOn_iff]
  refine ⟨fun h ↦ (h_least.2 (mem_image_of_mem _ hv)).antisymm
    (h _ (optValue_mem_primalFeasible hγ hR)), fun h w hw ↦ ?_⟩
  rw [← h]
  exact h_least.2 (mem_image_of_mem _ hw)

/-- **Uniqueness in the primal linear program**: with countably many actions, bounded rewards and
`γ < 1`, if the finite measure `μ` charges every state, then a feasible solution `v` minimizes
`∫ v dμ` if and only if it is the optimal value. -/
theorem isMinOn_primalFeasible_iff_eq_optValue (hμ : ∀ s, μ {s} ≠ 0) (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : v ∈ M.primalFeasible γ) :
    IsMinOn (fun v ↦ ∫ s, v s ∂μ) (M.primalFeasible γ) v ↔ v = M.optValue γ := by
  rw [isMinOn_primalFeasible_iff hγ hR hv, ae_eq_top.2 hμ, Filter.eventuallyEq_top]

end FiniteMeasure

variable [IsProbabilityMeasure μ] [Nonempty 𝓢] [Nonempty 𝓐]

section Countable

variable [Countable 𝓐]

/-- **Strong duality**: with countably many actions, bounded rewards and `γ < 1`, the supremum of
the dual objective over the flow polytope of the probability measure `μ` is `∫ v* dμ`, the minimum
of the primal linear program (`Learning.MDP.isLeast_integral_primalFeasible`). -/
theorem isLUB_dualObjective (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsLUB (M.dualObjective γ '' M.flowPolytope γ μ) (∫ s, M.optValue γ s ∂μ) := by
  have h_int := integrable_optValue hγ hR μ
  refine ⟨forall_mem_image.2 fun x hx ↦
    dualObjective_le_integral hγ hR hx (optValue_mem_primalFeasible hγ hR), fun b hb ↦ ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  -- the occupancy measure of a policy of value at least `v* - δ` is `δ`-optimal
  obtain ⟨d, hd, h_le⟩ := exists_sub_le_value_of_le_bellman hγ hR (measurable_optValue hγ hR)
    (abs_optValue_le hγ hR) (bellman_optValue hγ hR).ge hδ
  have h_mono := integral_mono (h_int.sub (integrable_const δ)) (integrable_value hγ hR μ) h_le
  have h_value := hb (mem_image_of_mem _ (occupancy_mem_flowPolytope (M := M) (γ := γ) (μ := μ)
    (Algorithm.markov fun _ ↦ Kernel.deterministic d hd)))
  rw [dualObjective_occupancy hγ hR, runValue_markov_const hγ hR] at h_value
  simp only [Pi.sub_apply, integral_sub h_int (integrable_const δ), integral_const, probReal_univ,
    one_smul] at h_mono
  linarith

/-- With countably many actions, bounded rewards and `γ < 1`, a flow measure `x` of the probability
measure `μ` is an optimal solution of the dual linear program if and only if its objective is
`∫ v* dμ`. -/
theorem isMaxOn_dualObjective_iff (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hx : x ∈ M.flowPolytope γ μ) :
    IsMaxOn (M.dualObjective γ) (M.flowPolytope γ μ) x ↔
      M.dualObjective γ x = ∫ s, M.optValue γ s ∂μ := by
  have h_lub := isLUB_dualObjective (μ := μ) hγ hR
  rw [isMaxOn_iff]
  refine ⟨fun h ↦ (h_lub.1 (mem_image_of_mem _ hx)).antisymm (h_lub.2 (forall_mem_image.2 h)),
    fun h y hy ↦ ?_⟩
  rw [h]
  exact h_lub.1 (mem_image_of_mem _ hy)

/-- **Dual optimality by complementary slackness**: with countably many actions, bounded rewards
and `γ < 1`, a flow measure `x` of the probability measure `μ` is an optimal solution of the dual
linear program if and only if it is carried by the optimal actions: `Q* (s, a) = v* s` for
`x`-almost every `(s, a)`. -/
theorem isMaxOn_dualObjective_iff_ae (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hx : x ∈ M.flowPolytope γ μ) :
    IsMaxOn (M.dualObjective γ) (M.flowPolytope γ μ) x ↔
      ∀ᵐ p ∂x, M.optQValue γ p = M.optValue γ p.1 := by
  rw [isMaxOn_dualObjective_iff hγ hR hx, optQValue_eq_lookahead,
    dualObjective_eq_integral_iff hγ hR hx (optValue_mem_primalFeasible hγ hR)]

/-- **Dual optimal policies**: with countably many actions, bounded rewards and `γ < 1`, the
occupancy measure of a stationary policy `π` from the probability measure `μ` is an optimal solution
of the dual linear program if and only if the value of `π` is the optimal value almost everywhere
for `μ`. -/
theorem isMaxOn_dualObjective_occupancy_iff {π : Kernel 𝓢 𝓐} [IsMarkovKernel π] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsMaxOn (M.dualObjective γ) (M.flowPolytope γ μ)
        (M.occupancy γ (Algorithm.markov fun _ ↦ π) μ) ↔
      M.value γ π =ᵐ[μ] M.optValue γ := by
  rw [isMaxOn_dualObjective_iff hγ hR (occupancy_mem_flowPolytope _),
    dualObjective_occupancy hγ hR, runValue_markov_const hγ hR]
  exact integral_eq_iff_of_ae_le (integrable_value hγ hR μ) (integrable_optValue hγ hR μ)
    (.of_forall (value_le_optValue hγ hR))

/-- **The dual optimal policies do not depend on the initial law**: with countably many actions,
bounded rewards and `γ < 1`, if the probability measure `μ` charges every state, then the
occupancy measure of a stationary policy `π` from `μ` is an optimal solution of the dual linear
program if and only if `π` is optimal, a condition without `μ` (for deterministic policies,
[P, Proposition 6.9.5]). -/
theorem isMaxOn_dualObjective_occupancy_iff_value_eq_optValue (hμ : ∀ s, μ {s} ≠ 0)
    {π : Kernel 𝓢 𝓐} [IsMarkovKernel π] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsMaxOn (M.dualObjective γ) (M.flowPolytope γ μ)
        (M.occupancy γ (Algorithm.markov fun _ ↦ π) μ) ↔
      M.value γ π = M.optValue γ := by
  rw [isMaxOn_dualObjective_occupancy_iff hγ hR, ae_eq_top.2 hμ, Filter.eventuallyEq_top]

/-- **The optimal solutions of the dual linear program** [P, Theorem 6.9.4]: with a state space with
measurable singletons, countably many actions, bounded rewards and `γ < 1`, if the probability
measure `μ` charges every state, then the optimal solutions of the dual are the occupancy measures
from `μ` of the optimal stationary policies. -/
theorem setOf_isMaxOn_dualObjective [MeasurableSingletonClass 𝓢]
    (hμ : ∀ s, μ {s} ≠ 0) (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    {x ∈ M.flowPolytope γ μ | IsMaxOn (M.dualObjective γ) (M.flowPolytope γ μ) x} =
      {x | ∃ (π : Kernel 𝓢 𝓐) (_ : IsMarkovKernel π), M.value γ π = M.optValue γ ∧
        M.occupancy γ (Algorithm.markov fun _ ↦ π) μ = x} := by
  -- a finite measure charges at most countably many points
  have : Countable 𝓢 := countable_univ_iff.1 <|
    μ.countable_positiveSingletons.mono fun s _ ↦ (μ.mem_positiveSingletons_iff s).2 (hμ s)
  ext x
  constructor
  · rintro ⟨hx, h_max⟩
    have : IsFiniteMeasure x := (mem_flowPolytope_iff.1 hx).1
    have hx_eq := eq_occupancy_of_isCondKernel (π := x.countableCondKernel) hγ hx
    rw [hx_eq] at h_max
    exact ⟨x.countableCondKernel, inferInstance,
      (isMaxOn_dualObjective_occupancy_iff_value_eq_optValue hμ hγ hR).1 h_max, hx_eq.symm⟩
  · rintro ⟨π, _, hπ, rfl⟩
    exact ⟨occupancy_mem_flowPolytope _,
      (isMaxOn_dualObjective_occupancy_iff_value_eq_optValue hμ hγ hR).2 hπ⟩

end Countable

section Finite

variable [Finite 𝓐]

/-- **Existence of an optimal basic solution of the dual linear program** (part of
[P, Theorem 6.9.4]): with finitely many actions with measurable singletons, bounded rewards and
`γ < 1`, some extreme point of the flow polytope of the probability measure `μ` maximizes the dual
objective. -/
theorem exists_mem_extremePoints_isMaxOn [MeasurableSingletonClass 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    ∃ x ∈ (M.flowPolytope γ μ).extremePoints ℝ≥0,
      IsMaxOn (M.dualObjective γ) (M.flowPolytope γ μ) x := by
  have := Fintype.ofFinite 𝓐
  have hg := measurable_greedy (M := M) (γ := γ) (measurable_optValue hγ hR)
  refine ⟨_, occupancy_policyAlg_mem_extremePoints hγ hg,
    (isMaxOn_dualObjective_iff hγ hR (occupancy_mem_flowPolytope _)).2 ?_⟩
  rw [dualObjective_occupancy hγ hR, runValue_policyAlg_greedy hγ hR]

/-- **Strong duality with attainment**: with finitely many actions, bounded rewards and `γ < 1`, the
largest value of the dual objective on the flow polytope of the probability measure `μ` is
`∫ v* dμ`, the minimum of the primal linear program
(`Learning.MDP.isLeast_integral_primalFeasible`). -/
theorem isGreatest_dualObjective (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsGreatest (M.dualObjective γ '' M.flowPolytope γ μ) (∫ s, M.optValue γ s ∂μ) := by
  obtain ⟨alg, h_alg⟩ := (isGreatest_runValue (M := M) (μ := μ) hγ hR).1
  refine ⟨⟨_, occupancy_mem_flowPolytope alg, ?_⟩, (isLUB_dualObjective hγ hR).1⟩
  rw [dualObjective_occupancy hγ hR]
  exact h_alg

end Finite

end Learning.MDP
