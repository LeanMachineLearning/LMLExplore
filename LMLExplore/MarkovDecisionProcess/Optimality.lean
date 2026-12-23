/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.Comparison
public import LMLExplore.MarkovDecisionProcess.ValueIteration.Basic

/-!
# The optimality equation of a discounted MDP

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP on a measurable state space `𝓢` with countably many actions and
bounded rewards, and let `0 ≤ γ < 1`. Write `T` for the Bellman optimality operator
`M.bellman γ`, `v*` for the optimal value `M.optValue γ` (the supremum of the discounted values of
all history-dependent policies) and `Q* = r + γ P v*` for the optimal action value
`M.optQValue γ`.

The optimality equation `T v = v` has a unique bounded measurable solution, by Banach's fixed
point theorem on the bounded measurable functions (`Learning.MDP.exists_bellman_eq`), and every
bounded measurable solution is `v*`, by comparison with sub- and supersolutions
(`Learning.MDP.eq_optValue_of_bellman_eq`). This file draws the consequences for `v*` and for
the policies of `M`:
* `v*` is measurable and solves the optimality equation, so it is the unique bounded measurable
  fixed point of `T`;
* a stationary policy is optimal if and only if its value solves the optimality equation;
* `v* s = ⨆ a, Q* (s, a)`, and `Q*` is the unique bounded measurable solution of
  `Q = r + γ P (s' ↦ ⨆ a, Q (s', a))`;
* for finitely many actions, the deterministic stationary policy greedy for `v*` has value `v*`;
  its runs from every initial law `μ` have discounted value `∫ v* dμ`, the largest value of all
  algorithms from `μ`, and `v*` is the largest value of a measurable deterministic stationary
  policy, attained by the greedy policy.

For countably many actions the supremum over the actions need not be attained, and the comparison
of a subsolution with `v*` goes through measurable `ε`-greedy policies
(`Learning.MDP.le_optValue_of_le_bellman`). These are the statements of [P, §6.2], there for a
countable state space, here on a general measurable state space.

## Main statements

* `Learning.MDP.bellman_optValue`: `T v* = v*` [P, Theorem 6.2.5 (a)];
  `Learning.MDP.measurable_optValue`, `Learning.MDP.integrable_optValue`: `v*` is measurable,
  and integrable for every finite measure.
* `Learning.MDP.value_greedy_optValue`: the greedy policy for `v*` has value `v*`
  [P, Theorem 6.2.7 (b)].
* `Learning.MDP.optQValue_greedy_optValue`: the action of the greedy policy for `v*` attains
  `Q*`.
* `Learning.MDP.optValueBM`, `Learning.MDP.isFixedPt_bellmanOp_optValueBM`: `v*` is the fixed point
  of the optimality operator on the bounded measurable functions.
* `Learning.MDP.abs_sub_optValue_le_of_bellman_le_succ`: a sequence of bounded measurable
  functions below `v*` with `T (u k) ≤ u (k + 1)` converges to `v*` at the geometric rate `γ ^ k`.
* `Learning.MDP.isGreatest_runValue`: from every initial law `μ`, `∫ v* dμ` is the largest
  discounted value of an algorithm, attained by the greedy policy for `v*`.
* `Learning.MDP.isGreatest_value`: `v*` is the largest value of a measurable deterministic
  stationary policy [P, Theorems 6.2.7 (c), 6.2.10 (a)].
* `Learning.MDP.value_eq_optValue_iff`: a stationary policy is optimal if and only if its value
  solves the optimality equation [P, Theorem 6.2.6].
* `Learning.MDP.iSup_optQValue`, `Learning.MDP.lookahead_iSup_optQValue`,
  `Learning.MDP.eq_optQValue_of_lookahead_iSup_eq`: the optimality equation for action values and
  the uniqueness of its bounded measurable solution.
* `Learning.MDP.optValue_nonneg`, `Learning.MDP.optQValue_nonneg`: with nonnegative mean rewards,
  `v*` and `Q*` are nonnegative.
* `Learning.MDP.qValue_le_optQValue`, `Learning.MDP.qValue_eq_optQValue`: the action value of a
  stationary policy is at most `Q*`, with equality for an optimal policy.
* `Learning.MDP.optQValue_eq_integral_resolvent_of_greedy`: for a deterministic policy `π`
  greedy for `Q*`, `Q* = (I - γ P^π)⁻¹ r`.
* `Learning.MDP.optQValue_sub_qValue_le_of_optValue_sub_value_le`: if `v* - v^π ≤ ε`, then
  `Q* - Q^π ≤ γ ε`.
* `Learning.MDP.bellmanEval_optValue_le`: `T_π v* ≤ v*` for the evaluation operator `T_π` of every
  stationary policy `π`; `Learning.MDP.bellmanEval_optValue_of_value_eq`: `T_π v* = v*` for an
  optimal stationary policy `π`; `Learning.MDP.exists_sub_le_bellmanEval_optValue`: for every
  `ε > 0`, some stationary policy `π` satisfies `v* - ε ≤ T_π v*`.
* `Learning.MDP.integral_optQValue_saKernel`, `Learning.MDP.integral_optQValue_saKernel_le`: for
  every stationary policy `π` and transition kernel `P'`, `P'^π_SA Q* = P' T_π v* ≤ P' v*`.
* `Learning.MDP.greedy_optValue_eq_of_forall_optQValue_lt`: a deterministic policy whose actions
  are the strict maximizers of `Q*` is the greedy policy for `v*`.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], §6.2
-/

public section

open MeasureTheory ProbabilityTheory Set Learning LMLExplore
open scoped ENNReal NNReal lp

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [Nonempty 𝓢]
  [Nonempty 𝓐] {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {C B : ℝ}

/-! ### The optimal value solves the optimality equation -/

section Countable

variable [Countable 𝓐]

/-- **The optimality equation** [P, Theorem 6.2.5 (a)]: with countably many actions, bounded
rewards and `γ < 1`, the optimal value is a fixed point of the Bellman optimality operator. By
`Learning.MDP.eq_optValue_of_bellman_eq`, it is its only bounded measurable fixed point. -/
theorem bellman_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.bellman γ (M.optValue γ) = M.optValue γ := by
  obtain ⟨u, hu, huB, hu_eq⟩ := exists_bellman_eq (M := M) hγ hR
  rwa [← eq_optValue_of_bellman_eq hγ hR hu huB hu_eq]

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal value is measurable. -/
theorem measurable_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    Measurable (M.optValue γ) := by
  obtain ⟨u, hu, huB, hu_eq⟩ := exists_bellman_eq (M := M) hγ hR
  rwa [← eq_optValue_of_bellman_eq hγ hR hu huB hu_eq]

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal value is integrable for
every finite measure on the states. -/
theorem integrable_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (μ : Measure 𝓢)
    [IsFiniteMeasure μ] : Integrable (M.optValue γ) μ :=
  integrable_of_abs_le (measurable_optValue hγ hR) (abs_optValue_le hγ hR) μ

/-- With countably many actions, bounded rewards and `γ < 1`, the discounted value of every
algorithm from the probability measure `μ` is at most `∫ v* dμ`. -/
theorem runValue_le_integral_optValue {μ : Measure 𝓢} [IsProbabilityMeasure μ] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (alg : Algorithm 𝓢 𝓐 ℝ) :
    M.runValue γ alg μ ≤ ∫ s, M.optValue γ s ∂μ :=
  runValue_le_integral_of_lookahead_le hγ hR (measurable_optValue hγ hR) (abs_optValue_le hγ hR)
    (fun p ↦ (lookahead_le_bellman (bddAbove_range_lookahead hR (abs_optValue_le hγ hR) p.1)
      p.2).trans_eq (congrFun (bellman_optValue hγ hR) p.1)) alg

/-! ### The optimal value as a bounded measurable function -/

variable (M γ) in
/-- With countably many actions, rewards bounded by `C` and `γ < 1`, the optimal value as an element
of `boundedMeasurable 𝓢`. It is the fixed point of the optimality operator
(`Learning.MDP.isFixedPt_bellmanOp_optValueBM`). -/
noncomputable def optValueBM (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    boundedMeasurable 𝓢 :=
  boundedMeasurable.mk (M.optValue γ) (measurable_optValue hγ hR)
    (bddAbove_def.2 ⟨C / (1 - γ), forall_mem_range.2 (abs_optValue_le hγ hR)⟩)

@[simp]
lemma coeFn_optValueBM (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    ⇑(M.optValueBM γ hγ hR : ℓ^∞(𝓢, ℝ)) = M.optValue γ :=
  boundedMeasurable.coeFn_mk ..

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal value is the fixed point
of the optimality operator on the bounded measurable functions. -/
lemma isFixedPt_bellmanOp_optValueBM (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    Function.IsFixedPt (M.bellmanOp γ hR) (M.optValueBM γ hγ hR) :=
  isFixedPt_bellmanOp_mk (measurable_optValue hγ hR) (abs_optValue_le hγ hR)
    (bellman_optValue hγ hR)

/-! ### Sequences dominating value iteration -/

/-- **Geometric convergence of sequences dominating value iteration**: with countably many actions,
bounded rewards and `γ < 1`, let `u` be a sequence of bounded measurable functions below the
optimal value with `T (u k) ≤ u (k + 1)` for all `k`, where `T` is the Bellman optimality operator.
If `u 0` is within `D` of the optimal value, then `u k` is within `γ ^ k * D` of it. -/
theorem abs_sub_optValue_le_of_bellman_le_succ (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    {D : ℝ} {u : ℕ → 𝓢 → ℝ} (hu : ∀ k, Measurable (u k)) (huB : ∀ k, ∃ B, ∀ s, |u k s| ≤ B)
    (hle : ∀ k, u k ≤ M.optValue γ) (hsucc : ∀ k, M.bellman γ (u k) ≤ u (k + 1))
    (hD : ∀ s, |u 0 s - M.optValue γ s| ≤ D) (k : ℕ) (s : 𝓢) :
    |u k s - M.optValue γ s| ≤ γ ^ k * D := by
  -- `u` as a sequence of elements of `boundedMeasurable 𝓢`
  choose K hK using huB
  set U : ℕ → boundedMeasurable 𝓢 := fun k ↦
    boundedMeasurable.mk (u k) (hu k) (bddAbove_def.2 ⟨K k, forall_mem_range.2 (hK k)⟩)
  have hU (k : ℕ) : ⇑(U k : ℓ^∞(𝓢, ℝ)) = u k := boundedMeasurable.coeFn_mk ..
  have hnorm := (isBlackwell_bellmanOp hR).norm_sub_le_of_map_le_succ
    boundedMeasurable.orderUnitNorm_one_eq_norm (isFixedPt_bellmanOp_optValueBM hγ hR) (u := U)
    (fun k ↦ boundedMeasurable.le_def.2 fun s ↦ by
      simpa only [hU, coeFn_optValueBM] using hle k s)
    (fun k ↦ boundedMeasurable.le_def.2 fun s ↦ by
      simpa only [coeFn_bellmanOp, hU] using hsucc k s) k
  simpa only [hU, coeFn_optValueBM] using
    boundedMeasurable.abs_sub_apply_le_mul_of_norm_sub_le (pow_nonneg γ.coe_nonneg k) hnorm
      (by simpa only [hU, coeFn_optValueBM] using hD) s

end Countable

/-! ### The greedy policy for the optimal value -/

section Greedy

variable [Fintype 𝓐]

/-- **The greedy policy for the optimal value is optimal** [P, Theorem 6.2.7 (b)]: with finitely
many actions, bounded rewards and `γ < 1`, the value of the deterministic stationary policy greedy
for `v*` is `v*`. -/
theorem value_greedy_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hg : Measurable (M.greedy γ (M.optValue γ))) :
    M.value γ (Kernel.deterministic (M.greedy γ (M.optValue γ)) hg) = M.optValue γ := by
  refine (eq_value_of_bellmanEval_eq hγ hR (measurable_optValue hγ hR) (abs_optValue_le hγ hR)
    ?_).symm
  rw [bellmanEval_greedy (measurable_optValue hγ hR), bellman_optValue hγ hR]

/-- With finitely many actions, bounded rewards and `γ < 1`, the action of the greedy policy for
`v*` at every state `s` has optimal action value `v* s`. -/
theorem optQValue_greedy_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    M.optQValue γ (s, M.greedy γ (M.optValue γ) s) = M.optValue γ s := by
  rw [optQValue_eq_lookahead, lookahead_greedy, bellman_optValue hγ hR]

/-- With finitely many actions, bounded rewards and `γ < 1`, the discounted value of the runs of
the deterministic stationary policy greedy for `v*` from the probability measure `μ` is
`∫ v* dμ`. -/
theorem runValue_policyAlg_greedy {μ : Measure 𝓢} [IsProbabilityMeasure μ] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hg : Measurable (M.greedy γ (M.optValue γ))) :
    M.runValue γ (policyAlg (M.greedy γ (M.optValue γ)) hg) μ = ∫ s, M.optValue γ s ∂μ := by
  rw [policyAlg_eq_markov, runValue_markov_const hγ hR, value_greedy_optValue hγ hR hg]

end Greedy

/-! ### Optimal policies -/

section Finite

variable [Finite 𝓐]

/-- **Optimality from every initial law**: with finitely many actions, bounded rewards and
`γ < 1`, from every probability measure `μ` the largest discounted value of an algorithm is
`∫ v* dμ`, attained by the deterministic stationary policy greedy for `v*`
(`Learning.MDP.runValue_policyAlg_greedy`). -/
theorem isGreatest_runValue {μ : Measure 𝓢} [IsProbabilityMeasure μ] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsGreatest (range fun alg : Algorithm 𝓢 𝓐 ℝ ↦ M.runValue γ alg μ)
      (∫ s, M.optValue γ s ∂μ) := by
  have := Fintype.ofFinite 𝓐
  exact ⟨⟨_, runValue_policyAlg_greedy hγ hR (measurable_greedy (measurable_optValue hγ hR))⟩,
    forall_mem_range.2 (runValue_le_integral_optValue hγ hR)⟩

/-- **Existence of an optimal deterministic stationary policy** [P, Theorems 6.2.7 (c),
6.2.10 (a)]: with finitely many actions, bounded rewards and `γ < 1`, the optimal value is the
largest value of a measurable deterministic stationary policy, attained by the policy greedy for
`v*` (`Learning.MDP.value_greedy_optValue`). -/
theorem isGreatest_value (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsGreatest (range fun d : {d : 𝓢 → 𝓐 // Measurable d} ↦
      M.value γ (Kernel.deterministic d d.property)) (M.optValue γ) := by
  have := Fintype.ofFinite 𝓐
  exact ⟨⟨⟨_, measurable_greedy (measurable_optValue hγ hR)⟩, value_greedy_optValue hγ hR _⟩,
    forall_mem_range.2 fun _ ↦ value_le_optValue hγ hR⟩

end Finite

section Countable

variable [Countable 𝓐]

/-- **A stationary policy is optimal if and only if its value solves the optimality equation**
([P, Theorem 6.2.6], for stationary policies): with countably many actions, bounded rewards and
`γ < 1`, the value of a stationary policy `π` is the optimal value if and only if it is a fixed
point of the Bellman optimality operator. -/
theorem value_eq_optValue_iff {π : Kernel 𝓢 𝓐} [IsMarkovKernel π] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.value γ π = M.optValue γ ↔ M.bellman γ (M.value γ π) = M.value γ π := by
  refine ⟨fun h ↦ ?_, eq_optValue_of_bellman_eq hγ hR (measurable_value hγ hR) (abs_value_le hγ hR)⟩
  rw [h]
  exact bellman_optValue hγ hR

/-! ### The optimality equation for action values -/

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal action value is
measurable. -/
theorem measurable_optQValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    Measurable (M.optQValue γ) := by
  rw [optQValue_eq_lookahead]
  exact measurable_lookahead (measurable_optValue hγ hR)

/-- With countably many actions, bounded rewards and `γ < 1`, the section `a ↦ Q* (s, a)` of the
optimal action value is integrable for every finite measure on actions. -/
theorem integrable_optQValue_prodMk_left (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢)
    (μ : Measure 𝓐) [IsFiniteMeasure μ] : Integrable (fun a ↦ M.optQValue γ (s, a)) μ :=
  integrable_of_abs_le ((measurable_optQValue hγ hR).comp measurable_prodMk_left)
    (fun a ↦ abs_optQValue_le hγ hR (s, a)) μ

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal action value is at most
the optimal value: `Q* (s, a) ≤ v* s`. -/
theorem optQValue_le_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) (a : 𝓐) :
    M.optQValue γ (s, a) ≤ M.optValue γ s := by
  rw [optQValue_eq_lookahead]
  exact (lookahead_le_bellman (bddAbove_range_lookahead hR (abs_optValue_le hγ hR) s) a).trans_eq
    (congrFun (bellman_optValue hγ hR) s)

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal value at `s` is the
largest optimal action value at `s`: `v* s = ⨆ a, Q* (s, a)`. -/
theorem iSup_optQValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    ⨆ a, M.optQValue γ (s, a) = M.optValue γ s := by
  rw [optQValue_eq_lookahead, ← bellman_def, bellman_optValue hγ hR]

/-- With countably many actions, bounded nonnegative mean rewards and `γ < 1`, the optimal value
is nonnegative: `0` is a subsolution of the optimality equation. -/
theorem optValue_nonneg (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : ∀ p, 0 ≤ meanReward M.R p) (s : 𝓢) : 0 ≤ M.optValue γ s := by
  refine le_optValue_of_le_bellman (v := 0) hγ hR measurable_const (B := 0) (fun _ ↦ by simp)
    (fun s ↦ ?_) s
  obtain ⟨a⟩ := ‹Nonempty 𝓐›
  rw [bellman_def]
  refine le_trans ?_ (le_ciSup (bddAbove_range_lookahead (v := 0) hR (B := 0) (fun _ ↦ by simp)
    s) a)
  simpa [lookahead_def] using hr (s, a)

/-- With countably many actions, bounded nonnegative mean rewards and `γ < 1`, the optimal action
value is nonnegative. -/
theorem optQValue_nonneg (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hr : ∀ p, 0 ≤ meanReward M.R p) (p : 𝓢 × 𝓐) : 0 ≤ M.optQValue γ p := by
  rw [optQValue_def]
  exact add_nonneg (hr p) (mul_nonneg γ.property (integral_nonneg (optValue_nonneg hγ hR hr)))

/-- **The optimality equation for action values**: with countably many actions, bounded rewards and
`γ < 1`, the optimal action value satisfies `Q* = r + γ P (s' ↦ ⨆ a, Q* (s', a))`. -/
theorem lookahead_iSup_optQValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.lookahead γ (fun s ↦ ⨆ a, M.optQValue γ (s, a)) = M.optQValue γ := by
  rw [funext (iSup_optQValue hγ hR), optQValue_eq_lookahead]

/-- **Uniqueness in the optimality equation for action values**: with countably many actions,
bounded rewards and `γ < 1`, a bounded measurable solution `Q` of
`Q = r + γ P (s' ↦ ⨆ a, Q (s', a))` is the optimal action value. -/
theorem eq_optQValue_of_lookahead_iSup_eq (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    {Q : 𝓢 × 𝓐 → ℝ} (hQ : Measurable Q) (hQB : ∀ p, |Q p| ≤ B)
    (h : M.lookahead γ (fun s ↦ ⨆ a, Q (s, a)) = Q) :
    Q = M.optQValue γ := by
  -- `v s = ⨆ a, Q (s, a)` is a bounded measurable solution of the optimality equation, hence `v*`
  set v : 𝓢 → ℝ := fun s ↦ ⨆ a, Q (s, a)
  have hv : Measurable v := Measurable.iSup fun _ ↦ hQ.comp measurable_prodMk_right
  have hvB (s : 𝓢) : |v s| ≤ B := abs_ciSup_le fun a ↦ hQB (s, a)
  have hTv : M.bellman γ v = v := by
    ext s
    rw [bellman_def, h]
  rw [← h, eq_optValue_of_bellman_eq hγ hR hv hvB hTv, optQValue_eq_lookahead]

/-! ### Action values of stationary policies -/

section Stationary

variable {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

/-- With countably many actions, bounded rewards and `γ < 1`, the action value of every stationary
policy is at most the optimal action value: `Q^π ≤ Q*`. -/
theorem qValue_le_optQValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.qValue γ π ≤ M.optQValue γ := fun p ↦ by
  rw [qValue_eq_lookahead, optQValue_eq_lookahead]
  exact lookahead_mono (integrable_of_abs_le (measurable_value hγ hR) (abs_value_le hγ hR) _)
    (integrable_optValue hγ hR _) (value_le_optValue hγ hR)

/-- With countably many actions, bounded rewards and `γ < 1`, a stationary policy whose value is
within `ε` of the optimal value, `v* - v^π ≤ ε`, has action values within `γ ε` of the optimal
action values: `Q* - Q^π ≤ γ ε`. -/
theorem optQValue_sub_qValue_le_of_optValue_sub_value_le (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {ε : ℝ} (hπ : ∀ s, M.optValue γ s - M.value γ π s ≤ ε)
    (p : 𝓢 × 𝓐) :
    M.optQValue γ p - M.qValue γ π p ≤ γ * ε := by
  have hv := integrable_optValue hγ hR (M.P p)
  have hv' := integrable_of_abs_le (measurable_value (π := π) hγ hR) (abs_value_le hγ hR) (M.P p)
  rw [optQValue_def, qValue_eq_lookahead, lookahead_def, add_sub_add_left_eq_sub, ← mul_sub,
    ← integral_sub hv hv']
  gcongr
  exact (integral_mono (hv.sub hv') (integrable_const ε) hπ).trans_eq (by simp)

/-- With countably many actions, bounded rewards and `γ < 1`, the evaluation operator `T_π` of a
stationary policy maps the optimal value to a function below it: `T_π v* ≤ v*`. -/
theorem bellmanEval_optValue_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.bellmanEval γ π (M.optValue γ) ≤ M.optValue γ := by
  have hvB := abs_optValue_le hγ hR
  exact (bellmanEval_le_bellman
    (fun s ↦ integrable_lookahead_prodMk_left hR (measurable_optValue hγ hR) hvB s _)
    (bddAbove_range_lookahead hR hvB)).trans_eq (bellman_optValue hγ hR)

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal action value integrated
against the state-action kernel of a stationary policy `π` built on the transition kernel of any
MDP `M'` is `T_π v*` integrated against that transition kernel, where `T_π` is the evaluation
operator of `π`: `P'^π_SA Q* = P' T_π v*`. This is the counterpart of `integral_qValue_saKernel` for
the optimal action value. -/
theorem integral_optQValue_saKernel {𝓡 : Type*} {m𝓡 : MeasurableSpace 𝓡} (M' : MDP 𝓢 𝓐 𝓡)
    (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (p : 𝓢 × 𝓐) :
    ∫ q, M.optQValue γ q ∂(M'.saKernel π p) =
      ∫ s, M.bellmanEval γ π (M.optValue γ) s ∂(M'.P p) := by
  rw [integral_saKernel (integrable_of_abs_le (measurable_optQValue hγ hR)
    (abs_optQValue_le hγ hR) _)]
  simp only [optQValue_eq_lookahead, bellmanEval_def]

/-- With countably many actions, bounded rewards and `γ < 1`, the optimal action value integrated
against the state-action kernel of a stationary policy `π` built on the transition kernel of any
MDP `M'` is at most the optimal value integrated against that transition kernel:
`P'^π_SA Q* ≤ P' v*`. This is the inequality counterpart of `integral_qValue_saKernel`. -/
theorem integral_optQValue_saKernel_le {𝓡 : Type*} {m𝓡 : MeasurableSpace 𝓡} (M' : MDP 𝓢 𝓐 𝓡)
    (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (p : 𝓢 × 𝓐) :
    ∫ q, M.optQValue γ q ∂(M'.saKernel π p) ≤ ∫ s, M.optValue γ s ∂(M'.P p) := by
  rw [integral_optQValue_saKernel M' hγ hR]
  exact integral_mono
    (integrable_bellmanEval hR (measurable_optValue hγ hR) (abs_optValue_le hγ hR) _)
    (integrable_optValue hγ hR _) (bellmanEval_optValue_le hγ hR)

omit [Countable 𝓐] [Nonempty 𝓐] [IsMarkovKernel π] in
/-- The action value of an optimal stationary policy is the optimal action value: if
`v^π = v*`, then `Q^π = Q*`. -/
theorem qValue_eq_optQValue (h : M.value γ π = M.optValue γ) : M.qValue γ π = M.optQValue γ := by
  rw [qValue_eq_lookahead, h, optQValue_eq_lookahead]

omit [Countable 𝓐] [Nonempty 𝓐] in
/-- With bounded rewards and `γ < 1`, the evaluation operator of an optimal stationary policy fixes
the optimal value: if `v^π = v*`, then `T_π v* = v*`. -/
theorem bellmanEval_optValue_of_value_eq (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (h : M.value γ π = M.optValue γ) : M.bellmanEval γ π (M.optValue γ) = M.optValue γ := by
  rw [← h, bellmanEval_value hγ hR]

end Stationary

/-- With countably many actions, bounded rewards and `γ < 1`, for every `ε > 0` there is a
stationary policy `π` with `v* - ε ≤ T_π v*`, where `T_π` is the evaluation operator of `π`. -/
theorem exists_sub_le_bellmanEval_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {ε : ℝ}
    (hε : 0 < ε) : ∃ π : Kernel 𝓢 𝓐, IsMarkovKernel π ∧
      ∀ s, M.optValue γ s - ε ≤ M.bellmanEval γ π (M.optValue γ) s := by
  have hv := measurable_optValue hγ hR
  have hd : Measurable (M.approxGreedy γ ε (M.optValue γ)) := measurable_approxGreedy hv
  have h := (isApproxGreedy_iff_bellman_sub_le_bellmanEval hv hd).1
    (isApproxGreedy_approxGreedy hε _)
  rw [bellman_optValue hγ hR] at h
  exact ⟨Kernel.deterministic _ hd, inferInstance, h⟩

/-- For a measurable deterministic policy `π` greedy for the optimal action value,
`Q* (s, π s) = v* s`, with countably many actions, bounded rewards and `γ < 1`, the optimal action
value is the resolvent of the mean reward under the state-action kernel `P^π` of `π`:
`Q* = (I - γ P^π)⁻¹ r`. -/
theorem optQValue_eq_integral_resolvent_of_greedy [MeasurableSingletonClass 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {π : 𝓢 → 𝓐} (hπm : Measurable π)
    (hπ : ∀ s, M.optQValue γ (s, π s) = M.optValue γ s) :
    M.optQValue γ = fun p ↦ ∫ q, meanReward M.R q
      ∂(Kernel.resolvent γ (M.saKernel (Kernel.deterministic π hπm)) p) := by
  refine Kernel.eq_integral_resolvent_of_eq_add hγ (measurable_meanReward _)
    (abs_meanReward_le hR) (measurable_optQValue hγ hR) (abs_optQValue_le hγ hR) fun p ↦ ?_
  rw [integral_saKernel_deterministic _
    (integrable_of_abs_le (measurable_optQValue hγ hR) (abs_optQValue_le hγ hR) _), optQValue_def]
  simp only [hπ]

end Countable

/-! ### Uniqueness of the optimal action -/

section Greedy

variable [Fintype 𝓐]

/-- With finitely many actions, bounded rewards and `γ < 1`, if at every state `s` the action
`d s` has a strictly larger optimal action value than every other action, then `d` is the greedy
policy for the optimal value. -/
theorem greedy_optValue_eq_of_forall_optQValue_lt (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) {d : 𝓢 → 𝓐}
    (hd : ∀ s a, a ≠ d s → M.optQValue γ (s, a) < M.optQValue γ (s, d s)) :
    M.greedy γ (M.optValue γ) = d := by
  ext s
  by_contra h
  -- the greedy action attains `v* s ≥ Q* (s, d s)`
  linarith [hd s _ h, optQValue_le_optValue hγ hR s (d s), optQValue_greedy_optValue hγ hR s]

end Greedy

end Learning.MDP
