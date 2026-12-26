/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.FixedPoint.DynamicProgramming
public import LMLExplore.MarkovDecisionProcess.Bellman
public import LMLExplore.MarkovDecisionProcess.Value

/-!
# Bellman operators on bounded measurable functions and value iteration

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP on a measurable state space `𝓢`, with rewards bounded by `C`, and
let `0 ≤ γ < 1`. The Bellman optimality operator `M.bellman γ`, for countably many actions, and the
evaluation operator `M.bellmanEval γ π` of a stationary policy `π` map bounded measurable functions
to bounded measurable functions. They therefore act on the Banach space
`LMLExplore.boundedMeasurable 𝓢` of bounded measurable functions with the sup norm, as
`M.bellmanOp γ hR` and `M.bellmanEvalOp γ π hR`. The evaluation operator is the affine map
`v ↦ r_π + γ P_π v`, where `r_π` is the mean reward of `π` and the state kernel
`P_π = M.stateKernel π` acts by `Kernel.integralCLM`.

On that space they satisfy Blackwell's conditions for the constant function `1`, whose order-unit
norm is the sup norm, so they are `γ`-contractions [P, Proposition 6.2.4] and Banach's fixed point
theorem applies.

Value iteration is studied pointwise, without the operator on `boundedMeasurable 𝓢`, for every
nonempty action set and on a general measurable state space. Write `T` for `M.bellman γ`. The
statements about the iterates of `T` assume that these are measurable, as they are for countably
many actions (`Learning.MDP.measurable_bellman_iterate`):
* the contraction bounds: for bounded measurable `v` and `w`, `|v - w| ≤ D` gives
  `|T v - T w| ≤ γ * D`, and `|Tⁿ v - Tⁿ w| ≤ γ ^ n * D` if the iterates are measurable;
* the geometric decay of the increments of value iteration: if `v` is bounded and the iterates
  `Tⁿ v` are measurable, then `|Tⁿ⁺¹ v - Tⁿ v| ≤ γ ^ n * D`, where `D` bounds `|T v - v|` at every
  state [P, Theorem 6.3.1 (b)];
* the existence of a solution of the optimality equation `T u = u`: if the iterates `Tⁿ 0` are
  measurable, they converge uniformly to a measurable solution bounded by `C / (1 - γ)` (the
  existence part of [P, Theorem 6.2.5 (a)], where `𝓢` is countable);
* the uniqueness of a bounded measurable solution (the uniqueness part of
  [P, Theorem 6.2.5 (a)]);
* the convergence of value iteration `v, T v, T² v, …` to a bounded measurable solution `u`, for
  bounded `v` with measurable iterates, at the geometric rate `|Tⁿ v - u| ≤ γ ^ n * D / (1 - γ)`,
  where `D` bounds `|T v - v|` at every state [P, Theorem 6.3.3 (d)];
* monotone iterates: if they are measurable, they decrease (resp. increase) from the first one with
  `T v ≤ v` (resp. `v ≤ T v`) [P, Proposition 6.3.2 (b)].

For countably many actions, the evaluation operators of the stationary policies are below the
optimality operator, and for finitely many actions, at every `v` the greedy policy for `v`, which
is measurable and deterministic, attains it. Together with Blackwell's conditions, this makes the
operators an instance of the abstract dynamic programming of `LMLExplore.IsPolicyIteration` and
`LMLExplore.IsModifiedPolicyIteration`, with `boundedMeasurable 𝓢` as space of values.

## Main definitions

* `Learning.MDP.bellmanOp M γ hR`: the optimality operator acting on `boundedMeasurable 𝓢`.
* `Learning.MDP.policyRewardBM M π hR`: the mean reward `r_π` of `π` as an element of
  `boundedMeasurable 𝓢`.
* `Learning.MDP.bellmanEvalOp M γ π hR`: the evaluation operator `v ↦ r_π + γ P_π v` of `π` acting
  on `boundedMeasurable 𝓢`.
* `Learning.MDP.valueBM M γ π hγ hR`: the value `v^π` of `π` as an element of
  `boundedMeasurable 𝓢`, the fixed point of `Learning.MDP.bellmanEvalOp M γ π hR`
  (`Learning.MDP.isFixedPt_bellmanEvalOp_valueBM`).

## Main statements

* `Learning.MDP.isBlackwell_bellmanOp`, `Learning.MDP.contractingWith_bellmanOp`,
  `Learning.MDP.isBlackwell_bellmanEvalOp`, `Learning.MDP.contractingWith_bellmanEvalOp`: the
  operators satisfy Blackwell's conditions and are `γ`-contractions of `boundedMeasurable 𝓢`;
  `Learning.MDP.coeFn_bellmanEvalOp`: pointwise, the evaluation operator is `M.bellmanEval γ π`.
* `Learning.MDP.isFixedPt_bellmanEvalOp_iff`, `Learning.MDP.ringInverse_apply_policyRewardBM`:
  the value `v^π` of `π` is the unique fixed point of its evaluation operator, and
  `v^π = (1 - γ P_π)⁻¹ r_π` in the Banach algebra of continuous linear maps of
  `boundedMeasurable 𝓢` [P, Theorem 6.1.1].
* `Learning.MDP.abs_bellman_sub_le`, `Learning.MDP.abs_bellmanEval_sub_le`: the contraction
  bounds, stated pointwise for bounded measurable value functions.
* `Learning.MDP.bellmanEvalOp_le_bellmanOp`, `Learning.MDP.bellmanEvalOp_greedy`: the evaluation
  operators of the stationary policies are below the optimality operator, and for finitely many
  actions the greedy policy attains it.
* `Learning.MDP.exists_bellman_eq`: if the iterates `T^[n] 0` are measurable, as they are for
  countably many actions, they converge uniformly to a solution of the optimality equation bounded
  by `C / (1 - γ)`; `Learning.MDP.eq_of_bellman_eq`: the optimality equation has at most one bounded
  measurable solution.
* `Learning.MDP.abs_bellman_iterate_sub_le`: if the iterates `T^[n] v` are measurable, value
  iteration converges geometrically to the solution.
* `Learning.MDP.abs_bellman_iterate_sub_bellman_iterate_le`: if the iterates of `v` and `w` are
  measurable, their distance decays geometrically.
* `Learning.MDP.abs_bellman_iterate_succ_sub_le`: if the iterates `T^[n] v` are measurable, the
  increments of value iteration decay geometrically; `Learning.MDP.bellman_iterate_succ_le`: the
  one-sided form `T^[n + 1] v - T^[n] v ≤ γ ^ n * b` when `T v - v ≤ b`.
* `Learning.MDP.antitone_bellman_iterate`, `Learning.MDP.monotone_bellman_iterate`: monotone
  iterates, if the iterates are measurable.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], §§6.2–6.3
* [D. Blackwell, *Discounted dynamic programming*, 1965][Bla65]
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function LMLExplore Learning
open scoped ENNReal NNReal Topology lp

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {u v w : 𝓢 → ℝ} {B B' C D b : ℝ}

/-! ### The optimality operator on bounded measurable functions -/

section Optimality

variable [Countable 𝓐] [Nonempty 𝓐]

variable (M γ) in
/-- The Bellman optimality operator `M.bellman γ`, for countably many actions and rewards bounded
by `C`, as a map of the bounded measurable functions on `𝓢`. -/
noncomputable def bellmanOp (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (v : boundedMeasurable 𝓢) :
    boundedMeasurable 𝓢 :=
  boundedMeasurable.mk (M.bellman γ ⇑(v : ℓ^∞(𝓢, ℝ)))
    (measurable_bellman (boundedMeasurable.measurable v))
    (bddAbove_def.2 ⟨C + γ * ‖v‖,
      forall_mem_range.2 (abs_bellman_le hR (boundedMeasurable.abs_apply_le_norm v))⟩)

variable (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)

@[simp]
lemma coeFn_bellmanOp (v : boundedMeasurable 𝓢) :
    ⇑(M.bellmanOp γ hR v : ℓ^∞(𝓢, ℝ)) = M.bellman γ ⇑(v : ℓ^∞(𝓢, ℝ)) :=
  boundedMeasurable.coeFn_mk ..

/-- The iterates of `M.bellmanOp γ hR` are those of `M.bellman γ`. -/
@[simp]
lemma coeFn_bellmanOp_iterate (n : ℕ) (v : boundedMeasurable 𝓢) :
    ⇑((M.bellmanOp γ hR)^[n] v : ℓ^∞(𝓢, ℝ)) = (M.bellman γ)^[n] ⇑(v : ℓ^∞(𝓢, ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', coeFn_bellmanOp, ih, iterate_succ_apply']

variable {hR}

/-- A bounded measurable fixed point of `M.bellman γ` is a fixed point of `M.bellmanOp γ hR`. -/
lemma isFixedPt_bellmanOp_mk (hu : Measurable u) (huB : ∀ s, |u s| ≤ B)
    (hu_eq : M.bellman γ u = u) :
    IsFixedPt (M.bellmanOp γ hR)
      (boundedMeasurable.mk u hu (bddAbove_def.2 ⟨B, forall_mem_range.2 huB⟩)) :=
  boundedMeasurable.ext fun s ↦ by rw [coeFn_bellmanOp, boundedMeasurable.coeFn_mk, hu_eq]

variable (hR)

/-- With bounded rewards and countably many actions, the optimality operator satisfies Blackwell's
conditions on the bounded measurable functions, for the constant function `1`. -/
theorem isBlackwell_bellmanOp : IsBlackwell 1 γ (M.bellmanOp γ hR) where
  monotone v w hvw := boundedMeasurable.le_def.2 fun s ↦ by
    simp only [coeFn_bellmanOp]
    exact bellman_mono (fun _ ↦ boundedMeasurable.integrable v _)
      (fun _ ↦ boundedMeasurable.integrable w _)
      (bddAbove_range_lookahead hR (boundedMeasurable.abs_apply_le_norm w))
      (boundedMeasurable.le_def.1 hvw) s
  map_add_smul_le v c _ := le_of_eq <| boundedMeasurable.ext fun s ↦ by
    simp only [coeFn_bellmanOp, boundedMeasurable.coeFn_add, boundedMeasurable.coeFn_smul,
      boundedMeasurable.coeFn_one, Pi.smul_one_eq_const]
    rw [bellman_add_const (fun _ ↦ boundedMeasurable.integrable v _)
      (bddAbove_range_lookahead hR (boundedMeasurable.abs_apply_le_norm v))]

/-- With bounded rewards, countably many actions and `γ < 1`, the optimality operator is a
`γ`-contraction of the bounded measurable functions with the sup norm [P, Proposition 6.2.4]. -/
theorem contractingWith_bellmanOp (hγ : γ < 1) : ContractingWith γ (M.bellmanOp γ hR) :=
  (isBlackwell_bellmanOp hR).contractingWith boundedMeasurable.orderUnitNorm_one_eq_norm hγ

end Optimality

/-! ### Value iteration -/

section ValueIteration

variable [Nonempty 𝓐]

/-- With bounded rewards, the optimality operator is a `γ`-contraction for the sup norm, stated
pointwise: if bounded measurable `v` and `w` satisfy `|v - w| ≤ D`, then
`|M.bellman γ v - M.bellman γ w| ≤ γ * D`. -/
theorem abs_bellman_sub_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (hw : Measurable w) (hwB : ∀ s, |w s| ≤ B')
    (hD : ∀ s, |v s - w s| ≤ D) (s : 𝓢) :
    |M.bellman γ v s - M.bellman γ w s| ≤ γ * D := by
  rw [bellman_def, bellman_def]
  refine abs_ciSup_sub_ciSup_le (bddAbove_range_lookahead hR hwB s) fun a ↦ ?_
  simp only [lookahead_def, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, NNReal.abs_eq]
  rw [← integral_sub (integrable_of_abs_le hv hvB _) (integrable_of_abs_le hw hwB _)]
  gcongr
  exact abs_integral_le_of_abs_le hD

/-- With bounded rewards, the iterates of the optimality operator `T = M.bellman γ` contract
geometrically for the sup norm: if bounded `v` and `w` satisfy `|v - w| ≤ D` and their iterates
`T^[n] v` and `T^[n] w` are measurable, as they are for countably many actions and measurable `v`
and `w` (`Learning.MDP.measurable_bellman_iterate`), then `|T^[n] v - T^[n] w| ≤ γ ^ n * D`. -/
theorem abs_bellman_iterate_sub_bellman_iterate_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : ∀ n, Measurable ((M.bellman γ)^[n] v)) (hvB : ∀ s, |v s| ≤ B)
    (hw : ∀ n, Measurable ((M.bellman γ)^[n] w)) (hwB : ∀ s, |w s| ≤ B')
    (hD : ∀ s, |v s - w s| ≤ D) (n : ℕ) (s : 𝓢) :
    |(M.bellman γ)^[n] v s - (M.bellman γ)^[n] w s| ≤ γ ^ n * D := by
  choose K hK using exists_abs_bellman_iterate_le (M := M) (γ := γ) hR hvB
  choose K' hK' using exists_abs_bellman_iterate_le (M := M) (γ := γ) hR hwB
  induction n generalizing s with
  | zero => simpa using hD s
  | succ n ih =>
    simpa only [iterate_succ_apply', pow_succ', mul_assoc] using
      abs_bellman_sub_le hR (hv n) (hK n) (hw n) (hK' n) ih s

/-- **The increments of value iteration decay geometrically**: with rewards bounded by `C`, if a
bounded `v` satisfies `|T v - v| ≤ D` and its iterates `T^[n] v` are measurable, as they are for
countably many actions and a measurable `v` (`Learning.MDP.measurable_bellman_iterate`), then
`|T^[n + 1] v - T^[n] v| ≤ γ ^ n * D`. For `γ < 1` and `ε > 0`, the bound `δ = γ ^ n * D` meets
the stopping rule `2 * γ * δ < ε * (1 - γ)` of value iteration for all large `n`, as in
[P, Theorem 6.3.1 (b)]. -/
theorem abs_bellman_iterate_succ_sub_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : ∀ n, Measurable ((M.bellman γ)^[n] v)) (hvB : ∀ s, |v s| ≤ B)
    (hD : ∀ s, |M.bellman γ v s - v s| ≤ D) (n : ℕ) (s : 𝓢) :
    |(M.bellman γ)^[n + 1] v s - (M.bellman γ)^[n] v s| ≤ γ ^ n * D := by
  simpa only [iterate_succ_apply] using abs_bellman_iterate_sub_bellman_iterate_le hR
    (fun n ↦ by simpa only [iterate_succ_apply] using hv (n + 1)) (abs_bellman_le hR hvB) hv hvB
    hD n s

/-- **The optimality equation has a solution** (the fixed-point part of [P, Theorem 6.2.5 (a)]):
with rewards bounded by `C` and `γ < 1`, if the iterates `T^[n] 0` of the optimality operator
`T = M.bellman γ` are measurable, as they are for countably many actions
(`Learning.MDP.measurable_bellman_iterate`), then they converge uniformly to a measurable `u`
bounded by `C / (1 - γ)` with `T u = u`. It is the only bounded measurable solution
(`Learning.MDP.eq_of_bellman_eq`). -/
theorem exists_bellman_eq (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hT : ∀ n, Measurable ((M.bellman γ)^[n] 0)) :
    ∃ u : 𝓢 → ℝ, Measurable u ∧ (∀ s, |u s| ≤ C / (1 - γ)) ∧ M.bellman γ u = u ∧
      TendstoUniformly (fun n ↦ (M.bellman γ)^[n] 0) u atTop := by
  have h0 (s : 𝓢) : |(0 : 𝓢 → ℝ) s| ≤ 0 := by simp
  choose K hK using exists_abs_bellman_iterate_le (M := M) (γ := γ) hR h0
  have hstep (s : 𝓢) (n : ℕ) :
      dist ((M.bellman γ)^[n] 0 s) ((M.bellman γ)^[n + 1] 0 s) ≤ C * γ ^ n := by
    rw [dist_comm, Real.dist_eq, mul_comm]
    exact abs_bellman_iterate_succ_sub_le hR hT h0
      (fun s ↦ by simpa using abs_bellman_le (γ := γ) hR h0 s) n s
  -- the iterates converge to some `u`, at a geometric rate which is uniform in the state
  choose u hu using fun s ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ C hγ (hstep s))
  have hdist (n : ℕ) (s : 𝓢) : |(M.bellman γ)^[n] 0 s - u s| ≤ C * γ ^ n / (1 - γ) :=
    dist_le_of_le_geometric_of_tendsto _ C hγ (hstep s) (hu s) n
  have hrate : Tendsto (fun n : ℕ ↦ C * (γ : ℝ) ^ n / (1 - γ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one γ.coe_nonneg hγ).const_mul C).div_const
      (1 - γ : ℝ)
  have hum : Measurable u := measurable_of_tendsto_metrizable hT (tendsto_pi_nhds.2 hu)
  have huB (s : 𝓢) : |u s| ≤ C / (1 - γ) := by simpa using hdist 0 s
  refine ⟨u, hum, huB, funext fun s ↦ ?_, ?_⟩
  · -- `T^[n + 1] 0` converges to `T u`, since `T` is a contraction, and to `u`
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_)
      ((tendsto_add_atTop_iff_nat 1).2 (hu s))
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hrate.const_mul (γ : ℝ))
    rw [iterate_succ_apply', Real.dist_eq]
    exact abs_bellman_sub_le hR (hT n) (hK n) hum huB (hdist n) s
  · refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [hrate.eventually_lt_const hε] with n hn s
    rw [dist_comm]
    exact (hdist n s).trans_lt hn

/-- **Value iteration** [P, Theorem 6.3.3 (d)]: with bounded rewards and `γ < 1`, if the iterates
`(M.bellman γ)^[n] v` of a bounded `v` are measurable, as they are for countably many actions and a
measurable `v` (`Learning.MDP.measurable_bellman_iterate`), then they converge to the bounded
measurable solution `u` of the optimality equation at the geometric rate
`|(M.bellman γ)^[n] v - u| ≤ γ ^ n * D / (1 - γ)`, where `D` bounds `|M.bellman γ v - v|`. -/
theorem abs_bellman_iterate_sub_le (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : ∀ n, Measurable ((M.bellman γ)^[n] v)) (hvB : ∀ s, |v s| ≤ B) (hu : Measurable u)
    (huB : ∀ s, |u s| ≤ B') (hu_eq : M.bellman γ u = u) (hD : ∀ s, |M.bellman γ v s - v s| ≤ D)
    (n : ℕ) (s : 𝓢) :
    |(M.bellman γ)^[n] v s - u s| ≤ γ ^ n * D / (1 - γ) := by
  have hdist (n : ℕ) : |(M.bellman γ)^[n] v s - u s| ≤ γ ^ n * (B + B') := by
    simpa only [iterate_fixed hu_eq] using abs_bellman_iterate_sub_bellman_iterate_le hR hv hvB
      (w := u) (fun n ↦ by rwa [iterate_fixed hu_eq]) huB
      (fun s ↦ (abs_sub _ _).trans (add_le_add (hvB s) (huB s))) n s
  have hlim : Tendsto (fun n ↦ (M.bellman γ)^[n] v s) atTop (𝓝 (u s)) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) hdist <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one γ.coe_nonneg hγ).mul_const (B + B')
  rw [mul_comm]
  refine dist_le_of_le_geometric_of_tendsto (γ : ℝ) D hγ (fun n ↦ ?_) hlim n
  rw [dist_comm, Real.dist_eq, mul_comm]
  exact abs_bellman_iterate_succ_sub_le hR hv hvB hD n s

/-- **The optimality equation has at most one bounded measurable solution** (the uniqueness part
of [P, Theorem 6.2.5 (a)]): with bounded rewards and `γ < 1`, two bounded measurable solutions of
`M.bellman γ v = v` are equal. -/
theorem eq_of_bellman_eq (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hu : Measurable u)
    (huB : ∀ s, |u s| ≤ B) (hu_eq : M.bellman γ u = u) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B')
    (hv_eq : M.bellman γ v = v) : u = v := by
  ext s
  simpa [sub_eq_zero] using abs_bellman_iterate_sub_le hγ hR
    (fun n ↦ by rwa [iterate_fixed hu_eq]) huB hv hvB hv_eq (D := 0) (by simp [hu_eq]) 0 s

/-- With bounded rewards, if a bounded `v` satisfies `T v - v ≤ b` and its iterates `T^[n] v` are
measurable, as they are for countably many actions and a measurable `v`
(`Learning.MDP.measurable_bellman_iterate`), then the increments of value iteration satisfy
`T^[n + 1] v - T^[n] v ≤ γ ^ n * b`. This is the one-sided companion of
`Learning.MDP.abs_bellman_iterate_succ_sub_le`. -/
theorem bellman_iterate_succ_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : ∀ n, Measurable ((M.bellman γ)^[n] v)) (hvB : ∀ s, |v s| ≤ B)
    (hb : ∀ s, M.bellman γ v s - v s ≤ b) (n : ℕ) (s : 𝓢) :
    (M.bellman γ)^[n + 1] v s ≤ (M.bellman γ)^[n] v s + (γ : ℝ) ^ n * b := by
  choose K hK using exists_abs_bellman_iterate_le (M := M) (γ := γ) hR hvB
  have hint (k : ℕ) (p : 𝓢 × 𝓐) : Integrable ((M.bellman γ)^[k] v) (M.P p) :=
    integrable_of_abs_le (hv k) (hK k) _
  induction n generalizing s with
  | zero => simpa using (sub_le_iff_le_add').1 (hb s)
  | succ n ih =>
    calc (M.bellman γ)^[n + 1 + 1] v s = M.bellman γ ((M.bellman γ)^[n + 1] v) s := by
          rw [iterate_succ_apply']
      _ ≤ M.bellman γ ((M.bellman γ)^[n] v + fun _ ↦ (γ : ℝ) ^ n * b) s :=
          bellman_mono (hint (n + 1)) (fun p ↦ (hint n p).add (integrable_const _))
            (bddAbove_range_lookahead hR
              fun s ↦ (abs_add_le _ _).trans (add_le_add (hK n s) le_rfl))
            (fun s ↦ ih s) s
      _ = M.bellman γ ((M.bellman γ)^[n] v) s + γ * ((γ : ℝ) ^ n * b) := by
          rw [bellman_add_const (hint n) (bddAbove_range_lookahead hR (hK n)), Pi.add_apply]
      _ = (M.bellman γ)^[n + 1] v s + (γ : ℝ) ^ (n + 1) * b := by
          rw [iterate_succ_apply']
          ring

/-- **Monotone iterates, decreasing case** ([P, Proposition 6.3.2 (b)]): with bounded rewards, if a
bounded `v` satisfies `T v ≤ v` and its iterates `T^[n] v` are measurable, as they are for countably
many actions and a measurable `v` (`Learning.MDP.measurable_bellman_iterate`), then the iterates
decrease. Applied to an iterate `v = T^[N] v₀`, the iterates of value iteration decrease from the
first `N` with `T^[N + 1] v₀ ≤ T^[N] v₀`. -/
theorem antitone_bellman_iterate (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : ∀ n, Measurable ((M.bellman γ)^[n] v)) (hvB : ∀ s, |v s| ≤ B) (h : M.bellman γ v ≤ v) :
    Antitone fun n ↦ (M.bellman γ)^[n] v :=
  antitone_nat_of_succ_le fun n s ↦ by
    simpa using bellman_iterate_succ_le hR hv hvB (fun s ↦ sub_nonpos.2 (h s)) n s

/-- **Monotone iterates, increasing case** ([P, Proposition 6.3.2 (b)]): with bounded rewards, if a
bounded `v` satisfies `v ≤ T v` and its iterates `T^[n] v` are measurable, as they are for countably
many actions and a measurable `v` (`Learning.MDP.measurable_bellman_iterate`), then the iterates
increase. Applied to an iterate `v = T^[N] v₀`, the iterates of value iteration increase from the
first `N` with `T^[N] v₀ ≤ T^[N + 1] v₀`. -/
theorem monotone_bellman_iterate (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : ∀ n, Measurable ((M.bellman γ)^[n] v)) (hvB : ∀ s, |v s| ≤ B) (h : v ≤ M.bellman γ v) :
    Monotone fun n ↦ (M.bellman γ)^[n] v := by
  choose K hK using exists_abs_bellman_iterate_le (M := M) (γ := γ) hR hvB
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [iterate_succ_apply'] at ih ⊢
    exact bellman_mono (fun p ↦ integrable_of_abs_le (hv n) (hK n) _)
      (fun p ↦ integrable_of_abs_le
        (by simpa only [iterate_succ_apply'] using hv (n + 1)) (abs_bellman_le hR (hK n)) _)
      (bddAbove_range_lookahead hR (abs_bellman_le hR (hK n))) ih

end ValueIteration

/-! ### The evaluation operator on bounded measurable functions -/

section Evaluation

variable {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

variable (M π) in
/-- The mean reward `r_π` of the stationary policy `π` (`Learning.MDP.policyReward`), for rewards
bounded by `C`, as a bounded measurable function on `𝓢`. -/
noncomputable def policyRewardBM (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) : boundedMeasurable 𝓢 :=
  boundedMeasurable.mk (M.policyReward π) measurable_policyReward
    (bddAbove_def.2 ⟨C, forall_mem_range.2 (abs_policyReward_le hR)⟩)

@[simp]
lemma coeFn_policyRewardBM (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    ⇑(M.policyRewardBM π hR : ℓ^∞(𝓢, ℝ)) = M.policyReward π :=
  boundedMeasurable.coeFn_mk ..

variable (M γ π) in
/-- The evaluation operator of the stationary policy `π`, for rewards bounded by `C`, as the affine
map `v ↦ r_π + γ P_π v` of the bounded measurable functions on `𝓢`, where the state kernel
`P_π = M.stateKernel π` acts by `Kernel.integralCLM`. Pointwise, it is `M.bellmanEval γ π`
(`Learning.MDP.coeFn_bellmanEvalOp`). -/
noncomputable def bellmanEvalOp (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (v : boundedMeasurable 𝓢) :
    boundedMeasurable 𝓢 :=
  M.policyRewardBM π hR + (γ : ℝ) • (M.stateKernel π).integralCLM v

lemma bellmanEvalOp_def (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (v : boundedMeasurable 𝓢) :
    M.bellmanEvalOp γ π hR v = M.policyRewardBM π hR + (γ : ℝ) • (M.stateKernel π).integralCLM v :=
  (rfl)

variable (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)

@[simp]
lemma coeFn_bellmanEvalOp (v : boundedMeasurable 𝓢) :
    ⇑(M.bellmanEvalOp γ π hR v : ℓ^∞(𝓢, ℝ)) = M.bellmanEval γ π ⇑(v : ℓ^∞(𝓢, ℝ)) := by
  ext s
  rw [bellmanEvalOp_def, boundedMeasurable.coeFn_add, Pi.add_apply,
    bellmanEval_eq_policyReward_add hR (boundedMeasurable.measurable v)
      (boundedMeasurable.abs_apply_le_norm v)]
  simp

/-- The iterates of `M.bellmanEvalOp γ π hR` are those of `M.bellmanEval γ π`. -/
@[simp]
lemma coeFn_bellmanEvalOp_iterate (n : ℕ) (v : boundedMeasurable 𝓢) :
    ⇑((M.bellmanEvalOp γ π hR)^[n] v : ℓ^∞(𝓢, ℝ)) = (M.bellmanEval γ π)^[n] ⇑(v : ℓ^∞(𝓢, ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', coeFn_bellmanEvalOp, ih, iterate_succ_apply']

variable {hR} in
/-- A bounded measurable fixed point of `M.bellmanEval γ π` is a fixed point of
`M.bellmanEvalOp γ π hR`. -/
lemma isFixedPt_bellmanEvalOp_mk (hu : Measurable u) (huB : ∀ s, |u s| ≤ B)
    (hu_eq : M.bellmanEval γ π u = u) :
    IsFixedPt (M.bellmanEvalOp γ π hR)
      (boundedMeasurable.mk u hu (bddAbove_def.2 ⟨B, forall_mem_range.2 huB⟩)) :=
  boundedMeasurable.ext fun s ↦ by rw [coeFn_bellmanEvalOp, boundedMeasurable.coeFn_mk, hu_eq]

/-- With bounded rewards, the evaluation operator of a stationary policy satisfies Blackwell's
conditions on the bounded measurable functions, for the constant function `1`: the action of the
state kernel is monotone and fixes the constants. -/
theorem isBlackwell_bellmanEvalOp : IsBlackwell 1 γ (M.bellmanEvalOp γ π hR) where
  monotone v w hvw := by
    simp only [bellmanEvalOp_def]
    gcongr
    exact Kernel.monotone_integralCLM hvw
  map_add_smul_le v c _ := le_of_eq <| by
    simp only [bellmanEvalOp_def, map_add, map_smul, Kernel.integralCLM_one]
    module

/-- With bounded rewards and `γ < 1`, the evaluation operator of a stationary policy is a
`γ`-contraction of the bounded measurable functions with the sup norm [P, Proposition 6.2.4]. -/
theorem contractingWith_bellmanEvalOp (hγ : γ < 1) : ContractingWith γ (M.bellmanEvalOp γ π hR) :=
  (isBlackwell_bellmanEvalOp hR).contractingWith boundedMeasurable.orderUnitNorm_one_eq_norm hγ

/-- With bounded rewards, the evaluation operator of a stationary policy is a `γ`-contraction for
the sup norm, stated pointwise: if bounded measurable `v` and `w` satisfy `|v - w| ≤ D`, then
`|M.bellmanEval γ π v - M.bellmanEval γ π w| ≤ γ * D`. -/
theorem abs_bellmanEval_sub_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (hw : Measurable w) (hwB : ∀ s, |w s| ≤ B')
    (hD : ∀ s, |v s - w s| ≤ D) (s : 𝓢) :
    |M.bellmanEval γ π v s - M.bellmanEval γ π w s| ≤ γ * D :=
  boundedMeasurable.abs_sub_apply_le_of_isBlackwell_of_coeFn_eq (isBlackwell_bellmanEvalOp hR)
    (coeFn_bellmanEvalOp hR) hv hvB hw hwB hD s

end Evaluation

/-! ### The value of a stationary policy as a bounded measurable function -/

section Value

variable {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

variable (M γ π) in
/-- With rewards bounded by `C` and `γ < 1`, the value `v^π` of the stationary policy `π`
(`Learning.MDP.value`) as an element of `boundedMeasurable 𝓢`. It is the fixed point of the
evaluation operator of `π` (`Learning.MDP.isFixedPt_bellmanEvalOp_valueBM`), and its only one
(`Learning.MDP.isFixedPt_bellmanEvalOp_iff`). -/
noncomputable def valueBM (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    boundedMeasurable 𝓢 :=
  boundedMeasurable.mk (M.value γ π) (measurable_value hγ hR)
    (bddAbove_def.2 ⟨C / (1 - γ), forall_mem_range.2 (abs_value_le hγ hR)⟩)

@[simp]
lemma coeFn_valueBM (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    ⇑(M.valueBM γ π hγ hR : ℓ^∞(𝓢, ℝ)) = M.value γ π :=
  boundedMeasurable.coeFn_mk ..

/-- With bounded rewards and `γ < 1`, the value of a stationary policy is the fixed point of its
evaluation operator on the bounded measurable functions. -/
lemma isFixedPt_bellmanEvalOp_valueBM (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsFixedPt (M.bellmanEvalOp γ π hR) (M.valueBM γ π hγ hR) :=
  isFixedPt_bellmanEvalOp_mk (measurable_value hγ hR) (abs_value_le hγ hR)
    (bellmanEval_value hγ hR)

/-- **The value is the resolvent of the reward** [P, Theorem 6.1.1]: with bounded rewards and
`γ < 1`, the value of a stationary policy is `v^π = (1 - γ P_π)⁻¹ r_π` in the Banach algebra of
continuous linear maps of `boundedMeasurable 𝓢`. -/
theorem ringInverse_apply_policyRewardBM (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    Ring.inverse (1 - (γ : ℝ) • (M.stateKernel π).integralCLM) (M.policyRewardBM π hR) =
      M.valueBM γ π hγ hR := by
  rw [Kernel.ringInverse_one_sub_smul_integralCLM_apply_eq_iff hγ, ← bellmanEvalOp_def]
  exact (isFixedPt_bellmanEvalOp_valueBM hγ hR).symm

/-- **Policy evaluation** [P, Theorem 6.1.1]: with bounded rewards and `γ < 1`, a bounded
measurable function is a fixed point of the evaluation operator of a stationary policy `π` if and
only if it is the value `v^π` of `π`. -/
theorem isFixedPt_bellmanEvalOp_iff (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    {v : boundedMeasurable 𝓢} :
    IsFixedPt (M.bellmanEvalOp γ π hR) v ↔ v = M.valueBM γ π hγ hR := by
  rw [← ringInverse_apply_policyRewardBM hγ hR, eq_comm,
    Kernel.ringInverse_one_sub_smul_integralCLM_apply_eq_iff hγ, IsFixedPt, bellmanEvalOp_def,
    eq_comm]

end Value

/-- **Randomizing does not increase the supremum**: for countably many actions and bounded
rewards, the evaluation operator of every stationary policy is below the optimality operator on the
bounded measurable functions. -/
theorem bellmanEvalOp_le_bellmanOp [Countable 𝓐] [Nonempty 𝓐] {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (v : boundedMeasurable 𝓢) :
    M.bellmanEvalOp γ π hR v ≤ M.bellmanOp γ hR v :=
  boundedMeasurable.le_def.2 fun s ↦ by
    simpa using bellmanEval_le_bellman (M := M) (γ := γ) (π := π)
      (fun s ↦ integrable_lookahead_prodMk_left hR (boundedMeasurable.measurable v)
        (boundedMeasurable.abs_apply_le_norm v) s _)
      (bddAbove_range_lookahead hR (boundedMeasurable.abs_apply_le_norm v)) s

/-- For finitely many actions and bounded rewards, the greedy policy for a bounded measurable `v`
attains the optimality operator at `v`. -/
@[simp]
theorem bellmanEvalOp_greedy [Fintype 𝓐] [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (v : boundedMeasurable 𝓢) :
    M.bellmanEvalOp γ (Kernel.deterministic (M.greedy γ ⇑(v : ℓ^∞(𝓢, ℝ)))
      (measurable_greedy (boundedMeasurable.measurable v))) hR v = M.bellmanOp γ hR v :=
  boundedMeasurable.ext fun s ↦ by simp [boundedMeasurable.measurable v]

end Learning.MDP
