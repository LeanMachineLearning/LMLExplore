/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LMLExplore.Analysis.FixedPoint.OrderUnit
public import LMLExplore.MarkovDecisionProcess.Basic
public import LMLExplore.MeasureTheory.Order.ApproxArgmax
public import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
public import LMLExplore.Order.ConditionallyCompleteLattice.Group
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bellman operators of a discounted Markov decision process

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with mean reward `r = meanReward M.R` and transition kernel `P`, and
let `γ ≥ 0` be a discount factor. For a value function `v : 𝓢 → ℝ`, the *one-step lookahead*
`M.lookahead γ v (s, a) = r (s, a) + γ * ∫ v dP (s, a)` is the expected discounted return of playing
`a` in `s` and then collecting `v` at the next state. From it we define
* the evaluation operator `M.bellmanEval γ π` of a stationary policy `π : Kernel 𝓢 𝓐`, which
  averages the lookahead over the actions of `π`: `v ↦ r_π + γ P_π v`;
* the optimality operator `M.bellman γ`, which maximizes it over the actions:
  `M.bellman γ v s = ⨆ a, M.lookahead γ v (s, a)`;
* the greedy policy `M.greedy γ v`, which picks at every state an action attaining that maximum
  (for finitely many actions), and the predicate `M.IsApproxGreedy γ ε v d` that the deterministic
  policy `d` comes within `ε` of the maximum at every state;
* for countably many actions and `ε > 0`, the measurable `ε`-greedy policy `M.approxGreedy γ ε v`,
  which picks at every state an action within `ε` of the supremum, which need not be attained.

These operators are monotone and adding a constant `c` to their argument adds `γ * c` to their
value. As in Blackwell's sufficient conditions, they are therefore `γ`-contractions for the sup
norm, and they preserve bounded measurable functions. The optimality operator is the pointwise
maximum of the evaluation operators of the measurable deterministic stationary policies, attained
by the greedy policy, and no randomized policy does better. These are the hypotheses of the
abstract dynamic programming of `LMLExplore.IsPolicyIteration` and
`LMLExplore.IsModifiedPolicyIteration`, with the deterministic stationary policies as decisions.

Value functions are functions `𝓢 → ℝ` and the statements are pointwise, with integrability or
boundedness hypotheses where an integral is involved. On a finite state space, where every function
is bounded and measurable, the operators satisfy `LMLExplore.IsBlackwell` for the unit `1`, hence
are `γ`-Lipschitz for the sup norm of `𝓢 → ℝ`. On a general state space they act on bounded
measurable functions (`MarkovDecisionProcess/ValueIteration/Basic.lean`), where Blackwell's
conditions give their pointwise contraction bounds.

The optimality operator is defined for every action space, as a supremum in `ℝ`; it is meaningful
when the lookahead is bounded above in the action. The statements about it assume that bound,
together with integrability over the actions where they average the lookahead. Finitely many
actions give both, and so do bounded rewards and a bounded measurable value function
(`Learning.MDP.bddAbove_range_lookahead`, `Learning.MDP.integrable_lookahead_prodMk_left`).

## Main definitions

* `Learning.MDP.lookahead M γ v`: the one-step lookahead `(s, a) ↦ r (s, a) + γ * ∫ v dP (s, a)`.
* `Learning.MDP.bellmanEval M γ π`: the evaluation operator of the stationary policy `π`.
* `Learning.MDP.bellman M γ`: the Bellman optimality operator.
* `Learning.MDP.greedy M γ v`: the greedy deterministic policy for `v`.
* `Learning.MDP.IsApproxGreedy M γ ε v d`: the deterministic policy `d` is `ε`-greedy for `v`;
  greedy for `ε = 0`.
* `Learning.MDP.approxGreedy M γ ε v`: an `ε`-greedy deterministic policy for `v`, for countably
  many actions.

## Main statements

* `Learning.MDP.one_sub_coe_pos`: a discount factor `γ < 1` gives `0 < 1 - γ` in `ℝ`;
  `Learning.MDP.div_one_sub_coe_eq_add`: then `c / (1 - γ) = c + γ * (c / (1 - γ))`.
* `Learning.MDP.bellman_sub_add_le_bellman_sub`: the support inequality: `u ↦ T u - u` lies
  above its affine minorant at `v` given by a greedy action [P, Proposition 6.4.3].
* `Learning.MDP.bellman_mono`, `Learning.MDP.bellman_add_const`,
  `Learning.MDP.bellmanEval_mono`, `Learning.MDP.bellmanEval_add_const`: monotonicity and
  `T (v + c) = T v + γ * c`.
* `Learning.MDP.bellman_one_smul`: the optimality operator at the discount factor `γ` is
  `v ↦ T (γ • v)`, for `T` the undiscounted one.
* `Learning.MDP.const_le_bellman_const`: if `c` bounds the mean rewards from below, the constant
  `c / (1 - γ)` is below its image by `T` [P, (6.5.8)].
* `Learning.MDP.measurable_bellman`, `Learning.MDP.abs_bellman_le`,
  `Learning.MDP.measurable_bellmanEval`, `Learning.MDP.abs_bellmanEval_le`: the operators preserve
  bounded measurable functions, and so do their iterates (`Learning.MDP.measurable_bellman_iterate`,
  `Learning.MDP.exists_abs_bellman_iterate_le`, `Learning.MDP.measurable_bellmanEval_iterate`,
  `Learning.MDP.exists_abs_bellmanEval_iterate_le`), as do the compositions of the evaluation
  operators of several policies (`Learning.MDP.measurable_foldr_bellmanEval`,
  `Learning.MDP.exists_abs_foldr_bellmanEval_le`); `Learning.MDP.measurable_greedy`: the greedy
  policy of a measurable function is measurable.
* `Learning.MDP.isApproxGreedy_approxGreedy`, `Learning.MDP.measurable_approxGreedy`: for
  countably many actions and `ε > 0`, `M.approxGreedy γ ε v` is `ε`-greedy for `v`, and measurable
  when `v` is.
* `Learning.MDP.bellmanEval_le_bellman`: randomizing does not increase the supremum
  [P, Proposition 6.2.1]; `Learning.MDP.bellmanEval_greedy`: the greedy policy attains it, so the
  optimality operator is the maximum of the evaluation operators of measurable deterministic
  stationary policies; `Learning.MDP.isApproxGreedy_iff_bellman_sub_le_bellmanEval`,
  `Learning.MDP.isApproxGreedy_zero_iff_bellmanEval_eq`: a measurable deterministic policy is
  `ε`-greedy for `v` exactly when its evaluation operator at `v` is at least the optimality
  operator minus `ε`, and, for a lookahead bounded above, greedy exactly when it attains it.
* `Learning.MDP.isBlackwell_bellman`, `Learning.MDP.contractingWith_bellman`,
  `Learning.MDP.isBlackwell_bellmanEval`, `Learning.MDP.contractingWith_bellmanEval`: on a finite
  state space, the operators satisfy Blackwell's conditions and are `γ`-contractions of `𝓢 → ℝ`
  with the sup norm; `Learning.MDP.isTopical_bellman_one`: with bounded rewards, the undiscounted
  optimality operator is topical.
* `Learning.MDP.integral_add_mul_prod`: the lookahead `M.lookahead γ v p` is the mean of the
  one-step target `x + γ * v s`, for a reward `x` and an independent next state `s` drawn at `p`.
* `Learning.MDP.condExp_add_mul_ae_eq_lookahead`: for a transition `((s, a), r, s')` of law
  `ν ⊗ₘ (M.R ×ₖ M.P)`, the lookahead `M.lookahead γ v (s, a)` is the conditional expectation of the
  one-step target `r + γ * v s'` given `(s, a)`; `Learning.MDP.ae_add_mul_mem_Icc`: the range of
  this target for bounded `r` and `v`.
* `Learning.MDP.condExp_feedback_add_mul_obs_add_one`: along a run in the environment of `M`,
  the lookahead `M.lookahead γ V (O n, A n)` is the conditional expectation of the one-step target
  `Y n + γ * V (O (n + 1))` given the history up to the action of round `n`, for a finite state
  space and a value function `V` known at that action.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], §§6.1–6.2, Proposition 6.4.3, (6.5.8)
* [D. Blackwell, *Discounted dynamic programming*, 1965][Bla65]
-/

public section

open MeasureTheory ProbabilityTheory Set LMLExplore Learning
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}
  (M : MDP 𝓢 𝓐 ℝ) (γ : ℝ≥0) {v w : 𝓢 → ℝ} {B B' C D : ℝ}

variable {γ} in
/-- A discount factor `γ < 1` gives the positive normalization `0 < 1 - γ`. -/
lemma one_sub_coe_pos (hγ : γ < 1) : (0 : ℝ) < 1 - γ :=
  sub_pos.2 (NNReal.coe_lt_one.2 hγ)

variable {γ} in
/-- For a discount factor `γ < 1`, the constant `c / (1 - γ)` is the fixed point of
`x ↦ c + γ * x`. -/
lemma div_one_sub_coe_eq_add (hγ : γ < 1) (c : ℝ) :
    c / (1 - γ) = c + γ * (c / (1 - γ)) := by
  have := (one_sub_coe_pos hγ).ne'
  field_simp
  ring

/-! ### The one-step lookahead -/

/-- The one-step lookahead `r (s, a) + γ * ∫ v dP (s, a)` of a value function `v`: the expected
discounted return of playing `a` in state `s`, then collecting `v` at the next state. -/
noncomputable def lookahead (v : 𝓢 → ℝ) (p : 𝓢 × 𝓐) : ℝ :=
  meanReward M.R p + γ * ∫ s', v s' ∂(M.P p)

lemma lookahead_def (v : 𝓢 → ℝ) (p : 𝓢 × 𝓐) :
    M.lookahead γ v p = meanReward M.R p + γ * ∫ s', v s' ∂(M.P p) :=
  (rfl)

variable {M γ}

lemma lookahead_mono {p : 𝓢 × 𝓐} (hv : Integrable v (M.P p)) (hw : Integrable w (M.P p))
    (hvw : v ≤ w) : M.lookahead γ v p ≤ M.lookahead γ w p := by
  have := integral_mono hv hw hvw
  rw [lookahead_def, lookahead_def]
  gcongr

lemma lookahead_add_const {p : 𝓢 × 𝓐} (hv : Integrable v (M.P p)) (c : ℝ) :
    M.lookahead γ (v + fun _ ↦ c) p = M.lookahead γ v p + γ * c := by
  simp only [lookahead_def, Pi.add_apply]
  rw [integral_add hv (integrable_const c)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

variable (M γ) in
/-- The lookahead at the discount factor `γ` is the undiscounted lookahead of `γ • v`. -/
lemma lookahead_one_smul (v : 𝓢 → ℝ) : M.lookahead 1 ((γ : ℝ) • v) = M.lookahead γ v := by
  ext p
  simp [lookahead_def, integral_const_mul]

lemma measurable_lookahead (hv : Measurable v) : Measurable (M.lookahead γ v) :=
  (measurable_meanReward M.R).add <| measurable_const.mul
    (hv.stronglyMeasurable.integral_kernel (κ := M.P)).measurable

/-- Real rewards bounded by `C` have a mean bounded by `C`. -/
lemma abs_meanReward_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (p : 𝓢 × 𝓐) :
    |meanReward M.R p| ≤ C := by
  simpa only [Real.norm_eq_abs] using norm_meanReward_le M.R (hR p)

/-- With rewards bounded by `C` and `|v| ≤ B`, the lookahead is bounded by `C + γ * B`. -/
lemma abs_lookahead_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hvB : ∀ s, |v s| ≤ B)
    (p : 𝓢 × 𝓐) : |M.lookahead γ v p| ≤ C + γ * B := by
  rw [lookahead_def]
  refine (abs_add_le _ _).trans (add_le_add (abs_meanReward_le hR p) ?_)
  rw [abs_mul, NNReal.abs_eq]
  exact mul_le_mul_of_nonneg_left (abs_integral_le_of_abs_le hvB) γ.coe_nonneg

/-- With rewards bounded by `C` and `|v| ≤ B`, the lookahead at a state is bounded above in the
action, so that its supremum over the actions is meaningful. -/
lemma bddAbove_range_lookahead (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hvB : ∀ s, |v s| ≤ B)
    (s : 𝓢) : BddAbove (range fun a ↦ M.lookahead γ v (s, a)) :=
  ⟨C + γ * B, forall_mem_range.2 fun a ↦ (abs_le.1 (abs_lookahead_le hR hvB (s, a))).2⟩

/-- With bounded rewards, the lookahead of a bounded measurable function is integrable over the
actions, for every finite measure on them. -/
lemma integrable_lookahead_prodMk_left (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (s : 𝓢) (ν : Measure 𝓐) [IsFiniteMeasure ν] :
    Integrable (fun a ↦ M.lookahead γ v (s, a)) ν :=
  integrable_of_abs_le ((measurable_lookahead hv).comp measurable_prodMk_left)
    (fun a ↦ abs_lookahead_le hR hvB (s, a)) ν

/-- With bounded rewards, for bounded measurable `v` and `w`, the difference
`r (s, a) + γ * ∫ v dP (s, a) - w s` is integrable for every finite measure on the state-action
pairs. For `w = v`, it is the Bellman residual of `v`. -/
lemma integrable_lookahead_sub (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (hw : Measurable w) (hwB : ∀ s, |w s| ≤ B') (ν : Measure (𝓢 × 𝓐))
    [IsFiniteMeasure ν] :
    Integrable (fun p ↦ M.lookahead γ v p - w p.1) ν :=
  integrable_of_abs_le ((measurable_lookahead hv).sub (hw.comp measurable_fst))
    (fun p ↦ (abs_sub _ _).trans (add_le_add (abs_lookahead_le hR hvB p) (hwB _))) ν

/-! ### The optimality operator -/

variable (M γ) in
/-- The Bellman optimality operator `v ↦ (s ↦ ⨆ a, r (s, a) + γ * ∫ v dP (s, a))`. -/
noncomputable def bellman (v : 𝓢 → ℝ) (s : 𝓢) : ℝ := ⨆ a, M.lookahead γ v (s, a)

variable (M γ) in
lemma bellman_def (v : 𝓢 → ℝ) (s : 𝓢) : M.bellman γ v s = ⨆ a, M.lookahead γ v (s, a) :=
  (rfl)

/-- The lookahead at every action is below the optimality operator, when the lookahead is bounded
above in the action: for instance for finitely many actions (`Finite.bddAbove_range`), or for
bounded rewards and a bounded function (`Learning.MDP.bddAbove_range_lookahead`). -/
lemma lookahead_le_bellman {s : 𝓢} (hv : BddAbove (range fun a ↦ M.lookahead γ v (s, a)))
    (a : 𝓐) : M.lookahead γ v (s, a) ≤ M.bellman γ v s := by
  rw [bellman_def]
  exact le_ciSup hv a

/-- The optimality operator at `s` is at most `c` if and only if the lookahead at every action is,
when the lookahead is bounded above in the action. -/
lemma bellman_le_iff [Nonempty 𝓐] {s : 𝓢} {c : ℝ}
    (hv : BddAbove (range fun a ↦ M.lookahead γ v (s, a))) :
    M.bellman γ v s ≤ c ↔ ∀ a, M.lookahead γ v (s, a) ≤ c := by
  rw [bellman_def]
  exact ciSup_le_iff hv

variable (M γ) in
/-- The optimality operator at the discount factor `γ` is the undiscounted one at `γ • v`. -/
lemma bellman_one_smul (v : 𝓢 → ℝ) : M.bellman 1 ((γ : ℝ) • v) = M.bellman γ v := by
  ext s
  rw [bellman_def, bellman_def, lookahead_one_smul]

/-- With rewards bounded by `C` and `|v| ≤ B`, a bound `T v ≤ w` on the optimality operator `T`
bounds the lookahead at every action: `r (s, a) + γ * ∫ v dP (s, a) ≤ w s`. -/
lemma lookahead_le_of_bellman_le (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hvB : ∀ s, |v s| ≤ B)
    (hle : ∀ s, M.bellman γ v s ≤ w s) (p : 𝓢 × 𝓐) :
    M.lookahead γ v p ≤ w p.1 :=
  (lookahead_le_bellman (bddAbove_range_lookahead hR hvB p.1) p.2).trans (hle p.1)

/-- **Support inequality** [P, Proposition 6.4.3]: if the action `a` is greedy for `v` at the
state `s`, then `T u s - u s ≥ T v s - v s + (γ P_a (u - v) s - (u s - v s))`, where `T` is the
Bellman optimality operator and `P_a (u - v) s = ∫ (u - v) dP (s, a)`. In other words,
`u ↦ T u - u` lies above the affine map `u ↦ T v - v + (γ P_d - I) (u - v)` for a policy `d` greedy
for `v`, which is tangent to it at `v`. The lookahead of `u` is assumed bounded above in the action
at `s`, as it is for finitely many actions. -/
theorem bellman_sub_add_le_bellman_sub {u : 𝓢 → ℝ} {s : 𝓢} {a : 𝓐}
    (hu : Integrable u (M.P (s, a))) (hv : Integrable v (M.P (s, a)))
    (hu_bdd : BddAbove (range fun a ↦ M.lookahead γ u (s, a)))
    (ha : M.lookahead γ v (s, a) = M.bellman γ v s) :
    M.bellman γ v s - v s + ((γ : ℝ) * ∫ s', (u s' - v s') ∂(M.P (s, a)) - (u s - v s)) ≤
      M.bellman γ u s - u s := by
  have hle := lookahead_le_bellman hu_bdd a
  rw [lookahead_def] at hle ha
  rw [integral_sub hu hv, ← ha]
  linarith

/-- The optimality operator is monotone, when the lookahead of the larger function is bounded
above in the action at every state: for instance for finitely many actions
(`Finite.bddAbove_range`), or for bounded rewards and a bounded function
(`Learning.MDP.bddAbove_range_lookahead`). -/
theorem bellman_mono (hv : ∀ p, Integrable v (M.P p)) (hw : ∀ p, Integrable w (M.P p))
    (hw_bdd : ∀ s, BddAbove (range fun a ↦ M.lookahead γ w (s, a))) (hvw : v ≤ w) :
    M.bellman γ v ≤ M.bellman γ w := fun s ↦ by
  rw [bellman_def, bellman_def]
  exact ciSup_mono (hw_bdd s) fun _ ↦ lookahead_mono (hv _) (hw _) hvw

/-- Adding a constant `c` to the argument of the optimality operator adds `γ * c` to its value,
when the lookahead is bounded above in the action at every state: for instance for finitely many
actions (`Finite.bddAbove_range`), or for bounded rewards and a bounded function
(`Learning.MDP.bddAbove_range_lookahead`). -/
theorem bellman_add_const [Nonempty 𝓐] (hv : ∀ p, Integrable v (M.P p))
    (hv_bdd : ∀ s, BddAbove (range fun a ↦ M.lookahead γ v (s, a))) (c : ℝ) :
    M.bellman γ (v + fun _ ↦ c) = M.bellman γ v + fun _ ↦ γ * c := by
  ext s
  simp only [bellman_def, Pi.add_apply, lookahead_add_const (hv _)]
  exact ((OrderIso.addRight ((γ : ℝ) * c)).map_ciSup (hv_bdd s)).symm

/-- **A starting point for modified policy iteration** [P, (6.5.8)]: for `γ < 1`, if `c` bounds the
mean rewards from below, then the constant function `c / (1 - γ)` is below its image by the
optimality operator. The lookahead of that constant is assumed bounded above in the action, as it
is for finitely many actions or bounded rewards. -/
theorem const_le_bellman_const [Nonempty 𝓐] {c : ℝ} (hγ : γ < 1)
    (hc : ∀ p, c ≤ meanReward M.R p)
    (hbdd : ∀ s, BddAbove (range fun a ↦ M.lookahead γ (fun _ ↦ c / (1 - γ)) (s, a))) :
    (fun _ ↦ c / (1 - γ)) ≤ M.bellman γ (fun _ : 𝓢 ↦ c / (1 - γ)) := fun s ↦ by
  obtain ⟨a⟩ := ‹Nonempty 𝓐›
  refine le_trans ?_ (lookahead_le_bellman (hbdd s) a)
  rw [lookahead_def, integral_const, probReal_univ, one_smul]
  linarith [hc (s, a), div_one_sub_coe_eq_add hγ c]

/-- The optimality operator maps measurable functions to measurable functions, for countably many
actions. -/
theorem measurable_bellman [Countable 𝓐] (hv : Measurable v) : Measurable (M.bellman γ v) :=
  Measurable.iSup fun _ ↦ (measurable_lookahead hv).comp measurable_prodMk_right

/-- With rewards bounded by `C` and `|v| ≤ B`, the optimality operator is bounded by
`C + γ * B`. -/
theorem abs_bellman_le [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hvB : ∀ s, |v s| ≤ B)
    (s : 𝓢) : |M.bellman γ v s| ≤ C + γ * B := by
  rw [bellman_def]
  exact abs_ciSup_le fun a ↦ abs_lookahead_le hR hvB (s, a)

/-- The iterates of the optimality operator at a measurable `v` are measurable, for countably many
actions. -/
theorem measurable_bellman_iterate [Countable 𝓐] (hv : Measurable v) (n : ℕ) :
    Measurable ((M.bellman γ)^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_bellman ih

/-- With bounded rewards, the iterates of the optimality operator at a bounded `v` are bounded. -/
theorem exists_abs_bellman_iterate_le [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hvB : ∀ s, |v s| ≤ B) (n : ℕ) : ∃ B', ∀ s, |(M.bellman γ)^[n] v s| ≤ B' := by
  induction n with
  | zero => exact ⟨B, hvB⟩
  | succ n ih =>
    obtain ⟨B', hB'⟩ := ih
    exact ⟨C + γ * B', fun s ↦ by
      rw [Function.iterate_succ_apply']; exact abs_bellman_le hR hB' s⟩

/-! ### The greedy policy -/

variable (M γ) in
/-- The greedy deterministic policy for `v`: at every state, an action maximizing the lookahead
`r (s, a) + γ * ∫ v dP (s, a)`, chosen by LML's `argmax`. -/
noncomputable def greedy [Fintype 𝓐] [Nonempty 𝓐] (v : 𝓢 → ℝ) (s : 𝓢) : 𝓐 :=
  argmax fun a ↦ M.lookahead γ v (s, a)

variable (M γ) in
lemma greedy_def [Fintype 𝓐] [Nonempty 𝓐] (v : 𝓢 → ℝ) (s : 𝓢) :
    M.greedy γ v s = argmax fun a ↦ M.lookahead γ v (s, a) :=
  (rfl)

/-- The greedy action attains the maximum in the optimality operator. -/
@[simp]
theorem lookahead_greedy [Fintype 𝓐] [Nonempty 𝓐] (v : 𝓢 → ℝ) (s : 𝓢) :
    M.lookahead γ v (s, M.greedy γ v s) = M.bellman γ v s :=
  le_antisymm (lookahead_le_bellman (Finite.bddAbove_range _) _)
    ((bellman_le_iff (Finite.bddAbove_range _)).2 fun a ↦ by
      rw [greedy_def]; exact isMaxOn_argmax (fun a ↦ M.lookahead γ v (s, a)) (Set.mem_univ a))

variable (M γ) in
/-- The deterministic policy `d` is *`ε`-greedy* for `v`: at every state `s`, the lookahead
`r (s, d s) + γ * ∫ v dP (s, d s)` at the action `d s` is at least `M.bellman γ v s - ε`. A policy
is *greedy* for `v` when it is `0`-greedy: when the lookahead is bounded above in the action, the
action `d s` then attains the supremum `M.bellman γ v s`
(`Learning.MDP.isApproxGreedy_zero_iff`). -/
def IsApproxGreedy (ε : ℝ) (v : 𝓢 → ℝ) (d : 𝓢 → 𝓐) : Prop :=
  ∀ s, M.bellman γ v s - ε ≤ M.lookahead γ v (s, d s)

variable (M γ) in
lemma isApproxGreedy_def (ε : ℝ) (v : 𝓢 → ℝ) (d : 𝓢 → 𝓐) :
    M.IsApproxGreedy γ ε v d ↔ ∀ s, M.bellman γ v s - ε ≤ M.lookahead γ v (s, d s) :=
  (Iff.rfl)

/-- An `ε`-greedy policy is `ε'`-greedy for every `ε' ≥ ε`. -/
lemma IsApproxGreedy.mono {ε ε' : ℝ} {d : 𝓢 → 𝓐} (h : M.IsApproxGreedy γ ε v d) (hε : ε ≤ ε') :
    M.IsApproxGreedy γ ε' v d :=
  fun s ↦ (sub_le_sub_left hε _).trans (h s)

/-- When the lookahead is bounded above in the action, a deterministic policy is greedy for `v`
if and only if its actions attain the optimality operator at `v`. -/
theorem isApproxGreedy_zero_iff {d : 𝓢 → 𝓐}
    (hv : ∀ s, BddAbove (range fun a ↦ M.lookahead γ v (s, a))) :
    M.IsApproxGreedy γ 0 v d ↔ ∀ s, M.lookahead γ v (s, d s) = M.bellman γ v s := by
  simp only [isApproxGreedy_def, sub_zero]
  exact forall_congr' fun s ↦ ⟨fun h ↦ le_antisymm (lookahead_le_bellman (hv s) _) h, ge_of_eq⟩

/-- The greedy policy `M.greedy γ v` is greedy for `v`. -/
theorem isApproxGreedy_greedy [Fintype 𝓐] [Nonempty 𝓐] (v : 𝓢 → ℝ) :
    M.IsApproxGreedy γ 0 v (M.greedy γ v) :=
  fun s ↦ by rw [lookahead_greedy, sub_zero]

/-- The greedy policy of a measurable function is measurable. -/
theorem measurable_greedy [Fintype 𝓐] [Nonempty 𝓐] (hv : Measurable v) :
    Measurable (M.greedy γ v) :=
  measurable_argmax.comp <| measurable_pi_iff.2 fun _ ↦
    (measurable_lookahead hv).comp measurable_prodMk_right

variable (M γ) in
/-- For countably many actions and `ε > 0`, an `ε`-greedy deterministic policy for `v`: at every
state, an action whose lookahead `r (s, a) + γ * ∫ v dP (s, a)` exceeds the optimality operator
minus `ε`, chosen by the measurable `ε`-maximizer `LMLExplore.approxArgmax`. -/
noncomputable def approxGreedy [Countable 𝓐] [Nonempty 𝓐] (ε : ℝ) (v : 𝓢 → ℝ) (s : 𝓢) : 𝓐 :=
  approxArgmax ε fun a ↦ M.lookahead γ v (s, a)

variable (M γ) in
lemma approxGreedy_def [Countable 𝓐] [Nonempty 𝓐] (ε : ℝ) (v : 𝓢 → ℝ) (s : 𝓢) :
    M.approxGreedy γ ε v s = approxArgmax ε fun a ↦ M.lookahead γ v (s, a) :=
  (rfl)

/-- For `ε > 0`, the policy `M.approxGreedy γ ε v` is `ε`-greedy for `v`. -/
theorem isApproxGreedy_approxGreedy [Countable 𝓐] [Nonempty 𝓐] {ε : ℝ} (hε : 0 < ε)
    (v : 𝓢 → ℝ) : M.IsApproxGreedy γ ε v (M.approxGreedy γ ε v) :=
  (isApproxGreedy_def M γ _ _ _).2 fun s ↦ by
    rw [bellman_def, approxGreedy_def]
    exact (iSup_sub_lt_apply_approxArgmax hε _).le

/-- The `ε`-greedy policy of a measurable function is measurable. -/
theorem measurable_approxGreedy [Countable 𝓐] [Nonempty 𝓐] {ε : ℝ} (hv : Measurable v) :
    Measurable (M.approxGreedy γ ε v) :=
  (measurable_approxArgmax ε).comp <| measurable_pi_iff.2 fun _ ↦
    (measurable_lookahead hv).comp measurable_prodMk_right

/-! ### The evaluation operator of a stationary policy -/

variable (M γ) in
/-- The evaluation operator `v ↦ r_π + γ P_π v` of the stationary policy `π`, which averages the
lookahead over the actions of `π`: `s ↦ ∫ a, r (s, a) + γ * ∫ v dP (s, a) ∂(π s)`. -/
noncomputable def bellmanEval (π : Kernel 𝓢 𝓐) (v : 𝓢 → ℝ) (s : 𝓢) : ℝ :=
  ∫ a, M.lookahead γ v (s, a) ∂(π s)

variable (M γ) in
lemma bellmanEval_def (π : Kernel 𝓢 𝓐) (v : 𝓢 → ℝ) (s : 𝓢) :
    M.bellmanEval γ π v s = ∫ a, M.lookahead γ v (s, a) ∂(π s) :=
  (rfl)

variable {π : Kernel 𝓢 𝓐}

/-- The evaluation operator of a deterministic stationary policy `d` is the lookahead at the action
`d s`. -/
@[simp]
theorem bellmanEval_deterministic (hv : Measurable v) {d : 𝓢 → 𝓐} (hd : Measurable d) (s : 𝓢) :
    M.bellmanEval γ (Kernel.deterministic d hd) v s = M.lookahead γ v (s, d s) := by
  rw [bellmanEval_def]
  exact Kernel.integral_deterministic' hd
    ((measurable_lookahead hv).comp measurable_prodMk_left).stronglyMeasurable

/-- A measurable deterministic policy `d` is `ε`-greedy for a measurable `v` if and only if its
evaluation operator at `v` is at least the optimality operator minus `ε`. -/
theorem isApproxGreedy_iff_bellman_sub_le_bellmanEval (hv : Measurable v) {ε : ℝ} {d : 𝓢 → 𝓐}
    (hd : Measurable d) :
    M.IsApproxGreedy γ ε v d ↔
      M.bellman γ v - (fun _ ↦ ε) ≤ M.bellmanEval γ (Kernel.deterministic d hd) v := by
  simp only [isApproxGreedy_def, Pi.le_def, Pi.sub_apply, bellmanEval_deterministic hv hd]

/-- When the lookahead is bounded above in the action, a measurable deterministic policy `d` is
greedy for a measurable `v` if and only if its evaluation operator agrees with the optimality
operator at `v`. -/
theorem isApproxGreedy_zero_iff_bellmanEval_eq (hv : Measurable v) {d : 𝓢 → 𝓐}
    (hd : Measurable d) (hv_bdd : ∀ s, BddAbove (range fun a ↦ M.lookahead γ v (s, a))) :
    M.IsApproxGreedy γ 0 v d ↔
      M.bellmanEval γ (Kernel.deterministic d hd) v = M.bellman γ v := by
  simp only [isApproxGreedy_zero_iff hv_bdd, funext_iff, bellmanEval_deterministic hv hd]

/-- With bounded rewards, the evaluation operator is monotone on bounded measurable functions. -/
theorem bellmanEval_mono [IsFiniteKernel π] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (hw : Measurable w) (hwB : ∀ s, |w s| ≤ B')
    (hvw : v ≤ w) : M.bellmanEval γ π v ≤ M.bellmanEval γ π w := fun s ↦
  integral_mono (integrable_lookahead_prodMk_left hR hv hvB s _)
    (integrable_lookahead_prodMk_left hR hw hwB s _) fun _ ↦
    lookahead_mono (integrable_of_abs_le hv hvB _) (integrable_of_abs_le hw hwB _) hvw

/-- With bounded rewards, adding a constant `c` to a bounded measurable argument of the evaluation
operator adds `γ * c` to its value. -/
theorem bellmanEval_add_const [IsMarkovKernel π] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (c : ℝ) :
    M.bellmanEval γ π (v + fun _ ↦ c) = M.bellmanEval γ π v + fun _ ↦ γ * c := by
  ext s
  simp only [bellmanEval_def, Pi.add_apply, lookahead_add_const (integrable_of_abs_le hv hvB _)]
  rw [integral_add (integrable_lookahead_prodMk_left hR hv hvB s _) (integrable_const _)]
  simp

/-- The evaluation operator maps measurable functions to measurable functions. -/
theorem measurable_bellmanEval [IsSFiniteKernel π] (hv : Measurable v) :
    Measurable (M.bellmanEval γ π v) :=
  ((measurable_lookahead hv).stronglyMeasurable.integral_kernel_prod_right' (κ := π)).measurable

/-- With rewards bounded by `C` and `|v| ≤ B`, the evaluation operator is bounded by
`C + γ * B`. -/
theorem abs_bellmanEval_le [IsMarkovKernel π] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hvB : ∀ s, |v s| ≤ B) (s : 𝓢) : |M.bellmanEval γ π v s| ≤ C + γ * B := by
  rw [bellmanEval_def]
  exact abs_integral_le_of_abs_le fun a ↦ abs_lookahead_le hR hvB (s, a)

/-- With bounded rewards, the image of a bounded measurable function by the evaluation operator is
integrable for every finite measure on the states. -/
lemma integrable_bellmanEval [IsMarkovKernel π] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (μ : Measure 𝓢) [IsFiniteMeasure μ] :
    Integrable (M.bellmanEval γ π v) μ :=
  integrable_of_abs_le (measurable_bellmanEval hv) (abs_bellmanEval_le hR hvB) μ

/-- The iterates of the evaluation operator of a stationary policy at a measurable `v` are
measurable. -/
theorem measurable_bellmanEval_iterate [IsSFiniteKernel π] (hv : Measurable v) (n : ℕ) :
    Measurable ((M.bellmanEval γ π)^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_bellmanEval ih

/-- With bounded rewards, the iterates of the evaluation operator of a stationary policy at a
bounded `v` are bounded. -/
theorem exists_abs_bellmanEval_iterate_le [IsMarkovKernel π] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hvB : ∀ s, |v s| ≤ B) (n : ℕ) : ∃ B', ∀ s, |(M.bellmanEval γ π)^[n] v s| ≤ B' := by
  induction n with
  | zero => exact ⟨B, hvB⟩
  | succ n ih =>
    obtain ⟨B', hB'⟩ := ih
    exact ⟨C + γ * B', fun s ↦ by
      rw [Function.iterate_succ_apply']; exact abs_bellmanEval_le hR hB' s⟩

/-- The composition of the evaluation operators of the stationary policies `π i` along a list `l`
of indices, applied to a measurable `v`, is measurable. -/
theorem measurable_foldr_bellmanEval {ι : Type*} {π : ι → Kernel 𝓢 𝓐}
    [∀ i, IsSFiniteKernel (π i)] (hv : Measurable v) (l : List ι) :
    Measurable (l.foldr (fun i v ↦ M.bellmanEval γ (π i) v) v) := by
  induction l with
  | nil => exact hv
  | cons i l ih => exact measurable_bellmanEval ih

/-- With bounded rewards, the composition of the evaluation operators of the stationary policies
`π i` along a list `l` of indices, applied to a bounded `v`, is bounded. -/
theorem exists_abs_foldr_bellmanEval_le {ι : Type*} {π : ι → Kernel 𝓢 𝓐}
    [∀ i, IsMarkovKernel (π i)] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hvB : ∀ s, |v s| ≤ B)
    (l : List ι) : ∃ B', ∀ s, |l.foldr (fun i v ↦ M.bellmanEval γ (π i) v) v s| ≤ B' := by
  induction l with
  | nil => exact ⟨B, hvB⟩
  | cons i l ih =>
    obtain ⟨B', hB'⟩ := ih
    exact ⟨C + γ * B', abs_bellmanEval_le hR hB'⟩

/-! ### The optimality operator as the maximum of the evaluation operators -/

/-- **Randomizing does not increase the supremum** [P, Proposition 6.2.1]: the evaluation operator
of every stationary policy is below the optimality operator, when the lookahead is integrable for
the policy and bounded above in the action. Both hold for finitely many actions
(`Integrable.of_finite`, `Finite.bddAbove_range`), and for bounded rewards and a bounded measurable
function (`Learning.MDP.integrable_lookahead_prodMk_left`,
`Learning.MDP.bddAbove_range_lookahead`). -/
theorem bellmanEval_le_bellman [IsMarkovKernel π]
    (hv : ∀ s, Integrable (fun a ↦ M.lookahead γ v (s, a)) (π s))
    (hv_bdd : ∀ s, BddAbove (range fun a ↦ M.lookahead γ v (s, a))) :
    M.bellmanEval γ π v ≤ M.bellman γ v := fun s ↦ by
  rw [bellmanEval_def]
  calc ∫ a, M.lookahead γ v (s, a) ∂(π s)
      ≤ ∫ _, M.bellman γ v s ∂(π s) :=
        integral_mono (hv s) (integrable_const _) fun a ↦ lookahead_le_bellman (hv_bdd s) a
    _ = M.bellman γ v s := by simp

/-- The greedy policy for `v` attains the optimality operator at `v`. -/
@[simp]
theorem bellmanEval_greedy [Fintype 𝓐] [Nonempty 𝓐] (hv : Measurable v) :
    M.bellmanEval γ (Kernel.deterministic (M.greedy γ v) (measurable_greedy hv)) v =
      M.bellman γ v := by
  ext s
  rw [bellmanEval_deterministic hv, lookahead_greedy]

/-! ### Finite state spaces

On a finite state space with measurable singletons, every function `𝓢 → ℝ` is bounded and
measurable, and the operators satisfy Blackwell's conditions on `𝓢 → ℝ` for the unit `1`. -/

section Finite

variable [Finite 𝓢] [MeasurableSingletonClass 𝓢]

/-- On a finite state space, the optimality operator satisfies Blackwell's conditions. -/
theorem isBlackwell_bellman [Finite 𝓐] [Nonempty 𝓐] : IsBlackwell 1 γ (M.bellman γ) where
  monotone _ _ :=
    bellman_mono (fun _ ↦ .of_finite) (fun _ ↦ .of_finite) fun _ ↦ Finite.bddAbove_range _
  map_add_smul_le v c _ := by
    rw [Pi.smul_one_eq_const, Pi.smul_one_eq_const,
      bellman_add_const (fun _ ↦ .of_finite) (fun _ ↦ Finite.bddAbove_range _)]

/-- On a finite state space and with bounded rewards, the undiscounted optimality operator is
topical: it is monotone and commutes with the addition of constants. The action space need not be
finite. -/
theorem isTopical_bellman_one [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsTopical 1 (M.bellman 1) := by
  have hbdd (v : 𝓢 → ℝ) (s : 𝓢) : BddAbove (range fun a ↦ M.lookahead 1 v (s, a)) :=
    have ⟨_, hB⟩ := Finite.exists_le fun s ↦ |v s|
    bddAbove_range_lookahead hR hB s
  refine isTopical_one_iff.2 ⟨fun v w ↦
    bellman_mono (fun _ ↦ .of_finite) (fun _ ↦ .of_finite) (hbdd w), fun v c ↦ ?_⟩
  simpa using bellman_add_const (fun _ ↦ .of_finite) (hbdd v) c

/-- On a finite state space, the optimality operator is `γ`-Lipschitz for the sup norm. -/
theorem lipschitzWith_bellman [Fintype 𝓢] [Finite 𝓐] [Nonempty 𝓐] :
    LipschitzWith γ (M.bellman γ) :=
  isBlackwell_bellman.lipschitzWith orderUnitNorm_one_eq_norm

/-- On a finite state space, the optimality operator is a contraction for the sup norm when
`γ < 1`. -/
theorem contractingWith_bellman [Fintype 𝓢] [Finite 𝓐] [Nonempty 𝓐] (hγ : γ < 1) :
    ContractingWith γ (M.bellman γ) :=
  ⟨hγ, lipschitzWith_bellman⟩

/-- On a finite state space and with bounded rewards, the evaluation operator of a stationary
policy satisfies Blackwell's conditions. -/
theorem isBlackwell_bellmanEval [IsMarkovKernel π] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    IsBlackwell 1 γ (M.bellmanEval γ π) where
  monotone v w hvw := by
    obtain ⟨B, hB⟩ := Finite.exists_le fun s ↦ |v s|
    obtain ⟨B', hB'⟩ := Finite.exists_le fun s ↦ |w s|
    exact bellmanEval_mono hR .of_discrete hB .of_discrete hB' hvw
  map_add_smul_le v c _ := by
    obtain ⟨B, hB⟩ := Finite.exists_le fun s ↦ |v s|
    rw [Pi.smul_one_eq_const, Pi.smul_one_eq_const, bellmanEval_add_const hR .of_discrete hB]

/-- On a finite state space and with bounded rewards, the evaluation operator of a stationary
policy is `γ`-Lipschitz for the sup norm. -/
theorem lipschitzWith_bellmanEval [Fintype 𝓢] [IsMarkovKernel π]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) : LipschitzWith γ (M.bellmanEval γ π) :=
  (isBlackwell_bellmanEval hR).lipschitzWith orderUnitNorm_one_eq_norm

/-- On a finite state space and with bounded rewards, the evaluation operator of a stationary
policy is a contraction for the sup norm when `γ < 1`. -/
theorem contractingWith_bellmanEval [Fintype 𝓢] [IsMarkovKernel π]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hγ : γ < 1) : ContractingWith γ (M.bellmanEval γ π) :=
  ⟨hγ, lipschitzWith_bellmanEval hR⟩

end Finite

/-! ### The mean of the one-step target -/

/-- **The lookahead is the mean of the one-step target**: for a reward `x` drawn from `M.R p` and
an independent next state `s` drawn from `M.P p`, the target `x + γ * v s` has mean
`M.lookahead γ v p = r p + γ * ∫ v dP p`. -/
lemma integral_add_mul_prod {p : 𝓢 × 𝓐} (hR : Integrable (fun x ↦ x) (M.R p))
    (hv : Integrable v (M.P p)) :
    ∫ z : ℝ × 𝓢, (z.1 + γ * v z.2) ∂((M.R p).prod (M.P p)) = M.lookahead γ v p := by
  rw [integral_add (hR.comp_fst _) ((hv.comp_snd _).const_mul _), integral_const_mul,
    integral_fun_fst (fun x : ℝ ↦ x), integral_fun_snd v, lookahead_def, meanReward_def]
  simp

section Transition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure (𝓢 × 𝓐)} [SFinite ν]
  {Z : Ω → (𝓢 × 𝓐) × ℝ × 𝓢}

/-- For a transition `Z = ((s, a), r, s')` of law `ν ⊗ₘ (M.R ×ₖ M.P)`, with rewards in `[a, b]`, and
a measurable `v` with values in `[c, d]`, the one-step target `r + γ * v s'` lies almost surely in
`[a + γ * c, b + γ * d]`. -/
lemma ae_add_mul_mem_Icc {a b c d : ℝ} (hR : ∀ p, ∀ᵐ x ∂(M.R p), x ∈ Icc a b)
    (hZ : HasLaw Z (ν ⊗ₘ (M.R ×ₖ M.P)) P) (hv : Measurable v) (hvB : ∀ s, v s ∈ Icc c d) :
    ∀ᵐ ω ∂P, (Z ω).2.1 + γ * v (Z ω).2.2 ∈ Icc (a + γ * c) (b + γ * d) := by
  refine hZ.hasCondDistrib_of_compProd.ae_mem
    (t := {z | z.1 + γ * v z.2 ∈ Icc (a + γ * c) (b + γ * d)})
    ((by fun_prop : Measurable fun z : ℝ × 𝓢 ↦ z.1 + γ * v z.2) measurableSet_Icc)
    (ae_of_all _ fun ω ↦ ?_)
  have h : ∀ᵐ z ∂((M.R ×ₖ M.P) (Z ω).1), z.1 ∈ Icc a b := by
    rw [Kernel.prod_apply]
    exact Measure.quasiMeasurePreserving_fst.ae (hR _)
  filter_upwards [h] with z hz
  have hvz := hvB z.2
  exact ⟨by gcongr; exacts [hz.1, hvz.1], by gcongr; exacts [hz.2, hvz.2]⟩

/-- **The lookahead is the regression function of the one-step target**: for a transition
`Z = ((s, a), r, s')` of law `ν ⊗ₘ (M.R ×ₖ M.P)` and a measurable `v`, with `r` and `v s'`
integrable, the target `r + γ * v s'` has conditional expectation `M.lookahead γ v (s, a)` given the
pair `(s, a)`. -/
theorem condExp_add_mul_ae_eq_lookahead [IsFiniteMeasure P] (hZm : Measurable fun ω ↦ (Z ω).1)
    (hZ : HasLaw Z (ν ⊗ₘ (M.R ×ₖ M.P)) P) (hv : Measurable v)
    (hr_int : Integrable (fun ω ↦ (Z ω).2.1) P) (hv_int : Integrable (fun ω ↦ v (Z ω).2.2) P) :
    P[fun ω ↦ (Z ω).2.1 + γ * v (Z ω).2.2 | MeasurableSpace.comap (fun ω ↦ (Z ω).1) inferInstance]
      =ᵐ[P] fun ω ↦ M.lookahead γ v (Z ω).1 := by
  have hcd := hZ.hasCondDistrib_of_compProd
  have hr := (hcd.integrable_comp_prodMk_iff (g := fun z ↦ z.2.1)
    measurable_snd.fst.aestronglyMeasurable).1 hr_int
  have hv' := (hcd.integrable_comp_prodMk_iff (g := fun z ↦ v z.2.2)
    (hv.comp measurable_snd.snd).aestronglyMeasurable).1 hv_int
  -- the reward and the value of the next state are integrable at almost every pair `(s, a)`
  have hr_ae := ae_of_ae_map hZm.aemeasurable ((Measure.integrable_compProd_iff hr.1).1 hr).1
  have hv_ae := ae_of_ae_map hZm.aemeasurable ((Measure.integrable_compProd_iff hv'.1).1 hv').1
  filter_upwards [hcd.condExp_prod_ae_eq_integral hZm (hr.add (hv'.const_mul (γ : ℝ))), hr_ae,
    hv_ae] with ω hω hrω hvω
  rw [Kernel.prod_apply] at hrω hvω
  refine hω.trans ?_
  simp only [Pi.add_apply, Kernel.prod_apply]
  exact integral_add_mul_prod (hrω.of_comp_fst (IsProbabilityMeasure.ne_zero _))
    (hvω.of_comp_snd (IsProbabilityMeasure.ne_zero _))

end Transition

/-! ### The lookahead along runs -/

section Runs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] [Nonempty 𝓢]
  {O : ℕ → Ω → 𝓢} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → ℝ} {alg : Algorithm 𝓢 𝓐 ℝ} {μ : Measure 𝓢}

/-- **The lookahead is the conditional mean of the one-step target.** Along a run in the
environment of an MDP with bounded rewards and a finite state space, let `V ω` be a value function
known at the action of round `n`, that is measurable for the history before round `n`, the state
and the action of round `n`. Given that history, the target `Y n + γ * V (O (n + 1))` has
conditional expectation `M.lookahead γ V (O n, A n) = r (O n, A n) + γ * ∫ V dP (O n, A n)`. -/
theorem condExp_feedback_add_mul_obs_add_one [Finite 𝓢] [MeasurableSingletonClass 𝓢]
    (h : IsAlgEnvSeq O A Y alg (M.env μ) P) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (n : ℕ)
    {V : Ω → 𝓢 → ℝ} (hV : Measurable[h.filtrationAction n] V)
    (hV_int : Integrable (fun ω ↦ V ω (O (n + 1) ω)) P) :
    P[fun ω ↦ Y n ω + γ * V ω (O (n + 1) ω) | h.filtrationAction n] =ᵐ[P]
      fun ω ↦ M.lookahead γ (V ω) (O n ω, A n ω) := by
  have hX : Measurable fun ω ↦ ((history O A Y n ω, O n ω), A n ω) :=
    ((h.measurable_history n).prodMk (h.measurable_obs n)).prodMk (h.measurable_action n)
  -- `V` is a function of the history before round `n`, the state and the action of round `n`
  rw [h.filtrationAction_eq_comap] at hV ⊢
  obtain ⟨v, hv, rfl⟩ := hV.exists_eq_measurable_comp
  have hv' : Measurable fun z : ((Hist 𝓢 𝓐 ℝ n × 𝓢) × 𝓐) × 𝓢 ↦ v z.1 z.2 :=
    measurable_from_prod_countable_left fun s ↦ (measurable_pi_apply s).comp hv
  set g : ((Hist 𝓢 𝓐 ℝ n × 𝓢) × 𝓐) × (ℝ × 𝓢) → ℝ := fun z ↦ z.2.1 + γ * v z.1 z.2.2
  have hg : Measurable g :=
    measurable_snd.fst.add
      (measurable_const.mul (hv'.comp (measurable_fst.prodMk measurable_snd.snd)))
  -- the reward and the next state have conditional law `M.R (s, a) ⊗ M.P (s, a)`
  have hcd := (isKeyDetermined_env M μ).hasCondDistrib_feedback_obs_add_one h n
  have hY_int : Integrable (Y n) P :=
    .of_bound (h.measurable_feedback n).aestronglyMeasurable C (by
      simpa [Real.norm_eq_abs] using ae_abs_feedback_le h hR n)
  have hint : Integrable g (P.map (fun ω ↦ ((history O A Y n ω, O n ω), A n ω)) ⊗ₘ
      ((M.R ×ₖ M.P).comap (fun p ↦ (p.1.2, p.2)) (by fun_prop))) :=
    (hcd.integrable_comp_prodMk_iff hg.aestronglyMeasurable).1 (hY_int.add (hV_int.const_mul _))
  filter_upwards [hcd.condExp_prod_ae_eq_integral hX hint] with ω hω
  refine hω.trans ?_
  -- the conditional mean is the integral against the product law
  simp only [g, Kernel.comap_apply, Kernel.prod_apply, Function.comp_apply]
  exact integral_add_mul_prod (.of_bound aestronglyMeasurable_id C
    (by simpa [Real.norm_eq_abs] using hR (O n ω, A n ω))) .of_finite

end Runs

end Learning.MDP
