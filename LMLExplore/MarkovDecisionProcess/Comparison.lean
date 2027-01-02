/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.RunValue
public import LMLExplore.MarkovDecisionProcess.Value

/-!
# Comparison of discounted values with sub- and supersolutions of the Bellman equations

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards, mean reward `r` and transition kernel `P`,
let `0 ≤ γ < 1`, and let `v : 𝓢 → ℝ` be bounded and measurable. Along every run of every
algorithm in `M.env μ`, with states `S n` and actions `A n`, the expected one-step lookahead
`r (S n, A n) + γ * ∫ v dP (S n, A n)` is the expected reward of round `n` plus `γ` times the
expectation of `v (S (n + 1))`. Summing the discounted differences between the lookahead and `v`
therefore telescopes:

`runValue γ alg μ = ∫ v dμ + ∑' n, γ ^ n * E[lookahead γ v (S n, A n) - v (S n)]`.

This identity compares the value of an algorithm with `v` without any reduction to Markov
policies, and gives:
* if `v` is a *supersolution*, `r (s, a) + γ * ∫ v dP (s, a) ≤ v s` for all `s` and `a`, then
  the value of every algorithm from `μ` is at most `∫ v dμ`, hence `v* ≤ v`;
* if `v` is a *subsolution* of the evaluation equation of a stationary policy `π`,
  `v ≤ r_π + γ P_π v`, then `v ≤ v^π`;
* if `v` is an approximate subsolution, `v - ε ≤ r_π + γ P_π v`, then `v - ε / (1 - γ) ≤ v^π`;
  in particular, if `v ≤ T v`, every measurable deterministic policy `ε`-greedy for `v` has value
  at least `v - ε / (1 - γ)`;
* if `v` is a subsolution of the optimality equation, `v ≤ T v`, then `v ≤ v*`, through the
  measurable `ε`-greedy policies for `v` as `ε → 0` (for countably many actions);
* hence, for countably many actions, a bounded measurable solution of the optimality equation
  `T v = v` is `v*`;
* for every action set, a bounded measurable solution of the optimality equation for which a
  measurable deterministic policy is greedy is `v*`, and this policy is optimal.

For a stationary policy `π` and `v = v^π`, the lookahead is the action value of `π` and the
differences have mean zero under `π`, so the discounted value of the runs of `π` from `μ` is
`∫ v^π dμ`. In particular `v^π ≤ v*`.

Here `T` is the Bellman optimality operator `M.bellman γ` and `v*` the optimal value
`M.optValue γ`, the supremum of the discounted values of all history-dependent policies.

## Main statements

* `Learning.MDP.integral_lookahead`: along a run, the expected lookahead of `v` at round `n` is
  the expected reward of round `n` plus `γ` times the expectation of `v` at round `n + 1`.
* `Learning.MDP.integral_lookahead_sub`, `Learning.MDP.integral_lookahead_sub_markov`: the same
  for the expected difference between the lookahead of `v` and a bounded measurable `w`, and its
  form for a Markov policy, against the laws of the states.
* `Learning.MDP.runValue_eq_integral_add_tsum`: the telescoping identity above, along every run
  of every algorithm; `Learning.MDP.runValue_markov_const_eq_integral_add_tsum`: its form for a
  stationary policy `π`, in terms of the evaluation operator of `π` and the laws of the states.
* `Learning.MDP.runValue_le_integral_of_lookahead_le`, `Learning.MDP.optValue_le_of_lookahead_le`,
  `Learning.MDP.optValue_le_of_bellman_le`: a supersolution bounds the value of every algorithm
  and the optimal value [P, Theorem 6.2.2 (a)]; `Learning.MDP.optValue_le_div_one_sub`: if the mean
  rewards are at most `b`, then `v* ≤ b / (1 - γ)`.
* `Learning.MDP.runValue_markov_const`: the value of the runs of a stationary policy `π` from `μ`
  is `∫ v^π dμ`, and `Learning.MDP.runValue_markov_const_dirac`: from the state `s`, it is `v^π s`;
  `Learning.MDP.value_le_optValue`: `v^π ≤ v*`.
* `Learning.MDP.integral_sub_integral_value_le_of_forall_integral_le`: if the loss `v - T_π v` has
  integral at most `W` against the law of the state of every round of `π`, then
  `∫ v dμ - ∫ v^π dμ ≤ W / (1 - γ)`.
* `Learning.MDP.bellmanEval_iterate_succ_sub`, `Learning.MDP.bellmanEval_iterate_eq_add_sum`: the
  increments of the iterates of `T_π` are `T_π^[n + 1] v - T_π^[n] v = (γ P_π) ^ n (T_π v - v)`,
  so `T_π^[n] v = v + ∑ k < n, (γ P_π) ^ k (T_π v - v)`.
* `Learning.MDP.value_eq_add_tsum`: for every bounded measurable `v`,
  `v^π = v + ∑ n, γ ^ n P_π ^ n (T_π v - v)`, where `T_π` is the evaluation operator of `π`.
* `Learning.MDP.le_value_of_le_bellmanEval`, `Learning.MDP.le_optValue_of_le_bellman`: a subsolution
  is a lower bound of `v^π`, respectively of `v*` [P, Theorem 6.2.2 (b)];
  `Learning.MDP.sub_div_le_value_of_sub_le_bellmanEval`: `v - ε ≤ T_π v → v - ε / (1 - γ) ≤ v^π`;
  `Learning.MDP.sub_div_le_value_of_isApproxGreedy`: if `v ≤ T v`, a policy `ε`-greedy for `v` has
  value at least `v - ε / (1 - γ)`; `Learning.MDP.exists_sub_le_value_of_le_bellman`: hence, for
  countably many actions and every `δ > 0`, some measurable deterministic policy has value at least
  `v - δ`; `Learning.MDP.bellmanEval_le_value`: policy improvement, `v ≤ T_π v → T_π v ≤ v^π`.
* `Learning.MDP.eq_optValue_of_bellman_eq`: for countably many actions, a bounded measurable
  solution of the optimality equation is the optimal value [P, Theorem 6.2.2 (c)].
* `Learning.MDP.eq_value_of_isApproxGreedy`, `Learning.MDP.eq_optValue_of_isApproxGreedy`,
  `Learning.MDP.isGreatest_runValue_policyAlg`: if a measurable deterministic policy `d` is greedy
  for a bounded measurable solution `v` of the optimality equation, then `v = v^d = v*`, and the
  runs of `d` have the largest value of all algorithms from every initial law.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], Theorem 6.2.2
-/

public section

open MeasureTheory ProbabilityTheory Learning LMLExplore
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [Nonempty 𝓢]
  {M : MDP 𝓢 𝓐 ℝ} {γ : ℝ≥0} {C B : ℝ} {v : 𝓢 → ℝ}

/-! ### The telescoping identity along a run -/

section Runs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : ℕ → Ω → 𝓢} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → ℝ} {alg : Algorithm 𝓢 𝓐 ℝ} {μ : Measure 𝓢}

/-- Along a run in an MDP with bounded rewards, the expected one-step lookahead of a bounded
measurable `v` at the state-action pair of round `n` is the expected mean reward of round `n`
plus `γ` times the expectation of `v` at the state of round `n + 1`. -/
theorem integral_lookahead (h : IsAlgEnvSeq S A Y alg (M.env μ) P)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (n : ℕ) :
    ∫ ω, M.lookahead γ v (S n ω, A n ω) ∂P =
      ∫ ω, meanReward M.R (S n ω, A n ω) ∂P + γ * ∫ ω, v (S (n + 1) ω) ∂P := by
  have hm : Measurable fun ω ↦ (S n ω, A n ω) := h.measurable_obs_action n
  have hPv : Measurable fun p ↦ ∫ s', v s' ∂(M.P p) :=
    (hv.stronglyMeasurable.integral_kernel (κ := M.P)).measurable
  simp_rw [lookahead_def]
  rw [integral_add (integrable_of_abs_le (f := fun ω ↦ meanReward M.R (S n ω, A n ω))
      ((measurable_meanReward M.R).comp hm) (fun ω ↦ abs_meanReward_le hR _) P)
      ((integrable_of_abs_le (f := fun ω ↦ ∫ s', v s' ∂(M.P (S n ω, A n ω))) (hPv.comp hm)
        (fun ω ↦ abs_integral_le_of_abs_le hvB) P).const_mul _),
    integral_const_mul]
  congr 2
  -- the state of round `n + 1` has law `M.P ∘ₘ law (S n, A n)`
  rw [← integral_map (h.measurable_obs (n + 1)).aemeasurable hv.aestronglyMeasurable,
    (hasLaw_obs_add_one h n).map_eq, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp (integrable_of_abs_le hv hvB _), Kernel.const_apply,
    integral_map hm.aemeasurable hPv.aestronglyMeasurable]

/-- Along a run in an MDP with bounded rewards, for bounded measurable `v` and `w`, the expected
difference between the one-step lookahead of `v` at the state-action pair of round `n` and `w` at
the state of round `n` is the expected mean reward of round `n`, plus `γ` times the expectation of
`v` at the state of round `n + 1`, minus the expectation of `w` at the state of round `n`. -/
theorem integral_lookahead_sub (h : IsAlgEnvSeq S A Y alg (M.env μ) P)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    {w : 𝓢 → ℝ} {B' : ℝ} (hw : Measurable w) (hwB : ∀ s, |w s| ≤ B') (n : ℕ) :
    ∫ ω, (M.lookahead γ v (S n ω, A n ω) - w (S n ω)) ∂P =
      ∫ ω, meanReward M.R (S n ω, A n ω) ∂P + γ * ∫ ω, v (S (n + 1) ω) ∂P -
        ∫ ω, w (S n ω) ∂P := by
  rw [integral_sub (integrable_of_abs_le (f := fun ω ↦ M.lookahead γ v (S n ω, A n ω))
      ((measurable_lookahead hv).comp (h.measurable_obs_action n))
      (fun _ ↦ abs_lookahead_le hR hvB _) P)
      (integrable_of_abs_le (f := fun ω ↦ w (S n ω)) (hw.comp (h.measurable_obs n))
        (fun _ ↦ hwB _) P),
    integral_lookahead h hR hv hvB n]

/-- Along a run of the Markov policy `π` in an MDP with bounded rewards, for bounded measurable `v`
and `w`, the expected difference between the one-step lookahead of `v` at the state-action pair of
round `n` and `w` at the state of round `n` is the integral of `T_{π n} v - w` against the law
`stateMarginal (fun _ ↦ M.P) π μ n` of the state of round `n`, where `T_{π n}` is the evaluation
operator of `π n`. -/
theorem integral_lookahead_sub_markov {π : ℕ → Kernel 𝓢 𝓐} [∀ n, IsMarkovKernel (π n)]
    [IsProbabilityMeasure μ] (h : IsAlgEnvSeq S A Y (Algorithm.markov π) (M.env μ) P)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    {w : 𝓢 → ℝ} {B' : ℝ} (hw : Measurable w) (hwB : ∀ s, |w s| ≤ B') (n : ℕ) :
    ∫ ω, (M.lookahead γ v (S n ω, A n ω) - w (S n ω)) ∂P =
      ∫ s, (M.bellmanEval γ (π n) v s - w s) ∂(stateMarginal (fun _ ↦ M.P) π μ n) := by
  -- the state-action pair of round `n` has law `μₙ ⊗ₘ π n`
  have hlaw := (hasLaw_obs_action_markov h n).integral_comp
    (f := fun p ↦ M.lookahead γ v p - w p.1)
    (integrable_lookahead_sub hR hv hvB hw hwB _).aestronglyMeasurable
  simp only [Function.comp_def] at hlaw
  rw [hlaw, Measure.integral_compProd (integrable_lookahead_sub hR hv hvB hw hwB _)]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [integral_sub (integrable_lookahead_prodMk_left hR hv hvB s _) (integrable_const _),
    integral_const, probReal_univ, one_smul, bellmanEval_def]

/-- **Telescoping identity**: along every run of `alg` in `M.env μ`, with bounded rewards, `γ < 1`
and a bounded measurable `v`, the discounted value of `alg` is `∫ v dμ` plus the discounted sum of
the expected differences between the one-step lookahead of `v` and `v` along the run. -/
theorem runValue_eq_integral_add_tsum [IsProbabilityMeasure μ]
    (h : IsAlgEnvSeq S A Y alg (M.env μ) P) (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) :
    M.runValue γ alg μ = ∫ s, v s ∂μ +
      ∑' n, (γ : ℝ) ^ n * ∫ ω, (M.lookahead γ v (S n ω, A n ω) - v (S n ω)) ∂P := by
  have hm (n : ℕ) : Measurable fun ω ↦ (S n ω, A n ω) := h.measurable_obs_action n
  -- discounted bounded sequences are summable
  have hsum {f : ℕ → ℝ} {K : ℝ} (hf : ∀ n, |f n| ≤ K) : Summable fun n ↦ (γ : ℝ) ^ n * f n :=
    .of_norm_bounded ((summable_geometric_of_lt_one γ.coe_nonneg hγ).mul_right K) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, NNReal.abs_eq]
      gcongr
      exact hf n
  set a : ℕ → ℝ := fun n ↦ ∫ ω, v (S n ω) ∂P
  set r : ℕ → ℝ := fun n ↦ ∫ ω, meanReward M.R (S n ω, A n ω) ∂P
  have ha : Summable fun n ↦ (γ : ℝ) ^ n * a n :=
    hsum fun n ↦ abs_integral_le_of_abs_le fun _ ↦ hvB _
  have hr : Summable fun n ↦ (γ : ℝ) ^ n * r n :=
    hsum fun n ↦ abs_integral_le_of_abs_le fun _ ↦ abs_meanReward_le hR _
  -- the terms of the series are `γ ^ n * r n + (γ ^ (n + 1) * a (n + 1) - γ ^ n * a n)`
  have hterm (n : ℕ) : (γ : ℝ) ^ n * ∫ ω, (M.lookahead γ v (S n ω, A n ω) - v (S n ω)) ∂P =
      (γ : ℝ) ^ n * r n + ((γ : ℝ) ^ (n + 1) * a (n + 1) - (γ : ℝ) ^ n * a n) := by
    rw [integral_lookahead_sub h hR hv hvB hv hvB n]
    ring
  have hr_eq : M.runValue γ alg μ = ∑' n, (γ : ℝ) ^ n * r n := by
    rw [runValue_eq_tsum h hγ hR]
    refine tsum_congr fun n ↦ ?_
    rw [integral_map (hm n).aemeasurable (measurable_meanReward M.R).aestronglyMeasurable]
  have ha0 : a 0 = ∫ s, v s ∂μ :=
    (hasLaw_obs_zero h).integral_comp hv.aestronglyMeasurable
  have ha_succ : Summable fun n ↦ (γ : ℝ) ^ (n + 1) * a (n + 1) :=
    (summable_nat_add_iff 1).2 ha
  simp_rw [hterm]
  rw [hr.tsum_add (ha_succ.sub ha), ha_succ.tsum_sub ha, ha.tsum_eq_zero_add, hr_eq, ← ha0]
  simp

/-- **Telescoping identity for a stationary policy**: with bounded rewards, `γ < 1` and a bounded
measurable `v`, the discounted value of the runs of the stationary policy `π` from `μ` is `∫ v dμ`
plus the discounted sum of the integrals of `T_π v - v` against the laws `P_π ^ n ∘ₘ μ` of the
states, where `T_π` is the evaluation operator of `π`. -/
theorem runValue_markov_const_eq_integral_add_tsum [IsProbabilityMeasure μ] {π : Kernel 𝓢 𝓐}
    [IsMarkovKernel π] (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) :
    M.runValue γ (Algorithm.markov fun _ ↦ π) μ = ∫ s, v s ∂μ +
      ∑' n, (γ : ℝ) ^ n *
        ∫ s, (M.bellmanEval γ π v s - v s) ∂((M.stateKernel π ^ n : Kernel 𝓢 𝓢) ∘ₘ μ) := by
  have h := IT.isAlgEnvSeq_trajMeasure (Algorithm.markov fun _ ↦ π) (M.env μ)
  rw [runValue_eq_integral_add_tsum h hγ hR hv hvB]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [integral_lookahead_sub_markov h hR hv hvB hv hvB n, stateMarginal_const]

end Runs

/-! ### Supersolutions -/

section Supersolution

/-- **Comparison with a supersolution** [P, Theorem 6.2.2 (a)]: with bounded rewards and `γ < 1`,
if a bounded measurable `v` satisfies `r (s, a) + γ * ∫ v dP (s, a) ≤ v s` for all `s` and `a`,
then the discounted value of every algorithm from the probability measure `μ` is at most
`∫ v dμ`. -/
theorem runValue_le_integral_of_lookahead_le {μ : Measure 𝓢} [IsProbabilityMeasure μ]
    (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (hle : ∀ p, M.lookahead γ v p ≤ v p.1) (alg : Algorithm 𝓢 𝓐 ℝ) :
    M.runValue γ alg μ ≤ ∫ s, v s ∂μ := by
  rw [runValue_eq_integral_add_tsum (IT.isAlgEnvSeq_trajMeasure alg (M.env μ)) hγ hR hv hvB,
    add_le_iff_nonpos_right]
  exact tsum_nonpos fun n ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (integral_nonpos fun _ ↦ sub_nonpos.2 (hle _))

/-- [P, Theorem 6.2.2 (a)]: with bounded rewards and `γ < 1`, a bounded measurable `v` such that
`r (s, a) + γ * ∫ v dP (s, a) ≤ v s` for all `s` and `a` dominates the optimal value. -/
theorem optValue_le_of_lookahead_le [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (hle : ∀ p, M.lookahead γ v p ≤ v p.1) :
    M.optValue γ ≤ v := fun s ↦
  (optValue_le_iff hγ hR).2 fun alg ↦
    (runValue_le_integral_of_lookahead_le hγ hR hv hvB hle alg).trans_eq
      (integral_dirac' _ s hv.stronglyMeasurable)

/-- [P, Theorem 6.2.2 (a)]: with bounded rewards and `γ < 1`, a bounded measurable `v` with
`T v ≤ v` dominates the optimal value, where `T` is the Bellman optimality operator. -/
theorem optValue_le_of_bellman_le [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (hle : M.bellman γ v ≤ v) :
    M.optValue γ ≤ v :=
  optValue_le_of_lookahead_le hγ hR hv hvB (lookahead_le_of_bellman_le hR hvB hle)

/-- With bounded rewards and `γ < 1`, if the mean rewards are at most `b`, then the optimal value is
at most `b / (1 - γ)`. -/
theorem optValue_le_div_one_sub [Nonempty 𝓐] {b : ℝ} (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hb : ∀ p, meanReward M.R p ≤ b) (s : 𝓢) :
    M.optValue γ s ≤ b / (1 - γ) := by
  refine optValue_le_of_lookahead_le hγ hR (measurable_const (a := b / (1 - γ))) (fun _ ↦ le_rfl)
    (fun p ↦ ?_) s
  rw [lookahead_def, integral_const, probReal_univ, one_smul]
  linarith [hb p, div_one_sub_coe_eq_add hγ b]

end Supersolution

/-! ### Stationary policies and subsolutions -/

section Subsolution

variable {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

/-- With bounded rewards and `γ < 1`, the discounted value of the runs of the stationary policy
`π` from the probability measure `μ` is the integral `∫ v^π dμ` of the value of `π`. -/
theorem runValue_markov_const {μ : Measure 𝓢} [IsProbabilityMeasure μ] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.runValue γ (Algorithm.markov fun _ ↦ π) μ = ∫ s, M.value γ π s ∂μ := by
  rw [runValue_markov_const_eq_integral_add_tsum hγ hR (measurable_value (π := π) hγ hR)
    (abs_value_le hγ hR), bellmanEval_value hγ hR]
  simp

omit [Nonempty 𝓢] in
/-- **Bounding the suboptimality round by round**: with bounded rewards and `γ < 1`, if the loss
`v - T_π v` of a bounded measurable `v` under the evaluation operator of the stationary policy `π`
has integral at most `W` against the law `P_π ^ n ∘ₘ μ` of the state of every round `n`, then
`∫ v dμ - ∫ v^π dμ ≤ W / (1 - γ)`. -/
theorem integral_sub_integral_value_le_of_forall_integral_le {μ : Measure 𝓢}
    [IsProbabilityMeasure μ] (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) {W : ℝ}
    (hW : ∀ n, ∫ s, (v s - M.bellmanEval γ π v s) ∂((M.stateKernel π ^ n : Kernel 𝓢 𝓢) ∘ₘ μ) ≤ W) :
    ∫ s, v s ∂μ - ∫ s, M.value γ π s ∂μ ≤ W / (1 - γ) := by
  have : Nonempty 𝓢 := nonempty_of_isProbabilityMeasure μ
  set gap : ℕ → ℝ := fun n ↦
    ∫ s, (M.bellmanEval γ π v s - v s) ∂((M.stateKernel π ^ n : Kernel 𝓢 𝓢) ∘ₘ μ)
  have hgap (n : ℕ) : -W ≤ gap n := by
    rw [neg_le, ← integral_neg]
    simpa only [neg_sub] using hW n
  have hgapB (n : ℕ) : |gap n| ≤ C + γ * B + B :=
    abs_integral_le_of_abs_le fun s ↦
      (abs_sub _ _).trans (add_le_add (abs_bellmanEval_le hR hvB s) (hvB s))
  have hgeom := hasSum_geometric_of_lt_one γ.coe_nonneg (NNReal.coe_lt_one.2 hγ)
  have hsum : Summable fun n ↦ (γ : ℝ) ^ n * gap n :=
    .of_norm_bounded (hgeom.summable.mul_right (C + γ * B + B)) fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      gcongr
      exact hgapB n
  have h_tsum : (1 - γ : ℝ)⁻¹ * -W ≤ ∑' n, (γ : ℝ) ^ n * gap n :=
    hasSum_le (fun n ↦ mul_le_mul_of_nonneg_left (hgap n) (by positivity))
      (hgeom.mul_right (-W)) hsum.hasSum
  have h := runValue_markov_const_eq_integral_add_tsum (μ := μ) (π := π) hγ hR hv hvB
  rw [runValue_markov_const hγ hR] at h
  rw [div_eq_inv_mul]
  linarith

/-- With bounded rewards and `γ < 1`, the discounted value of the runs of the stationary policy
`π` from the state `s` is the value `v^π s`. -/
theorem runValue_markov_const_dirac (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (s : 𝓢) :
    M.runValue γ (Algorithm.markov fun _ ↦ π) (Measure.dirac s) = M.value γ π s := by
  rw [runValue_markov_const hγ hR, integral_dirac' _ s (measurable_value hγ hR).stronglyMeasurable]

/-- With bounded rewards and `γ < 1`, the value of every stationary policy is at most the
optimal value. -/
theorem value_le_optValue (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) :
    M.value γ π ≤ M.optValue γ := fun s ↦
  (runValue_markov_const_dirac hγ hR s).symm.trans_le (runValue_le_optValue hγ hR _ s)

omit [Nonempty 𝓢] in
/-- With bounded rewards, the increments of the iterates of the evaluation operator `T_π` of a
stationary policy at a bounded measurable `v` are
`T_π^[n + 1] v - T_π^[n] v = γ ^ n P_π ^ n (T_π v - v)`, where `P_π` is the state kernel of `π`. -/
theorem bellmanEval_iterate_succ_sub (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (n : ℕ) (s : 𝓢) :
    (M.bellmanEval γ π)^[n + 1] v s - (M.bellmanEval γ π)^[n] v s =
      (γ : ℝ) ^ n * ∫ s', (M.bellmanEval γ π v s' - v s') ∂((M.stateKernel π ^ n) s) := by
  -- the iterates of `T_π` at `v` are bounded measurable
  have hm := measurable_bellmanEval_iterate (M := M) (γ := γ) (π := π) hv
  choose K hB using exists_abs_bellmanEval_iterate_le (M := M) (γ := γ) (π := π) hR hvB
  have hg : Measurable fun s' ↦ M.bellmanEval γ π v s' - v s' :=
    (measurable_bellmanEval hv).sub hv
  have hgi (μ : Measure 𝓢) [IsFiniteMeasure μ] :
      Integrable (fun s' ↦ M.bellmanEval γ π v s' - v s') μ :=
    (integrable_bellmanEval hR hv hvB _).sub (integrable_of_abs_le hv hvB _)
  induction n generalizing s with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, pow_zero, one_mul,
      Kernel.one_def, Kernel.id_apply]
    rw [integral_dirac' _ s hg.stronglyMeasurable]
  | succ n ih =>
    calc (M.bellmanEval γ π)^[n + 1 + 1] v s - (M.bellmanEval γ π)^[n + 1] v s
        = M.bellmanEval γ π ((M.bellmanEval γ π)^[n + 1] v) s -
            M.bellmanEval γ π ((M.bellmanEval γ π)^[n] v) s := by
          rw [Function.iterate_succ_apply' _ (n + 1), Function.iterate_succ_apply' _ n]
      _ = γ * ∫ s', ((M.bellmanEval γ π)^[n + 1] v s' - (M.bellmanEval γ π)^[n] v s')
            ∂(M.stateKernel π s) := by
          rw [bellmanEval_eq_policyReward_add hR (hm (n + 1)) (hB (n + 1)),
            bellmanEval_eq_policyReward_add hR (hm n) (hB n),
            integral_sub (integrable_of_abs_le (hm (n + 1)) (hB (n + 1)) _)
              (integrable_of_abs_le (hm n) (hB n) _)]
          ring
      _ = γ * ∫ s', (γ : ℝ) ^ n * ∫ s'', (M.bellmanEval γ π v s'' - v s'')
            ∂((M.stateKernel π ^ n) s') ∂(M.stateKernel π s) := by
          simp_rw [ih]
      _ = (γ : ℝ) ^ (n + 1) * ∫ s', (M.bellmanEval γ π v s' - v s')
            ∂((M.stateKernel π ^ (n + 1)) s) := by
          rw [integral_const_mul, pow_succ (M.stateKernel π) n, Kernel.mul_eq_comp,
            Kernel.integral_comp (hgi _)]
          ring

omit [Nonempty 𝓢] in
/-- **Expansion of the iterates of the evaluation operator**: with bounded rewards, the iterates of
the evaluation operator `T_π` of a stationary policy at a bounded measurable `v` are
`T_π^[n] v = v + ∑ k < n, γ ^ k P_π ^ k (T_π v - v)`, where `P_π` is the state kernel of `π`. As
`n → ∞`, this becomes the Newton form `Learning.MDP.value_eq_add_tsum` of the value. -/
theorem bellmanEval_iterate_eq_add_sum (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (n : ℕ) (s : 𝓢) :
    (M.bellmanEval γ π)^[n] v s = v s + ∑ k ∈ Finset.range n, (γ : ℝ) ^ k *
      ∫ s', (M.bellmanEval γ π v s' - v s') ∂((M.stateKernel π ^ k) s) := by
  have h := Finset.sum_range_sub (fun k ↦ (M.bellmanEval γ π)^[k] v s) n
  simp only [bellmanEval_iterate_succ_sub hR hv hvB, Function.iterate_zero, id_eq] at h
  rw [h]
  ring

/-- **Newton form of the value**: with bounded rewards and `γ < 1`, for every bounded measurable
`v`, the value of the stationary policy `π` is
`v^π = v + ∑ n, γ ^ n P_π ^ n (T_π v - v)`, where `T_π` is the evaluation operator of `π` and
`P_π` its state kernel; that is, `v^π = v + (I - γ P_π)⁻¹ (T_π v - v)`. -/
theorem value_eq_add_tsum (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v)
    (hvB : ∀ s, |v s| ≤ B) (s : 𝓢) :
    M.value γ π s = v s + ∑' n, (γ : ℝ) ^ n *
      ∫ s', (M.bellmanEval γ π v s' - v s') ∂((M.stateKernel π ^ n) s) := by
  have h := runValue_markov_const_eq_integral_add_tsum (μ := Measure.dirac s) (π := π) hγ hR hv
    hvB
  rw [runValue_markov_const_dirac hγ hR, integral_dirac' _ s hv.stronglyMeasurable] at h
  simpa only [Measure.dirac_bind (Kernel.measurable _)] using h

/-- **Comparison with a subsolution** [P, Theorem 6.2.2 (b)]: with bounded rewards and `γ < 1`,
a bounded measurable `v` with `v ≤ r_π + γ P_π v` is at most the value of the stationary
policy `π`. -/
theorem le_value_of_le_bellmanEval (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (hle : v ≤ M.bellmanEval γ π v) :
    v ≤ M.value γ π := fun s ↦ by
  rw [value_eq_add_tsum hγ hR hv hvB s, le_add_iff_nonneg_right]
  exact tsum_nonneg fun n ↦ mul_nonneg (by positivity)
    (integral_nonneg fun s' ↦ sub_nonneg.2 (hle s'))

/-- **Policy improvement**: with bounded rewards and `γ < 1`, if a bounded measurable `v`
satisfies `v ≤ T_π v`, where `T_π` is the evaluation operator of the stationary policy `π`, then
`T_π v ≤ v^π`. -/
theorem bellmanEval_le_value (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (hle : v ≤ M.bellmanEval γ π v) :
    M.bellmanEval γ π v ≤ M.value γ π :=
  (bellmanEval_mono hR hv hvB (measurable_value hγ hR) (abs_value_le hγ hR)
    (le_value_of_le_bellmanEval hγ hR hv hvB hle)).trans_eq (bellmanEval_value hγ hR)

/-- **Comparison with an approximate subsolution**: with bounded rewards and `γ < 1`, a bounded
measurable `v` with `v - ε ≤ r_π + γ P_π v` is at most `ε / (1 - γ)` above the value of the
stationary policy `π`: `v - ε / (1 - γ) ≤ v^π`. This is the pointwise analogue, for the evaluation
operator, of `LMLExplore.IsBlackwell.sub_smul_le_of_sub_smul_le_map`, without its sign condition on
`ε`; the case `ε = 0` is `Learning.MDP.le_value_of_le_bellmanEval`. -/
theorem sub_div_le_value_of_sub_le_bellmanEval (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) {ε : ℝ}
    (hle : ∀ s, v s - ε ≤ M.bellmanEval γ π v s) (s : 𝓢) :
    v s - ε / (1 - γ) ≤ M.value γ π s := by
  set c := ε / (1 - γ)
  have hc : c = ε + γ * c := div_one_sub_coe_eq_add hγ ε
  -- `v - c` is a subsolution: `T_π (v - c) = T_π v - γ * c ≥ v - ε - γ * c = v - c`
  have h := le_value_of_le_bellmanEval (π := π) hγ hR (hv.add measurable_const)
    (B := B + |-c|) (fun s ↦ (abs_add_le _ _).trans (add_le_add_left (hvB s) _)) (fun s ↦ by
      rw [bellmanEval_add_const hR hv hvB]
      simp only [Pi.add_apply]
      linarith [hle s]) s
  simpa only [Pi.add_apply, ← sub_eq_add_neg] using h

/-- **`ε`-greedy policies for a subsolution**: with bounded rewards and `γ < 1`, let a bounded
measurable `v` satisfy `v ≤ T v`, where `T` is the Bellman optimality operator. A measurable
deterministic policy `d` that is `ε`-greedy for `v` has value at least `v - ε / (1 - γ)`. -/
theorem sub_div_le_value_of_isApproxGreedy (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (hle : v ≤ M.bellman γ v) {ε : ℝ} {d : 𝓢 → 𝓐}
    (hd : Measurable d) (hg : M.IsApproxGreedy γ ε v d) (s : 𝓢) :
    v s - ε / (1 - γ) ≤ M.value γ (Kernel.deterministic d hd) s :=
  sub_div_le_value_of_sub_le_bellmanEval hγ hR hv hvB (fun s ↦
    (sub_le_sub_right (hle s) ε).trans
      ((isApproxGreedy_iff_bellman_sub_le_bellmanEval hv hd).1 hg s)) s

/-- **Nearly optimal policies for a subsolution**: with countably many actions, bounded rewards and
`γ < 1`, let a bounded measurable `v` satisfy `v ≤ T v`, where `T` is the Bellman optimality
operator. For every `δ > 0`, some measurable deterministic policy has value at least `v - δ` in
every state. -/
theorem exists_sub_le_value_of_le_bellman [Countable 𝓐] [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (hle : v ≤ M.bellman γ v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : 𝓢 → 𝓐) (hd : Measurable d), ∀ s, v s - δ ≤ M.value γ (Kernel.deterministic d hd) s := by
  have h1γ : (0 : ℝ) < 1 - γ := sub_pos.2 (NNReal.coe_lt_one.2 hγ)
  -- the policy is `δ * (1 - γ)`-greedy for `v`
  refine ⟨M.approxGreedy γ (δ * (1 - γ)) v, measurable_approxGreedy hv, fun s ↦ ?_⟩
  have h := sub_div_le_value_of_isApproxGreedy hγ hR hv hvB hle (measurable_approxGreedy hv)
    (isApproxGreedy_approxGreedy (mul_pos hδ h1γ) v) s
  rwa [mul_div_cancel_right₀ _ h1γ.ne'] at h

/-- **Comparison with a subsolution** [P, Theorem 6.2.2 (b)]: with countably many actions, bounded
rewards and `γ < 1`, a bounded measurable `v` with `v ≤ T v` is at most the optimal value, where
`T` is the Bellman optimality operator. -/
theorem le_optValue_of_le_bellman [Countable 𝓐] [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (hle : v ≤ M.bellman γ v) :
    v ≤ M.optValue γ := fun s ↦ by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨d, hd, h⟩ := exists_sub_le_value_of_le_bellman hγ hR hv hvB hle hδ
  linarith [h s, value_le_optValue (π := Kernel.deterministic d hd) hγ hR s]

/-- **Uniqueness in the optimality equation** [P, Theorem 6.2.2 (c)]: with countably many actions,
bounded rewards and `γ < 1`, a bounded measurable solution `v` of `T v = v` is the optimal value,
where `T` is the Bellman optimality operator. -/
theorem eq_optValue_of_bellman_eq [Countable 𝓐] [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (h : M.bellman γ v = v) :
    v = M.optValue γ :=
  le_antisymm (le_optValue_of_le_bellman hγ hR hv hvB h.ge)
    (optValue_le_of_bellman_le hγ hR hv hvB h.le)

/-! ### Greedy policies for a solution of the optimality equation -/

section Greedy

variable {d : 𝓢 → 𝓐}

omit [Nonempty 𝓢] in
/-- With bounded rewards and `γ < 1`, a bounded measurable solution `v` of the optimality equation
`T v = v` is the value of every measurable deterministic stationary policy greedy for `v`. -/
theorem eq_value_of_isApproxGreedy (hγ : γ < 1) (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B) (h : M.bellman γ v = v) (hd : Measurable d)
    (hg : M.IsApproxGreedy γ 0 v d) :
    v = M.value γ (Kernel.deterministic d hd) :=
  eq_value_of_bellmanEval_eq hγ hR hv hvB <| ((isApproxGreedy_zero_iff_bellmanEval_eq hv hd
    (bddAbove_range_lookahead hR hvB)).1 hg).trans h

/-- With bounded rewards and `γ < 1`, a bounded measurable solution `v` of the optimality equation
`T v = v` for which a measurable deterministic policy is greedy is the optimal value. For countably
many actions, `Learning.MDP.eq_optValue_of_bellman_eq` needs no greedy policy. -/
theorem eq_optValue_of_isApproxGreedy [Nonempty 𝓐] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (h : M.bellman γ v = v) (hd : Measurable d) (hg : M.IsApproxGreedy γ 0 v d) :
    v = M.optValue γ :=
  le_antisymm ((eq_value_of_isApproxGreedy hγ hR hv hvB h hd hg).trans_le (value_le_optValue hγ hR))
    (optValue_le_of_bellman_le hγ hR hv hvB h.le)

/-- With bounded rewards and `γ < 1`, let `v` be a bounded measurable solution of the optimality
equation `T v = v`. From every probability measure `μ`, the runs of a measurable deterministic
stationary policy greedy for `v` have the largest discounted value of all algorithms. -/
theorem isGreatest_runValue_policyAlg {μ : Measure 𝓢} [IsProbabilityMeasure μ] (hγ : γ < 1)
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hv : Measurable v) (hvB : ∀ s, |v s| ≤ B)
    (h : M.bellman γ v = v) (hd : Measurable d) (hg : M.IsApproxGreedy γ 0 v d) :
    IsGreatest (Set.range fun alg : Algorithm 𝓢 𝓐 ℝ ↦ M.runValue γ alg μ)
      (M.runValue γ (policyAlg d hd) μ) := by
  refine ⟨Set.mem_range_self _, Set.forall_mem_range.2 fun alg ↦ ?_⟩
  rw [policyAlg_eq_markov, runValue_markov_const hγ hR,
    ← eq_value_of_isApproxGreedy hγ hR hv hvB h hd hg]
  exact runValue_le_integral_of_lookahead_le hγ hR hv hvB
    (lookahead_le_of_bellman_le hR hvB h.le) alg

end Greedy

end Subsolution

end Learning.MDP
