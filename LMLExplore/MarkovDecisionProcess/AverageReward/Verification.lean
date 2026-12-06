/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.AverageReward.Criteria

/-!
# Verification theorems for the average-reward optimality equation

Let `M : MDP 𝓢 𝓐 ℝ` be an MDP with bounded rewards, mean reward `r` and transition kernel `P`,
let `g` be a real number and `h : 𝓢 → ℝ` a bounded measurable function, and write `T` for the
undiscounted Bellman optimality operator `M.bellman 1`, `T h s = sup_a (r (s, a) + ∫ h dP (s, a))`.
The *average-reward optimality equation* (in its unichain form) asks for `g + h = T h`: the constant
`g` is then the optimal gain and `h` a relative value function. This file proves that solutions
and one-sided solutions of the equation bound the lower and upper gains of
`Learning.MDP.lowerGain` and `Learning.MDP.upperGain`, on a general measurable state space:
* if `T h ≤ g + h`, no algorithm, that is no history-dependent policy, has an upper gain above `g`
  from any initial law; hence the optimal upper gain `g*₊` is at most `g`;
* if `g + h ≤ T_π h` for the evaluation operator `T_π` of a stationary policy `π`, the lower gain
  of `π` is at least `g` from every initial law. In particular, if `g + h ≤ T h`, the policy greedy
  for `h` has lower gain at least `g` for finitely many actions, and for countably many actions
  the optimal lower gain `g*₋` is at least `g`, through the `ε`-greedy policies for `h`;
* hence, if `g + h = T h`, then `g*₋ = g*₊ = g`, and for finitely many actions the policy greedy
  for `h` is average-optimal: its lower and upper gains are `g`, and its lower gain is at least
  the upper gain of every algorithm, from every initial law.

All of these follow from the finite-horizon telescoping identity of
`Learning.MDP.runReturn_eq_integral_add_sum` with the constant terminal values `h`: along every
run, each round contributes `E[r (S n, A n) + ∫ h dP (S n, A n) - h (S n)]`, which lies on one side
of `g`, and the boundary terms `∫ h dμ` and `E[h (S N)]` are at most `sup |h|` in absolute value.
For instance, if `T h ≤ g + h`, the expected total reward of the first `N` rounds of every algorithm
is at most `N * g + 2 * sup |h|`.

## Main statements

* `Learning.MDP.runReturn_le_mul_add_of_lookahead_le`,
  `Learning.MDP.upperGain_le_of_lookahead_le`: if `r (s, a) + ∫ h dP (s, a) ≤ g + h s` for all `s`
  and `a`, the `N`-step return of every algorithm is at most `N * g + 2 * B`, for `|h| ≤ B`, and its
  upper gain is at most `g`.
* `Learning.MDP.optUpperGain_le_of_bellman_le`: if `T h ≤ g + h`, then `g*₊ ≤ g`
  [P, Theorem 8.4.1 (a)].
* `Learning.MDP.mul_sub_le_runReturn_markov_of_le_bellmanEval`,
  `Learning.MDP.le_lowerGain_of_le_bellmanEval`: if `g + h ≤ T_π h`, the `N`-step return of the
  stationary policy `π` is at least `N * g - 2 * B`, and its lower gain is at least `g`.
* `Learning.MDP.le_lowerGain_greedy`: for finitely many actions, if `g + h ≤ T h`, the policy
  greedy for `h` has lower gain at least `g`.
* `Learning.MDP.le_optLowerGain_of_le_bellman`: for countably many actions, if `g + h ≤ T h`, then
  `g ≤ g*₋` [P, Theorem 8.4.1 (b)].
* `Learning.MDP.optLowerGain_eq_of_bellman_eq`, `Learning.MDP.optUpperGain_eq_of_bellman_eq`: for
  countably many actions, if `g + h = T h`, then `g*₋ = g*₊ = g` [P, Theorem 8.4.1 (c)].
* `Learning.MDP.lowerGain_greedy_of_bellman_eq`, `Learning.MDP.upperGain_greedy_of_bellman_eq`,
  `Learning.MDP.upperGain_le_lowerGain_greedy`: for finitely many actions, if `g + h = T h`, the
  policy greedy for `h` has lower and upper gains `g` and is average-optimal [P, Theorem 8.4.4].

## Implementation notes

Puterman states these results for finite state and action sets; the telescoping argument needs
neither, and the bounds hold for every initial probability law. Puterman's lower
bound (b) compares with the supremum of the lower gains; here it is also stated for the stationary
policies `π` with `g + h ≤ T_π h`, whose existence for countably many actions comes from the
measurable `ε`-greedy policies `Learning.MDP.approxGreedy`.

## References

* [M. L. Puterman, *Markov Decision Processes*, 1994][P], §8.4.1
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset LMLExplore
open scoped NNReal

namespace Learning.MDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐} [Nonempty 𝓢]
  {M : MDP 𝓢 𝓐 ℝ} {C B g : ℝ} {h : 𝓢 → ℝ} {μ : Measure 𝓢}

/-! ### Upper bounds on the gains of all algorithms -/

/-- With bounded rewards and `|h| ≤ B`, the undiscounted `N`-step returns of `alg` with terminal
rewards `h` and `0` differ by at most `B`, and `∫ h dμ` is at most `B` in absolute value. -/
private lemma abs_runReturn_sub_runReturn_zero_le [IsProbabilityMeasure μ]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (alg : Algorithm 𝓢 𝓐 ℝ) (N : ℕ) :
    |M.runReturn 1 N h alg μ - M.runReturn 1 N 0 alg μ| ≤ B ∧ |∫ s, h s ∂μ| ≤ B := by
  refine ⟨?_, abs_integral_le_of_abs_le hhB⟩
  simpa using abs_runReturn_sub_runReturn_le (γ := 1) (N := N) (v := 0) (B' := 0) hR hh hhB
    measurable_zero (by simp) (by simpa using hhB) alg μ

/-- With bounded rewards, if `r (s, a) + ∫ h dP (s, a) ≤ g + h s` for all `s` and `a`, where
`|h| ≤ B` is measurable, then the undiscounted `N`-step return of every algorithm from the
probability measure `μ` is at most `N * g + 2 * B`. -/
theorem runReturn_le_mul_add_of_lookahead_le [IsProbabilityMeasure μ]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (hle : ∀ p, M.lookahead 1 h p ≤ g + h p.1) (alg : Algorithm 𝓢 𝓐 ℝ) (N : ℕ) :
    M.runReturn 1 N 0 alg μ ≤ N * g + 2 * B := by
  have hrun := IT.isAlgEnvSeq_trajMeasure alg (M.env μ)
  -- Step 1: each round of the telescoping identity contributes at most `g`
  have hterm (n : ℕ) : ∫ ω, (M.lookahead 1 h (IT.obs n ω, IT.action n ω) - h (IT.obs n ω))
      ∂(trajMeasure alg (M.env μ)) ≤ g := by
    have hint := (integrable_lookahead_sub (γ := 1) hR hh hhB hh hhB
      ((trajMeasure alg (M.env μ)).map fun ω ↦ (IT.obs n ω, IT.action n ω))).comp_measurable
      (hrun.measurable_obs_action n)
    calc _ ≤ ∫ _, g ∂(trajMeasure alg (M.env μ)) :=
          integral_mono hint (integrable_const g) fun ω ↦ by
            simpa using hle (IT.obs n ω, IT.action n ω)
      _ = g := by simp
  have h1 : M.runReturn 1 N h alg μ ≤ ∫ s, h s ∂μ + N * g := by
    rw [runReturn_eq_integral_add_sum (w := fun _ ↦ h) hrun hR (fun _ ↦ hh) (fun _ ↦ hhB) N]
    gcongr
    calc _ ≤ ∑ n ∈ range N, g := sum_le_sum fun n _ ↦ by simpa using hterm n
      _ = N * g := by simp
  -- Step 2: the boundary terms are at most `B` in absolute value
  obtain ⟨h2, h3⟩ := abs_runReturn_sub_runReturn_zero_le (μ := μ) (alg := alg) (N := N) hR hh hhB
  linarith [abs_le.1 h2, abs_le.1 h3]

/-- With bounded rewards, if `r (s, a) + ∫ h dP (s, a) ≤ g + h s` for all `s` and `a`, where `h` is
bounded and measurable, then the upper gain of every algorithm from the probability measure `μ`
is at most `g`. -/
theorem upperGain_le_of_lookahead_le [IsProbabilityMeasure μ] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B) (hle : ∀ p, M.lookahead 1 h p ≤ g + h p.1)
    (alg : Algorithm 𝓢 𝓐 ℝ) :
    M.upperGain alg μ ≤ g :=
  upperGain_le_of_runReturn_le hR (runReturn_le_mul_add_of_lookahead_le hR hh hhB hle alg)

omit [Nonempty 𝓢] in
/-- The bound `T h ≤ g + h` on the undiscounted optimality operator `T` gives the bound
`r (s, a) + ∫ h dP (s, a) ≤ g + h s` at every action. -/
private lemma lookahead_le_of_bellman_le [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hhB : ∀ s, |h s| ≤ B) (hle : ∀ s, M.bellman 1 h s ≤ g + h s) (p : 𝓢 × 𝓐) :
    M.lookahead 1 h p ≤ g + h p.1 :=
  (bellman_le_iff (bddAbove_range_lookahead hR hhB p.1)).1 (hle p.1) p.2

/-- **Upper bound on the optimal gain** [P, Theorem 8.4.1 (a)]: with bounded rewards, if a bounded
measurable `h` satisfies `T h ≤ g + h`, where `T` is the undiscounted optimality operator, then
the optimal upper gain is at most `g` at every state. -/
theorem optUpperGain_le_of_bellman_le [Nonempty 𝓐] (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C)
    (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B) (hle : ∀ s, M.bellman 1 h s ≤ g + h s) (s : 𝓢) :
    M.optUpperGain s ≤ g :=
  (optUpperGain_le_iff hR).2 fun alg ↦
    upperGain_le_of_lookahead_le hR hh hhB (lookahead_le_of_bellman_le hR hhB hle) alg

/-! ### Lower bounds on the gains of stationary policies -/

section Stationary

variable {π : Kernel 𝓢 𝓐} [IsMarkovKernel π]

/-- With bounded rewards, if `g + h ≤ T_π h`, where `T_π` is the undiscounted evaluation operator
of the stationary policy `π` and `|h| ≤ B` is measurable, then the undiscounted `N`-step return of
`π` from the probability measure `μ` is at least `N * g - 2 * B`. -/
theorem mul_sub_le_runReturn_markov_of_le_bellmanEval [IsProbabilityMeasure μ]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (hle : ∀ s, g + h s ≤ M.bellmanEval 1 π h s) (N : ℕ) :
    N * g - 2 * B ≤ M.runReturn 1 N 0 (Algorithm.markov fun _ ↦ π) μ := by
  -- Step 1: each round of the telescoping identity contributes at least `g`
  have h1 := integral_sub_sum_le_runReturn_markov (π := fun _ ↦ π) (μ := μ) (N := N)
    (w := fun _ ↦ h) (ε := fun _ ↦ -g) (γ := 1) hR (fun _ ↦ hh) (fun _ ↦ hhB)
    fun _ _ s ↦ by simpa [add_comm] using hle s
  simp only [NNReal.coe_one, one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_neg,
    sub_neg_eq_add] at h1
  -- Step 2: the boundary terms are at most `B` in absolute value
  obtain ⟨h2, h3⟩ := abs_runReturn_sub_runReturn_zero_le
    (μ := μ) (alg := Algorithm.markov fun _ ↦ π) (N := N) hR hh hhB
  linarith [abs_le.1 h2, abs_le.1 h3]

/-- **Lower bound on the gain of a stationary policy**: with bounded rewards, if `g + h ≤ T_π h`,
where `T_π` is the undiscounted evaluation operator of the stationary policy `π` and `h` is bounded
and measurable, then the lower gain of `π` from the probability measure `μ` is at least `g`. -/
theorem le_lowerGain_of_le_bellmanEval [IsProbabilityMeasure μ]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (hle : ∀ s, g + h s ≤ M.bellmanEval 1 π h s) :
    g ≤ M.lowerGain (Algorithm.markov fun _ ↦ π) μ :=
  le_lowerGain_of_le_runReturn hR (mul_sub_le_runReturn_markov_of_le_bellmanEval hR hh hhB hle)

end Stationary

/-- With bounded rewards and finitely many actions, if a bounded measurable `h` satisfies
`g + h ≤ T h`, where `T` is the undiscounted optimality operator, then the deterministic
stationary policy greedy for `h` has lower gain at least `g` from every probability measure `μ`. -/
theorem le_lowerGain_greedy [Fintype 𝓐] [Nonempty 𝓐] [IsProbabilityMeasure μ]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (hle : ∀ s, g + h s ≤ M.bellman 1 h s) :
    g ≤ M.lowerGain
      (Algorithm.markov fun _ ↦ Kernel.deterministic (M.greedy 1 h) (measurable_greedy hh)) μ :=
  le_lowerGain_of_le_bellmanEval hR hh hhB fun s ↦ by rw [bellmanEval_greedy hh]; exact hle s

/-- **Lower bound on the optimal gain** [P, Theorem 8.4.1 (b)]: with bounded rewards and countably
many actions, if a bounded measurable `h` satisfies `g + h ≤ T h`, where `T` is the undiscounted
optimality operator, then the optimal lower gain is at least `g` at every state. -/
theorem le_optLowerGain_of_le_bellman [Countable 𝓐] [Nonempty 𝓐]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (hle : ∀ s, g + h s ≤ M.bellman 1 h s) (s : 𝓢) :
    g ≤ M.optLowerGain s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- an `ε`-greedy policy for `h` has lower gain at least `g - ε`
  have hd := measurable_approxGreedy (M := M) (γ := 1) (ε := ε) hh
  have hgreedy := (isApproxGreedy_def M 1 ε h _).1 (isApproxGreedy_approxGreedy hε h)
  have hlow := le_lowerGain_of_le_bellmanEval (μ := Measure.dirac s) (g := g - ε)
    (π := Kernel.deterministic _ hd) hR hh hhB fun s' ↦ by
      rw [bellmanEval_deterministic hh hd]
      linarith [hgreedy s', hle s']
  linarith [lowerGain_le_optLowerGain hR
    (Algorithm.markov fun _ ↦ Kernel.deterministic _ hd) s]

/-! ### Solutions of the optimality equation -/

section Equation

/-- **The optimal gain of a solution** [P, Theorem 8.4.1 (c)]: with bounded rewards and countably
many actions, if a bounded measurable `h` solves the optimality equation `g + h = T h`, where `T`
is the undiscounted optimality operator, then the optimal lower gain is `g` at every state. -/
theorem optLowerGain_eq_of_bellman_eq [Countable 𝓐] [Nonempty 𝓐]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (heq : ∀ s, M.bellman 1 h s = g + h s) (s : 𝓢) :
    M.optLowerGain s = g :=
  le_antisymm ((optLowerGain_le_optUpperGain hR s).trans
      (optUpperGain_le_of_bellman_le hR hh hhB (fun s ↦ (heq s).le) s))
    (le_optLowerGain_of_le_bellman hR hh hhB (fun s ↦ (heq s).ge) s)

/-- **The optimal gain of a solution** [P, Theorem 8.4.1 (c)]: with bounded rewards and countably
many actions, if a bounded measurable `h` solves the optimality equation `g + h = T h`, where `T`
is the undiscounted optimality operator, then the optimal upper gain is `g` at every state. -/
theorem optUpperGain_eq_of_bellman_eq [Countable 𝓐] [Nonempty 𝓐]
    (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h) (hhB : ∀ s, |h s| ≤ B)
    (heq : ∀ s, M.bellman 1 h s = g + h s) (s : 𝓢) :
    M.optUpperGain s = g :=
  le_antisymm (optUpperGain_le_of_bellman_le hR hh hhB (fun s ↦ (heq s).le) s)
    ((le_optLowerGain_of_le_bellman hR hh hhB (fun s ↦ (heq s).ge) s).trans
      (optLowerGain_le_optUpperGain hR s))

variable [Fintype 𝓐] [Nonempty 𝓐] [IsProbabilityMeasure μ]

/-- With bounded rewards and finitely many actions, if a bounded measurable `h` solves the
optimality equation `g + h = T h`, where `T` is the undiscounted optimality operator, then the
deterministic stationary policy greedy for `h` has lower gain `g` from every probability
measure `μ`. -/
theorem lowerGain_greedy_of_bellman_eq (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h)
    (hhB : ∀ s, |h s| ≤ B) (heq : ∀ s, M.bellman 1 h s = g + h s) :
    M.lowerGain
      (Algorithm.markov fun _ ↦ Kernel.deterministic (M.greedy 1 h) (measurable_greedy hh)) μ =
      g :=
  le_antisymm ((lowerGain_le_upperGain hR _ μ).trans (upperGain_le_of_lookahead_le hR hh hhB
      (lookahead_le_of_bellman_le hR hhB fun s ↦ (heq s).le) _))
    (le_lowerGain_greedy hR hh hhB fun s ↦ (heq s).ge)

/-- With bounded rewards and finitely many actions, if a bounded measurable `h` solves the
optimality equation `g + h = T h`, where `T` is the undiscounted optimality operator, then the
deterministic stationary policy greedy for `h` has upper gain `g` from every probability
measure `μ`. -/
theorem upperGain_greedy_of_bellman_eq (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h)
    (hhB : ∀ s, |h s| ≤ B) (heq : ∀ s, M.bellman 1 h s = g + h s) :
    M.upperGain
      (Algorithm.markov fun _ ↦ Kernel.deterministic (M.greedy 1 h) (measurable_greedy hh)) μ =
      g :=
  le_antisymm (upperGain_le_of_lookahead_le hR hh hhB
      (lookahead_le_of_bellman_le hR hhB fun s ↦ (heq s).le) _)
    ((le_lowerGain_greedy hR hh hhB fun s ↦ (heq s).ge).trans (lowerGain_le_upperGain hR _ μ))

/-- **Average optimality of the greedy policy** [P, Theorem 8.4.4]: with bounded rewards and
finitely many actions, if a bounded measurable `h` solves the optimality equation `g + h = T h`,
where `T` is the undiscounted optimality operator, then from every probability measure `μ` the
lower gain of the deterministic stationary policy greedy for `h` is at least the upper gain of
every algorithm. -/
theorem upperGain_le_lowerGain_greedy (hR : ∀ p, ∀ᵐ x ∂(M.R p), |x| ≤ C) (hh : Measurable h)
    (hhB : ∀ s, |h s| ≤ B) (heq : ∀ s, M.bellman 1 h s = g + h s) (alg : Algorithm 𝓢 𝓐 ℝ) :
    M.upperGain alg μ ≤ M.lowerGain
      (Algorithm.markov fun _ ↦ Kernel.deterministic (M.greedy 1 h) (measurable_greedy hh)) μ :=
  (upperGain_le_of_lookahead_le hR hh hhB
      (lookahead_le_of_bellman_le hR hhB fun s ↦ (heq s).le) alg).trans_eq
    (lowerGain_greedy_of_bellman_eq hR hh hhB heq).symm

end Equation

end Learning.MDP
