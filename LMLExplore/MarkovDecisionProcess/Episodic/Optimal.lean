/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MarkovDecisionProcess.BackwardInduction
public import LMLExplore.MarkovDecisionProcess.Episodic.Value.Basic
import LMLExplore.Order.ConditionallyCompleteLattice.Basic

/-!
# Optimal values and the optimal policy of an episodic MDP

For an episodic MDP `M : EpisodicMDP 𝓢 𝓐` and a horizon `H`, the optimal values `V*_h` and the
optimal action values `Q*_h` are defined by the optimality equations, by backward induction from
`V*_H = 0`:
* `Q*_h (s, a) = r_h (s, a) + ∫ V*_{h+1} dP_h (s, a)`;
* `V*_h s = ⨆ a, Q*_h (s, a)` for `h < H`, and `V*_h = 0` for `h ≥ H`.

For a finite action set, the greedy deterministic Markov policy `π*`, which plays at the step `h`
an action maximizing `Q*_h (s, ·)` (chosen by LML's measurable `argmax`), has the value `V*_h` at
every step.

In the time-augmented MDP `M.augmented`, `Q*_h (s, a)` is the one-step lookahead of the optimal
values at the augmented state `(s, h)` (`lookahead_augmented_optValue`), the optimality equation
is the Bellman optimality operator of `M.augmented` (`optValue_eq_bellman_augmented`), and `π*` is
the greedy policy `MDP.greedy` of `M.augmented` for the optimal values. Hence `V*_h s` is the value
at `(s, h)` of the `(H - h)`-th iterate of that operator from the terminal value `0`
(`optValue_eq_bellman_iterate_augmented`), and the optimality of backward induction in
`M.augmented` (`LMLExplore.MarkovDecisionProcess.BackwardInduction`) applies: for bounded rewards
and a nonempty countable action set, `V*_h s` is the supremum over all algorithms, that is over all
history-dependent policies, of the expected reward of the `H - h` remaining steps from `(s, h)`
(`iSup_runReturn_augmented_eq_optValue`).

In particular no Markov policy has a larger value: `V^π_h ≤ V*_h` for every Markov policy `π`.
These are the comparisons that the regret and sample complexity bounds of episodic learning start
from: the regret of a learner is the sum over the episodes of `V*_0 - V^{π_k}_0` for the policies
`π_k` it plays.

The greedy optimal policy `optPolicy` follows, in its construction as an `argmax` of the
backed-up action values at each step and state, the policy `greedy` of the formalization
entropy-mdp (`github.com/RemyDegenne/entropy-mdp`, file `Essakine2026Tight/EV2026/Algorithm.lean`,
by Rémy Degenne, Apache 2.0), which is its entropic analogue.

## Main definitions

* `Learning.MDP.Episodic.EpisodicMDP.optValue M H h s`: the optimal value `V*_h s`.
* `Learning.MDP.Episodic.EpisodicMDP.optQValue M H h s a`: the optimal action value
  `Q*_h (s, a)`.
* `Learning.MDP.Episodic.EpisodicMDP.optPolicy M H h s`: the action of the greedy optimal policy
  at the step `h` and the state `s`, for a finite action set.
* `Learning.MDP.Episodic.EpisodicMDP.IsEpsOptimal M H μ ε π`: the Markov policy `π` is `ε`-optimal
  from the initial law `μ`, `∫ V*_0 dμ ≤ ∫ V^π_0 dμ + ε`.

## Main statements

* `Learning.MDP.Episodic.EpisodicMDP.optValue_of_lt`,
  `Learning.MDP.Episodic.EpisodicMDP.optValue_of_le`: the optimality equation
  `V*_h s = ⨆ a, Q*_h (s, a)` for `h < H`, and `V*_h = 0` for `H ≤ h`.
* `Learning.MDP.Episodic.EpisodicMDP.optValue_congr`,
  `Learning.MDP.Episodic.EpisodicMDP.optQValue_congr`,
  `Learning.MDP.Episodic.EpisodicMDP.optPolicy_congr`: the optimal values and the greedy optimal
  policy from a step on only depend on the model from that step on, and so do the values in
  another MDP of the greedy optimal policy (`value_optPolicy_congr`).
* `Learning.MDP.Episodic.EpisodicMDP.measurable_optValue`,
  `Learning.MDP.Episodic.EpisodicMDP.measurable_optQValue`: for a countable action set, the
  optimal values are measurable.
* `Learning.MDP.Episodic.EpisodicMDP.lookahead_augmented_optValue`,
  `Learning.MDP.Episodic.EpisodicMDP.optValue_eq_bellman_augmented`: the optimal action values and
  the optimality equation in the augmented MDP.
* `Learning.MDP.Episodic.EpisodicMDP.optValue_eq_bellman_iterate_augmented`: the optimal values are
  iterates of the Bellman optimality operator of the augmented MDP.
* `Learning.MDP.Episodic.EpisodicMDP.optValue_mem_Icc`: for rewards in `[a, b]` and a nonempty
  countable action set, the optimal value at the step `h` lies in `[(H - h) a, (H - h) b]`, and in
  `[0, H]` for rewards in `[0, 1]` (`optValue_mem_Icc_zero_horizon`). The optimal action values
  before the horizon (`optQValue_mem_Icc_zero_horizon`) and the gaps `V*_h - V^π_h` of the Markov
  policies (`optValue_sub_value_mem_Icc_zero_horizon`) then also lie in `[0, H]`.
* `Learning.MDP.Episodic.EpisodicMDP.runReturn_augmented_le_integral_optValue`,
  `Learning.MDP.Episodic.EpisodicMDP.runReturn_augmented_dirac_le_optValue`: for bounded rewards
  and a nonempty countable action set, the return of the remaining steps of every algorithm in the
  augmented MDP, from an initial law concentrated on the step `h`, is at most the optimal value.
* `Learning.MDP.Episodic.EpisodicMDP.iSup_runReturn_augmented_eq_optValue`: under the same
  assumptions, the optimal value is the supremum of these returns over all algorithms;
  `Learning.MDP.Episodic.EpisodicMDP.isGreatest_runReturn_augmented`: for a nonempty finite action
  set, it is the largest of them.
* `Learning.MDP.Episodic.EpisodicMDP.value_le_optValue`,
  `Learning.MDP.Episodic.EpisodicMDP.qValue_le_optQValue`: for bounded rewards and a nonempty
  countable action set, the values of every Markov policy are at most the optimal values.
* `Learning.MDP.Episodic.EpisodicMDP.optQValue_sub_le_qValue_of_optValue_sub_le`: values within
  `c` of the optimal values at the step `h + 1` give action values within `c` of the optimal ones
  at the step `h`.
* `Learning.MDP.Episodic.EpisodicMDP.optQValue_optPolicy`: for a finite action set, the greedy
  action attains the optimal value.
* `Learning.MDP.Episodic.EpisodicMDP.value_optPolicy`,
  `Learning.MDP.Episodic.EpisodicMDP.qValue_optPolicy`: for a finite action set, the values of
  the greedy optimal policy are the optimal values at every step. It is thus `ε`-optimal for every
  `ε ≥ 0` (`isEpsOptimal_optPolicy`).

## References

* [P] M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*,
  Wiley, 1994, §4.3, Theorems 4.3.2 and 4.3.3, and Theorem 4.4.2.
* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, 2022, §1.2.
-/

public section

open MeasureTheory ProbabilityTheory Learning LMLExplore

namespace Learning.MDP.Episodic.EpisodicMDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}

/-! ### Optimal values and optimal action values -/

variable (M : EpisodicMDP 𝓢 𝓐) (H : ℕ)

/-- The optimal value `V*_h s` at the step `h` and the state `s`, with the horizon `H`. It is
defined by the optimality equations, by backward induction:
`V*_h s = ⨆ a, (r_h (s, a) + ∫ V*_{h+1} dP_h (s, a))` for `h < H`, and `V*_h = 0` for `h ≥ H`.
See `optValue_of_lt` and `optValue_of_le`. The supremum is meaningful for bounded rewards and a
nonempty countable action set (`optValue_mem_Icc`). -/
noncomputable def optValue (h : ℕ) (s : 𝓢) : ℝ :=
  if h < H then
    ⨆ a, (M.meanReward h s a + ∫ s', optValue (h + 1) s' ∂(M.trans h (s, a)))
  else 0
termination_by H - h

/-- The optimal action value `Q*_h (s, a) = r_h (s, a) + ∫ V*_{h+1} dP_h (s, a)` at the step `h`,
with the horizon `H`: the reward of the action `a` at the state `s` plus the expected optimal value
of the next state. -/
noncomputable def optQValue (h : ℕ) (s : 𝓢) (a : 𝓐) : ℝ :=
  M.meanReward h s a + ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a))

lemma optQValue_def (h : ℕ) (s : 𝓢) (a : 𝓐) :
    M.optQValue H h s a = M.meanReward h s a + ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a)) :=
  (rfl)

variable {M H} {h : ℕ}

/-- **The optimality equation.** Before the horizon, the optimal value is the supremum of the
optimal action values: `V*_h s = ⨆ a, Q*_h (s, a)`. -/
theorem optValue_of_lt (hh : h < H) (s : 𝓢) :
    M.optValue H h s = ⨆ a, M.optQValue H h s a := by
  rw [optValue]
  simp only [hh, ↓reduceIte, optQValue_def]

/-- From the horizon on, the optimal value is zero. -/
theorem optValue_of_le (hh : H ≤ h) (s : 𝓢) : M.optValue H h s = 0 := by
  rw [optValue]
  simp [not_lt.2 hh]

@[simp]
lemma optValue_self (s : 𝓢) : M.optValue H H s = 0 :=
  optValue_of_le le_rfl s

/-- The optimal values from the step `h₀` on only depend on the transition kernels and the mean
rewards from the step `h₀` on. -/
theorem optValue_congr {M' : EpisodicMDP 𝓢 𝓐} {h₀ : ℕ}
    (htrans : ∀ h, h₀ ≤ h → M.trans h = M'.trans h)
    (hr : ∀ h, h₀ ≤ h → M.meanReward h = M'.meanReward h) {h : ℕ} (hh : h₀ ≤ h) :
    M.optValue H h = M'.optValue H h := by
  funext s
  by_cases hH : h < H
  · have hV : M.optValue H (h + 1) = M'.optValue H (h + 1) :=
      optValue_congr htrans hr (hh.trans (Nat.le_succ h))
    simp only [optValue_of_lt hH, optQValue_def, hV, htrans h hh, hr h hh]
  · rw [optValue_of_le (not_lt.1 hH), optValue_of_le (not_lt.1 hH)]
termination_by H - h

/-- The optimal action values from the step `h₀` on only depend on the transition kernels and
the mean rewards from the step `h₀` on. -/
theorem optQValue_congr {M' : EpisodicMDP 𝓢 𝓐} {h₀ : ℕ}
    (htrans : ∀ h, h₀ ≤ h → M.trans h = M'.trans h)
    (hr : ∀ h, h₀ ≤ h → M.meanReward h = M'.meanReward h) (hh : h₀ ≤ h) :
    M.optQValue H h = M'.optQValue H h := by
  funext s a
  rw [optQValue_def, optQValue_def, optValue_congr htrans hr (hh.trans (Nat.le_succ h)),
    htrans h hh, hr h hh]

/-- At the last step before the horizon, the optimal action value is the mean reward. -/
theorem optQValue_of_le_add_one (hh : H ≤ h + 1) (s : 𝓢) (a : 𝓐) :
    M.optQValue H h s a = M.meanReward h s a := by
  simp [optQValue_def, optValue_of_le hh]

/-! ### The optimality equations in the augmented MDP -/

variable (M H) in
/-- The optimal action value is the one-step lookahead, in the augmented MDP and without discount,
of the optimal values read at the step of the augmented state. -/
theorem lookahead_augmented_optValue (s : 𝓢) (h : ℕ) (a' : 𝓐) :
    M.augmented.lookahead 1 (fun q ↦ M.optValue H q.2 q.1) ((s, h), a') = M.optQValue H h s a' := by
  rw [lookahead_augmented, NNReal.coe_one, one_mul, optQValue_def]

/-- **The optimality equation in the augmented MDP.** Before the horizon, the optimal value is the
Bellman optimality operator of the augmented MDP, without discount, applied to the optimal values
read at the step of the augmented state. -/
theorem optValue_eq_bellman_augmented (hh : h < H) (s : 𝓢) :
    M.optValue H h s = M.augmented.bellman 1 (fun q ↦ M.optValue H q.2 q.1) (s, h) := by
  simp only [MDP.bellman_def, lookahead_augmented_optValue, optValue_of_lt hh]

variable (M H) in
/-- **The optimal values by backward induction in the augmented MDP.** The optimal value at the
step `h` and the state `s` is the value at the augmented state `(s, h)` of the `(H - h)`-th iterate
of the Bellman optimality operator of the augmented MDP, without discount, from the terminal value
`0`. -/
theorem optValue_eq_bellman_iterate_augmented (h : ℕ) (s : 𝓢) :
    M.optValue H h s = (M.augmented.bellman 1)^[H - h] 0 (s, h) := by
  by_cases hh : h < H
  · rw [Function.iterate_sub_eq_apply _ _ hh, optValue_eq_bellman_augmented hh]
    simp only [MDP.bellman_def, lookahead_augmented, optValue_eq_bellman_iterate_augmented (h + 1)]
  · simp [optValue_of_le (not_lt.1 hh), Nat.sub_eq_zero_of_le (not_lt.1 hh)]
termination_by H - h

/-! ### Measurability and bounds -/

section Countable

variable [Countable 𝓐]

/-- For a countable action set, the optimal value at every step is a measurable function of the
state. -/
theorem measurable_optValue (h : ℕ) : Measurable (M.optValue H h) := by
  by_cases hh : h < H
  · have hQ : Measurable fun p : 𝓢 × 𝓐 ↦ M.optQValue H h p.1 p.2 :=
      measurable_meanReward_add_integral (M := M) (measurable_optValue (h + 1)) h
    rw [funext (optValue_of_lt hh)]
    exact Measurable.iSup fun a ↦ hQ.comp measurable_prodMk_right
  · rw [funext (optValue_of_le (not_lt.1 hh))]
    exact measurable_const
termination_by H - h

/-- For a countable action set, the optimal action value at every step is a measurable function
of the state-action pair. -/
theorem measurable_optQValue (h : ℕ) :
    Measurable fun p : 𝓢 × 𝓐 ↦ M.optQValue H h p.1 p.2 :=
  measurable_meanReward_add_integral (M := M) (measurable_optValue (h + 1)) h

/-- The optimal values at all steps, read at the step of the augmented state, form a measurable
function on the augmented states. -/
private lemma measurable_optValue_augmented :
    Measurable fun q : 𝓢 × ℕ ↦ M.optValue H q.2 q.1 :=
  measurable_from_prod_countable_left fun h ↦ measurable_optValue h

variable {a b : ℝ}

variable [Nonempty 𝓐]

/-- For rewards in `[a, b]` and a nonempty countable action set, the optimal value at the step
`h` lies in `[(H - h) a, (H - h) b]`. -/
theorem optValue_mem_Icc (hM : M.RewardsIn (Set.Icc a b)) (h : ℕ) (s : 𝓢) :
    M.optValue H h s ∈ Set.Icc ((H - h : ℕ) * a) ((H - h : ℕ) * b) := by
  by_cases hh : h < H
  · -- the optimal action values lie in the same interval, and so does their supremum
    have hQ : ∀ a', M.optQValue H h s a' ∈ Set.Icc ((H - h : ℕ) * a) ((H - h : ℕ) * b) :=
      meanReward_add_integral_mem_Icc hM hh (measurable_optValue (h + 1))
        (fun s' ↦ optValue_mem_Icc hM (h + 1) s') s
    rw [optValue_of_lt hh]
    exact ciSup_mem_Icc hQ
  · rw [optValue_of_le (not_lt.1 hh), Nat.sub_eq_zero_of_le (not_lt.1 hh)]
    simp
termination_by H - h

/-- For rewards in `[a, b]` and a nonempty countable action set, the optimal action value at a
step `h < H` lies in `[(H - h) a, (H - h) b]`. -/
theorem optQValue_mem_Icc (hM : M.RewardsIn (Set.Icc a b)) (hh : h < H) (s : 𝓢) (a' : 𝓐) :
    M.optQValue H h s a' ∈ Set.Icc ((H - h : ℕ) * a) ((H - h : ℕ) * b) :=
  meanReward_add_integral_mem_Icc hM hh (measurable_optValue (h + 1)) (optValue_mem_Icc hM (h + 1))
    s a'

/-- For bounded rewards and a nonempty countable action set, the optimal value at every step is
integrable with respect to every finite measure on the states. -/
theorem integrable_optValue (hM : M.RewardsIn (Set.Icc a b)) (h : ℕ) {μ : Measure 𝓢}
    [IsFiniteMeasure μ] : Integrable (M.optValue H h) μ :=
  .of_mem_Icc _ _ (measurable_optValue h).aemeasurable (.of_forall (optValue_mem_Icc hM h))

/-- For nonnegative rewards in `[0, b]`, the optimal value is nonnegative. -/
theorem optValue_nonneg (hM : M.RewardsIn (Set.Icc 0 b)) (h : ℕ) (s : 𝓢) :
    0 ≤ M.optValue H h s := by
  simpa using (optValue_mem_Icc (H := H) hM h s).1

/-- For rewards in `[a, 1]`, the optimal value at the step `h` is at most the number `H - h` of
steps to go. -/
theorem optValue_le (hM : M.RewardsIn (Set.Icc a 1)) (h : ℕ) (s : 𝓢) :
    M.optValue H h s ≤ (H - h : ℕ) := by
  simpa using (optValue_mem_Icc (H := H) hM h s).2

/-- For rewards in `[0, 1]` and a nonempty countable action set, the optimal value at every step
lies in `[0, H]`. -/
theorem optValue_mem_Icc_zero_horizon (hM : M.RewardsIn (Set.Icc 0 1)) (h : ℕ) (s : 𝓢) :
    M.optValue H h s ∈ Set.Icc 0 (H : ℝ) :=
  ⟨optValue_nonneg hM h s, (optValue_le hM h s).trans (by exact_mod_cast Nat.sub_le H h)⟩

/-- For rewards in `[0, 1]` and a nonempty countable action set, the optimal action value at a step
`h < H` lies in `[0, H]`. -/
theorem optQValue_mem_Icc_zero_horizon (hM : M.RewardsIn (Set.Icc 0 1)) (hh : h < H) (s : 𝓢)
    (a' : 𝓐) : M.optQValue H h s a' ∈ Set.Icc 0 (H : ℝ) := by
  have hQ := optQValue_mem_Icc hM hh s a'
  rw [mul_zero, mul_one] at hQ
  exact ⟨hQ.1, hQ.2.trans (by exact_mod_cast Nat.sub_le H h)⟩

/-- For bounded rewards, every optimal action value before the horizon is at most the optimal
value. -/
theorem optQValue_le_optValue (hM : M.RewardsIn (Set.Icc a b)) (hh : h < H) (s : 𝓢) (a' : 𝓐) :
    M.optQValue H h s a' ≤ M.optValue H h s := by
  rw [optValue_of_lt hh]
  exact le_ciSup ⟨_, Set.forall_mem_range.2 fun a'' ↦ (optQValue_mem_Icc hM hh s a'').2⟩ a'

/-! ### Optimality among all algorithms -/

section Algorithms

variable [Nonempty 𝓢] {C : ℝ}

/-- **No algorithm does better than the optimal values.** For rewards in `[-C, C]`, a nonempty
countable action set and an initial law `μ` concentrated on the step `h`, the undiscounted
`(H - h)`-step return of every algorithm in the augmented MDP, without terminal reward, is at most
the integral of the optimal value `V*_h` against `μ`. -/
theorem runReturn_augmented_le_integral_optValue (hM : M.RewardsIn (Set.Icc (-C) C))
    {μ : Measure (𝓢 × ℕ)} [IsProbabilityMeasure μ] (hμ : ∀ᵐ p ∂μ, p.2 = h)
    (alg : Algorithm (𝓢 × ℕ) 𝓐 ℝ) :
    M.augmented.runReturn 1 (H - h) 0 alg μ ≤ ∫ p, M.optValue H h p.1 ∂μ := by
  refine (MDP.runReturn_le_integral_bellman_iterate hM.ae_abs_augmented_R_le
    (MDP.measurable_bellman_iterate measurable_zero) (B := 0) (by simp) alg).trans_eq
    (integral_congr_ae (hμ.mono ?_))
  rintro ⟨s, _⟩ rfl
  exact (optValue_eq_bellman_iterate_augmented M H _ s).symm

/-- For rewards in `[-C, C]` and a nonempty countable action set, the undiscounted `(H - h)`-step
return in the augmented MDP, without terminal reward, of every algorithm started at the state `s`
and the step `h` is at most the optimal value `V*_h s`. -/
theorem runReturn_augmented_dirac_le_optValue (hM : M.RewardsIn (Set.Icc (-C) C)) (h : ℕ) (s : 𝓢)
    (alg : Algorithm (𝓢 × ℕ) 𝓐 ℝ) :
    M.augmented.runReturn 1 (H - h) 0 alg (Measure.dirac (s, h)) ≤ M.optValue H h s :=
  (runReturn_augmented_le_integral_optValue hM (h := h)
    ((ae_dirac_iff (measurableSet_eq_fun measurable_snd measurable_const)).2 rfl) alg).trans_eq
    (integral_dirac' (fun p : 𝓢 × ℕ ↦ M.optValue H h p.1) _
      ((measurable_optValue h).comp measurable_fst).stronglyMeasurable)

/-- **The optimal values are optimal among all algorithms** [P, Theorem 4.3.2]. For rewards in
`[-C, C]` and a nonempty countable action set, the optimal value `V*_h s` is the supremum over all
algorithms, that is over all history-dependent policies, of the expected reward of the `H - h`
remaining steps from the state `s` at the step `h`: their undiscounted `(H - h)`-step return in the
augmented MDP, without terminal reward. -/
theorem iSup_runReturn_augmented_eq_optValue (hM : M.RewardsIn (Set.Icc (-C) C)) (h : ℕ)
    (s : 𝓢) :
    ⨆ alg : Algorithm (𝓢 × ℕ) 𝓐 ℝ, M.augmented.runReturn 1 (H - h) 0 alg (Measure.dirac (s, h)) =
      M.optValue H h s := by
  rw [MDP.iSup_runReturn_eq_bellman_iterate hM.ae_abs_augmented_R_le measurable_zero (B := 0)
    (by simp), optValue_eq_bellman_iterate_augmented]

end Algorithms

/-! ### Optimality among Markov policies -/

variable {π : ℕ → Kernel 𝓢 𝓐} [∀ h, IsMarkovKernel (π h)]

/-- **Optimality of the optimal values among Markov policies.** For bounded rewards and a nonempty
countable action set, the value of every Markov policy is at most the optimal value, at every step
and state: `V^π_h ≤ V*_h`. -/
theorem value_le_optValue (hM : M.RewardsIn (Set.Icc a b)) (h : ℕ) (s : 𝓢) :
    M.value H π h s ≤ M.optValue H h s := by
  have : Nonempty 𝓢 := ⟨s⟩
  have hM' : M.RewardsIn (Set.Icc (-max |a| |b|) (max |a| |b|)) :=
    hM.mono fun x hx ↦ abs_le.1 (abs_le_max_abs_abs hx.1 hx.2)
  -- `V^π_h s` is the return of an algorithm in the augmented MDP
  rw [← runReturn_augmented_markov_dirac hM']
  exact runReturn_augmented_dirac_le_optValue hM' h s _

/-- For bounded rewards and a nonempty countable action set, the action value of every Markov
policy is at most the optimal action value: `Q^π_h ≤ Q*_h`. -/
theorem qValue_le_optQValue (hM : M.RewardsIn (Set.Icc a b)) (h : ℕ) (s : 𝓢) (a' : 𝓐) :
    M.qValue H π h s a' ≤ M.optQValue H h s a' := by
  rw [qValue_def, optQValue_def]
  gcongr M.meanReward h s a' + ?_
  exact integral_mono (integrable_value hM (h + 1)) (integrable_optValue hM (h + 1))
    (value_le_optValue hM (h + 1))

/-- For rewards in `[a, b]`, the gap `V*_h s - V^π_h s` of every Markov policy `π` lies in
`[0, (H - h) (b - a)]`. -/
theorem optValue_sub_value_mem_Icc (hM : M.RewardsIn (Set.Icc a b)) (h : ℕ) (s : 𝓢) :
    M.optValue H h s - M.value H π h s ∈ Set.Icc 0 ((H - h : ℕ) * (b - a)) :=
  ⟨sub_nonneg.2 (value_le_optValue hM h s), by
    rw [mul_sub]
    linarith [(optValue_mem_Icc (H := H) hM h s).2, (value_mem_Icc (H := H) (π := π) hM h s).1]⟩

/-- For rewards in `[0, 1]`, the gap `V*_h s - V^π_h s` of every Markov policy `π` lies in
`[0, H]`. -/
theorem optValue_sub_value_mem_Icc_zero_horizon (hM : M.RewardsIn (Set.Icc 0 1)) (h : ℕ) (s : 𝓢) :
    M.optValue H h s - M.value H π h s ∈ Set.Icc 0 (H : ℝ) := by
  have hD := optValue_sub_value_mem_Icc (H := H) (π := π) hM h s
  rw [sub_zero, mul_one] at hD
  exact ⟨hD.1, hD.2.trans (by exact_mod_cast Nat.sub_le H h)⟩

/-- If the values of a Markov policy `π` at the step `h + 1` are within `c` of the optimal values,
then so are its action values at the step `h`: `V*_{h+1} - c ≤ V^π_{h+1}` gives
`Q*_h - c ≤ Q^π_h`. -/
theorem optQValue_sub_le_qValue_of_optValue_sub_le (hM : M.RewardsIn (Set.Icc a b)) {c : ℝ}
    (h : ℕ) (hV : ∀ s', M.optValue H (h + 1) s' - c ≤ M.value H π (h + 1) s') (s : 𝓢) (a' : 𝓐) :
    M.optQValue H h s a' - c ≤ M.qValue H π h s a' := by
  have hc := integrable_const (μ := M.trans h (s, a')) c
  have h₁ : ∫ s', (M.optValue H (h + 1) s' - c) ∂(M.trans h (s, a')) ≤
      ∫ s', M.value H π (h + 1) s' ∂(M.trans h (s, a')) :=
    integral_mono ((integrable_optValue hM (h + 1)).sub hc) (integrable_value hM (h + 1))
      hV
  rw [integral_sub (integrable_optValue hM (h + 1)) hc, integral_const, probReal_univ,
    one_smul] at h₁
  rw [optQValue_def, qValue_def]
  linarith

end Countable

/-! ### The greedy optimal policy -/

section Greedy

variable [Fintype 𝓐] [Nonempty 𝓐]

variable (M H) in
/-- The greedy optimal policy: at the step `h` and the state `s`, an action maximizing the optimal
action value `Q*_h (s, ·)`. It is the greedy policy `MDP.greedy` of the augmented MDP, without
discount, for the optimal values, at the augmented state `(s, h)`. -/
noncomputable def optPolicy (h : ℕ) (s : 𝓢) : 𝓐 :=
  M.augmented.greedy 1 (fun q ↦ M.optValue H q.2 q.1) (s, h)

variable (M H) in
lemma optPolicy_def (h : ℕ) (s : 𝓢) :
    M.optPolicy H h s = M.augmented.greedy 1 (fun q ↦ M.optValue H q.2 q.1) (s, h) :=
  (rfl)

/-- The greedy optimal policy from the step `h₀` on only depends on the transition kernels and
the mean rewards from the step `h₀` on. -/
theorem optPolicy_congr {M' : EpisodicMDP 𝓢 𝓐} {h₀ : ℕ}
    (htrans : ∀ h, h₀ ≤ h → M.trans h = M'.trans h)
    (hr : ∀ h, h₀ ≤ h → M.meanReward h = M'.meanReward h) (hh : h₀ ≤ h) :
    M.optPolicy H h = M'.optPolicy H h := by
  funext s
  simp only [optPolicy_def, MDP.greedy_def, lookahead_augmented_optValue,
    optQValue_congr htrans hr hh]

/-- The greedy optimal policy is measurable at every step. -/
theorem measurable_optPolicy (h : ℕ) : Measurable (M.optPolicy H h) :=
  (MDP.measurable_greedy measurable_optValue_augmented).comp measurable_prodMk_right

/-- Before the horizon, the action of the greedy optimal policy attains the optimal value:
`Q*_h (s, π*_h s) = V*_h s`. -/
@[simp]
theorem optQValue_optPolicy (hh : h < H) (s : 𝓢) :
    M.optQValue H h s (M.optPolicy H h s) = M.optValue H h s := by
  rw [← lookahead_augmented_optValue, optPolicy_def, MDP.lookahead_greedy,
    optValue_eq_bellman_augmented hh]

/-- **The greedy optimal policy is optimal.** For a finite action set, the deterministic Markov
policy playing the greedy optimal policy `M.optPolicy H` has the optimal value `V*_h` at every
step. -/
theorem value_optPolicy (h : ℕ) (s : 𝓢) :
    M.value H (fun h ↦ Kernel.deterministic (M.optPolicy H h) (measurable_optPolicy h)) h s =
      M.optValue H h s := by
  by_cases hh : h < H
  · have hV := funext (value_optPolicy (h + 1))
    rw [value_deterministic_of_lt _ hh, qValue_def, hV, ← optQValue_def, optQValue_optPolicy hh]
  · rw [value_of_le (not_lt.1 hh), optValue_of_le (not_lt.1 hh)]
termination_by H - h

/-- For a finite action set, the action values of the deterministic Markov policy playing the
greedy optimal policy `M.optPolicy H` are the optimal action values: `Q^{π*}_h = Q*_h`. -/
theorem qValue_optPolicy (h : ℕ) (s : 𝓢) (a : 𝓐) :
    M.qValue H (fun h ↦ Kernel.deterministic (M.optPolicy H h) (measurable_optPolicy h)) h s a =
      M.optQValue H h s a := by
  rw [qValue_def, funext (value_optPolicy (h + 1)), optQValue_def]

/-- The values in `M` from the step `h₀` on of the greedy optimal policy of an episodic MDP `M₁`
only depend on the transition kernels and the mean rewards of `M₁` from the step `h₀` on. -/
theorem value_optPolicy_congr {M₁ M₂ : EpisodicMDP 𝓢 𝓐} {h₀ : ℕ}
    (htrans : ∀ h, h₀ ≤ h → M₁.trans h = M₂.trans h)
    (hr : ∀ h, h₀ ≤ h → M₁.meanReward h = M₂.meanReward h) {h : ℕ} (hh : h₀ ≤ h) :
    M.value H (fun h ↦ Kernel.deterministic (M₁.optPolicy H h) (measurable_optPolicy h)) h =
      M.value H (fun h ↦ Kernel.deterministic (M₂.optPolicy H h) (measurable_optPolicy h)) h := by
  refine value_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun h' hh' ↦ ?_) hh
  ext1 s
  rw [Kernel.deterministic_apply, Kernel.deterministic_apply,
    optPolicy_congr (h₀ := h₀) htrans hr hh']

end Greedy

/-! ### The optimal values are attained -/

/-- **The optimal values are attained** [P, Theorems 4.3.3, 4.4.2]. For rewards in `[-C, C]`, a
nonempty finite action set and an initial law `μ` concentrated on the step `h`, the integral of the
optimal value `V*_h` against `μ` is the largest undiscounted `(H - h)`-step return of an algorithm
in the augmented MDP, without terminal reward. -/
theorem isGreatest_runReturn_augmented [Finite 𝓐] [Nonempty 𝓐] [Nonempty 𝓢] {C : ℝ}
    (hM : M.RewardsIn (Set.Icc (-C) C)) {μ : Measure (𝓢 × ℕ)} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ p ∂μ, p.2 = h) :
    IsGreatest (Set.range fun alg : Algorithm (𝓢 × ℕ) 𝓐 ℝ ↦
      M.augmented.runReturn 1 (H - h) 0 alg μ) (∫ p, M.optValue H h p.1 ∂μ) := by
  have := Fintype.ofFinite 𝓐
  -- the maximum is attained by the Markov policy playing the greedy optimal policy `M.optPolicy H`
  refine ⟨⟨_, (runReturn_augmented_markov hM hμ (π := fun h ↦
      Kernel.deterministic (M.optPolicy H h) (measurable_optPolicy h))).trans ?_⟩,
    Set.forall_mem_range.2 (runReturn_augmented_le_integral_optValue hM hμ)⟩
  simp_rw [value_optPolicy]

/-! ### `ε`-optimal policies -/

section EpsOptimal

variable (M H) in
/-- The Markov policy `π` is **`ε`-optimal** for the horizon `H` and the initial law `μ`: its value
at the step `0`, averaged over `μ`, is within `ε` of the optimal one,
`∫ V*_0 dμ ≤ ∫ V^π_0 dμ + ε`. -/
def IsEpsOptimal (μ : Measure 𝓢) (ε : ℝ) (π : ℕ → Kernel 𝓢 𝓐) : Prop :=
  ∫ s, M.optValue H 0 s ∂μ ≤ ∫ s, M.value H π 0 s ∂μ + ε

variable {μ : Measure 𝓢} {ε ε' : ℝ} {π : ℕ → Kernel 𝓢 𝓐}

lemma isEpsOptimal_iff : M.IsEpsOptimal H μ ε π ↔
    ∫ s, M.optValue H 0 s ∂μ ≤ ∫ s, M.value H π 0 s ∂μ + ε :=
  .rfl

/-- From the fixed initial state `s`, the policy `π` is `ε`-optimal iff `V*_0 s ≤ V^π_0 s + ε`. -/
@[simp]
lemma isEpsOptimal_dirac_iff [MeasurableSingletonClass 𝓢] {s : 𝓢} :
    M.IsEpsOptimal H (Measure.dirac s) ε π ↔ M.optValue H 0 s ≤ M.value H π 0 s + ε := by
  rw [isEpsOptimal_iff, integral_dirac, integral_dirac]

/-- An `ε`-optimal policy is `ε'`-optimal for every `ε' ≥ ε`. -/
lemma IsEpsOptimal.mono (h : M.IsEpsOptimal H μ ε π) (hε : ε ≤ ε') : M.IsEpsOptimal H μ ε' π :=
  isEpsOptimal_iff.2 ((isEpsOptimal_iff.1 h).trans (by gcongr))

/-- For a finite action set, the greedy optimal policy is `ε`-optimal for every `ε ≥ 0` and every
initial law. -/
lemma isEpsOptimal_optPolicy [Fintype 𝓐] [Nonempty 𝓐] (hε : 0 ≤ ε) :
    M.IsEpsOptimal H μ ε
      fun h ↦ Kernel.deterministic (M.optPolicy H h) (measurable_optPolicy h) := by
  simp_rw [isEpsOptimal_iff, value_optPolicy]
  linarith

end EpsOptimal

end Learning.MDP.Episodic.EpisodicMDP
