/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LMLExplore.MarkovDecisionProcess.Episodic.Occupancy
public import LMLExplore.MarkovDecisionProcess.Episodic.Optimal
public import LMLExplore.MarkovDecisionProcess.Episodic.Policy

import LMLExplore.Analysis.Convex.Integral
import LMLExplore.MeasureTheory.Integral.Bochner.Basic

/-!
# Optimistic value iteration in an episodic MDP

Optimistic algorithms for episodic MDPs plan in an estimated model `M' : EpisodicMDP 𝓢 𝓐` with a
bonus `b_h (s, a)` added to its rewards. For a horizon `H`, optimistic value iteration computes, by
backward induction from `V̂_H = 0`,

* `Q̂_h (s, a) = min (r'_h (s, a) + b_h (s, a) + ∫ V̂_{h+1} dP'_h (s, a), H)`;
* `V̂_h s = ⨆ a, Q̂_h (s, a)` for `h < H`,

and the `H`-step policy `π̂` that maximizes `Q̂_h (s, ·)` at every step `h` and state `s`. The
action values are clipped at `H`, an upper bound on the return of an episode with rewards in
`[0, 1]`.

This file compares these values with those of another MDP `M`, in which the policy is played, when
`M` and `M'` have the same mean rewards and the rewards of `M` lie in `[0, 1]`:

* **Optimism** [AJKS, Lemma 7.4]: if the bonus dominates the error of the model on the optimal
  values of `M`, `∫ V*_{h+1} dP_h (s, a) - ∫ V*_{h+1} dP'_h (s, a) ≤ b_h (s, a)`, then
  `V*_h ≤ V̂_h`.
* **Suboptimality of the optimistic policy**: then, for every initial law `μ`,
  `∫ V*_0 dμ - ∫ V^π̂_0 dμ ≤ ∑_h ∫ (b_h + ∫ V̂_{h+1} dP'_h - ∫ V̂_{h+1} dP_h) dd^π̂_h`, with
  `d^π̂_h` the occupancy measure of `π̂` in `M`. The regret of an optimistic learner is therefore
  controlled along the policies it plays.
* **Multiplicative errors**: if the error of the model on the optimistic values is controlled up to
  a small multiple `ρ` of the gap `V̂ - V*`, the bonus plus this error being at most
  `c_h (s, a) + ρ ∫ (V̂_{h+1} - V*_{h+1}) dP_h (s, a)`, then
  `∫ V*_0 dμ - ∫ V^π̂_0 dμ ≤ ∑_h (1 + ρ) ^ h ∫ c_h dd^π̂_h`.

The state space is a measurable space and the action space is countable, and finite for the policy.

## Main definitions

* `Learning.MDP.Episodic.EpisodicMDP.optimisticValue M H b h s`,
  `Learning.MDP.Episodic.EpisodicMDP.optimisticQValue M H b h s a`: the optimistic values and action
  values for the bonus `b`.
* `Learning.MDP.Episodic.EpisodicMDP.optimisticPolicy M H b`: the `H`-step policy greedy for the
  optimistic action values.

## Main statements

* `Learning.MDP.Episodic.EpisodicMDP.optValue_le_optimisticValue`: optimism.
* `Learning.MDP.Episodic.EpisodicMDP.integral_optValue_sub_integral_value_optimisticPolicy_le`: the
  suboptimality of the optimistic policy.
* `integral_optValue_sub_integral_value_optimisticPolicy_le_sum_pow_mul`, in the same namespace: the
  suboptimality of the optimistic policy for multiplicative errors, of which the previous bound is
  the case `ρ = 0`.

## References

* [AJKS] A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
  Algorithms*, version of 31 January 2022, Chapter 7.
-/

public section

open MeasureTheory ProbabilityTheory Finset Learning LMLExplore

namespace Learning.MDP.Episodic.EpisodicMDP

variable {𝓢 𝓐 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓐 : MeasurableSpace 𝓐}

/-! ### Optimistic values -/

section Defs

variable (M : EpisodicMDP 𝓢 𝓐) (H : ℕ) (b : ℕ → 𝓢 → 𝓐 → ℝ)

/-- The optimistic value `V̂_h s` of the MDP `M` with the bonus `b` and the horizon `H`, defined by
backward induction: `V̂_h s = ⨆ a, min (r_h (s, a) + b_h (s, a) + ∫ V̂_{h+1} dP_h (s, a), H)` for
`h < H`, and `V̂_h = 0` for `h ≥ H`. See `optimisticValue_of_lt` and `optimisticValue_of_le`. -/
noncomputable def optimisticValue (h : ℕ) (s : 𝓢) : ℝ :=
  if h < H then
    ⨆ a, min (M.meanReward h s a + b h s a + ∫ s', optimisticValue (h + 1) s' ∂(M.trans h (s, a))) H
  else 0
termination_by H - h

/-- The optimistic action value
`Q̂_h (s, a) = min (r_h (s, a) + b_h (s, a) + ∫ V̂_{h+1} dP_h (s, a), H)` of the MDP `M` with the
bonus `b` and the horizon `H`. -/
noncomputable def optimisticQValue (h : ℕ) (s : 𝓢) (a : 𝓐) : ℝ :=
  min (M.meanReward h s a + b h s a + ∫ s', M.optimisticValue H b (h + 1) s' ∂(M.trans h (s, a))) H

lemma optimisticQValue_def (h : ℕ) (s : 𝓢) (a : 𝓐) :
    M.optimisticQValue H b h s a = min (M.meanReward h s a + b h s a +
      ∫ s', M.optimisticValue H b (h + 1) s' ∂(M.trans h (s, a))) H :=
  (rfl)

variable {M H b} {h : ℕ}

/-- Before the horizon, the optimistic value is the supremum of the optimistic action values. -/
lemma optimisticValue_of_lt (hh : h < H) (s : 𝓢) :
    M.optimisticValue H b h s = ⨆ a, M.optimisticQValue H b h s a := by
  rw [optimisticValue]
  simp only [hh, ↓reduceIte, optimisticQValue_def]

/-- From the horizon on, the optimistic value is zero. -/
lemma optimisticValue_of_le (hh : H ≤ h) (s : 𝓢) : M.optimisticValue H b h s = 0 := by
  rw [optimisticValue]
  simp [not_lt.2 hh]

@[simp]
lemma optimisticValue_self (s : 𝓢) : M.optimisticValue H b H s = 0 :=
  optimisticValue_of_le le_rfl s

/-- The optimistic action values are clipped at the horizon. -/
lemma optimisticQValue_le (h : ℕ) (s : 𝓢) (a : 𝓐) : M.optimisticQValue H b h s a ≤ H :=
  min_le_right _ _

/-- Before the horizon, every optimistic action value is at most the optimistic value. -/
lemma optimisticQValue_le_optimisticValue (hh : h < H) (s : 𝓢) (a : 𝓐) :
    M.optimisticQValue H b h s a ≤ M.optimisticValue H b h s := by
  rw [optimisticValue_of_lt hh]
  exact le_ciSup ⟨(H : ℝ), Set.forall_mem_range.2 (optimisticQValue_le h s)⟩ a

/-! ### Measurability and bounds -/

variable [Countable 𝓐]

/-- For a measurable bonus and a countable action set, the optimistic value at every step is a
measurable function of the state. -/
lemma measurable_optimisticValue (hb : ∀ h, Measurable fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2) (h : ℕ) :
    Measurable (M.optimisticValue H b h) := by
  by_cases hh : h < H
  · have hQ := (measurable_meanReward_add_integral (M := M)
      (measurable_optimisticValue hb (h + 1)) h).add (hb h)
    rw [funext (optimisticValue_of_lt hh)]
    refine Measurable.iSup fun a ↦ ?_
    simp only [optimisticQValue_def, add_right_comm _ (b h _ a)]
    exact (hQ.comp measurable_prodMk_right).min measurable_const
  · rw [funext (optimisticValue_of_le (not_lt.1 hh))]
    exact measurable_const
termination_by H - h

/-- For a measurable bonus and a countable action set, the optimistic action value at every step is
a measurable function of the state-action pair. -/
lemma measurable_optimisticQValue (hb : ∀ h, Measurable fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2) (h : ℕ) :
    Measurable fun p : 𝓢 × 𝓐 ↦ M.optimisticQValue H b h p.1 p.2 := by
  simp only [optimisticQValue_def, add_right_comm _ (b h _ _)]
  exact ((measurable_meanReward_add_integral (measurable_optimisticValue hb (h + 1)) h).add
    (hb h)).min measurable_const

omit [Countable 𝓐] in
/-- For nonnegative mean rewards and bonuses, the optimistic values lie in `[0, H]`. -/
lemma optimisticValue_mem_Icc (hM : ∀ h s a, 0 ≤ M.meanReward h s a) (hb : ∀ h s a, 0 ≤ b h s a)
    (h : ℕ) (s : 𝓢) : M.optimisticValue H b h s ∈ Set.Icc 0 (H : ℝ) := by
  by_cases hh : h < H
  · rw [optimisticValue_of_lt hh]
    refine ⟨Real.iSup_nonneg fun a ↦ ?_, Real.iSup_le (optimisticQValue_le h s) H.cast_nonneg⟩
    rw [optimisticQValue_def]
    have := integral_nonneg (μ := M.trans h (s, a))
      fun s' ↦ (optimisticValue_mem_Icc hM hb (h + 1) s').1
    exact le_min (by linarith [hM h s a, hb h s a]) H.cast_nonneg
  · simp [optimisticValue_of_le (not_lt.1 hh)]
termination_by H - h

omit [Countable 𝓐] in
/-- For nonnegative mean rewards and bonuses, the optimistic action values lie in `[0, H]`. -/
lemma optimisticQValue_mem_Icc (hM : ∀ h s a, 0 ≤ M.meanReward h s a) (hb : ∀ h s a, 0 ≤ b h s a)
    (h : ℕ) (s : 𝓢) (a : 𝓐) : M.optimisticQValue H b h s a ∈ Set.Icc 0 (H : ℝ) := by
  have := integral_nonneg (μ := M.trans h (s, a))
    fun s' ↦ (optimisticValue_mem_Icc (H := H) hM hb (h + 1) s').1
  exact ⟨le_min (by linarith [hM h s a, hb h s a]) H.cast_nonneg, optimisticQValue_le h s a⟩

/-! ### Optimism -/

/-- **Optimism** [AJKS, Lemma 7.4]: let `M` have rewards in `[0, 1]` and let `M'` have the same mean
rewards. If the nonnegative measurable bonus `b` dominates the error of the transitions of `M'` on
the optimal values of `M`, `∫ V*_{h+1} dP_h (s, a) - ∫ V*_{h+1} dP'_h (s, a) ≤ b_h (s, a)` for
`h < H`, then the optimistic values of `M'` are at least the optimal values of `M`. -/
theorem optValue_le_optimisticValue [Nonempty 𝓐] {M' : EpisodicMDP 𝓢 𝓐}
    (hM : M.RewardsIn (Set.Icc 0 1)) (hr : M'.meanReward = M.meanReward)
    (hb : ∀ h, Measurable fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2) (hb0 : ∀ h s a, 0 ≤ b h s a)
    (hopt : ∀ h < H, ∀ s a, ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a)) -
      ∫ s', M.optValue H (h + 1) s' ∂(M'.trans h (s, a)) ≤ b h s a) (h : ℕ) (s : 𝓢) :
    M.optValue H h s ≤ M'.optimisticValue H b h s := by
  by_cases hh : h < H
  · have hr0 (h s a) : 0 ≤ M'.meanReward h s a := hr ▸ (meanReward_mem_Icc hM h s a).1
    rw [optValue_of_lt hh]
    refine ciSup_le fun a ↦ le_trans ?_ (optimisticQValue_le_optimisticValue hh s a)
    -- the optimal action value is at most the clipping level, and at most the optimistic backup
    refine le_min ?_ ((optQValue_mem_Icc hM hh s a).2.trans (by simp))
    have hmono : ∫ s', M.optValue H (h + 1) s' ∂(M'.trans h (s, a)) ≤
        ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M'.trans h (s, a)) :=
      integral_mono (integrable_optValue hM (h + 1))
        (.of_mem_Icc 0 H (measurable_optimisticValue hb (h + 1)).aemeasurable
          (.of_forall (optimisticValue_mem_Icc hr0 hb0 (h + 1))))
        fun s' ↦ optValue_le_optimisticValue hM hr hb hb0 hopt (h + 1) s'
    rw [optQValue_def, hr]
    linarith [hopt h hh s a]
  · rw [optValue_of_le (not_lt.1 hh), optimisticValue_of_le (not_lt.1 hh)]
termination_by H - h

end Defs

/-! ### The optimistic policy -/

section Policy

variable [Fintype 𝓐] [Nonempty 𝓐] {M : EpisodicMDP 𝓢 𝓐} {H : ℕ} {b : ℕ → 𝓢 → 𝓐 → ℝ}

variable (M H b) in
/-- The optimistic `H`-step policy: at the step `h` and the state `s`, an action maximizing the
optimistic action value `Q̂_h (s, ·)`, ties being broken by LML's `argmax`. -/
noncomputable def optimisticPolicy : Policy 𝓢 𝓐 H :=
  fun h s ↦ argmax (M.optimisticQValue H b h s)

variable (M H b) in
lemma optimisticPolicy_def (h : Fin H) (s : 𝓢) :
    M.optimisticPolicy H b h s = argmax (M.optimisticQValue H b h s) :=
  (rfl)

/-- The action of the optimistic policy attains the optimistic value. -/
@[simp]
lemma optimisticQValue_optimisticPolicy (h : Fin H) (s : 𝓢) :
    M.optimisticQValue H b h s (M.optimisticPolicy H b h s) = M.optimisticValue H b h s := by
  rw [optimisticValue_of_lt h.isLt, optimisticPolicy_def]
  exact le_antisymm (le_ciSup (Set.finite_range _).bddAbove _)
    (ciSup_le fun a ↦ isMaxOn_argmax _ (Set.mem_univ a))

/-- For a measurable bonus, the optimistic policy is measurable at every step. -/
lemma measurable_optimisticPolicy (hb : ∀ h, Measurable fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2) (h : Fin H) :
    Measurable (M.optimisticPolicy H b h) :=
  measurable_argmax.comp (Measurable.of_eval fun _ ↦
    (measurable_optimisticQValue hb h).comp measurable_prodMk_right)

/-- **Suboptimality of the optimistic policy, with multiplicative errors** [AJKS, proof of
Theorem 7.6]: let `M` have rewards in `[0, 1]` and let `M'` have the same mean rewards. Let `b` be a
nonnegative measurable bonus that dominates the error of the transitions of `M'` on the optimal
values of `M`, `∫ V*_{h+1} dP_h (s, a) - ∫ V*_{h+1} dP'_h (s, a) ≤ b_h (s, a)` for `h < H`. Suppose
that for `h < H`, the bonus and the error of the transitions of `M'` on its optimistic values `V̂`
are together at most `c_h (s, a) + ρ ∫ (V̂_{h+1} - V*_{h+1}) dP_h (s, a)`, for some `ρ ≥ 0`. Then
for every initial probability measure `μ`, the optimistic policy `π̂` of `M'` satisfies
`∫ V*_0 dμ - ∫ V^π̂_0 dμ ≤ ∑_{h < H} (1 + ρ) ^ h ∫ c_h dd^π̂_h` in `M`, where `d^π̂_h` is the
occupancy measure of `π̂` in `M`, if the functions `c_h` are integrable against it. -/
theorem integral_optValue_sub_integral_value_optimisticPolicy_le_sum_pow_mul
    {M' : EpisodicMDP 𝓢 𝓐} {μ : Measure 𝓢} [IsProbabilityMeasure μ]
    (hM : M.RewardsIn (Set.Icc 0 1)) (hr : M'.meanReward = M.meanReward)
    (hb : ∀ h, Measurable fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2) (hb0 : ∀ h s a, 0 ≤ b h s a)
    (hopt : ∀ h < H, ∀ s a, ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a)) -
      ∫ s', M.optValue H (h + 1) s' ∂(M'.trans h (s, a)) ≤ b h s a)
    {c : ℕ → 𝓢 → 𝓐 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : ∀ h < H, Integrable (fun p : 𝓢 × 𝓐 ↦ c h p.1 p.2) (M.occupancy
      ((M'.optimisticPolicy H b).toKernel (measurable_optimisticPolicy hb)) μ h))
    (herr : ∀ h < H, ∀ s a,
      b h s a + ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M'.trans h (s, a)) -
        ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M.trans h (s, a)) ≤
      c h s a + ρ * ∫ s', (M'.optimisticValue H b (h + 1) s' - M.optValue H (h + 1) s')
        ∂(M.trans h (s, a))) :
    ∫ s, M.optValue H 0 s ∂μ - ∫ s, M.value H
        ((M'.optimisticPolicy H b).toKernel (measurable_optimisticPolicy hb)) 0 s ∂μ ≤
      ∑ h ∈ range H, (1 + ρ) ^ h * ∫ p, c h p.1 p.2 ∂(M.occupancy
        ((M'.optimisticPolicy H b).toKernel (measurable_optimisticPolicy hb)) μ h) := by
  set π := (M'.optimisticPolicy H b).toKernel (measurable_optimisticPolicy hb) with hπ_def
  have hr0 (h s a) : 0 ≤ M'.meanReward h s a := hr ▸ (meanReward_mem_Icc hM h s a).1
  have hV_le := optValue_le_optimisticValue hM hr hb hb0 hopt
  have hVi (ν : Measure 𝓢) [IsFiniteMeasure ν] (h : ℕ) :
      Integrable (M'.optimisticValue H b h) ν :=
    .of_mem_Icc 0 H (measurable_optimisticValue hb h).aemeasurable
      (.of_forall (optimisticValue_mem_Icc hr0 hb0 h))
  -- the optimistic values dominate the optimal values
  have h_opt : ∫ s, M.optValue H 0 s ∂μ - ∫ s, M.value H π 0 s ∂μ ≤
      ∫ s, (M'.optimisticValue H b 0 s - M.value H π 0 s) ∂μ := by
    rw [integral_sub (hVi μ 0) (integrable_value hM 0)]
    exact sub_le_sub_right (integral_mono (integrable_optValue hM 0) (hVi μ 0) (hV_le 0)) _
  -- the gap between the optimistic values and the values of the policy satisfies a recursion
  refine h_opt.trans (integral_le_sum_pow_mul_integral_occupancy
    (D := fun h s ↦ M'.optimisticValue H b h s - M.value H π h s) (add_nonneg zero_le_one hρ)
    (fun h _ ↦ (hVi _ h).sub (integrable_value hM h)) hc (fun h hh ↦ ?_) (by simp))
  have hc_meas := (hc h hh).aestronglyMeasurable
  rw [occupancy_def] at hc_meas
  filter_upwards [hc_meas.ae_of_compProd] with s hcs
  set a := M'.optimisticPolicy H b ⟨h, hh⟩ s
  have hπ : π h s = Measure.dirac a := by
    rw [hπ_def, Policy.toKernel_apply, Policy.extend_of_lt _ hh]
  have hV : M'.optimisticValue H b h s ≤ M.meanReward h s a + b h s a +
      ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M'.trans h (s, a)) := by
    rw [← optimisticQValue_optimisticPolicy ⟨h, hh⟩ s, ← hr]
    exact min_le_left _ _
  have hVπ : ∫ s', (M'.optimisticValue H b (h + 1) s' - M.optValue H (h + 1) s')
        ∂(M.trans h (s, a)) ≤
      ∫ s', (M'.optimisticValue H b (h + 1) s' - M.value H π (h + 1) s') ∂(M.trans h (s, a)) :=
    integral_mono ((hVi _ _).sub (integrable_optValue hM (h + 1)))
      ((hVi _ _).sub (integrable_value hM (h + 1)))
      fun s' ↦ sub_le_sub_left (value_le_optValue hM (h + 1) s') _
  have h_split := integral_sub (hVi (M.trans h (s, a)) (h + 1))
    (integrable_value (π := π) (H := H) hM (h + 1))
  -- the integrand of the recursion is measurable for the Dirac measure at `a`
  have hD := ((measurable_optimisticValue (M := M') (H := H) hb (h + 1)).sub
    (measurable_value (M := M) (H := H) (π := π) (h + 1))).stronglyMeasurable
  have hF : StronglyMeasurable fun a' ↦ (1 + ρ) * ∫ s',
      (M'.optimisticValue H b (h + 1) s' - M.value H π (h + 1) s') ∂(M.trans h (s, a')) :=
    (hD.integral_kernel.comp_measurable measurable_prodMk_left).const_mul (1 + ρ)
  rw [hπ] at hcs ⊢
  have h_dirac := (hcs.add hF.aestronglyMeasurable).integral_dirac
  simp only [Pi.add_apply] at h_dirac
  have hVπ_eq : M.value H π h s = M.qValue H π h s a := M.value_toKernel_fin _ ⟨h, hh⟩ s
  rw [h_dirac, hVπ_eq, qValue_def]
  linarith [herr h hh s a, mul_le_mul_of_nonneg_left hVπ hρ]

/-- **Suboptimality of the optimistic policy**: let `M` have rewards in `[0, 1]` and let `M'` have
the same mean rewards. Let `b` be a measurable bonus with values in `[0, B]` that dominates the
error of the transitions of `M'` on the optimal values of `M`,
`∫ V*_{h+1} dP_h (s, a) - ∫ V*_{h+1} dP'_h (s, a) ≤ b_h (s, a)` for `h < H`. Then for every initial
probability measure `μ`, the optimistic policy `π̂` of `M'` satisfies
`∫ V*_0 dμ - ∫ V^π̂_0 dμ ≤ ∑_h ∫ (b_h + ∫ V̂_{h+1} dP'_h - ∫ V̂_{h+1} dP_h) dd^π̂_h` in `M`, where
`d^π̂_h` is the occupancy measure of `π̂` in `M` and `V̂` are the optimistic values of `M'`. -/
theorem integral_optValue_sub_integral_value_optimisticPolicy_le {M' : EpisodicMDP 𝓢 𝓐} {B : ℝ}
    {μ : Measure 𝓢} [IsProbabilityMeasure μ] (hM : M.RewardsIn (Set.Icc 0 1))
    (hr : M'.meanReward = M.meanReward) (hb : ∀ h, Measurable fun p : 𝓢 × 𝓐 ↦ b h p.1 p.2)
    (hbB : ∀ h s a, b h s a ∈ Set.Icc 0 B)
    (hopt : ∀ h < H, ∀ s a, ∫ s', M.optValue H (h + 1) s' ∂(M.trans h (s, a)) -
      ∫ s', M.optValue H (h + 1) s' ∂(M'.trans h (s, a)) ≤ b h s a) :
    ∫ s, M.optValue H 0 s ∂μ - ∫ s, M.value H
        ((M'.optimisticPolicy H b).toKernel (measurable_optimisticPolicy hb)) 0 s ∂μ ≤
      ∑ h ∈ range H, ∫ p, (b h p.1 p.2 + ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M'.trans h p) -
          ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M.trans h p))
        ∂(M.occupancy
          ((M'.optimisticPolicy H b).toKernel (measurable_optimisticPolicy hb)) μ h) := by
  have hr0 (h s a) : 0 ≤ M'.meanReward h s a := hr ▸ (meanReward_mem_Icc hM h s a).1
  have hb0 (h s a) : 0 ≤ b h s a := (hbB h s a).1
  -- the expectations of the optimistic values at the next states are integrable
  have hVi (κ : Kernel (𝓢 × 𝓐) 𝓢) [IsMarkovKernel κ] (ν : Measure (𝓢 × 𝓐)) [IsFiniteMeasure ν]
      (h : ℕ) : Integrable (fun p ↦ ∫ s', M'.optimisticValue H b h s' ∂(κ p)) ν :=
    .of_mem_Icc 0 H
      (measurable_optimisticValue hb h).stronglyMeasurable.integral_kernel.measurable.aemeasurable
      (.of_forall fun _ ↦ integral_mem_Icc_of_ae_mem_Icc
        (measurable_optimisticValue hb h).aemeasurable
        (.of_forall (optimisticValue_mem_Icc hr0 hb0 h)))
  have hbi (ν : Measure (𝓢 × 𝓐)) [IsFiniteMeasure ν] (h : ℕ) :
      Integrable (fun p ↦ b h p.1 p.2) ν :=
    .of_mem_Icc 0 B (hb h).aemeasurable (.of_forall fun p ↦ hbB h p.1 p.2)
  -- the case `ρ = 0` of the bound with multiplicative errors
  have h_main := integral_optValue_sub_integral_value_optimisticPolicy_le_sum_pow_mul (μ := μ)
    (c := fun h s a ↦ b h s a + ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M'.trans h (s, a)) -
      ∫ s', M'.optimisticValue H b (h + 1) s' ∂(M.trans h (s, a))) hM hr hb hb0 hopt le_rfl
    (fun h _ ↦ ((hbi _ h).add (hVi (M'.trans h) _ (h + 1))).sub (hVi (M.trans h) _ (h + 1)))
    (fun h _ s a ↦ by simp)
  simpa only [add_zero, one_pow, one_mul] using h_main

end Policy

end Learning.MDP.Episodic.EpisodicMDP
