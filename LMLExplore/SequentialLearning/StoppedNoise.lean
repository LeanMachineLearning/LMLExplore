/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.HistoryDensity
public import LeanMachineLearning.SequentialLearning.SumRewards
public import Mathlib.Probability.Moments.SubGaussian
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Probability.Moments.SubGaussian.Basic

/-!
# The noise of an arm at the stopping time of a bandit run

Run an algorithm against a stochastic bandit `κ` with real rewards until a stopping rule `S` stops,
at the time `τ`. Let the arm `c` have mean `m` and `v`-sub-Gaussian rewards: `y - m` satisfies
`HasSubgaussianMGF (fun y ↦ y - m) v (κ c)`. The noise of the arm is
`M = S_c(τ) - N_c(τ) m`, for the number of pulls `N_c(τ)` and the sum of rewards `S_c(τ)`. For every
real `θ`, `exp (θ M - N_c(τ) v θ² / 2)` is the product along the stopped history of a function of
the arm and the reward with mean at most `1`, so that its expectation on the event that the rule
stops is at most `1`. With `θ = ± 1 / s`, this gives
`E[|M| / s; τ < ∞] ≤ 1 + v / (2 s²) E[N_c(τ); τ < ∞]` for every `s > 0`. All expectations are lower
integrals, without any assumption on `τ`; for `E[N_c(τ)] = ∞` and `v ≠ 0`, the bound is trivial.

This bound replaces the second moment `E[M²] ≤ v E[N_c(τ)]` of Wald's second identity, for which
the noise must first be shown to be square integrable at a random time.

## Main statements

* `LMLExplore.sum_ite_action_eq_mul_sumRewards'_sub_sub`: the sum over the rounds of a history of
  `θ (y - m) - w` at the pulls of the arm `c`, as a function of the number of pulls and the sum of
  the rewards of `c`.
* `Learning.measurable_sigma_sumRewards'`: the sum of the rewards of an arm in a history of variable
  length is measurable.
* `Learning.setLIntegral_stoppedHistMeasure_exp_sumRewards'_sub_le_one`: for a sub-Gaussian arm,
  `E[exp (θ M - N_c(τ) v θ² / 2); τ < ∞] ≤ 1`.
* `Learning.setLIntegral_stoppedHistMeasure_abs_sumRewards'_sub_div_le`: for a sub-Gaussian arm and
  `s > 0`, `E[|M| / s; τ < ∞] ≤ 1 + v / (2 s²) E[N_c(τ); τ < ∞]`.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal NNReal

namespace LMLExplore

/-- The sum over the rounds of a history of `θ (y - m) - w` at the pulls of the arm `c`, with
observations `y`, is `θ (S_c - N_c m) - N_c w` for the number of pulls `N_c` and the sum of the
rewards `S_c` of `c`. -/
lemma sum_ite_action_eq_mul_sumRewards'_sub_sub {𝓞 α : Type*} [DecidableEq α] {n : ℕ}
    (h : Hist 𝓞 α ℝ n) (c : α) (m θ w : ℝ) :
    ∑ t, (if (h t).action = c then θ * ((h t).feedback - m) - w else 0) =
      θ * (sumRewards' n h c - pullCount' n h c * m) - pullCount' n h c * w := by
  rw [sumRewards', pullCount'_eq_sum]
  push_cast
  simp only [sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> simp

end LMLExplore

namespace Learning

open LMLExplore

variable {α : Type*} {mα : MeasurableSpace α} [DecidableEq α] [MeasurableSingletonClass α]

/-- The sum of the rewards of the arm `c` in a history of variable length is a measurable function
of the history. -/
@[fun_prop]
lemma measurable_sigma_sumRewards' {𝓞 𝓨 : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓨 : MeasurableSpace 𝓨}
    [AddCommMonoid 𝓨] [MeasurableAdd₂ 𝓨] (c : α) :
    Measurable fun x : Σ n : ℕ, Hist 𝓞 α 𝓨 n ↦ sumRewards' x.1 x.2 c :=
  measurable_sigma fun n ↦ measurable_sumRewards' n c

variable {κ : Kernel α ℝ} [IsMarkovKernel κ] {alg : Algorithm Unit α ℝ}
  {S : Set (Σ n : ℕ, Hist Unit α ℝ n)} {c : α} {m : ℝ} {v : ℝ≥0}

/-- **Exponential moments of the noise of an arm at a stopping time.** Let the rewards of the arm
`c` be `v`-sub-Gaussian around `m`. Run an algorithm against the bandit `κ` until the stopping rule
`S` stops, at the time `τ`. For every real `θ`, the expectation of
`exp (θ (S_c(τ) - N_c(τ) m) - N_c(τ) v θ² / 2)` on the event that the rule stops is at most `1`,
where `N_c(τ)` and `S_c(τ)` are the number of pulls and the sum of the rewards of `c`. -/
theorem setLIntegral_stoppedHistMeasure_exp_sumRewards'_sub_le_one
    (hc : HasSubgaussianMGF (fun y ↦ y - m) v (κ c)) (hS : MeasurableSet S) (θ : ℝ) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (θ * (sumRewards' x.1 x.2 c - pullCount' x.1 x.2 c * m) -
        pullCount' x.1 x.2 c * (v * θ ^ 2 / 2)))
      ∂stoppedHistMeasure alg (Environment.bandit κ) S ≤ 1 := by
  set z : α → ℝ → ℝ := fun a y ↦ if a = c then θ * (y - m) - v * θ ^ 2 / 2 else 0 with hz
  have hzm : Measurable (Function.uncurry z) :=
    Measurable.ite (measurable_fst (measurableSet_singleton c)) (by fun_prop) measurable_const
  refine le_of_eq_of_le (lintegral_congr fun x ↦ ?_)
    (setLIntegral_stoppedHistMeasure_prod_le_one (alg := alg) (ν₀ := κ)
      (g := fun a y ↦ ENNReal.ofReal (Real.exp (z a y))) hzm.exp.ennreal_ofReal (fun a ↦ ?_) hS)
  · rw [← ENNReal.ofReal_exp_sum, sum_ite_action_eq_mul_sumRewards'_sub_sub]
  · by_cases ha : a = c
    · simpa [hz, ha] using hc.lintegral_exp_mul_sub_le_one θ
    · simp [hz, ha]

/-- **Mean absolute noise of an arm at a stopping time.** Let the rewards of the arm `c` be
`v`-sub-Gaussian around `m`. Run an algorithm against the bandit `κ` until the stopping rule `S`
stops, at the time `τ`. For every `s > 0`,
`E[|S_c(τ) - N_c(τ) m| / s; τ < ∞] ≤ 1 + v / (2 s²) E[N_c(τ); τ < ∞]`, where `N_c(τ)` and `S_c(τ)`
are the number of pulls and the sum of the rewards of `c`. -/
theorem setLIntegral_stoppedHistMeasure_abs_sumRewards'_sub_div_le
    (hc : HasSubgaussianMGF (fun y ↦ y - m) v (κ c)) (hS : MeasurableSet S) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in S, ENNReal.ofReal (|sumRewards' x.1 x.2 c - pullCount' x.1 x.2 c * m| / s)
        ∂stoppedHistMeasure alg (Environment.bandit κ) S ≤
      1 + ENNReal.ofReal (v / (2 * s ^ 2)) * ∫⁻ x in S, pullCount' x.1 x.2 c
        ∂stoppedHistMeasure alg (Environment.bandit κ) S := by
  set P := (stoppedHistMeasure alg (Environment.bandit κ) S).restrict S
  set N : (Σ n : ℕ, Hist Unit α ℝ n) → ℝ := fun x ↦ pullCount' x.1 x.2 c
  set M : (Σ n : ℕ, Hist Unit α ℝ n) → ℝ := fun x ↦ sumRewards' x.1 x.2 c - N x * m
  have hMm : Measurable M := by fun_prop
  set e : ℝ → (Σ n : ℕ, Hist Unit α ℝ n) → ℝ≥0∞ :=
    fun θ x ↦ ENNReal.ofReal (Real.exp (θ * M x - N x * (v * θ ^ 2 / 2)))
  have he (θ : ℝ) : ∫⁻ x, e θ x ∂P ≤ 1 :=
    setLIntegral_stoppedHistMeasure_exp_sumRewards'_sub_le_one hc hS θ
  -- `|u| ≤ (exp (u - w) + exp (-u - w)) / 2 + w`, for `u = M / s` and `w = v N / (2 s²)`
  have hpt (x : Σ n : ℕ, Hist Unit α ℝ n) : ENNReal.ofReal (|M x| / s) ≤
      ENNReal.ofReal 2⁻¹ * (e s⁻¹ x + e (-s⁻¹) x) +
        ENNReal.ofReal (v / (2 * s ^ 2)) * pullCount' x.1 x.2 c := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.abs_le_exp_sub_add_exp_neg_sub_div_two_add (M x / s) (v / (2 * s ^ 2) * N x)
    rw [abs_div, abs_of_pos hs] at h
    have e1 : s⁻¹ * M x - N x * (v * s⁻¹ ^ 2 / 2) = M x / s - v / (2 * s ^ 2) * N x := by
      field_simp
    have e2 : -s⁻¹ * M x - N x * (v * (-s⁻¹) ^ 2 / 2) = -(M x / s) - v / (2 * s ^ 2) * N x := by
      field_simp
    rw [e1, e2]
    linarith
  calc ∫⁻ x, ENNReal.ofReal (|M x| / s) ∂P
  _ ≤ ∫⁻ x, ENNReal.ofReal 2⁻¹ * (e s⁻¹ x + e (-s⁻¹) x) +
        ENNReal.ofReal (v / (2 * s ^ 2)) * pullCount' x.1 x.2 c ∂P := lintegral_mono hpt
  _ = ENNReal.ofReal 2⁻¹ * (∫⁻ x, e s⁻¹ x ∂P + ∫⁻ x, e (-s⁻¹) x ∂P) +
        ENNReal.ofReal (v / (2 * s ^ 2)) * ∫⁻ x, pullCount' x.1 x.2 c ∂P := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop)]
  _ ≤ ENNReal.ofReal 2⁻¹ * (1 + 1) +
        ENNReal.ofReal (v / (2 * s ^ 2)) * ∫⁻ x, pullCount' x.1 x.2 c ∂P := by
      gcongr <;> exact he _
  _ = 1 + ENNReal.ofReal (v / (2 * s ^ 2)) * ∫⁻ x, pullCount' x.1 x.2 c ∂P := by
      rw [one_add_one_eq_two, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

end Learning
