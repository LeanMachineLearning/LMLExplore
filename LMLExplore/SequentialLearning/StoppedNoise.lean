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
import LMLExplore.SequentialLearning.SumRewards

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

The first bound holds more generally for the noises of finitely many arms, with one number `θ a` for
each arm, and for the mixtures of these exponentials over a measure on the parameters `θ`. Mixtures
of this form are the evidences of best arm identification
(`LMLExplore/Identification/Task/BestArm/Gaussian/ExplicitEvidence.lean`).

This bound replaces the second moment `E[M²] ≤ v E[N_c(τ)]` of Wald's second identity, for which
the noise must first be shown to be square integrable at a random time.

## Main statements

* `Learning.setLIntegral_stoppedHistMeasure_lintegral_exp_sum_sumRewards'_sub_le`: for sub-Gaussian
  arms `a ∈ s`, the mixture over an s-finite measure `π` on the parameters of the exponentials
  `exp (∑ a ∈ s, (θ a (S_a(τ) - N_a(τ) m a) - N_a(τ) v a (θ a)² / 2))` has expectation at most
  `π(univ)` on the event that the rule stops.
* `Learning.setLIntegral_stoppedHistMeasure_exp_sumRewards'_sub_le_one`: for a sub-Gaussian arm,
  `E[exp (θ M - N_c(τ) v θ² / 2); τ < ∞] ≤ 1`.
* `Learning.setLIntegral_stoppedHistMeasure_abs_sumRewards'_sub_div_le`: for a sub-Gaussian arm and
  `s > 0`, `E[|M| / s; τ < ∞] ≤ 1 + v / (2 s²) E[N_c(τ); τ < ∞]`.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal NNReal

namespace Learning

open LMLExplore

variable {α : Type*} {mα : MeasurableSpace α} [DecidableEq α] [MeasurableSingletonClass α]

variable {κ : Kernel α ℝ} [IsMarkovKernel κ] {alg : Algorithm Unit α ℝ}
  {S : Set (Σ n : ℕ, Hist Unit α ℝ n)} {c : α} {m : ℝ} {v : ℝ≥0}

/-- **Mixtures of the exponentials of the noise at a stopping time.** Let `s` be a finite set of
arms such that the rewards of each `a ∈ s` are `v a`-sub-Gaussian around `m a`, and let `θ φ a` be a
real number for each parameter `φ` and each arm `a`, measurable in `φ` for `a ∈ s`. Run an algorithm
against the bandit `κ` until the stopping rule `S` stops, at the time `τ`. Then the mixture over an
s-finite measure `π` on the parameters of
`exp (∑ a ∈ s, (θ φ a (S_a(τ) - N_a(τ) m a) - N_a(τ) v a (θ φ a)² / 2))` has expectation at most
`π(univ)` on the event that the rule stops, where `N_a(τ)` and `S_a(τ)` are the number of pulls and
the sum of the rewards of `a`. -/
theorem setLIntegral_stoppedHistMeasure_lintegral_exp_sum_sumRewards'_sub_le {Φ : Type*}
    {mΦ : MeasurableSpace Φ} {π : Measure Φ} [SFinite π] {s : Finset α} {m : α → ℝ} {v : α → ℝ≥0}
    (hs : ∀ a ∈ s, HasSubgaussianMGF (fun y ↦ y - m a) (v a) (κ a)) {θ : Φ → α → ℝ}
    (hθ : ∀ a ∈ s, Measurable fun φ ↦ θ φ a) (hS : MeasurableSet S) :
    ∫⁻ x in S, ∫⁻ φ, ENNReal.ofReal (Real.exp (∑ a ∈ s,
        (θ φ a * (sumRewards' x.1 x.2 a - pullCount' x.1 x.2 a * m a) -
          pullCount' x.1 x.2 a * (v a * θ φ a ^ 2 / 2)))) ∂π
      ∂stoppedHistMeasure alg (Environment.bandit κ) S ≤ π Set.univ := by
  set z : Φ → α → ℝ → ℝ := fun φ a y ↦
    ∑ c ∈ s, if a = c then θ φ c * (y - m c) - v c * θ φ c ^ 2 / 2 else 0 with hz
  have hzm : Measurable fun p : Φ × α × ℝ ↦ z p.1 p.2.1 p.2.2 := by
    refine Finset.measurable_fun_sum _ fun c hc ↦ Measurable.ite
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton c)) ?_ measurable_const
    have : Measurable fun p : Φ × α × ℝ ↦ θ p.1 c := (hθ c hc).comp measurable_fst
    fun_prop
  refine le_of_eq_of_le (lintegral_congr fun x ↦ lintegral_congr fun φ ↦ ?_)
    (setLIntegral_stoppedHistMeasure_lintegral_prod_le (alg := alg) (ν₀ := κ)
      (g := fun φ a y ↦ ENNReal.ofReal (Real.exp (z φ a y))) hzm.exp.ennreal_ofReal
      (ae_of_all _ fun φ a ↦ ?_) hS)
  · rw [← ENNReal.ofReal_exp_sum, sum_comm]
    simp only [sum_ite_action_eq_mul_sumRewards'_sub_sub]
  · by_cases ha : a ∈ s
    · simpa [hz, ha] using (hs a ha).lintegral_exp_mul_sub_le_one (θ φ a)
    · simp [hz, ha]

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
  simpa using setLIntegral_stoppedHistMeasure_lintegral_exp_sum_sumRewards'_sub_le (alg := alg)
    (π := Measure.dirac ()) (s := {c}) (m := fun _ ↦ m) (v := fun _ ↦ v) (θ := fun _ _ ↦ θ)
    (by simpa using hc) (by fun_prop) hS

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
