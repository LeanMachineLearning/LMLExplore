/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.BrownianMotion.ExitProbability
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import LMLExplore.Probability.HasCondDistrib
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Lindeberg

/-!
# Smoothed exit probabilities of a Brownian motion, and one small centered step

Let `K` be a closed set of real numbers and `T` a set of times. The exit probability
`BrownianReal.exitProb K T m` is the probability that a Brownian motion started at `m` is outside
`K` at some time of `T`. As a function of `m` it is not smooth in general: for `T = {0}`, it is `0`
on `K` and `1` outside `K`. We average it over the starting points near `m` with a smooth weight
`ρ`, a `ContDiffBump`. The smoothed exit probability is a smooth function of `m`, with derivatives
bounded uniformly over the closed sets `K` and over `T`, and it is between the bounds of the exit
probability over the points at a distance less than `ρ.rOut` of `m`.

It has the Markov property at a fixed time: its mean at `m + y`, for a centered Gaussian `y` of
variance `s`, is its value at `m` for the times `s + u`, `u ∈ T`. Lindeberg's replacement of one
increment then gives the main result. When `y` has another centered law of variance `s`, carried by
`[-c, c]`, the same equality holds up to an error `C c s`, where the constant `C` depends on the
weight `ρ` only. We also state this step conditionally on a σ-algebra.

## Main definitions

* `ProbabilityTheory.BrownianReal.smoothExitProb ρ K T m`: the average of the exit probability over
  the starting points near `m`.
* `ProbabilityTheory.BrownianReal.smoothStepConst ρ`: the constant `C`, half the integral of the
  absolute value of the third derivative of the normalized weight.

## Main statements

* `ProbabilityTheory.BrownianReal.contDiff_smoothExitProb` and
  `ProbabilityTheory.BrownianReal.abs_iteratedDeriv_smoothExitProb_le`: for a closed set `K`, the
  smoothed exit probability is smooth, and its derivatives are bounded.
* `ProbabilityTheory.BrownianReal.integral_smoothExitProb_add`: the Markov property at a fixed time,
  for a closed set `K`.
* `ProbabilityTheory.BrownianReal.abs_integral_smoothExitProb_add_sub_le`: one step with a centered
  law carried by `[-c, c]`, for a closed set `K`.
* `ProbabilityTheory.BrownianReal.abs_condExp_smoothExitProb_add_sub_le`: the same step given a
  σ-algebra `m`, from a starting point and for times `u ≤ R` that are measurable for `m`, under a
  finite measure.

## Implementation notes

The definition, its regularity and the Markov property are adapted from
`EValuesResearch/ForLMLExplore/Probability/BrownianMotion/SmoothExitProbability.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which has them for the intervals `[-a, a]` and a
given Brownian motion. The error of one step is `C c³` there, for a variance at most `c²`. The error
`C c s` is proportional to the variance `s`, so that the errors of the steps of a martingale can be
added whatever the number of steps.
-/

public section

open ContinuousLinearMap MeasureTheory Metric Set TauCeti
open scoped Convolution NNReal

namespace ProbabilityTheory

namespace BrownianReal

variable {ρ : ContDiffBump (0 : ℝ)} {K K' : Set ℝ} {T T' : Set ℝ≥0} {m a : ℝ}

/-- The average of the exit probability over the starting points near `m`, with the smooth
weight `ρ`: the value at `m` of the convolution of `ρ`, normalized to have the integral `1`, and
the exit probability. -/
noncomputable def smoothExitProb (ρ : ContDiffBump (0 : ℝ)) (K : Set ℝ) (T : Set ℝ≥0) : ℝ → ℝ :=
  ρ.normed volume ⋆[lsmul ℝ ℝ, volume] exitProb K T

/-- The smoothed exit probability is an integral of the exit probability against the normalized
weight `ρ`. -/
lemma smoothExitProb_apply (ρ : ContDiffBump (0 : ℝ)) (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) :
    smoothExitProb ρ K T m = ∫ y, ρ.normed volume y * exitProb K T (m - y) := by
  simp [smoothExitProb, convolution_def]

/-- The smoothed exit probability for an empty set of times is `0`. -/
@[simp]
lemma smoothExitProb_empty (ρ : ContDiffBump (0 : ℝ)) (K : Set ℝ) (m : ℝ) :
    smoothExitProb ρ K ∅ m = 0 := by
  simp [smoothExitProb_apply]

/-- The smoothed probability of leaving the whole line is `0`. -/
@[simp]
lemma smoothExitProb_univ (ρ : ContDiffBump (0 : ℝ)) (T : Set ℝ≥0) (m : ℝ) :
    smoothExitProb ρ univ T m = 0 := by
  simp [smoothExitProb_apply]

/-- The smoothed exit probability is nonnegative. -/
lemma smoothExitProb_nonneg (ρ : ContDiffBump (0 : ℝ)) (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) :
    0 ≤ smoothExitProb ρ K T m := by
  rw [smoothExitProb_apply]
  exact integral_nonneg fun y ↦ mul_nonneg (ρ.nonneg_normed y) (exitProb_nonneg K T _)

/-- The norm of the smoothed exit probability is at most `1`. -/
lemma norm_smoothExitProb_le_one (ρ : ContDiffBump (0 : ℝ)) (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) :
    ‖smoothExitProb ρ K T m‖ ≤ 1 :=
  ρ.norm_normed_convolution_le (ae_of_all _ (norm_exitProb_le_one K T)) m

/-- The smoothed exit probability is at most `1`. -/
lemma smoothExitProb_le_one (ρ : ContDiffBump (0 : ℝ)) (K : Set ℝ) (T : Set ℝ≥0) (m : ℝ) :
    smoothExitProb ρ K T m ≤ 1 :=
  (Real.le_norm_self _).trans (norm_smoothExitProb_le_one ρ K T m)

/-! ### Regularity -/

private lemma convolutionExists_exitProb (ρ : ContDiffBump (0 : ℝ)) (hK : IsClosed K)
    (T : Set ℝ≥0) :
    ConvolutionExists (ρ.normed volume) (exitProb K T) (lsmul ℝ ℝ) volume :=
  ρ.hasCompactSupport_normed.convolutionExists_left _ ρ.continuous_normed
    (locallyIntegrable_exitProb hK T)

private lemma integrable_normed_mul_exitProb (ρ : ContDiffBump (0 : ℝ)) (hK : IsClosed K)
    (T : Set ℝ≥0) (m : ℝ) :
    Integrable fun y ↦ ρ.normed volume y * exitProb K T (m - y) := by
  simpa using (convolutionExists_exitProb ρ hK T m).integrable

/-- The smoothed exit probability of a closed set is a smooth function of the starting point. -/
lemma contDiff_smoothExitProb (hK : IsClosed K) (T : Set ℝ≥0) {n : ℕ∞} :
    ContDiff ℝ n (smoothExitProb ρ K T) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
    (locallyIntegrable_exitProb hK T)

/-- The smoothed exit probability of a closed set is a continuous function of the starting point. -/
@[fun_prop]
lemma continuous_smoothExitProb (hK : IsClosed K) (T : Set ℝ≥0) :
    Continuous (smoothExitProb ρ K T) :=
  (contDiff_smoothExitProb hK T (n := 0)).continuous

/-- The `n`-th derivative of the smoothed exit probability of a closed set is at most the integral
of the absolute value of the `n`-th derivative of the normalized weight `ρ`. -/
lemma abs_iteratedDeriv_smoothExitProb_le (hK : IsClosed K) (T : Set ℝ≥0) (n : ℕ) (m : ℝ) :
    |iteratedDeriv n (smoothExitProb ρ K T) m| ≤ ∫ y, |iteratedDeriv n (ρ.normed volume) y| := by
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, smoothExitProb] using
    ρ.hasCompactSupport_normed.norm_iteratedFDeriv_convolution_left_le
      (ρ.contDiff_normed (n := n)) le_rfl (locallyIntegrable_exitProb hK T)
      (norm_exitProb_le_one K T) m

/-- The smoothed exit probability of a closed set at the times `u ≤ t` is a measurable function of
the pair of `t` and of the starting point. -/
lemma measurable_smoothExitProb_Iic (hK : IsClosed K) :
    Measurable fun p : ℝ≥0 × ℝ ↦ smoothExitProb ρ K (Iic p.1) p.2 := by
  simp only [smoothExitProb_apply]
  have h : Measurable fun q : (ℝ≥0 × ℝ) × ℝ ↦
      ρ.normed volume q.2 * exitProb K (Iic q.1.1) (q.1.2 - q.2) :=
    (ρ.continuous_normed.measurable.comp measurable_snd).mul
      ((measurable_exitProb_Iic hK).comp (by fun_prop :
        Measurable fun q : (ℝ≥0 × ℝ) × ℝ ↦ (q.1.1, q.1.2 - q.2)))
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-! ### Comparison with the exit probability at the points near `m` -/

/-- The smoothed exit probability is antitone in the set to leave and monotone in the set of times,
when the smaller set to leave is closed. -/
@[gcongr]
lemma smoothExitProb_mono (hK' : IsClosed K') (hK : K' ⊆ K) (hT : T ⊆ T') (m : ℝ) :
    smoothExitProb ρ K T m ≤ smoothExitProb ρ K' T' m := by
  rw [smoothExitProb_apply, smoothExitProb_apply]
  refine integral_mono_of_nonneg
    (.of_forall fun y ↦ mul_nonneg (ρ.nonneg_normed y) (exitProb_nonneg K T _))
    (integrable_normed_mul_exitProb ρ hK' T' m) (.of_forall fun y ↦ ?_)
  exact mul_le_mul_of_nonneg_left (exitProb_mono hK hT _) (ρ.nonneg_normed y)

/-- The smoothed exit probability of a closed set at the times of a union is at most the sum of the
smoothed exit probabilities. -/
lemma smoothExitProb_union_le (hK : IsClosed K) (T T' : Set ℝ≥0) (m : ℝ) :
    smoothExitProb ρ K (T ∪ T') m ≤ smoothExitProb ρ K T m + smoothExitProb ρ K T' m := by
  have h1 := integrable_normed_mul_exitProb ρ hK T m
  have h2 := integrable_normed_mul_exitProb ρ hK T' m
  simp only [smoothExitProb_apply]
  rw [← integral_add h1 h2]
  refine integral_mono (integrable_normed_mul_exitProb ρ hK _ m) (h1.add h2) fun y ↦ ?_
  simp only [← mul_add]
  exact mul_le_mul_of_nonneg_left (exitProb_union_le K T T' _) (ρ.nonneg_normed y)

/-- An upper bound of the exit probability of a closed set at the starting points near `m` is an
upper bound of the smoothed exit probability at `m`. -/
lemma smoothExitProb_le (hK : IsClosed K) (h : ∀ z ∈ ball m ρ.rOut, exitProb K T z ≤ a) :
    smoothExitProb ρ K T m ≤ a :=
  convolution_lsmul_le_of_forall_le ρ.support_normed_eq.subset ρ.nonneg_normed ρ.integral_normed
    (convolutionExists_exitProb ρ hK T m) h

/-- A lower bound of the exit probability of a closed set at the starting points near `m` is a
lower bound of the smoothed exit probability at `m`. -/
lemma le_smoothExitProb (hK : IsClosed K) (h : ∀ z ∈ ball m ρ.rOut, a ≤ exitProb K T z) :
    a ≤ smoothExitProb ρ K T m :=
  le_convolution_lsmul_of_forall_le ρ.support_normed_eq.subset ρ.nonneg_normed ρ.integral_normed
    (convolutionExists_exitProb ρ hK T m) h

/-- Let `K` be a closed set that contains the interval of radius `2 ρ.rOut` around `m`. The smoothed
exit probability at `m` for the times `u ≤ s` is at most `3 s² / ρ.rOut⁴`. -/
lemma smoothExitProb_Iic_le (hK : IsClosed K) (h : closedBall m (2 * ρ.rOut) ⊆ K) (s : ℝ≥0) :
    smoothExitProb ρ K (Iic s) m ≤ 3 * s ^ 2 / ρ.rOut ^ 4 := by
  refine smoothExitProb_le hK fun z hz ↦
    exitProb_Iic_le_of_closedBall_subset ρ.rOut_pos (.trans ?_ h) s
  exact closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])

/-- Let `K` be a closed set that contains the interval of radius `2 ρ.rOut` around `m`. The smoothed
exit probability at `m` for the times `u ≤ s + r` is at most the one for the times `s + u`, `u ≤ r`,
plus `3 s² / ρ.rOut⁴`. -/
lemma smoothExitProb_Iic_add_le (hK : IsClosed K) (h : closedBall m (2 * ρ.rOut) ⊆ K) (s r : ℝ≥0) :
    smoothExitProb ρ K (Iic (s + r)) m ≤
      smoothExitProb ρ K ((s + ·) '' Iic r) m + 3 * s ^ 2 / ρ.rOut ^ 4 := by
  have hsub : Iic (s + r) ⊆ (s + ·) '' Iic r ∪ Iic s := by
    intro u hu
    rcases le_total u s with hus | hus
    · exact .inr hus
    · exact .inl ⟨u - s, mem_Iic.2 (tsub_le_iff_left.2 (mem_Iic.1 hu)), add_tsub_cancel_of_le hus⟩
  calc smoothExitProb ρ K (Iic (s + r)) m
      ≤ smoothExitProb ρ K ((s + ·) '' Iic r ∪ Iic s) m :=
        smoothExitProb_mono hK subset_rfl hsub m
    _ ≤ smoothExitProb ρ K ((s + ·) '' Iic r) m + smoothExitProb ρ K (Iic s) m :=
        smoothExitProb_union_le hK _ _ m
    _ ≤ _ := by
        gcongr
        exact smoothExitProb_Iic_le hK h s

/-! ### One step -/

/-- **Markov property of the smoothed exit probability.** For a closed set `K`, the mean of the
smoothed exit probability at the points `m + y`, for `y` of law `N(0, s)`, is the smoothed exit
probability at `m` for the times `s + u`, `u ∈ T`. -/
lemma integral_smoothExitProb_add (hK : IsClosed K) (T : Set ℝ≥0) (s : ℝ≥0) (m : ℝ) :
    ∫ y, smoothExitProb ρ K T (m + y) ∂gaussianReal 0 s =
      smoothExitProb ρ K ((s + ·) '' T) m := by
  simp only [smoothExitProb_apply, ← integral_exitProb_add hK, ← integral_const_mul]
  rw [integral_integral_swap]
  · simp only [add_sub_right_comm]
  · exact ((ρ.integrable_normed (μ := volume)).comp_snd _).mul_bdd (c := 1)
      ((measurable_exitProb hK T).comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun p ↦ norm_exitProb_le_one K T _)

/-- The constant of the error of one step for the exit probability smoothed with the weight `ρ`:
half the integral of the absolute value of the third derivative of the normalized weight. -/
noncomputable def smoothStepConst (ρ : ContDiffBump (0 : ℝ)) : ℝ :=
  (∫ y, |iteratedDeriv 3 (ρ.normed volume) y|) / 2

/-- The constant `smoothStepConst ρ` is half the integral of the absolute value of the third
derivative of the normalized weight `ρ`. -/
lemma smoothStepConst_def (ρ : ContDiffBump (0 : ℝ)) :
    smoothStepConst ρ = (∫ y, |iteratedDeriv 3 (ρ.normed volume) y|) / 2 := (rfl)

/-- The constant `smoothStepConst ρ` is nonnegative. -/
lemma smoothStepConst_nonneg (ρ : ContDiffBump (0 : ℝ)) : 0 ≤ smoothStepConst ρ :=
  div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_two

/-- **One small centered step.** Let `K` be a closed set and `ν` a probability measure carried by
`[-c, c]`, of mean `0` and of variance `s`. The mean of the smoothed exit probability at `m + y`,
for `y` of law `ν`, is the smoothed exit probability at `m` for the times `s + u`, `u ∈ T`, up to an
error `C c s`, where the constant `C = smoothStepConst ρ` only depends on the weight `ρ`. -/
theorem abs_integral_smoothExitProb_add_sub_le (ρ : ContDiffBump (0 : ℝ)) (hK : IsClosed K)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ} {s : ℝ≥0} (hc : ∀ᵐ y ∂ν, |y| ≤ c)
    (h1 : ∫ y, y ∂ν = 0) (h2 : ∫ y, y ^ 2 ∂ν = s) (T : Set ℝ≥0) (m : ℝ) :
    |∫ y, smoothExitProb ρ K T (m + y) ∂ν - smoothExitProb ρ K ((s + ·) '' T) m| ≤
      smoothStepConst ρ * (c * s) := by
  set I := ∫ y, |iteratedDeriv 3 (ρ.normed volume) y|
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
  have hc0 : 0 ≤ c := by
    obtain ⟨y, hy⟩ := hc.exists
    exact (abs_nonneg y).trans hy
  have hint (k : ℕ) : Integrable (fun y ↦ |y| ^ k) ν :=
    .of_bound (by fun_prop) (c ^ k) (hc.mono fun y hy ↦ by
      rw [norm_pow, Real.norm_eq_abs, abs_abs]
      gcongr)
  have hν2 : Integrable (fun y ↦ y ^ 2) ν := by simpa only [sq_abs] using hint 2
  have hs : √s ≤ c := by
    refine Real.sqrt_le_iff.2 ⟨hc0, ?_⟩
    rw [← h2]
    refine (integral_mono_ae hν2 (integrable_const (c ^ 2)) (hc.mono fun y hy ↦ ?_)).trans_eq
      (by simp)
    exact sq_le_sq.2 (hy.trans (le_abs_self c))
  -- the third absolute moments of `ν` and of the centered Gaussian law of variance `s`
  have h3 : ∀ᵐ y ∂ν, |y| ^ 3 ≤ c * y ^ 2 := hc.mono fun y hy ↦ by
    rw [← sq_abs, pow_succ']
    gcongr
  have hν3 : ∫ y, |y| ^ 3 ∂ν ≤ c * s := by
    rw [← h2, ← integral_const_mul]
    exact integral_mono_ae (hint 3) (hν2.const_mul c) h3
  have hG3 : ∫ y, |y| ^ 3 ∂gaussianReal 0 s ≤ 2 * (c * s) := by
    have h : √(2 * s / Real.pi) ≤ c := (Real.sqrt_le_sqrt (div_le_of_le_mul₀ Real.pi_pos.le
      s.coe_nonneg (by nlinarith [Real.two_le_pi, s.coe_nonneg]))).trans hs
    rw [TauCeti.Probability.integral_abs_pow_three_gaussianReal]
    nlinarith [mul_le_mul_of_nonneg_left h s.coe_nonneg]
  -- the replacement step of Lindeberg
  have hstep := TauCeti.Probability.abs_integral_sub_integral_le (μ := ν) (ν := gaussianReal 0 s)
    (g := fun y ↦ smoothExitProb ρ K T (m + y)) (r := 2) (M := I)
    ((contDiff_smoothExitProb hK T (n := 3)).comp (contDiff_const.add contDiff_id))
    (fun y ↦ by
      rw [iteratedDeriv_comp_const_add]
      exact abs_iteratedDeriv_smoothExitProb_le hK T 3 (m + y))
    (hint 3)
    ((memLp_id_gaussianReal' (μ := 0) (v := s) 3 (by simp)).integrable_norm_pow (by norm_num))
    fun k hk ↦ by
      interval_cases k <;>
      simp [h1, h2, TauCeti.Probability.integral_sq_gaussianReal]
  rw [integral_smoothExitProb_add hK] at hstep
  calc _ ≤ I / 6 * (∫ y, |y| ^ 3 ∂ν + ∫ y, |y| ^ 3 ∂gaussianReal 0 s) := by
        simpa [Nat.factorial] using hstep
    _ ≤ I / 6 * (c * s + 2 * (c * s)) := by gcongr
    _ = smoothStepConst ρ * (c * s) := by rw [smoothStepConst]; ring

/-- **One small centered step, given a σ-algebra.** Let `K` be a closed set, `P` a finite measure
and `m` a sub-σ-algebra. Let `X` and `R ≥ 0` be `m`-measurable, and let `Y` be almost everywhere
measurable and almost surely in `[-c, c]`, with conditional mean `0` and conditional variance `V`
given `m`. Almost surely, the conditional mean of the smoothed exit probability at `X + Y`, for the
times `u ≤ R`, is the smoothed exit probability at `X` for the times `V + u`, `u ≤ R`, up to an
error `C c V`, with the constant `C = smoothStepConst ρ`. -/
theorem abs_condExp_smoothExitProb_add_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hK : IsClosed K) (hm : m ≤ mΩ)
    {X Y : Ω → ℝ} {R V : Ω → ℝ≥0} {c : ℝ} (hX : Measurable[m] X) (hR : Measurable[m] R)
    (hY : AEMeasurable Y P) (hYc : ∀ᵐ ω ∂P, |Y ω| ≤ c) (hY0 : P[Y | m] =ᵐ[P] 0)
    (hV : ∀ᵐ ω ∂P, (V ω : ℝ) = P[fun ω' ↦ Y ω' ^ 2 | m] ω) :
    ∀ᵐ ω ∂P, |P[fun ω' ↦ smoothExitProb ρ K (Iic (R ω')) (X ω' + Y ω') | m] ω -
        smoothExitProb ρ K ((V ω + ·) '' Iic (R ω)) (X ω)| ≤
      smoothStepConst ρ * (c * V ω) := by
  obtain ⟨κ, hκ, h⟩ := exists_isMarkovKernel_hasCondDistrib_id P hm hY
  -- the conditional laws `κ ω` are centered, carried by `[-c, c]` and of variance `V ω`
  have hc : ∀ᵐ ω ∂P, ∀ᵐ y ∂κ ω, |y| ≤ c :=
    (h.ae_comp_prodMk_iff (p := fun q ↦ |q.2| ≤ c)
      (measurableSet_le measurable_snd.norm measurable_const)).1 hYc
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := by
    refine .of_bound (hY.pow_const 2).aestronglyMeasurable (c ^ 2) (hYc.mono fun ω hω ↦ ?_)
    rw [norm_pow]
    gcongr
    exact hω
  have hY1 : Integrable Y P := .of_bound hY.aestronglyMeasurable c hYc
  have h1 := h.condExp_id_ae_eq_integral hm stronglyMeasurable_id hY1
  have h2 := h.condExp_id_ae_eq_integral hm (f := fun y ↦ y ^ 2) (by fun_prop) hY2
  -- the conditional mean is an integral for `κ ω`
  have hg : Measurable[m.prod inferInstance] fun q : Ω × ℝ ↦
      smoothExitProb ρ K (Iic (R q.1)) (X q.1 + q.2) :=
    (measurable_smoothExitProb_Iic hK).comp
      ((hR.comp measurable_fst).prodMk ((hX.comp measurable_fst).add measurable_snd))
  have h3 := h.condExp_id_comp_ae_eq_integral hm
    (F := fun ω y ↦ smoothExitProb ρ K (Iic (R ω)) (X ω + y)) hg.stronglyMeasurable
    ((h.integrable_comp_prodMk_iff hg.aestronglyMeasurable).2
      (.of_bound hg.aestronglyMeasurable 1 (.of_forall fun q ↦ norm_smoothExitProb_le_one ρ K _ _)))
  filter_upwards [hc, h1, h2, h3, hY0, hV] with ω hc h1 h2 h3 hY0 hV
  simp only [id] at h1 h2
  rw [h3]
  exact abs_integral_smoothExitProb_add_sub_le ρ hK hc (by rw [← h1, hY0, Pi.zero_apply])
    (by rw [← h2, hV]) (Iic (R ω)) (X ω)

end BrownianReal

end ProbabilityTheory
