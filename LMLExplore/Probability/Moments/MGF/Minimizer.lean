/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
import LMLExplore.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Strict convexity and the minimizer of a moment generating function

The moment generating function `t ↦ E[exp (t X)]` of a real random variable `X` that is not almost
surely `0` is strictly convex where it is finite. If it is finite everywhere and `X` takes positive
values and negative values, each with positive probability, then it tends to `∞` on both sides and
has a unique minimizer. The minimizer is `0` when `X` is centered, and otherwise it has the sign
opposite to that of the mean of `X`: the function is above its tangent at `0`, whose slope is
`E[X]`.

The measure can be any measure, also of infinite mass.

## Main statements

* `ProbabilityTheory.strictConvexOn_mgf`: strict convexity on `integrableExpSet X μ`.
* `ProbabilityTheory.strictMonoOn_mgf`: strict monotonicity on `integrableExpSet X μ`, when `X` is
  nonnegative.
* `ProbabilityTheory.tendsto_mgf_atTop`, `ProbabilityTheory.tendsto_mgf_atBot`: the limit `∞` at
  `∞`, when `X` is positive with positive probability, and at `-∞`, when `X` is negative with
  positive probability.
* `ProbabilityTheory.existsUnique_isMinOn_mgf`: existence and uniqueness of the minimizer.
* `ProbabilityTheory.sign_eq_neg_sign_integral_of_isMinOn_mgf`: the sign of the minimizer.

## Implementation notes

The statements generalize facts proved for one measure on `ℝ` in
`EValuesResearch/Results/MixtureMeanEstimator/MixtureLimit.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`.
-/

public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ}

/-- The moment generating function of a random variable that is not almost surely `0` is strictly
convex on the set where it is finite. -/
theorem strictConvexOn_mgf (hX : ¬ X =ᵐ[μ] 0) :
    StrictConvexOn ℝ (integrableExpSet X μ) (mgf X μ) := by
  refine ⟨convex_integrableExpSet, fun s hs t ht hst a b ha hb hab ↦ ?_⟩
  have hint : Integrable (fun ω ↦ a * exp (s * X ω) + b * exp (t * X ω)) μ :=
    (Integrable.const_mul hs a).add (Integrable.const_mul ht b)
  have hint' : Integrable (fun ω ↦ exp ((a * s + b * t) * X ω)) μ :=
    convex_integrableExpSet hs ht ha.le hb.le hab
  -- the exponential function is strictly convex
  have hlt (ω : Ω) (hω : X ω ≠ 0) :
      exp ((a * s + b * t) * X ω) < a * exp (s * X ω) + b * exp (t * X ω) := by
    have h := strictConvexOn_exp.2 (mem_univ (s * X ω)) (mem_univ (t * X ω))
      (fun h ↦ hst (mul_right_cancel₀ hω h)) ha hb hab
    simpa only [smul_eq_mul, add_mul, mul_assoc] using h
  have hle (ω : Ω) : exp ((a * s + b * t) * X ω) ≤ a * exp (s * X ω) + b * exp (t * X ω) := by
    by_cases hω : X ω = 0
    · simp [hω, hab]
    · exact (hlt ω hω).le
  simp only [smul_eq_mul, mgf]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (Integrable.const_mul hs a) (Integrable.const_mul ht b)]
  refine (integral_mono hint' hint hle).lt_of_ne fun h ↦ hX ?_
  filter_upwards [(integral_eq_iff_of_ae_le hint' hint (ae_of_all _ hle)).1 h] with ω hω
  by_contra h0
  exact (hlt ω h0).ne hω

/-- The moment generating function of a nonnegative random variable that is not almost surely `0` is
strictly increasing on the set where it is finite. -/
theorem strictMonoOn_mgf (hX : 0 ≤ᵐ[μ] X) (hX0 : ¬ X =ᵐ[μ] 0) :
    StrictMonoOn (mgf X μ) (integrableExpSet X μ) := by
  intro s hs t ht hst
  have hle : (fun ω ↦ exp (s * X ω)) ≤ᵐ[μ] fun ω ↦ exp (t * X ω) := by
    filter_upwards [hX] with ω hω
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_right hst.le hω)
  refine (integral_mono_ae hs ht hle).lt_of_ne fun h ↦ hX0 ?_
  filter_upwards [(integral_eq_iff_of_ae_le hs ht hle).1 h] with ω hω
  by_contra h0
  exact hst.ne (mul_right_cancel₀ h0 (exp_injective hω))

/-- If a random variable has a finite moment generating function at all large `t` and is positive
with positive probability, then its moment generating function tends to `∞` at `∞`. -/
theorem tendsto_mgf_atTop (h : ∀ᶠ t in atTop, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hX : μ {ω | 0 < X ω} ≠ 0) : Tendsto (mgf X μ) atTop atTop := by
  -- `X` is at least some `ε > 0` with positive probability
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ {ω | 1 / ((n : ℝ) + 1) ≤ X ω} ≠ 0 := by
    by_contra! h0
    refine hX (measure_mono_null (fun ω (hω : 0 < X ω) ↦ ?_) (measure_iUnion_null h0))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hω
    exact mem_iUnion.2 ⟨n, hn.le⟩
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨t₀, ht₀, ht₀pos⟩ := (h.and (eventually_gt_atTop 0)).exists
  have hset (t : ℝ) (ht : 0 < t) : {ω | exp (t * ε) ≤ exp (t * X ω)} = {ω | ε ≤ X ω} := by
    ext ω
    simp [ht]
  have hfin : μ {ω | ε ≤ X ω} ≠ ⊤ := by
    rw [← hset t₀ ht₀pos]
    exact (ht₀.measure_ge_lt_top (exp_pos _)).ne
  have hpos : 0 < μ.real {ω | ε ≤ X ω} := ENNReal.toReal_pos hn hfin
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hε)).atTop_mul_const hpos)
  filter_upwards [h, eventually_gt_atTop 0] with t ht ht0
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ (exp_pos (t * X ω)).le) ht
    (exp (t * ε))
  rwa [hset t ht0] at h1

/-- If a random variable has a finite moment generating function at all `t` close enough to `-∞` and
is negative with positive probability, then its moment generating function tends to `∞` at `-∞`. -/
theorem tendsto_mgf_atBot (h : ∀ᶠ t in atBot, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hX : μ {ω | X ω < 0} ≠ 0) : Tendsto (mgf X μ) atBot atTop := by
  have h1 : Tendsto (mgf (-X) μ) atTop atTop := by
    refine tendsto_mgf_atTop ?_ (by simpa using hX)
    filter_upwards [tendsto_neg_atTop_atBot.eventually h] with t ht
    simpa using ht
  refine (h1.comp tendsto_neg_atBot_atTop).congr fun t ↦ ?_
  rw [Function.comp_apply, mgf_neg, neg_neg]

/-- **The minimizer of a moment generating function.** If the moment generating function of a random
variable is finite everywhere, and the variable is positive with positive probability and negative
with positive probability, then the moment generating function has a unique minimizer. -/
theorem existsUnique_isMinOn_mgf (h : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hpos : μ {ω | 0 < X ω} ≠ 0) (hneg : μ {ω | X ω < 0} ≠ 0) :
    ∃! t, IsMinOn (mgf X μ) univ t := by
  have hX : ¬ X =ᵐ[μ] 0 := fun h0 ↦ hpos <| measure_mono_null
    (fun ω (hω : 0 < X ω) ↦ hω.ne') h0
  have hconv : StrictConvexOn ℝ univ (mgf X μ) := by
    simpa only [show integrableExpSet X μ = univ from eq_univ_of_forall h] using
      strictConvexOn_mgf hX
  have hlim : Tendsto (mgf X μ) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    exact ⟨tendsto_mgf_atBot (.of_forall h) hneg, tendsto_mgf_atTop (.of_forall h) hpos⟩
  obtain ⟨t, ht⟩ := (continuous_mgf h).exists_forall_le hlim
  exact ⟨t, fun s _ ↦ ht s, fun s hs ↦
    hconv.eq_of_isMinOn hs (fun u _ ↦ ht u) (mem_univ s) (mem_univ t)⟩

/-- **The sign of the minimizer of a moment generating function.** Let the moment generating
function of `X` be finite everywhere, for a variable `X` that is not almost surely `0`. A minimizer
of the function has the sign opposite to that of the integral of `X`. -/
theorem sign_eq_neg_sign_integral_of_isMinOn_mgf (h : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hX : ¬ X =ᵐ[μ] 0) (ht : IsMinOn (mgf X μ) univ t) :
    SignType.sign t = -SignType.sign (∫ ω, X ω ∂μ) := by
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [LMLExplore.interior_integrableExpSet_eq_univ h]
    exact mem_univ 0
  have hXi : Integrable X μ := integrable_of_mem_interior_integrableExpSet h0
  -- the function is above its tangent at `0`
  have htan (s : ℝ) : mgf X μ 0 + s * ∫ ω, X ω ∂μ ≤ mgf X μ s := by
    rw [mgf, mgf, ← integral_const_mul, ← integral_add (h 0) (hXi.const_mul s)]
    refine integral_mono ((h 0).add (hXi.const_mul s)) (h s) fun ω ↦ ?_
    have := add_one_le_exp (s * X ω)
    simp only [zero_mul, exp_zero]
    linarith
  have hle : t * ∫ ω, X ω ∂μ ≤ 0 := by
    have h1 : mgf X μ t ≤ mgf X μ 0 := ht (mem_univ (0 : ℝ))
    linarith [htan t]
  have hzero : t = 0 ↔ ∫ ω, X ω ∂μ = 0 := by
    constructor
    · rintro rfl
      rw [← deriv_mgf_zero h0]
      exact (ht.isLocalMin univ_mem).deriv_eq_zero
    · intro hm
      have hmin : IsMinOn (mgf X μ) univ 0 := fun s _ ↦ by simpa [hm] using htan s
      have hconv := strictConvexOn_mgf hX
      rw [show integrableExpSet X μ = univ from eq_univ_of_forall h] at hconv
      exact hconv.eq_of_isMinOn ht hmin (mem_univ _) (mem_univ _)
  rcases lt_trichotomy (∫ ω, X ω ∂μ) 0 with hm | hm | hm
  · have ht0 : 0 < t := (nonneg_of_mul_nonpos_left hle hm).lt_of_ne fun h ↦
      hm.ne (hzero.1 h.symm)
    simp [sign_pos ht0, sign_neg hm]
  · simp [hzero.2 hm, hm]
  · have ht0 : t < 0 := (nonpos_of_mul_nonpos_left hle hm).lt_of_ne fun h ↦ hm.ne' (hzero.1 h)
    simp [sign_neg ht0, sign_pos hm]

end ProbabilityTheory
