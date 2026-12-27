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
import LMLExplore.MeasureTheory.Measure.MeasureSpaceDef
import LMLExplore.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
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

* `ProbabilityTheory.strictConvexOn_mgf`: strict convexity on `integrableExpSet X μ`;
  `ProbabilityTheory.strictConvexOn_univ_mgf`: on `ℝ`, when the function is finite everywhere.
* `ProbabilityTheory.strictMonoOn_mgf`: strict monotonicity on `integrableExpSet X μ`, when `X` is
  nonnegative.
* `ProbabilityTheory.tendsto_mgf_atTop`, `ProbabilityTheory.tendsto_mgf_atBot`: the limit `∞` at
  `∞`, when `X` is positive with positive probability, and at `-∞`, when `X` is negative with
  positive probability; `ProbabilityTheory.tendsto_mgf_cocompact`: both limits together.
* `ProbabilityTheory.mgf_zero_add_mul_integral_le_mgf`: the function is above its tangent at `0`.
* `ProbabilityTheory.existsUnique_isMinOn_mgf`: existence and uniqueness of the minimizer.
* `ProbabilityTheory.sign_eq_neg_sign_integral_of_isMinOn_mgf`: the sign of the minimizer, when the
  function is finite in a neighborhood of `0`.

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

/-- If the moment generating function of a random variable that is not almost surely `0` is finite
everywhere, then it is strictly convex on `ℝ`. -/
theorem strictConvexOn_univ_mgf (h : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hX : ¬ X =ᵐ[μ] 0) : StrictConvexOn ℝ univ (mgf X μ) :=
  (strictConvexOn_mgf hX).subset (fun t _ ↦ h t) convex_univ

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
  obtain ⟨ε, hε, hn⟩ := exists_gt_measure_setOf_le_ne_zero hX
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

/-- If the moment generating function of a random variable is finite everywhere, and the variable is
positive with positive probability and negative with positive probability, then the moment
generating function tends to `∞` at `±∞`. -/
theorem tendsto_mgf_cocompact (h : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hpos : μ {ω | 0 < X ω} ≠ 0) (hneg : μ {ω | X ω < 0} ≠ 0) :
    Tendsto (mgf X μ) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  exact ⟨tendsto_mgf_atBot (.of_forall h) hneg, tendsto_mgf_atTop (.of_forall h) hpos⟩

/-- The moment generating function of an integrable random variable `X` is above its tangent at `0`,
the line of slope `∫ X ∂μ`, at every point where it is finite. -/
theorem mgf_zero_add_mul_integral_le_mgf (hX : Integrable X μ) (ht : t ∈ integrableExpSet X μ) :
    mgf X μ 0 + t * ∫ ω, X ω ∂μ ≤ mgf X μ t := by
  have hle (ω : Ω) : 1 + t * X ω ≤ exp (t * X ω) := by linarith [add_one_le_exp (t * X ω)]
  by_cases h0 : Integrable (fun ω ↦ exp (0 * X ω)) μ
  · rw [mgf, mgf, ← integral_const_mul, ← integral_add h0 (hX.const_mul t)]
    exact integral_mono (h0.add (hX.const_mul t)) ht fun ω ↦ by simpa using hle ω
  · -- the measure is infinite, and `mgf X μ 0` is `0` by convention
    rw [mgf, integral_undef h0, zero_add, ← integral_const_mul]
    exact integral_mono (hX.const_mul t) ht fun ω ↦ by linarith [hle ω]

/-- **The minimizer of a moment generating function.** If the moment generating function of a random
variable is finite everywhere, and the variable is positive with positive probability and negative
with positive probability, then the moment generating function has a unique minimizer. -/
theorem existsUnique_isMinOn_mgf (h : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hpos : μ {ω | 0 < X ω} ≠ 0) (hneg : μ {ω | X ω < 0} ≠ 0) :
    ∃! t, IsMinOn (mgf X μ) univ t := by
  have hX : ¬ X =ᵐ[μ] 0 := fun h0 ↦ hpos <| measure_mono_null
    (fun ω (hω : 0 < X ω) ↦ hω.ne') h0
  obtain ⟨t, ht⟩ := (continuous_mgf h).exists_forall_le (tendsto_mgf_cocompact h hpos hneg)
  exact ⟨t, fun s _ ↦ ht s, fun s hs ↦
    (strictConvexOn_univ_mgf h hX).eq_of_isMinOn hs (fun u _ ↦ ht u) (mem_univ s) (mem_univ t)⟩

/-- **The sign of the minimizer of a moment generating function.** Let the moment generating
function of `X` be finite in a neighborhood of `0`, for a variable `X` that is not almost surely
`0`. A minimizer of the function on the set where it is finite has the sign opposite to that of the
integral of `X`. -/
theorem sign_eq_neg_sign_integral_of_isMinOn_mgf (h0 : 0 ∈ interior (integrableExpSet X μ))
    (hX : ¬ X =ᵐ[μ] 0) (htS : t ∈ integrableExpSet X μ)
    (ht : IsMinOn (mgf X μ) (integrableExpSet X μ) t) :
    SignType.sign t = -SignType.sign (∫ ω, X ω ∂μ) := by
  have h0S : 0 ∈ integrableExpSet X μ := interior_subset h0
  have hXi : Integrable X μ := integrable_of_mem_interior_integrableExpSet h0
  have hle : t * ∫ ω, X ω ∂μ ≤ 0 := by
    have h1 : mgf X μ t ≤ mgf X μ 0 := ht h0S
    linarith [mgf_zero_add_mul_integral_le_mgf hXi htS]
  have hzero : t = 0 ↔ ∫ ω, X ω ∂μ = 0 := by
    constructor
    · rintro rfl
      rw [← deriv_mgf_zero h0]
      exact (ht.isLocalMin (mem_interior_iff_mem_nhds.1 h0)).deriv_eq_zero
    · intro hm
      have hmin : IsMinOn (mgf X μ) (integrableExpSet X μ) 0 := fun s hs ↦ by
        simpa [hm] using mgf_zero_add_mul_integral_le_mgf hXi hs
      exact (strictConvexOn_mgf hX).eq_of_isMinOn ht hmin htS h0S
  rcases lt_trichotomy (∫ ω, X ω ∂μ) 0 with hm | hm | hm
  · have ht0 : 0 < t := (nonneg_of_mul_nonpos_left hle hm).lt_of_ne fun h ↦
      hm.ne (hzero.1 h.symm)
    simp [sign_pos ht0, sign_neg hm]
  · simp [hzero.2 hm, hm]
  · have ht0 : t < 0 := (nonpos_of_mul_nonpos_left hle hm).lt_of_ne fun h ↦ hm.ne' (hzero.1 h)
    simp [sign_neg ht0, sign_pos hm]

end ProbabilityTheory
