/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Tilted
import LMLExplore.MeasureTheory.Measure.Real
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Exponential tilts and the cumulant generating function

Tilting a measure `μ` by `t * X` shifts the moment and cumulant generating functions of `X`:
under `μ.tilted (t * X ·)`, the moment generating function of `X` is
`s ↦ mgf X μ (t + s) / mgf X μ t` and its cumulant generating function is
`s ↦ cgf X μ (t + s) - cgf X μ t` (Tau Ceti's `TauCeti.mgf_tilted_mul` and
`TauCeti.cgf_tilted_mul`). Mathlib's `variance_tilted_mul` identifies the second derivative of the
cumulant generating function at `t` with the variance of `X` under this tilt, which shows that the
derivative of the cumulant generating function is monotone on the interior of
`integrableExpSet X μ`, and strictly increasing there as soon as `X` is not almost surely
constant. For a measure on `ℝ` and `X = id`, that derivative is the mean of the exponential tilts,
so the tilts of a probability measure which is not a Dirac mass by parameters in that interior
have pairwise distinct means.

Comparing a measure with its tilts also bounds probabilities from below. Under the tilt by
`t * X`, the event that `X` is near its mean `deriv (cgf X μ) t` has probability close to `1` by
Chebyshev's inequality, and the density of the tilt is bounded on that event. This change of
measure proves the lower bound of Cramér's theorem.

## Main statements

* `ProbabilityTheory.iteratedDeriv_two_cgf_pos`: if `X` is not almost surely constant, the second
  derivative of `cgf X μ` is positive on the interior of `integrableExpSet X μ`.
* `ProbabilityTheory.hasStrictDerivAt_deriv_cgf`: on the interior of `integrableExpSet X μ`,
  the derivative of `deriv (cgf X μ)` is `iteratedDeriv 2 (cgf X μ)`, and
  `ProbabilityTheory.continuousOn_iteratedDeriv_two_cgf`: this second derivative is continuous
  there.
* `ProbabilityTheory.hasDerivAt_cgf_sub_cgf_sub`: for `Λ = cgf X μ`, the derivative of the gap
  `t ↦ Λ(s) - Λ(t) - Λ'(t) (s - t)` at `s` between `Λ` and its tangent at `t`, and
  `ProbabilityTheory.mul_sq_div_two_le_cgf_sub`: this gap is at least `v (s - t)² / 2` if
  `t ≤ s` and `Λ'' ≥ v` on `[t, s]`.
* `ProbabilityTheory.variance_le_variance_of_mgf_le`: if `mgf X μ ≤ mgf Y μ'` near `0`, for two
  probability measures and finite exponential moments around `0`, then
  `Var[X; μ] ≤ Var[Y; μ']`.
* `ProbabilityTheory.monotoneOn_deriv_cgf`: `deriv (cgf X μ)` is monotone on the interior of
  `integrableExpSet X μ`.
* `ProbabilityTheory.strictMonoOn_deriv_cgf`: if `X` is not almost surely constant,
  `deriv (cgf X μ)` is strictly increasing on the interior of `integrableExpSet X μ`.
* `ProbabilityTheory.iteratedDeriv_two_cgf_id_pos`, `ProbabilityTheory.strictMonoOn_deriv_cgf_id`:
  the versions for a probability measure on `ℝ` which is not a Dirac mass.
* `ProbabilityTheory.tilted_mul_eq_withDensity_of_mgf_eq_exp`: if `mgf X μ t = exp c`, the tilt
  `μ.tilted (t * X ·)` has density `exp (t X - c)` with respect to `μ`.
* `ProbabilityTheory.isProbabilityMeasure_tilted_mul_of_mgf_pos`: if `mgf X μ t` is positive, the
  tilt `μ.tilted (t * X ·)` is a probability measure.
* `ProbabilityTheory.tilted_mul_apply_mem_Icc`: if `a ≤ t X ≤ b` on `A`, then
  `μ.tilted (t * X ·) A` lies between `exp (a - cgf X μ t) μ(A)` and `exp (b - cgf X μ t) μ(A)`.
* `ProbabilityTheory.exp_mul_le_measureReal_abs_sub_deriv_cgf_le`: for `t` in the interior of
  `integrableExpSet X μ`, `Λ = cgf X μ` and `c > 0`,
  `exp (-(t Λ'(t) - Λ(t) + |t| c)) (1 - Λ''(t) / c²) ≤ μ(|X - Λ'(t)| ≤ c)`.
-/

public section

open MeasureTheory Real Set Filter Topology

open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω}
  {X : Ω → ℝ} {t s : ℝ}

/-- If `X` is not almost surely constant, the second derivative of its cumulant generating
function is positive on the interior of `integrableExpSet X μ`: it is the variance of `X` under
the tilted measure `μ.tilted (t * X ·)`, which has the same null sets as `μ`. -/
lemma iteratedDeriv_two_cgf_pos (hX : ∀ c, ¬ X =ᵐ[μ] fun _ ↦ c)
    (ht : t ∈ interior (integrableExpSet X μ)) :
    0 < iteratedDeriv 2 (cgf X μ) t := by
  rw [← variance_tilted_mul ht]
  refine (variance_nonneg _ _).lt_of_ne' fun h ↦ hX (μ.tilted (t * X ·))[X] ?_
  exact (absolutelyContinuous_tilted (interior_subset ht)).ae_le
    (ae_eq_integral_of_variance_eq_zero (memLp_tilted_mul ht 2) h)

/-- On the interior of `integrableExpSet X μ`, the derivative of the derivative of the cumulant
generating function is its second iterated derivative, in the strict sense. -/
lemma hasStrictDerivAt_deriv_cgf (ht : t ∈ interior (integrableExpSet X μ)) :
    HasStrictDerivAt (deriv (cgf X μ)) (iteratedDeriv 2 (cgf X μ) t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (analyticOnNhd_cgf.deriv t ht).hasStrictDerivAt

/-- The second derivative of the cumulant generating function is continuous on the interior of
`integrableExpSet X μ`. -/
lemma continuousOn_iteratedDeriv_two_cgf :
    ContinuousOn (iteratedDeriv 2 (cgf X μ)) (interior (integrableExpSet X μ)) := fun t ht ↦ by
  rw [iteratedDeriv_eq_iterate]
  exact ((analyticAt_cgf ht).iterated_deriv 2).continuousAt.continuousWithinAt

/-- For `t` in the interior of `integrableExpSet X μ` and `Λ = cgf X μ`, the gap
`Λ(s) - Λ(t) - Λ'(t) (s - t)` at `s` between `Λ` and its tangent at `t` has the derivative
`-(s - t) Λ''(t)` with respect to `t`. -/
lemma hasDerivAt_cgf_sub_cgf_sub (s : ℝ) (ht : t ∈ interior (integrableExpSet X μ)) :
    HasDerivAt (fun t ↦ cgf X μ s - cgf X μ t - deriv (cgf X μ) t * (s - t))
      (-((s - t) * iteratedDeriv 2 (cgf X μ) t)) t := by
  have h1 := (analyticOnNhd_cgf _ ht).differentiableAt.hasDerivAt
  have h2 := (hasStrictDerivAt_deriv_cgf ht).hasDerivAt
  convert ((hasDerivAt_const t (cgf X μ s)).sub h1).sub
    (h2.mul ((hasDerivAt_const t s).sub (hasDerivAt_id' t))) using 1
  simp only [Pi.sub_apply]
  ring

/-- **A lower bound on the second derivative of the cumulant generating function bounds its distance
to its tangents.** If `[t, s]` is contained in the interior of `integrableExpSet X μ` and the second
derivative of `Λ = cgf X μ` is at least `v` on `[t, s]`, then
`v (s - t)² / 2 ≤ Λ(s) - Λ(t) - Λ'(t) (s - t)`. -/
lemma mul_sq_div_two_le_cgf_sub {v : ℝ} (hts : t ≤ s)
    (hsub : Icc t s ⊆ interior (integrableExpSet X μ))
    (hv : ∀ r ∈ Icc t s, v ≤ iteratedDeriv 2 (cgf X μ) r) :
    v * (s - t) ^ 2 / 2 ≤ cgf X μ s - cgf X μ t - deriv (cgf X μ) t * (s - t) := by
  -- the difference of the two sides is antitone in `t`, and vanishes at `t = s`
  have hderiv (r : ℝ) (hr : r ∈ Icc t s) : HasDerivAt
      (fun r ↦ cgf X μ s - cgf X μ r - deriv (cgf X μ) r * (s - r) - v * (s - r) ^ 2 / 2)
      (-((s - r) * (iteratedDeriv 2 (cgf X μ) r - v))) r := by
    convert (hasDerivAt_cgf_sub_cgf_sub s (hsub hr)).sub
      (((((hasDerivAt_id' r).const_sub s).pow 2).const_mul v).div_const 2) using 1
    push_cast
    ring
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc t s)
    (fun r hr ↦ (hderiv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by
      have hr := interior_subset hr
      rw [(hderiv r hr).deriv, neg_nonpos]
      exact mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 (hv r hr))
  have := hanti (left_mem_Icc.2 hts) (right_mem_Icc.2 hts) hts
  simp only [sub_self, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at this
  linarith

/-- **A domination of moment generating functions near `0` orders the variances.** If two real
random variables, on two probability spaces, have finite exponential moments around `0`, and the
moment generating function of the first is at most that of the second near `0`, then the variance
of the first is at most that of the second. -/
theorem variance_le_variance_of_mgf_le {μ' : Measure Ω'} {Y : Ω' → ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] (hX : 0 ∈ interior (integrableExpSet X μ))
    (hY : 0 ∈ interior (integrableExpSet Y μ')) (h : ∀ᶠ t in 𝓝 0, mgf X μ t ≤ mgf Y μ' t) :
    Var[X; μ] ≤ Var[Y; μ'] := by
  have h_min : IsLocalMin (cgf Y μ' - cgf X μ) 0 := by
    filter_upwards [h, isOpen_interior.mem_nhds hX] with t ht htX
    simpa [cgf] using log_le_log (mgf_pos (interior_subset htX)) ht
  have h_nonneg := TauCeti.deriv_deriv_nonneg_of_isLocalMin
    ((analyticAt_cgf hY).sub (analyticAt_cgf hX)).continuousAt h_min
  have h_deriv : deriv (cgf Y μ' - cgf X μ) =ᶠ[𝓝 0] deriv (cgf Y μ') - deriv (cgf X μ) := by
    filter_upwards [isOpen_interior.mem_nhds hX, isOpen_interior.mem_nhds hY] with t htX htY
    exact deriv_sub (analyticAt_cgf htY).differentiableAt (analyticAt_cgf htX).differentiableAt
  rw [h_deriv.deriv_eq, deriv_sub (hasStrictDerivAt_deriv_cgf hY).hasDerivAt.differentiableAt
    (hasStrictDerivAt_deriv_cgf hX).hasDerivAt.differentiableAt] at h_nonneg
  have h1 := variance_tilted_mul hX
  have h2 := variance_tilted_mul hY
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, zero_mul, tilted_const] at h1 h2
  rw [h1, h2]
  exact sub_nonneg.1 h_nonneg

/-- The derivative of the cumulant generating function is monotone on the interior of
`integrableExpSet X μ`: the cumulant generating function is convex there. -/
lemma monotoneOn_deriv_cgf : MonotoneOn (deriv (cgf X μ)) (interior (integrableExpSet X μ)) := by
  refine monotoneOn_of_deriv_nonneg convex_integrableExpSet.interior
    analyticOnNhd_cgf.deriv.continuousOn
    (analyticOnNhd_cgf.deriv.differentiableOn.mono interior_subset) fun t ht ↦ ?_
  rw [interior_interior] at ht
  rw [(hasStrictDerivAt_deriv_cgf ht).hasDerivAt.deriv, ← variance_tilted_mul ht]
  exact variance_nonneg _ _

/-- If `X` is not almost surely constant, the derivative of its cumulant generating function is
strictly increasing on the interior of `integrableExpSet X μ`. -/
lemma strictMonoOn_deriv_cgf (hX : ∀ c, ¬ X =ᵐ[μ] fun _ ↦ c) :
    StrictMonoOn (deriv (cgf X μ)) (interior (integrableExpSet X μ)) := by
  refine strictMonoOn_of_deriv_pos convex_integrableExpSet.interior
    analyticOnNhd_cgf.deriv.continuousOn fun t ht ↦ ?_
  rw [interior_interior] at ht
  rw [(hasStrictDerivAt_deriv_cgf ht).hasDerivAt.deriv]
  exact iteratedDeriv_two_cgf_pos hX ht

/-- The derivative of the cumulant generating function of a probability measure on `ℝ` which is
not a Dirac mass is strictly increasing on the interior of `integrableExpSet id ρ`. This
derivative is the mean of the exponential tilt `ρ.tilted (t * ·)` (`integral_tilted_mul_self`). -/
lemma strictMonoOn_deriv_cgf_id {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ c, ρ ≠ Measure.dirac c) :
    StrictMonoOn (deriv (cgf id ρ)) (interior (integrableExpSet id ρ)) :=
  strictMonoOn_deriv_cgf fun c h ↦ hρ c <| by simpa using (hasLaw_dirac_of_ae_eq h).map_eq

/-- The second derivative of the cumulant generating function of a probability measure on `ℝ`
which is not a Dirac mass is positive on the interior of `integrableExpSet id ρ`. It is the
variance of the exponential tilt `ρ.tilted (t * ·)` (`variance_tilted_mul`). -/
lemma iteratedDeriv_two_cgf_id_pos {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ c, ρ ≠ Measure.dirac c) (ht : t ∈ interior (integrableExpSet id ρ)) :
    0 < iteratedDeriv 2 (cgf id ρ) t :=
  iteratedDeriv_two_cgf_pos (fun c h ↦ hρ c <| by simpa using (hasLaw_dirac_of_ae_eq h).map_eq) ht

/-! ### The density of an exponential tilt -/

/-- **The density of an exponential tilt.** If the moment generating function of `X` at `t` is
`exp c`, the tilted measure `μ.tilted (t * X ·)` is the measure of density `exp (t X - c)` with
respect to `μ`. -/
lemma tilted_mul_eq_withDensity_of_mgf_eq_exp {c : ℝ} (h : mgf X μ t = exp c) :
    μ.tilted (t * X ·) = μ.withDensity fun ω ↦ ENNReal.ofReal (exp (t * X ω - c)) := by
  ext s hs
  simp_rw [tilted_mul_apply_mgf' hs, withDensity_apply _ hs, h, exp_sub]

/-- An exponential tilt `μ.tilted (t * X ·)` is a probability measure when the moment generating
function of `X` at `t` is positive. -/
lemma isProbabilityMeasure_tilted_mul_of_mgf_pos (h : 0 < mgf X μ t) :
    IsProbabilityMeasure (μ.tilted (t * X ·)) := by
  -- The moment generating function of the zero measure is `0`.
  have : NeZero μ := ⟨by rintro rfl; simp at h⟩
  exact isProbabilityMeasure_tilted (mgf_pos_iff.1 h)

/-! ### Lower bounds on probabilities by exponential tilting -/

/-- **Density bounds for an exponential tilt.** The tilted measure `μ.tilted (t * X ·)` has
density `exp (t X - cgf X μ t)` with respect to `μ`. If `t X` takes values in `[a, b]` on a set
`A`, the tilted measure of `A` therefore lies between `exp (a - cgf X μ t) μ(A)` and
`exp (b - cgf X μ t) μ(A)`. -/
lemma tilted_mul_apply_mem_Icc (ht : Integrable (fun ω ↦ exp (t * X ω)) μ) {A : Set Ω}
    (hA : NullMeasurableSet A μ) {a b : ℝ} (hX : ∀ ω ∈ A, t * X ω ∈ Icc a b) :
    μ.tilted (t * X ·) A ∈ Icc (ENNReal.ofReal (exp (a - cgf X μ t)) * μ A)
      (ENNReal.ofReal (exp (b - cgf X μ t)) * μ A) := by
  have h_mono {f g : Ω → ℝ} (h : ∀ ω ∈ A, f ω ≤ g ω) :
      ∫⁻ ω in A, ENNReal.ofReal (exp (f ω)) ∂μ ≤ ∫⁻ ω in A, ENNReal.ofReal (exp (g ω)) ∂μ :=
    lintegral_mono_ae ((ae_restrict_iff'₀ hA).2 (ae_of_all _ fun ω hω ↦ by gcongr; exact h ω hω))
  rw [← measure_congr ((tilted_absolutelyContinuous _ _).ae_le hA.toMeasurable_ae_eq),
    tilted_mul_apply_cgf' (measurableSet_toMeasurable _ _) ht,
    setLIntegral_congr hA.toMeasurable_ae_eq, ← setLIntegral_const, ← setLIntegral_const]
  exact ⟨h_mono fun ω hω ↦ by linarith [(hX ω hω).1], h_mono fun ω hω ↦ by linarith [(hX ω hω).2]⟩

/-- **Lower bound by exponential tilting.** Let `t` be in the interior of `integrableExpSet X μ`
for a nonzero measure `μ`, and let `Λ = cgf X μ`. Under the tilted measure `μ.tilted (t * X ·)`,
`X` has mean `m = Λ'(t)` and variance `Λ''(t)`. For every `c > 0`, the measure under `μ` of the
event that `X` is within `c` of `m` is at least `exp (-(t m - Λ(t) + |t| c)) (1 - Λ''(t) / c²)`.

This is the change of measure in the proof of the lower bound of Cramér's theorem, where `X` is a
sum of `n` independent copies of a random variable, `Λ` and `Λ''` grow linearly in `n`, and `c` is
proportional to `n`. -/
lemma exp_mul_le_measureReal_abs_sub_deriv_cgf_le [NeZero μ]
    (ht : t ∈ interior (integrableExpSet X μ)) {c : ℝ} (hc : 0 < c) :
    exp (-(t * deriv (cgf X μ) t - cgf X μ t + |t| * c)) *
        (1 - iteratedDeriv 2 (cgf X μ) t / c ^ 2) ≤
      μ.real {ω | |X ω - deriv (cgf X μ) t| ≤ c} := by
  set m := deriv (cgf X μ) t
  set A := {ω | |X ω - m| ≤ c}
  have h_int : Integrable (fun ω ↦ exp (t * X ω)) μ := interior_subset ht
  have hA : NullMeasurableSet A μ :=
    nullMeasurableSet_le
      (continuous_abs.measurable.comp_aemeasurable
        ((aemeasurable_of_mem_interior_integrableExpSet ht).sub_const m))
      aemeasurable_const
  have := isProbabilityMeasure_tilted h_int
  -- Chebyshev's inequality under the tilted measure, where `X` has mean `m` and variance `Λ''(t)`.
  have h_tilt : 1 - iteratedDeriv 2 (cgf X μ) t / c ^ 2 ≤ (μ.tilted (t * X ·)).real A := by
    rw [← variance_tilted_mul ht]
    refine LMLExplore.one_sub_le_measureReal_of_measure_compl_le
      (div_nonneg (variance_nonneg _ _) (sq_nonneg c)) ((measure_mono fun ω hω ↦ ?_).trans
        (meas_ge_le_variance_div_sq (memLp_tilted_mul ht 2) hc))
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_le] at hω
    simp only [mem_ofPred_eq, integral_tilted_mul_self ht]
    exact hω.le
  -- On `A`, `t X` is within `|t| c` of `t m`, which bounds the density of the tilted measure.
  have h_bounds := tilted_mul_apply_mem_Icc h_int hA (a := t * m - |t| * c) (b := t * m + |t| * c)
    fun ω hω ↦ by
      simp only [A, mem_ofPred_eq] at hω
      have := abs_le.1 (show |t * X ω - t * m| ≤ |t| * c by rw [← mul_sub, abs_mul]; gcongr)
      constructor <;> linarith
  -- `μ A` is finite, since the density of the tilted measure is bounded below on `A`.
  have h_fin : μ A ≠ ⊤ := by
    intro h
    have h_ge := h_bounds.1
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (exp_pos _)).ne'] at h_ge
    exact measure_ne_top _ A (top_le_iff.1 h_ge)
  have h_le : (μ.tilted (t * X ·)).real A ≤ exp (t * m + |t| * c - cgf X μ t) * μ.real A := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h_fin) h_bounds.2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at this
  calc exp (-(t * m - cgf X μ t + |t| * c)) * (1 - iteratedDeriv 2 (cgf X μ) t / c ^ 2)
  _ ≤ exp (-(t * m - cgf X μ t + |t| * c)) * (μ.tilted (t * X ·)).real A := by gcongr
  _ ≤ exp (-(t * m - cgf X μ t + |t| * c)) * (exp (t * m + |t| * c - cgf X μ t) * μ.real A) := by
    gcongr
  _ = μ.real A := by
    rw [← mul_assoc, ← exp_add,
      (by ring : -(t * m - cgf X μ t + |t| * c) + (t * m + |t| * c - cgf X μ t) = 0), exp_zero,
      one_mul]

end ProbabilityTheory
