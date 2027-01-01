/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.Mean
public import LMLExplore.Probability.Distributions.ExponentialFamily.Posterior.Basic
import LMLExplore.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Jeffreys prior of an exponential family: its image on the means and its lower tail

Let `ρ` be a measure on `𝓧` and `T : 𝓧 → ℝ` a statistic which is not `ρ`-almost everywhere
constant, with log-partition function `ψ = cgf T ρ` and set of means `M`. The Jeffreys prior of the
exponential family has the density `√ψ''` on the natural parameters (`Measure.jeffreysPrior`). This
file computes its image by the mean map `ψ'`: it has the density `1 / √V(x)` on the means `x ∈ M`,
where `V(x) = ψ''(η(x))` is the variance of `T` under the member of mean `x`, the *variance
function* of the family. An integral of a function of the mean against the Jeffreys prior is thus an
explicit integral over the means.

It then studies the mass of the Jeffreys prior on the low means, on which the analysis of Thompson
sampling with this prior [KKM13] depends. This mass can be infinite, as for the Gaussian family of a
fixed variance. What matters is the mass truncated below a mean `m`, where the means `x < m` are
weighted by `exp (-d(m, x))`, with `d` the divergence of the family. The Jeffreys prior has a *light
lower tail* (`Measure.HasLightJeffreysLowerTail`) if its mass on the means at most `c` is finite for
every mean `c`, or if the truncated mass is negligible compared to `d(m, μ)`, for every mean `μ`, as
`m` decreases. The second condition holds if `ψ''` is monotone near `-∞` and `θ² ψ''(θ) → ∞` as
`θ → -∞`. The gamma families of fixed shape `κ`, for which `θ² ψ''(θ) → κ`, are at the boundary of
this criterion, and both quantities are then of the same order.

## Main definitions

* `MeasureTheory.Measure.HasLightJeffreysLowerTail`: the Jeffreys prior of the exponential family
  has a light lower tail.

## Main statements

* `MeasureTheory.Measure.map_deriv_cgf_jeffreysPrior`: the image of the Jeffreys prior by the mean
  map has the density `x ↦ (√ψ''(η(x)))⁻¹` on `M`.
* `MeasureTheory.Measure.HasLightJeffreysLowerTail.of_measure_ne_top`: a Jeffreys prior that gives
  finite mass to the natural parameters of the means at most `c`, for every mean `c`, has a light
  lower tail.
* `MeasureTheory.Measure.HasLightJeffreysLowerTail.of_tendsto_sq_mul_iteratedDeriv`: if `ψ''` is
  monotone on some half-line `(-∞, b]` and `θ² ψ''(θ) → ∞` as `θ → -∞`, then the Jeffreys prior has
  a light lower tail.

## Implementation notes

Write `D(a, θ) = ψ(θ) - ψ(a) - ψ'(a) (θ - a)` for the divergence between the members of natural
parameters `a` and `θ`, and let `η` be the natural parameter of `μ`. For the truncation at the mean
`ψ'(a)`, the mass is at most `∫_{θ ≤ a} √ψ'' exp (-D(a, θ)) + ∫_a^{η(c)} √ψ''`. Under the second
criterion, the first integral is of order `√(a² ψ''(a))`, which is negligible compared to
`a² ψ''(a) ≤ 8 D(a, η)`. In the second integral, `√ψ''(θ)` is negligible compared to
`(η - θ) ψ''(θ)`, whose integral over `[a, η]` is `D(a, η)`.

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013, Section 2.
-/

public section

open ProbabilityTheory Real Set Filter

open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ}

/-- **The Jeffreys prior on the means.** For a statistic that is not almost everywhere constant, the
image of the Jeffreys prior by the mean map `ψ'` is the measure `dx / √V(x)` on the set of means of
the family, where `V(x) = ψ''(η(x))` is the variance of the statistic under the member of mean
`x`. -/
theorem map_deriv_cgf_jeffreysPrior (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    (ρ.jeffreysPrior T).map (deriv (cgf T ρ)) = (volume.restrict (ρ.expFamilyMeans T)).withDensity
      fun x ↦ ENNReal.ofReal (√(iteratedDeriv 2 (cgf T ρ) (ρ.natParam T x)))⁻¹ := by
  have hΘ : MeasurableSet (interior (integrableExpSet T ρ)) := isOpen_interior.measurableSet
  rw [expFamilyMeans_def, ← TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul hΘ
    (fun θ hθ ↦ (hasStrictDerivAt_deriv_cgf hθ).hasDerivAt.hasDerivWithinAt)
    (strictMonoOn_deriv_cgf hT).injOn, jeffreysPrior_def]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hΘ] with θ hθ
  -- `√V = V / √V`
  have hpos := iteratedDeriv_two_cgf_pos hT hθ
  rw [natParam_deriv_cgf hT hθ, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hpos,
    ← div_eq_mul_inv, div_sqrt]

/-! ### The mass of the Jeffreys prior on the low means -/

section LowerTail

/-- **Jeffreys priors of light lower tail.** The Jeffreys prior of the exponential family of `ρ`
with statistic `T` and divergence `d` has a *light lower tail* if one of two conditions holds.
Either it gives finite mass to the natural parameters of the means at most `c`, for every mean `c`
of the family. Or its mass on these parameters, truncated below a mean `m ≤ c` by the weight
`exp (-d(m, min m ψ'(θ)))`, is negligible compared to `d(m, μ)`: for all means `c < μ` of the family
and every `ε > 0`, there is a constant `C` such that every `L ≥ 0` has a mean `m ≤ c` with
`d(m, μ) ≥ L` and a truncated mass at most `ε L + C`. -/
def HasLightJeffreysLowerTail (ρ : Measure 𝓧) (T : 𝓧 → ℝ) : Prop :=
  (∀ c ∈ ρ.expFamilyMeans T, ρ.jeffreysPrior T {θ | deriv (cgf T ρ) θ ≤ c} ≠ ∞) ∨
    ∀ c ∈ ρ.expFamilyMeans T, ∀ μ ∈ ρ.expFamilyMeans T, c < μ → ∀ ε > 0, ∃ C : ℝ, ∀ L ≥ 0,
      ∃ m ∈ ρ.expFamilyMeans T, m ≤ c ∧ L ≤ ρ.expFamilyDiv T m μ ∧
        ∫⁻ θ in {θ | deriv (cgf T ρ) θ ≤ c},
          ENNReal.ofReal (exp (-ρ.expFamilyDiv T m (min m (deriv (cgf T ρ) θ))))
            ∂(ρ.jeffreysPrior T) ≤ ENNReal.ofReal (ε * L + C)

/-- The defining property of `HasLightJeffreysLowerTail`. -/
lemma hasLightJeffreysLowerTail_iff : ρ.HasLightJeffreysLowerTail T ↔
    (∀ c ∈ ρ.expFamilyMeans T, ρ.jeffreysPrior T {θ | deriv (cgf T ρ) θ ≤ c} ≠ ∞) ∨
      ∀ c ∈ ρ.expFamilyMeans T, ∀ μ ∈ ρ.expFamilyMeans T, c < μ → ∀ ε > 0, ∃ C : ℝ, ∀ L ≥ 0,
        ∃ m ∈ ρ.expFamilyMeans T, m ≤ c ∧ L ≤ ρ.expFamilyDiv T m μ ∧
          ∫⁻ θ in {θ | deriv (cgf T ρ) θ ≤ c},
            ENNReal.ofReal (exp (-ρ.expFamilyDiv T m (min m (deriv (cgf T ρ) θ))))
              ∂(ρ.jeffreysPrior T) ≤ ENNReal.ofReal (ε * L + C) :=
  Iff.rfl

/-- A Jeffreys prior that gives finite mass to the natural parameters of the means at most `c`, for
every mean `c` of the family, has a light lower tail. -/
lemma HasLightJeffreysLowerTail.of_measure_ne_top
    (h : ∀ c ∈ ρ.expFamilyMeans T, ρ.jeffreysPrior T {θ | deriv (cgf T ρ) θ ≤ c} ≠ ∞) :
    ρ.HasLightJeffreysLowerTail T :=
  Or.inl h

variable {a b c η ε : ℝ}

/-- The truncated mass of the Jeffreys prior on the means at most `c`, for the truncation at the
mean of the natural parameter `a`, split into the integrals of `√ψ''` weighted by `exp (-D(a, θ))`
below `a`, where `D(a, θ) = ψ(θ) - ψ(a) - ψ'(a) (θ - a)`, and of `√ψ''` between `a` and the natural
parameter of `c`. -/
private lemma setLIntegral_exp_neg_expFamilyDiv_min_jeffreysPrior_le
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hΘ : Iic a ⊆ interior (integrableExpSet T ρ))
    (hc : c ∈ ρ.expFamilyMeans T) (hac : a ≤ ρ.natParam T c) :
    ∫⁻ θ in {θ | deriv (cgf T ρ) θ ≤ c}, ENNReal.ofReal (exp (-ρ.expFamilyDiv T
        (deriv (cgf T ρ) a) (min (deriv (cgf T ρ) a) (deriv (cgf T ρ) θ)))) ∂(ρ.jeffreysPrior T) ≤
      (∫⁻ θ in Iic a, ENNReal.ofReal (√(iteratedDeriv 2 (cgf T ρ) θ) *
          exp (-(cgf T ρ θ - cgf T ρ a - deriv (cgf T ρ) a * (θ - a))))) +
        ∫⁻ θ in Ioc a (ρ.natParam T c), ENNReal.ofReal √(iteratedDeriv 2 (cgf T ρ) θ) := by
  have hS : MeasurableSet {θ | deriv (cgf T ρ) θ ≤ c} :=
    measurableSet_le (measurable_deriv _) measurable_const
  have hw : Measurable fun θ ↦ ENNReal.ofReal √(iteratedDeriv 2 (cgf T ρ) θ) := by
    rw [iteratedDeriv_succ]
    exact (measurable_deriv _).sqrt.ennreal_ofReal
  have haΘ := hΘ self_mem_Iic
  have hcΘ := natParam_mem_interior_integrableExpSet hc
  rw [jeffreysPrior_def, restrict_withDensity hS, restrict_restrict hS]
  refine (lintegral_withDensity_le_lintegral_mul _ hw _).trans ?_
  have hsub : {θ | deriv (cgf T ρ) θ ≤ c} ∩ interior (integrableExpSet T ρ) ⊆
      Iic a ∪ Ioc a (ρ.natParam T c) := by
    rw [Iic_union_Ioc_eq_Iic hac]
    rintro θ ⟨hθc, hθ⟩
    rw [Set.mem_ofPred_eq, ← deriv_cgf_natParam hc] at hθc
    exact ((strictMonoOn_deriv_cgf hT).le_iff_le hθ hcΘ).1 hθc
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · refine setLIntegral_mono' measurableSet_Iic fun θ hθ ↦ ?_
    rw [Pi.mul_apply, min_eq_right (monotoneOn_deriv_cgf (hΘ hθ) haΘ hθ), expFamilyDiv_def,
      natParam_deriv_cgf hT haΘ, natParam_deriv_cgf hT (hΘ hθ), ENNReal.ofReal_mul (sqrt_nonneg _)]
  · refine setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ ?_
    have hθΘ := convex_integrableExpSet.interior.ordConnected.out haΘ hcΘ (Ioc_subset_Icc_self hθ)
    simp [min_eq_left (monotoneOn_deriv_cgf haΘ hθΘ hθ.1.le)]

/-- If `√ψ'' ≤ ε (η - θ) ψ''(θ)` for `θ ∈ [a, b]`, then the integral of `√ψ''` over `(a, b]` is at
most `ε (ψ(η) - ψ(a) - ψ'(a) (η - a))`. -/
private lemma setLIntegral_Ioc_sqrt_le (hab : a ≤ b)
    (hΘ : Icc a b ⊆ interior (integrableExpSet T ρ)) (hη : η ∈ integrableExpSet T ρ) (hε : 0 ≤ ε)
    (hV : ∀ θ ∈ Icc a b, √(iteratedDeriv 2 (cgf T ρ) θ) ≤
      ε * ((η - θ) * iteratedDeriv 2 (cgf T ρ) θ)) :
    ∫⁻ θ in Ioc a b, ENNReal.ofReal √(iteratedDeriv 2 (cgf T ρ) θ) ≤
      ENNReal.ofReal (ε * (cgf T ρ η - cgf T ρ a - deriv (cgf T ρ) a * (η - a))) := by
  have hcont : ContinuousOn (fun θ ↦ ε * ((η - θ) * iteratedDeriv 2 (cgf T ρ) θ)) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_iteratedDeriv_two_cgf.mono hΘ))
  have hint : IntegrableOn (fun θ ↦ ε * ((η - θ) * iteratedDeriv 2 (cgf T ρ) θ)) (Ioc a b) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  calc _ ≤ ∫⁻ θ in Ioc a b, ENNReal.ofReal (ε * ((η - θ) * iteratedDeriv 2 (cgf T ρ) θ)) :=
        setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦
          ENNReal.ofReal_le_ofReal (hV θ (Ioc_subset_Icc_self hθ))
    _ = ENNReal.ofReal (∫ θ in a..b, ε * ((η - θ) * iteratedDeriv 2 (cgf T ρ) θ)) := by
        rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hint]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        exact (sqrt_nonneg _).trans (hV θ (Ioc_subset_Icc_self hθ))
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦
          -(ε * (cgf T ρ η - cgf T ρ θ - deriv (cgf T ρ) θ * (η - θ)))) (fun θ hθ ↦ ?_)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hint)]
        · have := cgf_add_deriv_cgf_mul_sub_le_cgf (hΘ (right_mem_Icc.2 hab)) hη
          nlinarith
        · rw [uIcc_of_le hab] at hθ
          convert ((hasDerivAt_cgf_sub_cgf_sub η (hΘ hθ)).const_mul ε).neg using 1
          ring

/-- If `ψ''` is monotone on `(-∞, a]` and `a² ψ''(2 a) ≥ 1`, then the gap `D(a, θ)` at `θ ≤ a`
between `ψ` and its tangent at `a` is at least `(2 a - θ) / |a|`. -/
private lemma two_mul_sub_div_neg_le_cgf_sub (ha : a < 0)
    (hΘ : Iic a ⊆ interior (integrableExpSet T ρ))
    (hmono : MonotoneOn (iteratedDeriv 2 (cgf T ρ)) (Iic a))
    (hV : 1 ≤ a ^ 2 * iteratedDeriv 2 (cgf T ρ) (2 * a)) {θ : ℝ} (hθ : θ ≤ a) :
    (2 * a - θ) / (-a) ≤ cgf T ρ θ - cgf T ρ a - deriv (cgf T ρ) a * (θ - a) := by
  have h2a : 2 * a ∈ Iic a := by rw [mem_Iic]; linarith
  have h1 := cgf_add_deriv_cgf_mul_sub_le_cgf (hΘ self_mem_Iic) (interior_subset (hΘ hθ))
  rcases le_total (2 * a) θ with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans (by linarith)
  -- `ψ'(a) - ψ'(2 a) ≥ |a| ψ''(2 a) ≥ 1 / |a|`, by the monotonicity of `ψ''` on `[2 a, a]`
  have hslope : iteratedDeriv 2 (cgf T ρ) (2 * a) * (a - 2 * a) ≤
      deriv (cgf T ρ) a - deriv (cgf T ρ) (2 * a) := by
    have hderiv (s : ℝ) (hs : s ∈ Icc (2 * a) a) :=
      (hasStrictDerivAt_deriv_cgf (hΘ hs.2)).hasDerivAt
    refine (convex_Icc (2 * a) a).mul_sub_le_image_sub_of_le_deriv
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_) _ (left_mem_Icc.2 h2a) _ (right_mem_Icc.2 h2a) h2a
    have hs := interior_subset hs
    rw [(hderiv s hs).deriv]
    exact hmono h2a hs.2 hs.1
  have h2 : 1 / (-a) ≤ deriv (cgf T ρ) a - deriv (cgf T ρ) (2 * a) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- add the gap at `θ` to the tangent at `2 a`, and the gap at `2 a` to the tangent at `a`
  have h3 := cgf_add_deriv_cgf_mul_sub_le_cgf (hΘ h2a) (interior_subset (hΘ hθ))
  have h4 := cgf_add_deriv_cgf_mul_sub_le_cgf (hΘ self_mem_Iic) (interior_subset (hΘ h2a))
  have h5 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h)
  rw [div_mul_eq_mul_div, one_mul] at h5
  linarith

/-- If `ψ''` is monotone on `(-∞, a]` and `a² ψ''(2 a) ≥ 1`, then the integral over `(-∞, a]` of
`√ψ''`, weighted by `exp (-D(a, θ))` with `D(a, θ) = ψ(θ) - ψ(a) - ψ'(a) (θ - a)`, is at most
`3 √(a² ψ''(a))`. -/
private lemma setLIntegral_Iic_sqrt_mul_exp_le (ha : a < 0)
    (hΘ : Iic a ⊆ interior (integrableExpSet T ρ))
    (hmono : MonotoneOn (iteratedDeriv 2 (cgf T ρ)) (Iic a))
    (hV : 1 ≤ a ^ 2 * iteratedDeriv 2 (cgf T ρ) (2 * a)) :
    ∫⁻ θ in Iic a, ENNReal.ofReal (√(iteratedDeriv 2 (cgf T ρ) θ) *
        exp (-(cgf T ρ θ - cgf T ρ a - deriv (cgf T ρ) a * (θ - a)))) ≤
      ENNReal.ofReal (3 * √(a ^ 2 * iteratedDeriv 2 (cgf T ρ) a)) := by
  have hc : 0 < (-a)⁻¹ := inv_pos.2 (neg_pos.2 ha)
  have ha0 := ha.ne
  have hE : ∫⁻ θ in Iic a, ENNReal.ofReal (exp ((-a)⁻¹ * θ)) =
      ENNReal.ofReal (exp (-1) * (-a)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic hc a)
      (.of_forall fun _ ↦ (exp_pos _).le), integral_exp_mul_Iic hc]
    field_simp
  calc _ ≤ ∫⁻ θ in Iic a, ENNReal.ofReal (√(iteratedDeriv 2 (cgf T ρ) a) * exp 2) *
          ENNReal.ofReal (exp ((-a)⁻¹ * θ)) := by
        refine setLIntegral_mono' measurableSet_Iic fun θ hθ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← exp_add]
        gcongr
        · exact hmono hθ self_mem_Iic hθ
        · have h1 := two_mul_sub_div_neg_le_cgf_sub ha hΘ hmono hV hθ
          have h2 : (2 * a - θ) / (-a) = -(2 + (-a)⁻¹ * θ) := by
            field_simp
            ring
          linarith
    _ = ENNReal.ofReal (exp 1 * (-a * √(iteratedDeriv 2 (cgf T ρ) a))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hE,
          ← ENNReal.ofReal_mul (by positivity), show (1 : ℝ) = 2 + -1 by norm_num, exp_add]
        ring_nf
    _ ≤ _ := by
        rw [sqrt_mul (sq_nonneg a), sqrt_sq_eq_abs, abs_of_neg ha]
        have := neg_pos.2 ha
        gcongr
        exact exp_one_lt_three.le

/-- If `ψ''` is monotone near `-∞` and `θ² ψ''(θ) → ∞` as `θ → -∞`, then for every natural parameter
`η` and every `ε > 0`, every `a` close enough to `-∞` satisfies `a² ψ''(2 a) ≥ 1`,
`√ψ''(a) ≤ ε (η - a) ψ''(a)`, `√(a² ψ''(a)) ≤ ε D(a, η)` and `a² ψ''(a) ≤ 8 D(a, η)`, where
`D(a, η) = ψ(η) - ψ(a) - ψ'(a) (η - a)`. -/
private lemma exists_forall_le_sq_mul_iteratedDeriv_two_cgf
    (hmono : ∃ b, MonotoneOn (iteratedDeriv 2 (cgf T ρ)) (Iic b))
    (htend : Tendsto (fun θ ↦ θ ^ 2 * iteratedDeriv 2 (cgf T ρ) θ) atBot atTop)
    (hη : η ∈ integrableExpSet T ρ) (hε : 0 < ε) (x : ℝ) :
    ∃ A < 0, A ≤ x ∧ Iic A ⊆ interior (integrableExpSet T ρ) ∧
      MonotoneOn (iteratedDeriv 2 (cgf T ρ)) (Iic A) ∧ ∀ a ≤ A,
        1 ≤ a ^ 2 * iteratedDeriv 2 (cgf T ρ) (2 * a) ∧
        √(iteratedDeriv 2 (cgf T ρ) a) ≤ ε * ((η - a) * iteratedDeriv 2 (cgf T ρ) a) ∧
        √(a ^ 2 * iteratedDeriv 2 (cgf T ρ) a) ≤
          ε * (cgf T ρ η - cgf T ρ a - deriv (cgf T ρ) a * (η - a)) ∧
        a ^ 2 * iteratedDeriv 2 (cgf T ρ) a ≤
          8 * (cgf T ρ η - cgf T ρ a - deriv (cgf T ρ) a * (η - a)) := by
  set V := iteratedDeriv 2 (cgf T ρ) with hV_def
  -- Step 1: `V` vanishes off the closure of `integrableExpSet T ρ`, which thus contains a half-line
  obtain ⟨b₁, hb₁⟩ : ∃ b, Iic b ⊆ interior (integrableExpSet T ρ) := by
    refine exists_Iic_subset_interior_integrableExpSet fun h ↦ ?_
    obtain ⟨y, hy⟩ := eventually_atBot.1 h
    obtain ⟨θ, hθ, hθy⟩ := ((htend.eventually_gt_atTop 0).and (eventually_lt_atBot y)).exists
    have h0 : cgf T ρ =ᶠ[𝓝 θ] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hθy] with t ht using cgf_undef (hy t (mem_Iio.1 ht).le)
    simp [hV_def, h0.iteratedDeriv_eq 2] at hθ
  -- Step 2: fix a reference parameter `b`, and take `a` small enough compared to `b`
  obtain ⟨b₂, hb₂⟩ := hmono
  obtain ⟨b, hb0, hbη, hb₁', hb₂'⟩ : ∃ b < 0, b ≤ η ∧ b ≤ b₁ ∧ b ≤ b₂ :=
    ((eventually_lt_atBot 0).and ((eventually_le_atBot η).and
      ((eventually_le_atBot b₁).and (eventually_le_atBot b₂)))).exists
  have hbΘ : Iic b ⊆ interior (integrableExpSet T ρ) := (Iic_subset_Iic.2 hb₁').trans hb₁
  have hbV : MonotoneOn V (Iic b) := hb₂.mono (Iic_subset_Iic.2 hb₂')
  have h2 : Tendsto (fun a : ℝ ↦ 2 * a) atBot atBot := tendsto_id.const_mul_atBot two_pos
  obtain ⟨A, hA⟩ := eventually_atBot.1 <| (eventually_le_atBot (2 * b)).and <|
    ((htend.comp h2).eventually_ge_atTop 4).and (htend.eventually_ge_atTop ((8 / ε) ^ 2))
  refine ⟨min A (min (2 * b) x), ?_, ?_, ?_, ?_, fun a ha ↦ ?_⟩
  · exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  · simp
  · exact fun a ha ↦ hbΘ (by simp only [mem_Iic, le_min_iff] at ha ⊢; linarith)
  · exact hbV.mono fun a ha ↦ by simp only [mem_Iic, le_min_iff] at ha ⊢; linarith
  obtain ⟨ha2b, h4, hε'⟩ := hA a (ha.trans (min_le_left _ _))
  have hab : a ≤ b := by linarith
  have ha0 : a < 0 := by linarith
  have hVa : 0 ≤ V a :=
    (mul_nonneg_iff_of_pos_left (sq_pos_of_neg ha0)).1 ((sq_nonneg _).trans hε')
  -- Step 3: the gap at `η` is at least the gap at `b`, where `b - a ≥ |a| / 2`
  have hgap : a ^ 2 * V a ≤ 8 * (cgf T ρ η - cgf T ρ a - deriv (cgf T ρ) a * (η - a)) := by
    have h1 := LMLExplore.add_mul_add_mul_sq_le_of_le_deriv2 (convex_Icc a b)
      (left_mem_Icc.2 hab)
      (fun s hs ↦ (analyticOnNhd_cgf _ (hbΘ hs.2)).differentiableAt.hasDerivAt)
      (fun s hs ↦ (hasStrictDerivAt_deriv_cgf (hbΘ hs.2)).hasDerivAt)
      (fun s hs ↦ hbV (mem_Iic.2 hab) hs.2 hs.1) (right_mem_Icc.2 hab)
    have h2 := cgf_add_deriv_cgf_mul_sub_le_cgf (hbΘ self_mem_Iic) hη
    have h3 := monotoneOn_deriv_cgf (hbΘ (mem_Iic.2 hab)) (hbΘ self_mem_Iic) hab
    have h4 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 hbη)
    have h5 : V a * (a ^ 2 / 4) ≤ V a * (b - a) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hVa
    linarith
  -- Step 4: `√(a² V(a))` is at least `8 / ε`, hence at most `(ε / 8) a² V(a)`
  have hsqrt : √(a ^ 2 * V a) ≤ ε / 8 * (a ^ 2 * V a) := by
    have h1 : 8 / ε ≤ √(a ^ 2 * V a) := le_sqrt_of_sq_le hε'
    rw [div_le_iff₀ hε] at h1
    nlinarith [sq_sqrt ((sq_nonneg _).trans hε'), sqrt_nonneg (a ^ 2 * V a)]
  refine ⟨?_, ?_, ?_, hgap⟩
  · simp only [Function.comp_apply] at h4
    linarith
  · rw [sqrt_mul (sq_nonneg a), sqrt_sq_eq_abs, abs_of_neg ha0] at hsqrt
    have h1 : √(V a) ≤ ε / 8 * (-a * V a) :=
      le_of_mul_le_mul_left (by linarith) (neg_pos.2 ha0)
    have h2 : 0 ≤ ε * ((η - a + a / 8) * V a) :=
      mul_nonneg hε.le (mul_nonneg (by linarith) hVa)
    linarith
  · linarith [mul_le_mul_of_nonneg_left hgap hε.le]

/-- **Jeffreys priors of light lower tail from the variance function.** Let the second derivative
`ψ''` of the log-partition function of the exponential family of `ρ` with statistic `T` be monotone
on some half-line `(-∞, b]`, and let `θ² ψ''(θ) → ∞` as `θ → -∞`. Then the Jeffreys prior of the
family has a light lower tail. The gamma families of fixed shape, for which `θ² ψ''(θ)` has a finite
limit, are at the boundary of this criterion. -/
theorem HasLightJeffreysLowerTail.of_tendsto_sq_mul_iteratedDeriv
    (hmono : ∃ b, MonotoneOn (iteratedDeriv 2 (cgf T ρ)) (Iic b))
    (htend : Tendsto (fun θ ↦ θ ^ 2 * iteratedDeriv 2 (cgf T ρ) θ) atBot atTop) :
    ρ.HasLightJeffreysLowerTail T := by
  refine Or.inr fun c hc μ hμ hcμ ε hε ↦ ?_
  have hT := not_ae_eq_const_of_mem_expFamilyMeans hc hμ hcμ.ne
  have hμΘ := natParam_mem_interior_integrableExpSet hμ
  have hcΘ := natParam_mem_interior_integrableExpSet hc
  obtain ⟨A, hA0, hAc, hAΘ, hAV, hA⟩ := exists_forall_le_sq_mul_iteratedDeriv_two_cgf hmono
    htend (interior_subset hμΘ) (show 0 < ε / 4 by positivity) (ρ.natParam T c)
  set V := iteratedDeriv 2 (cgf T ρ)
  set D : ℝ → ℝ := fun a ↦ cgf T ρ (ρ.natParam T μ) - cgf T ρ a -
    deriv (cgf T ρ) a * (ρ.natParam T μ - a) with hD
  have hDcont : ContinuousOn D (Iic A) := fun a ha ↦
    (hasDerivAt_cgf_sub_cgf_sub _ (hAΘ ha)).continuousAt.continuousWithinAt
  have hDtop : Tendsto D atBot atTop := by
    refine tendsto_atTop_mono' _ ?_ (htend.atTop_div_const (by norm_num : (0 : ℝ) < 8))
    filter_upwards [eventually_le_atBot A] with a ha
    linarith [(hA a ha).2.2.2]
  -- Step 1: the mass between `A` and the natural parameter of `c` is finite
  set M := ∫⁻ θ in Ioc A (ρ.natParam T c), ENNReal.ofReal √(V θ)
  have hM : M ≠ ∞ := by
    have hsub : Icc A (ρ.natParam T c) ⊆ interior (integrableExpSet T ρ) :=
      convex_integrableExpSet.interior.ordConnected.out (hAΘ self_mem_Iic) hcΘ
    exact (((continuousOn_iteratedDeriv_two_cgf.mono hsub).sqrt.integrableOn_Icc).mono_set
      Ioc_subset_Icc_self).lintegral_lt_top.ne
  refine ⟨ε * |D A| + M.toReal, fun L hL ↦ ?_⟩
  -- Step 2: truncate at the natural parameter `a ≤ A` with `D(a) = max L D(A)`
  obtain ⟨a, ha, haD⟩ : ∃ a ≤ A, D a = max L (D A) := by
    obtain ⟨a₁, ha₁, h⟩ := ((eventually_le_atBot A).and
      (hDtop.eventually_ge_atTop (max L (D A)))).exists
    obtain ⟨a, ha, haD⟩ := intermediate_value_Icc' ha₁ (hDcont.mono Icc_subset_Iic_self)
      ⟨le_max_right _ _, h⟩
    exact ⟨a, ha.2, haD⟩
  have haΘ := hAΘ ha
  have haA : Iic a ⊆ Iic A := Iic_subset_Iic.2 ha
  have hL' : 0 ≤ D a := haD ▸ le_max_of_le_left hL
  refine ⟨deriv (cgf T ρ) a, deriv_cgf_mem_expFamilyMeans haΘ, ?_, ?_, ?_⟩
  · rw [← deriv_cgf_natParam hc]
    exact monotoneOn_deriv_cgf haΘ hcΘ (ha.trans hAc)
  · rw [expFamilyDiv_def, natParam_deriv_cgf hT haΘ]
    exact (le_max_left _ _).trans_eq haD.symm
  -- Step 3: the mass below `a` is at most `3 (ε / 4) D(a)`, and that of `(a, A]` `(ε / 4) D(a)`
  have hlow := (setLIntegral_Iic_sqrt_mul_exp_le (ha.trans_lt hA0) (haA.trans hAΘ) (hAV.mono haA)
    (hA a ha).1).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hA a ha).2.2.1 (by norm_num)))
  have hmid := setLIntegral_Ioc_sqrt_le ha (Icc_subset_Iic_self.trans hAΘ) (interior_subset hμΘ)
    (by positivity) fun θ hθ ↦ (hA θ hθ.2).2.1
  refine (setLIntegral_exp_neg_expFamilyDiv_min_jeffreysPrior_le hT (haA.trans hAΘ) hc
    (ha.trans hAc)).trans ?_
  rw [← Ioc_union_Ioc_eq_Ioc ha hAc]
  calc _ ≤ ENNReal.ofReal (3 * (ε / 4 * D a)) + (ENNReal.ofReal (ε / 4 * D a) + M) :=
        add_le_add hlow ((lintegral_union_le _ _ _).trans (by gcongr))
    _ = ENNReal.ofReal (ε * D a + M.toReal) := by
        rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hM]
        ring_nf
    _ ≤ _ := by
        have : D a ≤ L + |D A| :=
          haD ▸ max_le (by linarith [abs_nonneg (D A)]) (by linarith [le_abs_self (D A)])
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [mul_le_mul_of_nonneg_left this hε.le]

end LowerTail

end MeasureTheory.Measure
