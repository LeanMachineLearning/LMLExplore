/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.QuadraticDiscriminant
import LMLExplore.Algebra.Order.Ring.Abs
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.MeasureTheory.Integral.Bochner.Basic

/-!
# Variances under a kernel, and of bounded random variables

The variance `Var[X; η b]` of a measurable real function `X` under the laws of an s-finite kernel
`η` is a measurable function of the starting point `b`, as the integrals of `X` and of `X ^ 2` are.
This is what makes one-step variances such as `κ (V ^ 2) - (κ V) ^ 2` of a Markov kernel `κ`
themselves integrable against kernels, in variance recursions of Markov chains.

A real random variable with `|X| ≤ B` almost surely has variance at most `B ^ 2`, the symmetric
case of Mathlib's `ProbabilityTheory.variance_le_sq_of_bounded`, and standard deviation at most
`B`.

The standard deviation `√Var[X; μ]` of a square-integrable random variable is the `L²` norm of the
centered variable `X - E[X]`, and the `L²` norm of a centered sum of pairwise independent,
square-integrable variables is the square root of the sum of their variances. The standard
deviation is a seminorm on square-integrable random variables: the Cauchy–Schwarz inequality
`cov[X, Y] ^ 2 ≤ Var[X] Var[Y]` gives the triangle inequality
`√Var[X + Y] ≤ √Var[X] + √Var[Y]`. In particular, two random variables within `D` of each other
almost surely have standard deviations within `D`, and, if both are bounded by `B`, variances
within `4 B D`. This compares the variance of an unknown function, such as the optimal value of a
Markov decision process, with the variance of a nearby computable one, and transfers a
Bernstein-type bound on the deviation `∫ Y dμ - ∫ Y dν` of the nearby function `Y` to `X`.

The variance is also the least centred second moment, `Var[X; μ] ≤ ∫ (X - c) ^ 2 ∂μ`, which
transports variances: between two functions within `D` of each other, and between two laws on a
finite space at a cost proportional to their `ℓ¹` distance [MDJKLV21, Lemma 12]. These variance
transports, and `variance_le_integral_sub_sq` and `variance_le_mul_integral_sub`, are adapted from
the paper project Essakine2026Tight (`github.com/RemyDegenne/Essakine2026Tight`, file
`Essakine2026Tight/ForLMLExplore/Probability/Moments/VarianceTransport.lean`, by Rémy Degenne,
Apache 2.0).

A random variable whose second moment is at most the square of its mean is almost surely constant.
The form for random variables with values in `ℝ≥0∞` is adapted from a step of
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/ProductMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. Under the law of density proportional to a
nonnegative function `f`, it says that `f` takes at most one value other than `0` when its first
three moments satisfy `m₁ m₃ ≤ m₂ ^ 2`, the equality case of the Cauchy–Schwarz inequality.

## Main statements

* `Measurable.variance_kernel`: `b ↦ Var[X; η b]` is measurable.
* `ProbabilityTheory.sq_integral_le_integral_sq`: Jensen's inequality `(∫ X dμ) ^ 2 ≤ ∫ X ^ 2 dμ`.
* `ProbabilityTheory.ae_eq_lintegral_of_lintegral_sq_le`: a random variable with values in `ℝ≥0∞`,
  of finite mean `c` and of second moment at most `c ^ 2`, is almost surely equal to `c`.
* `ProbabilityTheory.ae_eq_zero_or_eq_div_of_lintegral_mul_lintegral_pow_le`: for any measure, if
  the moments of `f` satisfy `m₁ m₃ ≤ m₂ ^ 2`, with `m₁` and `m₂` finite, then `f` is almost
  everywhere `0` or `m₂ / m₁`.
* `ProbabilityTheory.integral_abs_le_sqrt_mul_integral_sq_of_le_smul`:
  `∫ |X| dμ ≤ √(c * ∫ X ^ 2 dν)` for a probability measure `μ ≤ c • ν`.
* `ProbabilityTheory.variance_le_sq_of_abs_le`: `|X| ≤ B` almost surely gives `Var[X; μ] ≤ B ^ 2`.
* `ProbabilityTheory.sqrt_variance_le_of_abs_le`: `|X| ≤ B` almost surely gives `√Var[X; μ] ≤ B`.
* `ProbabilityTheory.sq_covariance_le_variance_mul_variance`: the Cauchy–Schwarz inequality
  `cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ]`.
* `ProbabilityTheory.variance_sum_le_sum_variance`: the variance of a finite sum of square
  integrable variables whose pairwise covariances are at most `0` is at most the sum of their
  variances.
* `ProbabilityTheory.sqrt_variance_add_le`: `√Var[X + Y; μ] ≤ √Var[X; μ] + √Var[Y; μ]`.
* `ProbabilityTheory.sqrt_variance_le_sqrt_variance_add_of_abs_sub_le`: if `|X - Y| ≤ D` almost
  surely, then `√Var[X; μ] ≤ √Var[Y; μ] + D`.
* `ProbabilityTheory.variance_le_variance_add_of_abs_sub_le`: if `|X|, |Y| ≤ B` and `|X - Y| ≤ d`
  almost surely, then `Var[X; μ] ≤ Var[Y; μ] + 4 B d`.
* `ProbabilityTheory.abs_integral_sub_integral_le_of_abs_sub_le`: a Bernstein-type bound
  `|∫ Y dμ - ∫ Y dν| ≤ a √Var[Y; μ] + b` transfers to every `X` uniformly within `d` of `Y`, at
  the cost of `(2 + a) d`.
* `ProbabilityTheory.abs_integral_sub_integral_le_of_abs_measureReal_singleton_sub_le`: on a finite
  space, Bernstein-type bounds `|μ {i} - ν {i}| ≤ √(2 μ {i} x) + x / 3` on the masses of the points
  give `|∫ f dμ - ∫ f dν| ≤ a ∫ f dμ + B ((2 a)⁻¹ + 1 / 3) n x` for every `a > 0` and every
  function `f` with values in `[0, B]`, where `n` is the number of points.
* `ProbabilityTheory.variance_le_integral_sub_sq`: `Var[X; μ] ≤ ∫ (X - c) ^ 2 ∂μ`.
* `ProbabilityTheory.variance_le_mul_integral_sub`: `X ∈ [c, d]` gives
  `Var[X; μ] ≤ (d - c) (𝔼 X - c)`.
* `ProbabilityTheory.variance_le_two_mul_variance_add_mul_integral_abs_sub`: if `|X - Y| ≤ D`, then
  `Var[X; μ] ≤ 2 Var[Y; μ] + 2 D 𝔼 |X - Y|`.
* `ProbabilityTheory.variance_le_variance_add_mul_sum_abs_sub`: on a finite space, for `f` with
  values in `[c, d]`, `Var[f; ν] ≤ Var[f; μ] + (d - c) ^ 2 / 2 * ∑ x, |μ {x} - ν {x}|`.
* `ProbabilityTheory.eLpNorm_two_sub_integral`: the `L²` norm of `X - E[X]` is `√Var[X; μ]`, for a
  square integrable `X`, and `ProbabilityTheory.eLpNorm_two_sum_sub_integral`: that of a centered
  sum of pairwise independent, square integrable variables is the square root of the sum of their
  variances.

## References

* [MDJKLV21] P. Ménard, O. D. Domingues, A. Jonsson, E. Kaufmann, E. Leurent and M. Valko,
  *Fast active learning for pure exploration in reinforcement learning*, ICML 2021.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {β δ : Type*} {mβ : MeasurableSpace β} {mδ : MeasurableSpace δ}

/-- The variance of a measurable real function under the laws of an s-finite kernel is a
measurable function of the starting point. -/
theorem Measurable.variance_kernel {η : Kernel β δ} [IsSFiniteKernel η] {X : δ → ℝ}
    (hX : Measurable X) :
    Measurable fun b ↦ Var[X; η b] := by
  simp only [variance, evariance]
  have h_mean : Measurable fun b ↦ ∫ z, X z ∂(η b) :=
    hX.stronglyMeasurable.integral_kernel.measurable
  refine ENNReal.measurable_toReal.comp (Measurable.lintegral_kernel_prod_right'
    (f := fun p : β × δ ↦ ‖X p.2 - ∫ z, X z ∂(η p.1)‖ₑ ^ 2) ?_)
  exact ((hX.comp measurable_snd).sub (h_mean.comp measurable_fst)).eNorm.pow_const 2

namespace ProbabilityTheory

section FiniteMeasure

variable {μ : Measure β} [IsFiniteMeasure μ] {X Y : β → ℝ}

/-- **The Cauchy–Schwarz inequality for the covariance**: for square-integrable real random
variables `X` and `Y` under a finite measure, `cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ]`. -/
theorem sq_covariance_le_variance_mul_variance (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  -- the quadratic `t ↦ Var[t • X + Y] = Var[X] t ^ 2 + 2 cov[X, Y] t + Var[Y]` is nonnegative
  have h (t : ℝ) : 0 ≤ Var[X; μ] * (t * t) + 2 * cov[X, Y; μ] * t + Var[Y; μ] := by
    have h₀ := variance_nonneg (t • X + Y) μ
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at h₀
    linear_combination h₀
  have h_discrim := discrim_le_zero h
  rw [discrim] at h_discrim
  linear_combination h_discrim / 4

/-- **The triangle inequality for the standard deviation**: for square-integrable real random
variables `X` and `Y` under a finite measure, `√Var[X + Y; μ] ≤ √Var[X; μ] + √Var[Y; μ]`. -/
theorem sqrt_variance_add_le (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    √Var[X + Y; μ] ≤ √Var[X; μ] + √Var[Y; μ] := by
  have hcov : cov[X, Y; μ] ≤ √Var[X; μ] * √Var[Y; μ] := by
    rw [← Real.sqrt_mul (variance_nonneg X μ)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (sq_covariance_le_variance_mul_variance hX hY))
  rw [Real.sqrt_le_left (by positivity), variance_add hX hY, add_sq,
    Real.sq_sqrt (variance_nonneg X μ), Real.sq_sqrt (variance_nonneg Y μ)]
  linarith

/-- The `L²` norm of a centered, square integrable random variable is its standard deviation. -/
theorem eLpNorm_two_sub_integral (hX : MemLp X 2 μ) :
    eLpNorm (fun b ↦ X b - μ[X]) 2 μ = ENNReal.ofReal √Var[X; μ] := by
  have h : MemLp (fun b ↦ X b - μ[X]) 2 μ := hX.sub (memLp_const _)
  rw [h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    variance_eq_integral hX.aemeasurable, Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  simp only [Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]

/-- The `L²` norm of a centered sum of pairwise independent, square integrable random variables is
the square root of the sum of their variances. -/
theorem eLpNorm_two_sum_sub_integral {ι : Type*} {s : Finset ι} {Y : ι → β → ℝ}
    (hY : ∀ i ∈ s, MemLp (Y i) 2 μ)
    (hindep : Set.Pairwise (s : Set ι) fun i j ↦ IndepFun (Y i) (Y j) μ) :
    eLpNorm (fun b ↦ ∑ i ∈ s, (Y i b - μ[Y i])) 2 μ =
      ENNReal.ofReal √(∑ i ∈ s, Var[Y i; μ]) := by
  have h := eLpNorm_two_sub_integral (memLp_finsetSum' s hY)
  rw [IndepFun.variance_sum hY hindep] at h
  rw [← h]
  congr with b
  simp only [Finset.sum_apply, Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun i hi ↦ (hY i hi).integrable one_le_two]

/-- The variance under a finite measure of a finite sum of square integrable random variables, any
two of which have a covariance at most `0`, is at most the sum of their variances. -/
theorem variance_sum_le_sum_variance {ι : Type*} {s : Finset ι} {Y : ι → β → ℝ}
    (hY : ∀ i ∈ s, MemLp (Y i) 2 μ)
    (hcov : (s : Set ι).Pairwise fun i j ↦ cov[Y i, Y j; μ] ≤ 0) :
    Var[∑ i ∈ s, Y i; μ] ≤ ∑ i ∈ s, Var[Y i; μ] := by
  classical
  rw [variance_sum' hY]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [← Finset.add_sum_erase _ _ hi, covariance_self (hY i hi).aemeasurable]
  refine add_le_of_nonpos_right (Finset.sum_nonpos fun j hj ↦ ?_)
  rw [Finset.mem_erase] at hj
  exact hcov hi hj.2 hj.1.symm

end FiniteMeasure

variable {μ : Measure β} [IsProbabilityMeasure μ] {X Y : β → ℝ} {B : ℝ}

/-- **Jensen's inequality for the square**: `(∫ X dμ) ^ 2 ≤ ∫ X ^ 2 dμ` for a square-integrable
real random variable under a probability measure, the nonnegativity of its variance. -/
theorem sq_integral_le_integral_sq (hX : MemLp X 2 μ) : (∫ b, X b ∂μ) ^ 2 ≤ ∫ b, X b ^ 2 ∂μ := by
  have h := variance_nonneg X μ
  rw [variance_eq_sub hX] at h
  simpa using h

/-- A random variable with values in `ℝ≥0∞`, of finite mean and with a second moment at most the
square of its mean, is almost surely equal to its mean. -/
theorem ae_eq_lintegral_of_lintegral_sq_le {f : β → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hf_fin : ∫⁻ b, f b ∂μ ≠ ∞) (h : ∫⁻ b, f b ^ 2 ∂μ ≤ (∫⁻ b, f b ∂μ) ^ 2) :
    ∀ᵐ b ∂μ, f b = ∫⁻ b, f b ∂μ := by
  have hfin : ∀ᵐ b ∂μ, f b < ∞ := ae_lt_top' hf hf_fin
  have hmean : ∫ b, (f b).toReal ∂μ = (∫⁻ b, f b ∂μ).toReal := integral_toReal hf hfin
  have hsq : ∫ b, (f b).toReal ^ 2 ∂μ = (∫⁻ b, f b ^ 2 ∂μ).toReal := by
    simp_rw [← ENNReal.toReal_pow]
    exact integral_toReal (hf.pow_const 2) (hfin.mono fun b hb ↦ ENNReal.pow_lt_top hb)
  have hL2 : MemLp (fun b ↦ (f b).toReal) 2 μ := by
    rw [memLp_two_iff_integrable_sq hf.ennreal_toReal.aestronglyMeasurable]
    simp_rw [← ENNReal.toReal_pow]
    exact integrable_toReal_of_lintegral_ne_top (hf.pow_const 2)
      (ne_top_of_le_ne_top (ENNReal.pow_ne_top hf_fin) h)
  have hvar : Var[fun b ↦ (f b).toReal; μ] = 0 := by
    refine le_antisymm ?_ (variance_nonneg _ _)
    rw [variance_eq_sub hL2]
    simpa [hmean, hsq] using ENNReal.toReal_mono (ENNReal.pow_ne_top hf_fin) h
  filter_upwards [ae_eq_integral_of_variance_eq_zero hL2 hvar, hfin] with b hb hb_fin
  rw [hmean] at hb
  exact (ENNReal.toReal_eq_toReal_iff' hb_fin.ne hf_fin).1 hb

/-- **Three moments of a function with one value other than `0`.** For a measure `ν`, if the
integrals `m₁, m₂, m₃` of `f`, `f ^ 2` and `f ^ 3`, for `f` with values in `ℝ≥0∞`, satisfy
`m₁ * m₃ ≤ m₂ ^ 2` with `m₁` and `m₂` finite, then `f` is almost everywhere `0` or `m₂ / m₁`. -/
theorem ae_eq_zero_or_eq_div_of_lintegral_mul_lintegral_pow_le {ν : Measure β} {f : β → ℝ≥0∞}
    (hf : AEMeasurable f ν) (h1 : ∫⁻ b, f b ∂ν ≠ ∞) (h2 : ∫⁻ b, f b ^ 2 ∂ν ≠ ∞)
    (h : (∫⁻ b, f b ∂ν) * ∫⁻ b, f b ^ 3 ∂ν ≤ (∫⁻ b, f b ^ 2 ∂ν) ^ 2) :
    ∀ᵐ b ∂ν, f b = 0 ∨ f b = (∫⁻ b, f b ^ 2 ∂ν) / ∫⁻ b, f b ∂ν := by
  rcases eq_or_ne (∫⁻ b, f b ∂ν) 0 with h0 | h0
  · exact ((lintegral_eq_zero_iff' hf).1 h0).mono fun b hb ↦ .inl hb
  -- under the law of density `f / ∫ f`, the second moment of `f` is at most the square of its mean
  set m := ∫⁻ b, f b ∂ν with hm
  have hdens : AEMeasurable (fun b ↦ f b / m) ν := hf.div_const _
  have : IsProbabilityMeasure (ν.withDensity fun b ↦ f b / m) := by
    constructor
    simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, div_eq_mul_inv]
    rw [lintegral_mul_const'' _ hf, ← hm, ENNReal.mul_inv_cancel h0 h1]
  have hpow (k : ℕ) : ∫⁻ b, f b ^ k ∂(ν.withDensity fun b ↦ f b / m) =
      (∫⁻ b, f b ^ (k + 1) ∂ν) / m := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hdens (hf.pow_const k)]
    simp only [Pi.mul_apply, div_eq_mul_inv]
    rw [← lintegral_mul_const'' _ (hf.pow_const _)]
    exact lintegral_congr fun b ↦ by ring
  have hmean : ∫⁻ b, f b ∂(ν.withDensity fun b ↦ f b / m) = (∫⁻ b, f b ^ 2 ∂ν) / m := by
    simpa using hpow 1
  have hsq : ∫⁻ b, f b ^ 2 ∂(ν.withDensity fun b ↦ f b / m) ≤
      (∫⁻ b, f b ∂(ν.withDensity fun b ↦ f b / m)) ^ 2 := by
    rw [hpow 2, hmean, div_eq_mul_inv, div_eq_mul_inv]
    rw [mul_pow, sq m⁻¹, ← mul_assoc]
    gcongr
    rwa [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl h0) (.inl h1), mul_comm]
  have key := ae_eq_lintegral_of_lintegral_sq_le
    (hf.mono_ac (withDensity_absolutelyContinuous _ _))
    (hmean.trans_ne (ENNReal.div_ne_top h2 h0)) hsq
  rw [hmean, ae_withDensity_iff' hdens] at key
  filter_upwards [key] with b hb
  exact or_iff_not_imp_left.2 fun hb0 ↦ hb (ENNReal.div_ne_zero.2 ⟨hb0, h1⟩)

/-- **Change of measure at the cost of a bounded density**: if the probability measure `μ` is at
most `c • ν`, then `∫ |X| dμ ≤ √(c * ∫ X ^ 2 dν)` for a real random variable `X` that is
square-integrable under `ν`. -/
theorem integral_abs_le_sqrt_mul_integral_sq_of_le_smul {ν : Measure β} {c : NNReal}
    (h : μ ≤ c • ν) (hX : MemLp X 2 ν) : ∫ b, |X b| ∂μ ≤ √(c * ∫ b, X b ^ 2 ∂ν) := by
  have hXc : MemLp X 2 (c • ν) := hX.smul_measure ENNReal.coe_ne_top
  refine Real.le_sqrt_of_sq_le ?_
  calc (∫ b, |X b| ∂μ) ^ 2 ≤ ∫ b, |X b| ^ 2 ∂μ :=
        sq_integral_le_integral_sq (hXc.mono_measure h).abs
    _ = ∫ b, X b ^ 2 ∂μ := by simp_rw [sq_abs]
    _ ≤ c * ∫ b, X b ^ 2 ∂ν :=
        integral_le_mul_integral_of_le_smul h (.of_forall fun _ ↦ sq_nonneg _) hXc.integrable_sq

/-- A real random variable bounded by `B` in absolute value almost surely has variance at most
`B ^ 2`. -/
theorem variance_le_sq_of_abs_le (hX : AEMeasurable X μ) (hXB : ∀ᵐ b ∂μ, |X b| ≤ B) :
    Var[X; μ] ≤ B ^ 2 :=
  (variance_le_sq_of_bounded (a := -B) (b := B) (hXB.mono fun _ ↦ abs_le.1) hX).trans_eq
    (by ring)

/-- A real random variable bounded by `B` in absolute value almost surely has standard deviation
at most `B`. -/
theorem sqrt_variance_le_of_abs_le (hX : AEMeasurable X μ) (hB : 0 ≤ B)
    (hXB : ∀ᵐ b ∂μ, |X b| ≤ B) : √Var[X; μ] ≤ B :=
  (Real.sqrt_le_left hB).2 (variance_le_sq_of_abs_le hX hXB)

/-- Two square-integrable real random variables within `D` of each other almost surely have
standard deviations within `D`: `√Var[X; μ] ≤ √Var[Y; μ] + D`. -/
theorem sqrt_variance_le_sqrt_variance_add_of_abs_sub_le (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    {D : ℝ} (hD : ∀ᵐ b ∂μ, |X b - Y b| ≤ D) :
    √Var[X; μ] ≤ √Var[Y; μ] + D := by
  have hD₀ : 0 ≤ D := by
    obtain ⟨b, hb⟩ := hD.exists
    exact (abs_nonneg _).trans hb
  have h := sqrt_variance_add_le hY (hX.sub hY)
  rw [add_sub_cancel] at h
  refine h.trans ?_
  gcongr
  exact sqrt_variance_le_of_abs_le (hX.sub hY).aemeasurable hD₀ hD

/-- **Comparison of the variances of two nearby bounded random variables**: if `|X| ≤ B` and
`|Y| ≤ B` almost surely and `|X - Y| ≤ d` almost surely, then `Var[X; μ] ≤ Var[Y; μ] + 4 B d`.
The difference `𝔼 (X ^ 2 - Y ^ 2) - (𝔼 X - 𝔼 Y) (𝔼 X + 𝔼 Y)` of the variances has two terms,
each at most `2 B d`. -/
theorem variance_le_variance_add_of_abs_sub_le (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hXB : ∀ᵐ b ∂μ, |X b| ≤ B) (hYB : ∀ᵐ b ∂μ, |Y b| ≤ B) {d : ℝ}
    (hXY : ∀ᵐ b ∂μ, |X b - Y b| ≤ d) :
    Var[X; μ] ≤ Var[Y; μ] + 4 * B * d := by
  have hXm : MemLp X 2 μ := .of_bound hX.aestronglyMeasurable B (hXB.mono fun _ h ↦ by
    rwa [Real.norm_eq_abs])
  have hYm : MemLp Y 2 μ := .of_bound hY.aestronglyMeasurable B (hYB.mono fun _ h ↦ by
    rwa [Real.norm_eq_abs])
  have hd : 0 ≤ d := by
    obtain ⟨b, hb⟩ := hXY.exists
    exact (abs_nonneg _).trans hb
  -- a bound `|f| ≤ c` almost surely bounds `|∫ f dμ|` by `c`
  have h_int {f : β → ℝ} {c : ℝ} (hf : ∀ᵐ b ∂μ, |f b| ≤ c) : |∫ b, f b ∂μ| ≤ c := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := f)
        (hf.mono fun b hb ↦ (Real.norm_eq_abs _).trans_le hb)
  have h₁ : μ[X ^ 2] - μ[Y ^ 2] ≤ 2 * B * d := by
    simp only [Pi.pow_apply]
    rw [← integral_sub hXm.integrable_sq hYm.integrable_sq]
    refine (le_abs_self _).trans (h_int ?_)
    filter_upwards [hXB, hYB, hXY] with b hXb hYb hXYb
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hXYb (abs_nonneg _)
      (by linarith [abs_nonneg (X b)])
  have h₂ : |μ[X] - μ[Y]| ≤ d := by
    rw [← integral_sub (hXm.integrable one_le_two) (hYm.integrable one_le_two)]
    exact h_int hXY
  have h₃ : |μ[X] + μ[Y]| ≤ 2 * B := by
    rw [← integral_add (hXm.integrable one_le_two) (hYm.integrable one_le_two)]
    refine h_int ?_
    filter_upwards [hXB, hYB] with b hXb hYb
    exact (abs_add_le _ _).trans (by linarith)
  have h₄ : -((μ[X] - μ[Y]) * (μ[X] + μ[Y])) ≤ d * (2 * B) :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul h₂ h₃ (abs_nonneg _) hd)
  rw [variance_eq_sub hXm, variance_eq_sub hYm]
  nlinarith

/-- **Perturbation of a Bernstein-type bound.** If `Y` satisfies the Bernstein-type bound
`|∫ Y dμ - ∫ Y dν| ≤ a √Var[Y; μ] + b`, with `a ≥ 0`, between two probability measures, and `X` is
uniformly within `d` of `Y`, then `|∫ X dμ - ∫ X dν| ≤ a √Var[X; μ] + (2 + a) d + b`. -/
theorem abs_integral_sub_integral_le_of_abs_sub_le {ν : Measure β} [IsProbabilityMeasure ν]
    (hXμ : MemLp X 2 μ) (hYμ : MemLp Y 2 μ) (hXν : Integrable X ν) (hYν : Integrable Y ν)
    {a b d : ℝ} (ha : 0 ≤ a) (hXY : ∀ x, |X x - Y x| ≤ d)
    (hY : |∫ x, Y x ∂μ - ∫ x, Y x ∂ν| ≤ a * √Var[Y; μ] + b) :
    |∫ x, X x ∂μ - ∫ x, X x ∂ν| ≤ a * √Var[X; μ] + (2 + a) * d + b := by
  -- the integrals of `X` and `Y` against a probability measure are within `d`
  have h_int {ρ : Measure β} [IsProbabilityMeasure ρ] (hX : Integrable X ρ)
      (hY : Integrable Y ρ) : |∫ x, X x ∂ρ - ∫ x, Y x ∂ρ| ≤ d := by
    rw [← integral_sub hX hY]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := ρ) (f := fun x ↦ X x - Y x)
        (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hXY x))
  have hμ := h_int (hXμ.integrable one_le_two) (hYμ.integrable one_le_two)
  have hν := h_int hXν hYν
  have hσ : a * √Var[Y; μ] ≤ a * (√Var[X; μ] + d) :=
    mul_le_mul_of_nonneg_left (sqrt_variance_le_sqrt_variance_add_of_abs_sub_le hYμ hXμ
      (ae_of_all _ fun x ↦ by rw [abs_sub_comm]; exact hXY x)) ha
  calc |∫ x, X x ∂μ - ∫ x, X x ∂ν|
      = |(∫ x, X x ∂μ - ∫ x, Y x ∂μ) - (∫ x, X x ∂ν - ∫ x, Y x ∂ν) +
          (∫ x, Y x ∂μ - ∫ x, Y x ∂ν)| := by ring_nf
    _ ≤ |∫ x, X x ∂μ - ∫ x, Y x ∂μ| + |∫ x, X x ∂ν - ∫ x, Y x ∂ν| +
          |∫ x, Y x ∂μ - ∫ x, Y x ∂ν| := (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ a * √Var[X; μ] + (2 + a) * d + b := by linarith

/-- **From the masses of the points to the integrals.** Let two finite measures on a finite type
satisfy the Bernstein-type bounds `|μ {i} - ν {i}| ≤ √(2 μ {i} x) + x / 3` at every point `i`. Then
for every function `f` with values in `[0, B]` and every `a > 0`,
`|∫ f dμ - ∫ f dν| ≤ a ∫ f dμ + B ((2 a)⁻¹ + 1 / 3) n x`, where `n` is the number of points: the
deviation is a small multiple of the integral itself, up to a term of order `x`. -/
theorem abs_integral_sub_integral_le_of_abs_measureReal_singleton_sub_le {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {μ ν : Measure ι} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : ι → ℝ} {B a x : ℝ} (hf : ∀ i, f i ∈ Set.Icc 0 B) (ha : 0 < a)
    (h : ∀ i, |μ.real {i} - ν.real {i}| ≤ √(2 * μ.real {i} * x) + x / 3) :
    |∫ i, f i ∂μ - ∫ i, f i ∂ν| ≤
      a * ∫ i, f i ∂μ + B * ((2 * a)⁻¹ + 1 / 3) * Fintype.card ι * x := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty]
  -- for `x < 0`, the bound at `i₀` would be negative
  have hx : 0 ≤ x := by
    by_contra! hx
    have h₀ := (abs_nonneg _).trans (h i₀)
    rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx.le)] at h₀
    linarith
  -- `√(2 m x) ≤ a m + x / (2 a)` by the inequality of arithmetic and geometric means
  have h_amgm (i : ι) : √(2 * μ.real {i} * x) ≤ a * μ.real {i} + (2 * a)⁻¹ * x := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h_eq : 4 * (a * μ.real {i}) * ((2 * a)⁻¹ * x) = 2 * μ.real {i} * x := by field_simp; ring
    linarith [four_mul_le_sq_add (a * μ.real {i}) ((2 * a)⁻¹ * x)]
  have h_term (i : ι) : |(μ.real {i} - ν.real {i}) * f i| ≤
      a * (μ.real {i} * f i) + B * ((2 * a)⁻¹ + 1 / 3) * x := by
    rw [abs_mul, abs_of_nonneg (hf i).1]
    calc _ ≤ (a * μ.real {i} + ((2 * a)⁻¹ + 1 / 3) * x) * f i := by
          gcongr
          · exact (hf i).1
          · linarith [h i, h_amgm i]
      _ = a * (μ.real {i} * f i) + f i * (((2 * a)⁻¹ + 1 / 3) * x) := by ring
      _ ≤ a * (μ.real {i} * f i) + B * (((2 * a)⁻¹ + 1 / 3) * x) := by
          gcongr
          exact (hf i).2
      _ = _ := by ring
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ h_term i).trans_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The variance is the least centred second moment: `Var[X; μ] ≤ ∫ (X - c) ^ 2 ∂μ` for every
`c`. -/
theorem variance_le_integral_sub_sq (hX : AEStronglyMeasurable X μ) (c : ℝ) :
    Var[X; μ] ≤ ∫ b, (X b - c) ^ 2 ∂μ := by
  have h := variance_le_expectation_sq (μ := μ) (X := fun b ↦ X b - c)
    (hX.sub aestronglyMeasurable_const)
  rwa [variance_sub_const hX c] at h

/-- A real random variable with values in `[c, d]` almost surely has variance at most
`(d - c) (𝔼 X - c)`; for `X ∈ [0, B]`, `Var[X; μ] ≤ B 𝔼 X`. This weakens the Bhatia–Davis
inequality `ProbabilityTheory.variance_le_sub_mul_sub`. -/
theorem variance_le_mul_integral_sub {c d : ℝ} (hX : AEMeasurable X μ)
    (h : ∀ᵐ b ∂μ, X b ∈ Set.Icc c d) : Var[X; μ] ≤ (d - c) * (μ[X] - c) := by
  have hm : μ[X] ∈ Set.Icc c d := integral_mem_Icc_of_ae_mem_Icc hX h
  refine (variance_le_sub_mul_sub h hX).trans ?_
  nlinarith [hm.1, hm.2]

/-- **Transport of the variance between two functions** [MDJKLV21, Lemma 12]: if `|X - Y| ≤ D`
almost surely, then `Var[X; μ] ≤ 2 Var[Y; μ] + 2 D 𝔼 |X - Y|`. The source states it for
functions with values in `[0, D]`. -/
theorem variance_le_two_mul_variance_add_mul_integral_abs_sub (hX : AEStronglyMeasurable X μ)
    (hY : MemLp Y 2 μ) {D : ℝ} (hD : ∀ᵐ b ∂μ, |X b - Y b| ≤ D) :
    Var[X; μ] ≤ 2 * Var[Y; μ] + 2 * D * ∫ b, |X b - Y b| ∂μ := by
  have hYc : Integrable (fun b ↦ (Y b - μ[Y]) ^ 2) μ := (hY.sub (memLp_const _)).integrable_sq
  have habs : Integrable (fun b ↦ |X b - Y b|) μ :=
    .of_bound (hX.sub hY.aestronglyMeasurable).norm D
      (hD.mono fun b hb ↦ by rwa [Real.norm_eq_abs, abs_abs])
  calc Var[X; μ] ≤ ∫ b, (X b - μ[Y]) ^ 2 ∂μ := variance_le_integral_sub_sq hX _
    _ ≤ ∫ b, (2 * D * |X b - Y b| + 2 * (Y b - μ[Y]) ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          ((habs.const_mul _).add (hYc.const_mul _)) ?_
        filter_upwards [hD] with b hb
        have hsq : (X b - Y b) ^ 2 ≤ D * |X b - Y b| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (X b - Y b)]
        nlinarith [sq_nonneg (X b - Y b - (Y b - μ[Y]))]
    _ = 2 * Var[Y; μ] + 2 * D * ∫ b, |X b - Y b| ∂μ := by
        rw [integral_add (habs.const_mul _) (hYc.const_mul _), integral_const_mul,
          integral_const_mul, variance_eq_integral hY.aestronglyMeasurable.aemeasurable]
        ring

/-- **Transport of the variance between two laws on a finite space** [MDJKLV21, Lemma 12]: for
probability measures `μ` and `ν` on a finite type and `f` with values in `[c, d]`,
`Var[f; ν] ≤ Var[f; μ] + (d - c) ^ 2 / 2 * ∑ x, |μ {x} - ν {x}|`. This sharpens the factor `3` of
the source to `1 / 2`. -/
theorem variance_le_variance_add_mul_sum_abs_sub {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ ν : Measure ι} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ι → ℝ} {c d : ℝ} (hf : ∀ x, f x ∈ Set.Icc c d) :
    Var[f; ν] ≤ Var[f; μ] + (d - c) ^ 2 / 2 * ∑ x, |μ.real {x} - ν.real {x}| := by
  have hfm : Measurable f := measurable_of_finite f
  set m := μ[f]
  have hm : m ∈ Set.Icc c d := integral_mem_Icc_of_ae_mem_Icc hfm.aemeasurable (.of_forall hf)
  -- the centred square `(f - m) ^ 2` has values in `[0, (d - c) ^ 2]`
  have hg x : (f x - m) ^ 2 ∈ Set.Icc 0 ((d - c) ^ 2) := sq_sub_mem_Icc_of_mem_Icc (hf x) hm
  have hsum (ρ : Measure ι) [IsProbabilityMeasure ρ] :
      ∫ x, (f x - m) ^ 2 ∂ρ = ∑ x, ρ.real {x} * (f x - m) ^ 2 := by
    simp [integral_fintype Integrable.of_finite]
  have hμ : Var[f; μ] = ∑ x, μ.real {x} * (f x - m) ^ 2 := by
    rw [variance_eq_integral hfm.aemeasurable, hsum]
  -- subtracting the constant `(d - c) ^ 2 / 2` does not change the difference of the sums
  have hshift : ∑ x, ν.real {x} * (f x - m) ^ 2 - ∑ x, μ.real {x} * (f x - m) ^ 2
      = ∑ x, (ν.real {x} - μ.real {x}) * ((f x - m) ^ 2 - (d - c) ^ 2 / 2) := by
    have h1 : ∑ x, ν.real {x} = ∑ x, μ.real {x} := by simp
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]
    ring
  have hterm x : (ν.real {x} - μ.real {x}) * ((f x - m) ^ 2 - (d - c) ^ 2 / 2)
      ≤ (d - c) ^ 2 / 2 * |μ.real {x} - ν.real {x}| := by
    rw [abs_sub_comm]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm]
    gcongr
    rw [abs_le]
    constructor <;> linarith [(hg x).1, (hg x).2]
  calc Var[f; ν] ≤ ∑ x, ν.real {x} * (f x - m) ^ 2 := by
        rw [← hsum]; exact variance_le_integral_sub_sq hfm.aestronglyMeasurable m
    _ = Var[f; μ] + ∑ x, (ν.real {x} - μ.real {x}) * ((f x - m) ^ 2 - (d - c) ^ 2 / 2) := by
        rw [← hshift, hμ]; ring
    _ ≤ Var[f; μ] + (d - c) ^ 2 / 2 * ∑ x, |μ.real {x} - ν.real {x}| := by
        rw [Finset.mul_sum]
        exact add_le_add_right (Finset.sum_le_sum fun x _ ↦ hterm x) _

end ProbabilityTheory
