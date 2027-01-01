/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import LMLExplore.Probability.Moments.Tilted
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Tilted

/-!
# Real Gaussian distributions: density, moments, tilts and sub-Gaussianity

Complements to Mathlib's `ProbabilityTheory.gaussianReal`:

* `LMLExplore.gaussianPDFReal_comm`: the density of `𝒩(μ, v)` at `x` is the density of `𝒩(x, v)`
  at `μ`.
* `LMLExplore.log_gaussianPDFReal`: the logarithm of the Gaussian density is a quadratic
  polynomial.
* `LMLExplore.strictAntiOn_gaussianPDFReal`: the density of `𝒩(μ, v)`, for `v ≠ 0`, is strictly
  decreasing on `[μ, ∞)`.
* `LMLExplore.tendsto_gaussianPDFReal_atTop`: the Gaussian density tends to `0` at `+∞`.
* `LMLExplore.integrable_sub_mul_gaussianPDFReal`: `x ↦ (x - μ) φ x` is integrable.
* `LMLExplore.prod_gaussianPDFReal_mul_gaussianPDFReal_expect`: the likelihood ratio of two means,
  for a finite sample of a Gaussian law of variance `v`, is the ratio of the densities of the laws
  of the sample mean.
* `MeasureTheory.Integrable.locallyIntegrable_of_gaussianReal`: a function integrable for
  `𝒩(μ, v)`, with `v ≠ 0`, is locally integrable for the Lebesgue measure.
* `LMLExplore.isNegInvariant_gaussianReal`: a centered Gaussian law is invariant under `x ↦ -x`.
* `LMLExplore.integral_sub_gaussianReal`: for `X ∼ 𝒩(μ, v)` and every `c`, `𝔼[X - c] = μ - c`, with
  the integrability statement `LMLExplore.integrable_sub_gaussianReal`.
* `LMLExplore.integral_sub_sq_gaussianReal`: for `X ∼ 𝒩(μ, v)` and every `c`,
  `𝔼[(X - c) ^ 2] = v + (μ - c) ^ 2`, with the integrability statement
  `LMLExplore.integrable_sub_sq_gaussianReal`.
* `LMLExplore.integral_abs_sub_pow_three_gaussianReal_le`: for `X ∼ 𝒩(μ, v)`,
  `𝔼[|X - μ| ^ 3] ≤ 2 v √v`.
* `LMLExplore.integrable_exp_mul_sub_sq_gaussianReal_iff`,
  `LMLExplore.integrableExpSet_sub_sq_gaussianReal`, `LMLExplore.mgf_sub_sq_gaussianReal`,
  `LMLExplore.cgf_sub_sq_gaussianReal`: for `X ∼ 𝒩(μ, v)`, `exp (t (X - μ) ^ 2)` is integrable
  iff `2 v t < 1`, and then `𝔼[exp (t (X - μ) ^ 2)] = (√(1 - 2 v t))⁻¹`; for `v ≠ 0`, the set of
  these `t` is `(-∞, (2 v)⁻¹)`.
* `LMLExplore.mgf_sub_const_sq_gaussianReal`: for `X ∼ 𝒩(μ, v)`, every `x₀` and `2 v t < 1`,
  `𝔼[exp (t (X - x₀) ^ 2)] = (√(1 - 2 v t))⁻¹ exp ((μ - x₀) ^ 2 t / (1 - 2 v t))`, with the
  integrability statement `LMLExplore.integrable_exp_mul_sub_const_sq_gaussianReal`.
* `LMLExplore.zero_mem_interior_integrableExpSet_sub_sq_gaussianReal`: for `X ∼ 𝒩(μ, v)` and every
  `x₀`, `(X - x₀) ^ 2` has exponential moments of all orders in a neighbourhood of `0`.
* `LMLExplore.lintegral_ofReal_exp_mul_gaussianReal`: the moment generating function
  `exp (μ t + v t ^ 2 / 2)` of `𝒩(μ, v)`, as a lower integral.
* `LMLExplore.tilted_mul_sub_sq_gaussianReal`: for `2 v t < 1`, tilting `𝒩(μ, v)` by
  `x ↦ t (x - μ) ^ 2` gives `𝒩(μ, v / (1 - 2 v t))`.
* `LMLExplore.integral_exp_neg_sq_div_two_gaussianReal`: for `X ∼ 𝒩(a, 1)`,
  `𝔼[exp (-X ^ 2 / 2)] = exp (-a ^ 2 / 4) / √2`.
* `LMLExplore.gaussianReal_absolutelyContinuous_gaussianReal`: two real Gaussian laws with nonzero
  variances are mutually absolutely continuous.
* `LMLExplore.rnDeriv_gaussianReal_gaussianReal`: the Radon-Nikodym derivative of `𝒩(μ₁, v₁)` with
  respect to `𝒩(μ₂, v₂)`, for `v₂ ≠ 0`, is the ratio of their densities.
* `LMLExplore.gaussianReal_tilted_sub_div_mul`: for `v ≠ 0`, tilting `𝒩(m, v)` by
  `x ↦ (μ - m) x / v` gives `𝒩(μ, v)`.
* `LMLExplore.withDensity_ofReal_exp_gaussianReal`: for `v ≠ 0`, `𝒩(μ, v)` has the density
  `y ↦ exp ((μ - m) (y - (m + μ) / 2) / v)` with respect to `𝒩(m, v)`.
* `LMLExplore.lintegral_ofReal_exp_gaussianReal_self`: the integral of this function under
  `𝒩(μ, v)` is `exp ((μ - m) ^ 2 / v)`; for `v ≠ 0`, it is the second moment of the density under
  `𝒩(m, v)`.
* `LMLExplore.withDensity_ofReal_exp_mul_sub_sq_mul_gaussianReal`: for `-1 < t`, the measure with
  density `y ↦ exp (y s - y ^ 2 t / 2)` with respect to `𝒩(0, 1)` is a multiple of
  `𝒩(s / (1 + t), 1 / (1 + t))`. It is adapted from
  `EValuesResearch/Results/SecondOrderIdentification/ExplicitEvidence.lean` in
  `RemyDegenne/evalues_research` at commit `d64e10e`, an identity of densities for natural `t`.
* `LMLExplore.hasSubgaussianMGF_sub_of_hasLaw_gaussianReal`: a random variable with law `𝒩(μ, v)`
  is `v`-sub-Gaussian around its mean, in the sense of `ProbabilityTheory.HasSubgaussianMGF`.
* `LMLExplore.gaussianReal_map_sub_sq`: the law of `(X - m) ^ 2` for `X ∼ 𝒩(m, 1)` is the gamma
  law `gammaMeasure (1 / 2) (1 / 2)`, the chi-squared law with one degree of freedom.
* `ProbabilityTheory.iIndepFun.hasLaw_sum_gaussianReal`: a finite sum of independent random
  variables of laws `𝒩(μ i, v i)` has law `𝒩(∑ μ i, ∑ v i)`.

The limit and integrability facts about the density, with Tau Ceti's bound
`TauCeti.Probability.gaussianPDFReal_le` and derivative
`TauCeti.Probability.hasDerivAt_gaussianPDFReal`, are the ingredients of the Gaussian tail bounds in
`LMLExplore.Probability.Distributions.Gaussian.Tail`.
There, `integral_exp_neg_sq_div_two_gaussianReal` enters the bound on the expected inverse of the
Gaussian tail at a Gaussian point.
`log_gaussianPDFReal`, `integral_sub_sq_gaussianReal`,
`gaussianReal_absolutelyContinuous_gaussianReal` and `rnDeriv_gaussianReal_gaussianReal` are the
ingredients of the closed form of the relative entropy between Gaussian laws.
The exponential moments and tilts of `(X - μ) ^ 2` make the Gaussian laws of a fixed mean an
exponential family with sufficient statistic `x ↦ (x - μ) ^ 2`, parametrized by the variance
(`LMLExplore.Probability.Distributions.ExponentialFamily.Gaussian`).
`hasSubgaussianMGF_sub_of_hasLaw_gaussianReal` shows that Gaussian rewards satisfy the
sub-Gaussian noise assumption of Mathlib's concentration inequalities.
`iIndepFun.hasLaw_sum_gaussianReal` extends Mathlib's `gaussianReal_add_gaussianReal_of_indepFun`
from two to finitely many summands; it gives the law of the sum of the first `s` rewards of an arm
with Gaussian rewards.

## Implementation notes

`tendsto_gaussianPDFReal_atTop` is adapted from the LMLPapers project (Rémy Degenne),
`LMLPapers/LeanMachineLearning/ForMathlib/Probability/Distributions/Gaussian/Real.lean` in
<https://github.com/LeanMachineLearning/LMLPapers>.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped BigOperators NNReal

namespace LMLExplore

variable {μ : ℝ} {v : ℝ≥0}

/-- The mean and the point play symmetric roles in the Gaussian density. -/
lemma gaussianPDFReal_comm (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x = gaussianPDFReal x v μ := by
  simp only [gaussianPDFReal_def, sub_sq_comm]

/-- The logarithm of the density of `𝒩(μ, v)` is `-log (2πv) / 2 - (x - μ) ^ 2 / (2v)`. -/
lemma log_gaussianPDFReal (hv : v ≠ 0) (x : ℝ) :
    log (gaussianPDFReal μ v x) = -log (2 * π * v) / 2 - (x - μ) ^ 2 / (2 * v) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [gaussianPDFReal_def, log_mul (by positivity) (exp_pos _).ne', log_inv,
    log_sqrt (by positivity), log_exp]
  ring

/-- The density of `𝒩(μ, v)`, for `v ≠ 0`, is strictly decreasing to the right of its mean. -/
lemma strictAntiOn_gaussianPDFReal (μ : ℝ) (hv : v ≠ 0) :
    StrictAntiOn (gaussianPDFReal μ v) (Set.Ici μ) := fun x hx y _ hxy ↦ by
  have hx : 0 ≤ x - μ := sub_nonneg.2 hx
  simp only [gaussianPDFReal_def]
  gcongr

/-- The Gaussian density tends to `0` at `+∞`. -/
lemma tendsto_gaussianPDFReal_atTop (μ : ℝ) (v : ℝ≥0) :
    Tendsto (gaussianPDFReal μ v) atTop (𝓝 0) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianPDFReal_zero_var, Pi.zero_def]
    exact tendsto_const_nhds
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have h : Tendsto (fun x : ℝ ↦ (x - μ) ^ 2 / (2 * v)) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-μ)
      tendsto_id)).atTop_div_const (by positivity)
  have := (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (√(2 * π * v))⁻¹
  rw [mul_zero] at this
  refine this.congr fun x ↦ ?_
  simp [gaussianPDFReal_def, neg_div, sub_eq_add_neg]

/-- `x ↦ (x - μ) φ x` is integrable for the Gaussian density `φ = gaussianPDFReal μ v`. -/
lemma integrable_sub_mul_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x ↦ (x - μ) * gaussianPDFReal μ v x) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  have hv' : (0 : ℝ) < v := by positivity
  have : (fun x ↦ (x - μ) * gaussianPDFReal μ v x) =
      fun x ↦ (√(2 * π * v))⁻¹ * ((x - μ) * exp (-(1 / (2 * v)) * (x - μ) ^ 2)) := by
    funext x
    rw [gaussianPDFReal, show -(x - μ) ^ 2 / (2 * v) = -(1 / (2 * v)) * (x - μ) ^ 2 by ring]
    ring
  rw [this]
  exact ((integrable_mul_exp_neg_mul_sq (by positivity)).comp_sub_right μ).const_mul _

/-- **Sufficiency of the sample mean.** For a sample `x` of size `n` and two means `μ` and `ν`, the
ratio of the likelihoods `∏ i, gaussianPDFReal μ v (x i)` and `∏ i, gaussianPDFReal ν v (x i)` is
the ratio at the sample mean of the densities of `𝒩(μ, v / n)` and `𝒩(ν, v / n)`. The equality is
stated without quotients. It holds for `v = 0` and for the empty sample, where both sides are `0`.
-/
lemma prod_gaussianPDFReal_mul_gaussianPDFReal_expect {ι : Type*} [Fintype ι] (v : ℝ≥0)
    (x : ι → ℝ) (μ ν : ℝ) :
    (∏ i, gaussianPDFReal μ v (x i)) * gaussianPDFReal ν (v / Fintype.card ι) (𝔼 i, x i) =
      (∏ i, gaussianPDFReal ν v (x i)) * gaussianPDFReal μ (v / Fintype.card ι) (𝔼 i, x i) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have h : ∑ i, (x i - μ) ^ 2 + Fintype.card ι * (𝔼 i, x i - ν) ^ 2 =
      ∑ i, (x i - ν) ^ 2 + Fintype.card ι * (𝔼 i, x i - μ) ^ 2 := by
    have h1 : ∑ i, (x i - μ) ^ 2 - ∑ i, (x i - ν) ^ 2 =
        ∑ i, (2 * (ν - μ) * x i + (μ ^ 2 - ν ^ 2)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Fintype.card_mul_expect x] at h1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    linear_combination h1
  simp only [gaussianPDFReal_def, Finset.prod_mul_distrib, ← exp_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib, mul_mul_mul_comm _ (rexp _), ← exp_add]
  congr 2
  push_cast
  field_simp
  linear_combination -h

/-- A function that is integrable for a real Gaussian law of nonzero variance is locally integrable
for the Lebesgue measure. -/
lemma _root_.MeasureTheory.Integrable.locallyIntegrable_of_gaussianReal {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} (hf : Integrable f (gaussianReal μ v))
    (hv : v ≠ 0) :
    LocallyIntegrable f := by
  have hc : Continuous fun x ↦ (gaussianPDFReal μ v x)⁻¹ :=
    Continuous.inv₀ (by rw [gaussianPDFReal_def]; fun_prop)
      fun x ↦ (gaussianPDFReal_pos μ v x hv).ne'
  refine (((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    hv).1 hf).locallyIntegrable.continuous_smul hc).congr (ae_of_all _ fun x ↦ ?_)
  simp [inv_smul_smul₀ (gaussianPDFReal_pos μ v x hv).ne']

/-- A centered Gaussian law is invariant under `x ↦ -x`. -/
instance isNegInvariant_gaussianReal (v : ℝ≥0) : (gaussianReal 0 v).IsNegInvariant :=
  ⟨by simpa only [Measure.neg_def, neg_zero] using gaussianReal_map_neg (μ := 0) (v := v)⟩

/-- The difference to any point is integrable under `𝒩(μ, v)`. -/
lemma integrable_sub_gaussianReal (c : ℝ) :
    Integrable (fun x ↦ x - c) (gaussianReal μ v) :=
  ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const c)

/-- The mean of the difference to any point `c` under `𝒩(μ, v)` is `μ - c`. -/
@[simp]
lemma integral_sub_gaussianReal (c : ℝ) :
    ∫ x, x - c ∂gaussianReal μ v = μ - c := by
  simpa using integral_sub ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable le_rfl)
    (integrable_const c)

/-- The square of the distance to any point is integrable under `𝒩(μ, v)`. -/
lemma integrable_sub_sq_gaussianReal (c : ℝ) :
    Integrable (fun x ↦ (x - c) ^ 2) (gaussianReal μ v) :=
  ((memLp_id_gaussianReal 2).sub (memLp_const c)).integrable_sq

/-- The second moment of `𝒩(μ, v)` around any point `c` is `v + (μ - c) ^ 2`. -/
@[simp]
lemma integral_sub_sq_gaussianReal (c : ℝ) :
    ∫ x, (x - c) ^ 2 ∂gaussianReal μ v = v + (μ - c) ^ 2 := by
  -- Translate by `c`, then use `Var[X] = 𝔼[X ^ 2] - 𝔼[X] ^ 2` for `X ∼ 𝒩(μ - c, v)`.
  have hvar := variance_eq_sub (memLp_id_gaussianReal (μ := μ - c) (v := v) 2)
  simp only [variance_id_gaussianReal, id_eq, Pi.pow_apply, integral_id_gaussianReal] at hvar
  rw [← gaussianReal_map_sub_const c] at hvar
  rw [integral_map (by fun_prop) (by fun_prop)] at hvar
  linarith

/-- For `X ∼ 𝒩(μ, v)`, `𝔼[|X - μ| ^ 3] ≤ 2 v √v`. -/
lemma integral_abs_sub_pow_three_gaussianReal_le (μ : ℝ) (v : ℝ≥0) :
    ∫ x, |x - μ| ^ 3 ∂gaussianReal μ v ≤ 2 * v * √v := by
  have h : (2 * (v : ℝ)) ^ (((3 : ℕ) : ℝ) / 2) = 2 * v * √(2 * v) := by
    rw [rpow_div_two_eq_sqrt _ (by positivity), rpow_natCast, pow_succ, sq_sqrt (by positivity)]
  have h2 : Gamma ((((3 : ℕ) : ℝ) + 1) / 2) = 1 := by norm_num
  rw [TauCeti.Probability.integral_abs_sub_pow_gaussianReal, h, h2, mul_one,
    div_le_iff₀ (by positivity), mul_assoc _ (√_), ← sqrt_mul v.coe_nonneg, mul_comm 2 (v : ℝ)]
  gcongr
  linarith [two_le_pi]

/-! ### Exponential moments of the squared deviation -/

/-- The pointwise identity behind the exponential moments of `(X - μ) ^ 2` for `X ∼ 𝒩(μ, v)`: the
density of `𝒩(μ, v)` times `exp (t (x - μ) ^ 2)` is the Gaussian function
`exp (-((2 v)⁻¹ - t) (x - μ) ^ 2)` up to the factor `(√(2πv))⁻¹`. -/
private lemma gaussianPDFReal_mul_exp_mul_sub_sq (μ : ℝ) (v : ℝ≥0) (t x : ℝ) :
    gaussianPDFReal μ v x * exp (t * (x - μ) ^ 2) =
      (√(2 * π * v))⁻¹ * exp (-((2 * (v : ℝ))⁻¹ - t) * (x - μ) ^ 2) := by
  rw [gaussianPDFReal_def, mul_assoc, ← exp_add]
  congr 2
  ring

/-- For `v ≠ 0`, `t < (2 v)⁻¹` iff `2 v t < 1`: the two forms of the condition on `t` under which
`exp (t (X - μ) ^ 2)` is integrable for `X ∼ 𝒩(μ, v)`. -/
private lemma lt_inv_two_mul_iff (hv : v ≠ 0) {t : ℝ} : t < (2 * (v : ℝ))⁻¹ ↔ 2 * v * t < 1 := by
  rw [← one_div, lt_div_iff₀ (by positivity), mul_comm]

/-- The exponential moment `𝔼[exp (t (X - μ) ^ 2)]` of `X ∼ 𝒩(μ, v)` is finite iff
`2 v t < 1`. -/
@[simp]
lemma integrable_exp_mul_sub_sq_gaussianReal_iff (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x ↦ exp (t * (x - μ) ^ 2)) (gaussianReal μ v) ↔ 2 * v * t < 1 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [gaussianReal_zero_var] using integrable_dirac (a := μ) (by simp)
  have hc : (√(2 * π * v))⁻¹ ≠ 0 := by positivity
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff (measurable_gaussianPDF _ _)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, mul_comm (exp _), gaussianPDFReal_mul_exp_mul_sub_sq,
    integrable_const_mul_iff (IsUnit.mk0 _ hc)]
  -- Translate by `μ` and use the integrability criterion of the Gaussian function.
  have h_iff : Integrable (fun x ↦ exp (-((2 * (v : ℝ))⁻¹ - t) * (x - μ) ^ 2)) ↔
      Integrable (fun x : ℝ ↦ exp (-((2 * (v : ℝ))⁻¹ - t) * x ^ 2)) :=
    ⟨fun h ↦ by simpa using h.comp_add_right μ, fun h ↦ h.comp_sub_right μ⟩
  rw [h_iff, integrable_exp_neg_mul_sq_iff, sub_pos, lt_inv_two_mul_iff hv]

/-- For `v ≠ 0`, the set of `t` at which `exp (t (X - μ) ^ 2)` is integrable for `X ∼ 𝒩(μ, v)` is
`(-∞, (2 v)⁻¹)`. -/
@[simp]
lemma integrableExpSet_sub_sq_gaussianReal (μ : ℝ) (hv : v ≠ 0) :
    integrableExpSet (fun x ↦ (x - μ) ^ 2) (gaussianReal μ v) = Set.Iio (2 * (v : ℝ))⁻¹ := by
  ext t
  rw [Set.mem_Iio, lt_inv_two_mul_iff hv]
  exact integrable_exp_mul_sub_sq_gaussianReal_iff μ v t

/-- The moment generating function of `(X - x₀) ^ 2` for `X ∼ 𝒩(μ, v)` is
`t ↦ (√(1 - 2 v t))⁻¹ exp ((μ - x₀) ^ 2 t / (1 - 2 v t))` on `2 v t < 1`. -/
lemma mgf_sub_const_sq_gaussianReal (x₀ μ : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 2 * v * t < 1) :
    mgf (fun x ↦ (x - x₀) ^ 2) (gaussianReal μ v) t =
      (√(1 - 2 * v * t))⁻¹ * exp ((μ - x₀) ^ 2 * t / (1 - 2 * v * t)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianReal_zero_var, mgf_dirac', mul_comm]
  have hv' : (0 : ℝ) < v := by positivity
  have h_map : gaussianReal μ v =
      (gaussianReal ((μ - x₀) / √v) 1).map fun y ↦ √v * y + x₀ := by
    rw [← Function.comp_def (· + x₀) (√v * ·), ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · field_simp; ring
    · ext; simp
  have h_sq (y : ℝ) : (√v * y + x₀ - x₀) ^ 2 = v * y ^ 2 := by
    rw [add_sub_cancel_right, mul_pow, sq_sqrt hv'.le]
  rw [h_map, mgf_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, h_sq]
  rw [mgf_const_mul, TauCeti.Probability.mgf_sq_gaussianReal_one _ (by linarith), neg_div,
    rpow_neg (by linarith), ← sqrt_eq_rpow, div_pow, sq_sqrt hv'.le]
  congr 3
  · ring
  · field_simp
  · ring

/-- For `X ∼ 𝒩(μ, v)` and every `x₀`, `exp (t (X - x₀) ^ 2)` is integrable when `2 v t < 1`. -/
lemma integrable_exp_mul_sub_const_sq_gaussianReal (x₀ μ : ℝ) (v : ℝ≥0) {t : ℝ}
    (ht : 2 * v * t < 1) : Integrable (fun x ↦ exp (t * (x - x₀) ^ 2)) (gaussianReal μ v) := by
  refine not_imp_comm.1 integral_undef ?_
  rw [← mgf, mgf_sub_const_sq_gaussianReal x₀ μ v ht]
  have : 0 < 1 - 2 * v * t := by linarith
  positivity

/-- For `X ∼ 𝒩(μ, v)` and every `x₀`, the square `(X - x₀) ^ 2` has exponential moments of all
orders in a neighbourhood of `0`. -/
lemma zero_mem_interior_integrableExpSet_sub_sq_gaussianReal (x₀ μ : ℝ) (v : ℝ≥0) :
    0 ∈ interior (integrableExpSet (fun x ↦ (x - x₀) ^ 2) (gaussianReal μ v)) := by
  rw [mem_interior_iff_mem_nhds]
  have h_cont : ContinuousAt (fun t : ℝ ↦ 2 * v * t) 0 := by fun_prop
  filter_upwards [h_cont.eventually_lt_const (u := 1) (by simp)] with t ht
  exact integrable_exp_mul_sub_const_sq_gaussianReal x₀ μ v ht

/-- The moment generating function of `(X - μ) ^ 2` for `X ∼ 𝒩(μ, v)` is
`t ↦ (√(1 - 2 v t))⁻¹` on `2 v t < 1`. -/
@[simp]
lemma mgf_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 2 * v * t < 1) :
    mgf (fun x ↦ (x - μ) ^ 2) (gaussianReal μ v) t = (√(1 - 2 * v * t))⁻¹ := by
  simpa using mgf_sub_const_sq_gaussianReal μ μ v ht

/-- The cumulant generating function of `(X - μ) ^ 2` for `X ∼ 𝒩(μ, v)` is
`t ↦ -log (1 - 2 v t) / 2` on `2 v t < 1`. -/
@[simp]
lemma cgf_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 2 * v * t < 1) :
    cgf (fun x ↦ (x - μ) ^ 2) (gaussianReal μ v) t = -log (1 - 2 * v * t) / 2 := by
  rw [cgf, mgf_sub_sq_gaussianReal μ v ht, log_inv, log_sqrt (by linarith)]
  ring

/-- The moment generating function of `𝒩(μ, v)`, as a lower integral:
`∫⁻ exp (t x) ∂𝒩(μ, v) = exp (μ t + v t ^ 2 / 2)`. -/
lemma lintegral_ofReal_exp_mul_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (t * x)) ∂gaussianReal μ v =
      ENNReal.ofReal (exp (μ * t + v * t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t)
    (ae_of_all _ fun _ ↦ (exp_pos _).le)]
  exact congrArg ENNReal.ofReal (congrFun mgf_fun_id_gaussianReal t)

/-- Tilting a Gaussian law by `x ↦ t (x - μ) ^ 2` rescales its variance and keeps its mean: for
`2 v t < 1`, `𝒩(μ, v)` tilted by `x ↦ t (x - μ) ^ 2` is `𝒩(μ, v / (1 - 2 v t))`. For `v = 0`,
both sides are the Dirac mass at `μ`. -/
@[simp]
lemma tilted_mul_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) {t : ℝ} (ht : 2 * v * t < 1) :
    (gaussianReal μ v).tilted (fun x ↦ t * (x - μ) ^ 2) =
      gaussianReal μ (v / (1 - 2 * v * t)).toNNReal := by
  rcases eq_or_ne v 0 with rfl | hv
  · -- The Dirac mass at `μ` is unchanged by tilting.
    simp only [gaussianReal_zero_var, NNReal.coe_zero, zero_div, Real.toNNReal_zero]
    rw [tilted_congr (ae_eq_dirac fun x ↦ t * (x - μ) ^ 2)]
    -- `Function.const ℝ (t * (μ - μ) ^ 2)` is `fun _ ↦ t * (μ - μ) ^ 2` by definition.
    exact tilted_const _ _
  have hv₀ : (0 : ℝ) < v := by positivity
  have hs : 0 < 1 - 2 * v * t := by linarith
  have hv' : (v / (1 - 2 * v * t)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  rw [Measure.tilted, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv',
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  have h_mgf : ∫ y, exp (t * (y - μ) ^ 2) ∂(volume.withDensity (gaussianPDF μ v)) =
      (√(1 - 2 * v * t))⁻¹ := by
    rw [← gaussianReal_of_var_ne_zero _ hv]
    exact mgf_sub_sq_gaussianReal μ v ht
  simp only [Pi.mul_apply, gaussianPDF_def] at h_mgf ⊢
  rw [h_mgf, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  -- `φ_v(x) exp (t (x - μ) ^ 2) √(1 - 2 v t) = φ_{v / (1 - 2 v t)}(x)`
  rw [div_inv_eq_mul, ← mul_assoc, gaussianPDFReal_mul_exp_mul_sub_sq, gaussianPDFReal_def,
    Real.coe_toNNReal _ (by positivity), mul_right_comm]
  congr 1
  · rw [mul_div_assoc', sqrt_div' _ hs.le]
    field_simp
  · congr 1
    field_simp

/-- `𝔼[exp (-X² / 2)] = exp (-a² / 4) / √2` for `X ∼ N(a, 1)`. -/
lemma integral_exp_neg_sq_div_two_gaussianReal (a : ℝ) :
    ∫ u, exp (-u ^ 2 / 2) ∂(gaussianReal a 1) = exp (-a ^ 2 / 4) / √2 := by
  have h := mgf_sub_const_sq_gaussianReal 0 a 1 (t := -1 / 2) (by norm_num)
  have h_two : 1 - 2 * ((1 : ℝ≥0) : ℝ) * (-1 / 2) = 2 := by norm_num
  rw [mgf, h_two] at h
  convert h using 1
  · congr with u
    ring_nf
  · rw [div_eq_inv_mul]
    ring_nf

section TwoGaussians

variable {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0}

/-- A real Gaussian distribution with nonzero variance is absolutely continuous with respect to
every real Gaussian distribution with nonzero variance. -/
lemma gaussianReal_absolutelyContinuous_gaussianReal (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    gaussianReal μ₁ v₁ ≪ gaussianReal μ₂ v₂ :=
  (gaussianReal_absolutelyContinuous μ₁ hv₁).trans (gaussianReal_absolutelyContinuous' μ₂ hv₂)

/-- The Radon-Nikodym derivative of `𝒩(μ₁, v₁)` with respect to `𝒩(μ₂, v₂)`, for `v₂ ≠ 0`, is
Lebesgue-almost everywhere the ratio of their densities. -/
lemma rnDeriv_gaussianReal_gaussianReal (μ₁ : ℝ) (v₁ : ℝ≥0) (μ₂ : ℝ) (hv₂ : v₂ ≠ 0) :
    (gaussianReal μ₁ v₁).rnDeriv (gaussianReal μ₂ v₂) =ᵐ[volume]
      fun x ↦ (gaussianPDF μ₂ v₂ x)⁻¹ * gaussianPDF μ₁ v₁ x := by
  rw [gaussianReal_of_var_ne_zero μ₂ hv₂]
  filter_upwards [Measure.rnDeriv_withDensity_right (gaussianReal μ₁ v₁) volume
    (measurable_gaussianPDF μ₂ v₂).aemeasurable
    (ae_of_all _ fun x ↦ (gaussianPDF_pos μ₂ hv₂ x).ne') (ae_of_all _ fun _ ↦ gaussianPDF_ne_top),
    rnDeriv_gaussianReal μ₁ v₁] with x hx hx'
  rw [hx, hx']

/-- For `v ≠ 0`, tilting `𝒩(m, v)` by `x ↦ (μ - m) x / v` gives `𝒩(μ, v)`. -/
theorem gaussianReal_tilted_sub_div_mul (m : ℝ) (hv : v ≠ 0) (μ : ℝ) :
    (gaussianReal m v).tilted ((μ - m) / v * ·) = gaussianReal μ v := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [TauCeti.Probability.gaussianReal_tilted_mul]
  congr 1
  field_simp
  ring

/-- **The likelihood ratio of two real Gaussian laws of the same variance** `v ≠ 0`: `𝒩(μ, v)` has
the density `y ↦ exp ((μ - m) (y - (m + μ) / 2) / v)` with respect to `𝒩(m, v)`. This density is
continuous in `(μ, m, y)`. -/
lemma withDensity_ofReal_exp_gaussianReal (m μ : ℝ) (hv : v ≠ 0) :
    (gaussianReal m v).withDensity
      (fun y ↦ ENNReal.ofReal (exp ((μ - m) * (y - (m + μ) / 2) / v))) = gaussianReal μ v := by
  have h := tilted_mul_eq_withDensity_of_mgf_eq_exp (X := id)
    (congrFun (mgf_id_gaussianReal (μ := m) (v := v)) ((μ - m) / v))
  refine Eq.trans ?_ (h.symm.trans (gaussianReal_tilted_sub_div_mul m hv μ))
  congr with y
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [id]
  field_simp
  ring_nf

/-- The integral under `𝒩(μ, v)` of `y ↦ exp ((μ - m) (y - (m + μ) / 2) / v)` is
`exp ((μ - m) ^ 2 / v)`. For `v ≠ 0`, this function is the density of `𝒩(μ, v)` with respect to
`𝒩(m, v)`, and its integral is `1` plus the chi-square divergence between the two laws. For
`v = 0`, both sides are `1`. -/
lemma lintegral_ofReal_exp_gaussianReal_self (m μ : ℝ) (v : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (exp ((μ - m) * (y - (m + μ) / 2) / v)) ∂gaussianReal μ v =
      ENNReal.ofReal (exp ((μ - m) ^ 2 / v)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have h (y : ℝ) : ENNReal.ofReal (exp ((μ - m) * (y - (m + μ) / 2) / v)) =
      ENNReal.ofReal (exp (-((μ - m) * ((m + μ) / 2) / v))) *
        ENNReal.ofReal (exp ((μ - m) / v * y)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    ring_nf
  simp_rw [h]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_ofReal_exp_mul_gaussianReal,
    ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  congr 2
  field_simp
  ring

end TwoGaussians

/-- For `-1 < t`, the measure with density `y ↦ exp (y s - y ^ 2 t / 2)` with respect to `𝒩(0, 1)`
is the Gaussian law `𝒩(s / (1 + t), 1 / (1 + t))` with mass `exp (s ^ 2 / (2 (1 + t))) / √(1 + t)`.
-/
lemma withDensity_ofReal_exp_mul_sub_sq_mul_gaussianReal {t : ℝ} (ht : -1 < t) (s : ℝ) :
    (gaussianReal 0 1).withDensity (fun y ↦ ENNReal.ofReal (exp (y * s - y ^ 2 * t / 2))) =
      ENNReal.ofReal ((√(1 + t))⁻¹ * exp (s ^ 2 / (2 * (1 + t)))) •
        gaussianReal (s / (1 + t)) (1 + t)⁻¹.toNNReal := by
  have h : 0 < 1 + t := by linarith
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ (by simpa using h),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  ext y
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  -- complete the square in the exponent
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ (inv_pos.2 h).le, NNReal.coe_one]
  rw [mul_assoc, ← exp_add, mul_mul_mul_comm, ← exp_add]
  congr 1
  · rw [mul_one, sqrt_mul (by positivity) (1 + t)⁻¹, sqrt_inv]
    field_simp
  · congr 1
    field_simp
    ring

/-- A random variable with law `𝒩(μ, v)` is `v`-sub-Gaussian around its mean `μ`. -/
lemma hasSubgaussianMGF_sub_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal μ v) P) :
    HasSubgaussianMGF (fun ω ↦ X ω - μ) v P := by
  have hY : HasLaw (fun ω ↦ X ω - μ) (gaussianReal 0 v) P := by
    simpa using gaussianReal_sub_const hX μ
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure_iff.mpr inferInstance
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← mgf_pos_iff, mgf_gaussianReal hY]
    exact exp_pos _
  · rw [mgf_gaussianReal hY, zero_mul, zero_add]

/-- The law of the squared deviation `(X - m) ^ 2` of `X ∼ 𝒩(m, 1)` is the gamma law of shape and
rate `1 / 2`, the chi-squared law with one degree of freedom: the law of the statistic of the
exponential family of `𝒩(m, 1)` with statistic `x ↦ (x - m) ^ 2`. -/
theorem gaussianReal_map_sub_sq (m : ℝ) :
    (gaussianReal m 1).map (fun x ↦ (x - m) ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  have h : gaussianReal m 1 = (gaussianReal 0 1).map (· + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  rw [h, Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
  simp_rw [add_sub_cancel_right]
  rw [TauCeti.Probability.gaussianReal_map_sq,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure one_pos]

end LMLExplore

namespace ProbabilityTheory.iIndepFun

/-- A finite sum of independent real random variables of laws `𝒩(m i, v i)` has the Gaussian law
`𝒩(∑ m i, ∑ v i)`. This extends `gaussianReal_add_gaussianReal_of_indepFun` to finitely many
summands. -/
theorem hasLaw_sum_gaussianReal {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (hX : iIndepFun X P) {m : ι → ℝ} {v : ι → ℝ≥0}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [gaussianReal_zero_var] using hasLaw_dirac_of_ae_eq (P := P) (ae_eq_refl _)
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have h_indep : IndepFun (X i) (fun ω ↦ ∑ j ∈ s, X j ω) P := by
      rw [← Finset.sum_fn]
      exact (hX.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hlaw j).aemeasurable) hi).symm
    exact ⟨(hlaw i).aemeasurable.add ih.aemeasurable,
      gaussianReal_add_gaussianReal_of_indepFun h_indep (hlaw i) ih⟩

end ProbabilityTheory.iIndepFun
