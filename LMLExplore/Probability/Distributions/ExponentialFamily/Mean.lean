/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
public import LMLExplore.Probability.Moments.IntegrableExpMul
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The mean parametrization of an exponential family

Let `ρ` be a measure on a measurable space `𝓧` and `T : 𝓧 → ℝ` a statistic which is not
`ρ`-almost everywhere constant, with log-partition function `ψ = cgf T ρ`. The mean of `T` under
the member `ρ_η = ρ.expFamily T η` of their exponential family is `ψ'(η)`, and the mean map `ψ'` is
strictly increasing on the interior of the natural-parameter set `integrableExpSet T ρ`. Its image
is the open interval of the *means* of the family, and its inverse `μ ↦ η(μ)` parametrizes the
family by the means: `μ ↦ ρ_η(μ)` is the member under which `T` has mean `μ`. This is how the
family appears in the bandit literature, where a model is a vector of means.

In the mean parametrization, the Kullback–Leibler divergence between two members is
`d(μ, μ') = KL(ρ_η(μ), ρ_η(μ')) = ψ(η(μ')) - ψ(η(μ)) - μ (η(μ') - η(μ))`. It is nonnegative, zero
exactly on the diagonal, continuous on the pairs of means, strictly convex in its first argument
and, in each argument, strictly decreasing below the other argument and strictly increasing above
it. It is not convex in its second argument in general (exponential distributions are a
counterexample). If `T` has variance at most `v` under the members with mean between `μ` and `μ'`,
then `d(μ, μ') ≥ (μ - μ')² / (2 v)`, the divergence between Gaussian laws of variance `v`. For
weights `w i ≥ 0`, the weighted divergence `z ↦ ∑ i, w i d(μ i, z)` is minimal at the weighted mean
`m` of the `μ i`, by the compensation identity
`∑ i, w i d(μ i, z) = ∑ i, w i d(μ i, m) + (∑ i, w i) d(m, z)`. With the free mean first,
`z ↦ ∑ i, w i d(z, μ i)` is minimal at the mean `x` whose natural parameter is the weighted mean
of the `η(μ i)`, by the identity
`∑ i, w i d(z, μ i) = ∑ i, w i d(x, μ i) + (∑ i, w i) d(z, x)`; these sums are the error exponents
of static allocations in fixed-budget identification, where the alternative comes first. For two
distinct means `μ₀` and `μ₁`, the slope `x* = (ψ(η(μ₀)) - ψ(η(μ₁))) / (η(μ₀) - η(μ₁))` of `ψ` is a
mean of the family with natural parameter strictly between `η(μ₀)` and `η(μ₁)`, at the same
divergence `d(x*, μ₀) = d(x*, μ₁)` from both: the Chernoff information of the two members
[Che52; CT06, Section 11.9]. The function `d` is the divergence of the transportation costs and
of the generalized likelihood ratio statistics of identification in bandits with arms in an
exponential family, for example in A. Garivier and E. Kaufmann, *Optimal best arm identification
with fixed confidence*, COLT 2016.

The lemmas `expFamilyPairCost_le_of_mem_expFamilyMeans`, `continuousAt_expFamilyDiv_div` and
`expFamilyDiv_div_pos` are adapted from the formalization Garivier2016Optimal
(`github.com/RemyDegenne/Garivier2016Optimal`, file
`Garivier2016Optimal/ForLMLExplore/Identification/Task/BestArmScalar.lean`, commit
`25fa4a8c0924ffe015f41f22aff90acc9a270076`, by Rémy Degenne, Apache 2.0) of the paper above.
The lemmas on the divergence with the free mean first and on the Chernoff point are adapted from
the formalization Degenne2023Existence (`github.com/RemyDegenne/Degenne2023Existence`, file
`Degenne2023Existence/ForLMLExplore/Probability/Distributions/ExponentialFamily/Mean.lean`,
commit `a4244176eae7d9dd79c5c082f361c3b3b2541c0f`, by Rémy Degenne, Apache 2.0) of R. Degenne,
*On the existence of a complexity in fixed budget bandit identification*, COLT 2023. The lemmas
`tendsto_cgf_id_sub_mul_cocompact` and
`mem_expFamilyMeans_id_of_measure_Iio_ne_zero_of_measure_Ioi_ne_zero` are adapted from the file
`Degenne2023Existence/ForLMLExplore/Probability/LargeDeviations/Cramer.lean`, commit
`5afa57772d415c17cfd89de287fb004ca51d8fb3`, of the same formalization.

## Main definitions

* `MeasureTheory.Measure.expFamilyMeans ρ T`: the set of means `ψ'(η)` of `T` under the members
  of the exponential family of `ρ` and `T` with natural parameter in the interior of
  `integrableExpSet T ρ`.
* `MeasureTheory.Measure.natParam ρ T μ`: the natural parameter `η(μ)` of the member of mean `μ`.
* `MeasureTheory.Measure.expFamilyDiv ρ T μ μ'`: the divergence
  `d(μ, μ') = ψ(η(μ')) - ψ(η(μ)) - μ (η(μ') - η(μ))`.
* `MeasureTheory.Measure.expFamilyPairCost ρ T μ₁ μ₂ w₁ w₂`: the cost
  `w₁ d(μ₁, m) + w₂ d(μ₂, m)` of moving two means to their weighted mean
  `m = (w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)`.

## Main statements

* `MeasureTheory.Measure.isOpen_expFamilyMeans`,
  `MeasureTheory.Measure.convex_expFamilyMeans`: the means form an open interval.
* `MeasureTheory.Measure.integral_expFamily_natParam`: the member `ρ_η(μ)` has mean `μ`;
  `MeasureTheory.Measure.expFamily_natParam_integral_of_mem_image`: conversely, a member `ρ_η` is
  the member of its mean.
* `MeasureTheory.Measure.mem_image_expFamily_iff`: the members `ρ_η` are the members `ρ_η(μ)` of
  the means `μ` of the family.
* `MeasureTheory.Measure.mem_expFamilyMeans_id_of_measure_Iio_ne_zero_of_measure_Ioi_ne_zero`: for
  a finite measure on `ℝ` with every exponential moment, every level charged on both sides is a
  mean of the exponential family of the identity, the minimizer of the coercive function
  `t ↦ cgf id ν t - t x` (`MeasureTheory.Measure.tendsto_cgf_id_sub_mul_cocompact`) being its
  natural parameter.
* `MeasureTheory.Measure.not_ae_eq_const_of_measure_Iio_ne_zero_of_measure_Ioi_ne_zero`: a
  measure on `ℝ` charging both sides of a level is not a Dirac mass.
* `MeasureTheory.Measure.not_ae_eq_const_of_mem_expFamilyMeans`: a family with two distinct means
  has a statistic that is not almost everywhere constant.
* `MeasureTheory.Measure.monotoneOn_natParam`: the natural parameter is monotone in the mean.
* `MeasureTheory.Measure.strictMonoOn_natParam`, `MeasureTheory.Measure.hasDerivAt_natParam`: the
  natural parameter is strictly increasing and differentiable in the mean, with derivative
  `1 / ψ''(η(μ))`.
* `MeasureTheory.Measure.klDiv_expFamily_natParam`: `KL(ρ_η(μ), ρ_η(μ')) = d(μ, μ')`.
* `MeasureTheory.Measure.expFamilyDiv_nonneg`,
  `MeasureTheory.Measure.expFamilyDiv_eq_zero_iff`: `d(μ, μ') ≥ 0`, with equality iff
  `μ = μ'`.
* `MeasureTheory.Measure.mul_sub_cgf_eq_sub_expFamilyDiv`: the log-likelihood
  `θ μ - ψ(θ)` is `η(μ) μ - ψ(η(μ)) - d(μ, ψ'(θ))`.
* `MeasureTheory.Measure.mul_sub_mul_cgf_le_max_natParam_sub_expFamilyDiv`: for `s ≥ 1`
  observations of sum `S ≥ s μ`, the log-likelihood `θ S - s ψ(θ)` is at most that of
  `max θ η(μ)` minus `d(μ, min μ ψ'(θ))`.
* `MeasureTheory.Measure.continuousOn_expFamilyDiv`: `d` is continuous on the pairs of means.
* `MeasureTheory.Measure.lipschitzOnWith_expFamilyDiv_left`: `d(·, μ')` is Lipschitz on a segment
  of means containing `μ'`.
* `MeasureTheory.Measure.strictConvexOn_expFamilyDiv_left`: `d` is strictly convex in its first
  argument.
* `MeasureTheory.Measure.strictAntiOn_expFamilyDiv_left`,
  `MeasureTheory.Measure.strictMonoOn_expFamilyDiv_left`,
  `MeasureTheory.Measure.strictAntiOn_expFamilyDiv_right`,
  `MeasureTheory.Measure.strictMonoOn_expFamilyDiv_right`: in each argument, `d` is strictly
  decreasing below the other argument and strictly increasing above it.
* `MeasureTheory.Measure.expFamilyDiv_le_expFamilyDiv_of_mem_uIcc`: `d(μ, γ) ≤ d(μ, x)` for a mean
  `γ` between `μ` and a mean `x`.
* `MeasureTheory.Measure.exists_mem_Icc_expFamilyDiv_eq`: between two means `μ' ≤ μ` there is a
  mean `z` with `d(μ, z) = d(μ', z)`.
* `MeasureTheory.Measure.expFamilyDiv_le_expFamilyDiv_left_of_mem_uIcc`: `d(γ, μ) ≤ d(x, μ)` for
  a mean `γ` between `μ` and a mean `x`.
* `MeasureTheory.Measure.exists_expFamilyDiv_le_and_expFamilyDiv_le`: for means with
  `(y₀ - y₁) (μ₀ - μ₁) ≤ 0`, some mean `z` has `d(z, μ₀) ≤ d(y₀, μ₀)` and `d(z, μ₁) ≤ d(y₁, μ₁)`.
* `MeasureTheory.Measure.sq_div_le_expFamilyDiv`,
  `MeasureTheory.Measure.ofReal_sq_div_le_klDiv_expFamily_natParam`: the sub-Gaussian
  comparison `d(μ, μ') ≥ (μ - μ')² / (2 v)` when `T` has variance at most `v` under the members
  with mean strictly between `μ` and `μ'`.
* `MeasureTheory.Measure.sum_mul_expFamilyDiv_eq`: the compensation identity
  `∑ i, w i d(μ i, z) = ∑ i, w i d(μ i, m) + (∑ i, w i) d(m, z)` for the weighted mean `m`.
* `MeasureTheory.Measure.sum_mul_expFamilyDiv_le`: for nonnegative weights, the weighted mean
  minimizes the weighted divergence `z ↦ ∑ i, w i d(μ i, z)` over the means of the family.
* `MeasureTheory.Measure.div_mem_expFamilyMeans`: a weighted mean of two means of the family is a
  mean of the family.
* `MeasureTheory.Measure.mul_expFamilyDiv_add_mul_expFamilyDiv_le_of_mul_eq`: the two-point case
  of `sum_mul_expFamilyDiv_le`.
* `MeasureTheory.Measure.expFamilyPairCost_le_mul_expFamilyDiv_add_mul_expFamilyDiv`: for
  `μ₂ ≤ μ₁` and nonnegative weights, `w₁ d(μ₁, x) + w₂ d(μ₂, y)` at means `x ≤ y` is at least its
  value `expFamilyPairCost` at `x = y = m`, the weighted mean of `μ₁` and `μ₂`; when
  `w₁ + w₂ > 0`, this is the minimum over these pairs.
* `MeasureTheory.Measure.expFamilyPairCost_le_of_mem_expFamilyMeans`: for nonnegative weights,
  `expFamilyPairCost` is at most `w₁ d(μ₁, z) + w₂ d(μ₂, z)` at every mean `z`, whatever the order
  of `μ₁` and `μ₂`.
* `MeasureTheory.Measure.continuousAt_expFamilyDiv_div`: the divergence `d(μ, m)` to the weighted
  mean `m` of two means is continuous in the weights at nonnegative weights that do not both
  vanish.
* `MeasureTheory.Measure.expFamilyDiv_div_pos`: for distinct means and `w₁ > 0`, the weighted mean
  `m` differs from `μ₂`, so that `d(μ₂, m) > 0`.
* `MeasureTheory.Measure.mul_expFamilyDiv_add_mul_expFamilyDiv_eq`: the two-point compensation
  identity `w₁ d(μ₁, z) + w₂ d(μ₂, z) = w₁ d(μ₁, m) + w₂ d(μ₂, m) + (w₁ + w₂) d(m, z)`.
* `MeasureTheory.Measure.strictMonoOn_expFamilyPairCost`: for distinct means and `w₁ > 0`, the
  cost `w₁ d(μ₁, m) + w₂ d(μ₂, m)` of moving them to their weighted mean `m` is strictly
  increasing in `w₂ ≥ 0`. `MeasureTheory.Measure.expFamilyPairCost_mono`: for any two means, it is
  monotone in the pair of nonnegative weights.
* `MeasureTheory.Measure.expFamilyPairCost_nonneg`, `MeasureTheory.Measure.expFamilyPairCost_pos`,
  `MeasureTheory.Measure.expFamilyPairCost_eq_zero`, `MeasureTheory.Measure.expFamilyPairCost_mul`:
  the cost of moving two means to their weighted mean is nonnegative, positive for distinct means
  and positive weights, zero when a weight vanishes, and homogeneous in the weights.
* `MeasureTheory.Measure.mul_eq_mul_of_expFamilyPairCost_midpoint_eq`: if that cost takes the
  same value at two pairs of weights and at their midpoint, then the two pairs are proportional.
* `MeasureTheory.Measure.continuousOn_expFamilyPairCost`: that cost is continuous in the means and
  the nonnegative weights.
* `MeasureTheory.Measure.sum_mul_expFamilyDiv_left_eq`: the compensation identity with the free
  mean first, `∑ i, w i d(z, μ i) = ∑ i, w i d(x, μ i) + (∑ i, w i) d(z, x)` for
  `(∑ i, w i) η(x) = ∑ i, w i η(μ i)`.
* `MeasureTheory.Measure.sum_mul_expFamilyDiv_left_le`: such an `x` minimizes
  `z ↦ ∑ i, w i d(z, μ i)` over the means of the family, for nonnegative weights.
* `MeasureTheory.Measure.mul_expFamilyDiv_add_mul_expFamilyDiv_left_le`: the two-point case, at
  the mean `ψ'(w₀ η(μ₀) + w₁ η(μ₁))`.
* `MeasureTheory.Measure.exists_mem_uIoo_deriv_cgf_eq_slope`: the slope `x*` of two distinct means
  is the mean of a natural parameter strictly between `η(μ₀)` and `η(μ₁)`.
* `MeasureTheory.Measure.expFamilyDiv_slope_eq`: `d(x*, μ₀) = d(x*, μ₁)`.
* `MeasureTheory.Measure.slope_cgf_natParam_eq_sub`,
  `MeasureTheory.Measure.slope_cgf_natParam_eq_add`:
  `x* = μ₀ - d(μ₀, μ₁) / (η(μ₀) - η(μ₁)) = μ₁ + d(μ₁, μ₀) / (η(μ₀) - η(μ₁))`.

## References

* [Che52] H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the
  sum of observations*, Annals of Mathematical Statistics 23, 1952.
* [CT06] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley, 2006.
-/

public section

open ProbabilityTheory InformationTheory Filter Set

open scoped Topology

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ} {η μ μ' : ℝ}

/-! ### The set of means and the natural parameter of a mean -/

/-- The set of means of the exponential family of `ρ` and `T`: the means `ψ'(η)` of `T` under the
members `ρ.expFamily T η` with natural parameter `η` in the interior of `integrableExpSet T ρ`,
where `ψ = cgf T ρ`. It is an interval, open when `T` is not `ρ`-almost everywhere constant
(`convex_expFamilyMeans`, `isOpen_expFamilyMeans`), and empty if that interior is. -/
noncomputable def expFamilyMeans (ρ : Measure 𝓧) (T : 𝓧 → ℝ) : Set ℝ :=
  deriv (cgf T ρ) '' interior (integrableExpSet T ρ)

/-- The natural parameter `η(μ)` of the member of mean `μ` of the exponential family of `ρ` and
`T`: the inverse of the mean map `ψ' = deriv (cgf T ρ)` on the interior of
`integrableExpSet T ρ`. The member of mean `μ` is `ρ.expFamily T (ρ.natParam T μ)`. The value is
meaningful for `μ ∈ ρ.expFamilyMeans T` only. -/
noncomputable def natParam (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (μ : ℝ) : ℝ :=
  Function.invFunOn (deriv (cgf T ρ)) (interior (integrableExpSet T ρ)) μ

/-- The Kullback–Leibler divergence in the mean parametrization of the exponential family of `ρ`
and `T`: `d(μ, μ') = ψ(η(μ')) - ψ(η(μ)) - μ (η(μ') - η(μ))`, with `ψ = cgf T ρ` and `η(μ)` the
natural parameter of the mean `μ`. For means `μ, μ'` of the family it is
`KL(ρ_η(μ), ρ_η(μ'))` (`klDiv_expFamily_natParam`). -/
noncomputable def expFamilyDiv (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (μ μ' : ℝ) : ℝ :=
  cgf T ρ (ρ.natParam T μ') - cgf T ρ (ρ.natParam T μ) - μ * (ρ.natParam T μ' - ρ.natParam T μ)

lemma expFamilyMeans_def (ρ : Measure 𝓧) (T : 𝓧 → ℝ) :
    ρ.expFamilyMeans T = deriv (cgf T ρ) '' interior (integrableExpSet T ρ) := (rfl)

lemma natParam_def (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (μ : ℝ) :
    ρ.natParam T μ = Function.invFunOn (deriv (cgf T ρ)) (interior (integrableExpSet T ρ)) μ :=
  (rfl)

lemma expFamilyDiv_def (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (μ μ' : ℝ) :
    ρ.expFamilyDiv T μ μ' =
      cgf T ρ (ρ.natParam T μ') - cgf T ρ (ρ.natParam T μ) -
        μ * (ρ.natParam T μ' - ρ.natParam T μ) :=
  (rfl)

lemma mem_expFamilyMeans_iff :
    μ ∈ ρ.expFamilyMeans T ↔ ∃ η ∈ interior (integrableExpSet T ρ), deriv (cgf T ρ) η = μ :=
  Iff.rfl

lemma deriv_cgf_mem_expFamilyMeans (hη : η ∈ interior (integrableExpSet T ρ)) :
    deriv (cgf T ρ) η ∈ ρ.expFamilyMeans T :=
  mem_image_of_mem _ hη

/-- The exponential family of the zero measure has the single mean `0`. -/
@[simp]
lemma expFamilyMeans_zero_measure (T : 𝓧 → ℝ) : (0 : Measure 𝓧).expFamilyMeans T = {0} := by
  simp [expFamilyMeans_def, cgf_zero_measure, integrableExpSet]

section BothSides

variable {ν : Measure ℝ} {x : ℝ}

/-- A measure charging a set `s` that avoids `x` charges the points of `s` at distance at least
`1 / (k + 1)` from `x`, for some `k`. -/
private lemma exists_measure_diff_ball_ne_zero {s : Set ℝ} (hs : ν s ≠ 0) (hx : x ∉ s) :
    ∃ k : ℕ, ν (s \ Metric.ball x (1 / (k + 1))) ≠ 0 := by
  by_contra! h
  refine hs (measure_mono_null (fun y hy ↦ ?_) (measure_iUnion_null h))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 (ne_of_mem_of_not_mem hy hx))
  exact mem_iUnion.2 ⟨k, hy, fun h' ↦ (Metric.mem_ball.1 h').not_ge hk.le⟩

/-- **Coercivity of `t ↦ cgf id ν t - t x`.** For a finite measure `ν` on `ℝ` with every
exponential moment that charges both sides of `x`, the function `t ↦ cgf id ν t - t x` tends to
`∞` at `±∞`: if `ν` gives mass `q > 0` to both `(-∞, x - a]` and `[x + a, ∞)`, then
`cgf id ν t - t x ≥ log q + a |t|`. -/
lemma tendsto_cgf_id_sub_mul_cocompact [IsFiniteMeasure ν]
    (h_int : ∀ t, Integrable (fun y ↦ Real.exp (t * y)) ν) (hlt : ν (Iio x) ≠ 0)
    (hgt : ν (Ioi x) ≠ 0) :
    Tendsto (fun t ↦ cgf id ν t - t * x) (cocompact ℝ) atTop := by
  obtain ⟨k₁, hk₁⟩ := exists_measure_diff_ball_ne_zero hlt (lt_irrefl x)
  obtain ⟨k₂, hk₂⟩ := exists_measure_diff_ball_ne_zero hgt (lt_irrefl x)
  set a : ℝ := 1 / (max k₁ k₂ + 1)
  have ha : 0 < a := by positivity
  have h_sub (s : Set ℝ) {k : ℕ} (hk : k ≤ max k₁ k₂) :
      s \ Metric.ball x (1 / (k + 1)) ⊆ s \ Metric.ball x a :=
    sdiff_subset_sdiff_right (Metric.ball_subset_ball (by simp only [a]; gcongr))
  set q := min (ν.real (Iio x \ Metric.ball x a)) (ν.real (Ioi x \ Metric.ball x a))
  have hq : 0 < q := lt_min
    (ENNReal.toReal_pos (fun h ↦ hk₁ (measure_mono_null (h_sub _ (le_max_left _ _)) h))
      (measure_ne_top _ _))
    (ENNReal.toReal_pos (fun h ↦ hk₂ (measure_mono_null (h_sub _ (le_max_right _ _)) h))
      (measure_ne_top _ _))
  -- Markov's inequality on the side of `x` towards which `t` points.
  have h_bound (t : ℝ) : Real.log q + a * |t| ≤ cgf id ν t - t * x := by
    obtain ⟨s, hqs, hs⟩ : ∃ s, q ≤ ν.real s ∧ ∀ y ∈ s, t * x + a * |t| ≤ t * y := by
      rcases le_total 0 t with ht | ht
      · refine ⟨Ioi x \ Metric.ball x a, min_le_right _ _, fun y ⟨hxy, hy⟩ ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hxy), not_lt] at hy
        rw [abs_of_nonneg ht]
        nlinarith
      · refine ⟨Iio x \ Metric.ball x a, min_le_left _ _, fun y ⟨hxy, hy⟩ ↦ ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hxy), not_lt] at hy
        rw [abs_of_nonpos ht]
        nlinarith
    have h_mgf : Real.exp (t * x + a * |t|) * q ≤ mgf id ν t :=
      (mul_le_mul_of_nonneg_left (hqs.trans (measureReal_mono fun y hy ↦
        Real.exp_le_exp.2 (hs y hy))) (Real.exp_pos _).le).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ (Real.exp_pos _).le) (h_int t) _)
    have h_log := Real.log_le_log (by positivity) h_mgf
    rw [Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp] at h_log
    rw [cgf]
    linarith
  refine tendsto_atTop_mono h_bound (tendsto_atTop_add_const_left _ _ ?_)
  simpa only [Real.norm_eq_abs] using (tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop ha

/-- A measure on `ℝ` charging both sides of `x` is not a Dirac mass: the identity is not almost
everywhere equal to a constant. -/
lemma not_ae_eq_const_of_measure_Iio_ne_zero_of_measure_Ioi_ne_zero (hlt : ν (Iio x) ≠ 0)
    (hgt : ν (Ioi x) ≠ 0) (c : ℝ) : ¬ (id =ᵐ[ν] fun _ ↦ c) := by
  intro hc
  rcases le_or_gt x c with hxc | hcx
  · exact hlt (measure_mono_null (fun y (hy : y < x) ↦ (hy.trans_le hxc).ne) (ae_iff.1 hc))
  · exact hgt (measure_mono_null (fun y (hy : x < y) ↦ (hcx.trans hy).ne') (ae_iff.1 hc))

/-- **A level charged on both sides is a mean.** For a finite measure `ν` on `ℝ` with every
exponential moment that charges both sides of `x`, the level `x` is a mean `ψ'(η)` of the
exponential family of `ν` and the identity, with `ψ = cgf id ν`: the natural parameter `η` is a
minimizer of the coercive function `t ↦ ψ(t) - t x`. -/
lemma mem_expFamilyMeans_id_of_measure_Iio_ne_zero_of_measure_Ioi_ne_zero [IsFiniteMeasure ν]
    (h_int : ∀ t, Integrable (fun y ↦ Real.exp (t * y)) ν) (hlt : ν (Iio x) ≠ 0)
    (hgt : ν (Ioi x) ≠ 0) :
    x ∈ ν.expFamilyMeans id := by
  have hν : ν ≠ 0 := fun h ↦ hlt (by simp [h])
  have hS : interior (integrableExpSet id ν) = univ :=
    LMLExplore.interior_integrableExpSet_eq_univ h_int
  have h_cont : Continuous fun t ↦ cgf id ν t - t * x :=
    ((continuous_mgf h_int).log fun t ↦ (mgf_pos' hν (h_int t)).ne').sub (by fun_prop)
  obtain ⟨t, ht⟩ := h_cont.exists_forall_le (tendsto_cgf_id_sub_mul_cocompact h_int hlt hgt)
  refine mem_expFamilyMeans_iff.2 ⟨t, hS ▸ mem_univ t, ?_⟩
  have hd := (analyticAt_cgf (hS ▸ mem_univ t)).differentiableAt.hasDerivAt.sub
    (hasDerivAt_mul_const x)
  have := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall ht) hd
  linarith

end BothSides

lemma natParam_mem_interior_integrableExpSet (hμ : μ ∈ ρ.expFamilyMeans T) :
    ρ.natParam T μ ∈ interior (integrableExpSet T ρ) :=
  Function.invFunOn_mem hμ

/-- The mean map sends the natural parameter of a mean `μ` to `μ`. -/
@[simp]
lemma deriv_cgf_natParam (hμ : μ ∈ ρ.expFamilyMeans T) : deriv (cgf T ρ) (ρ.natParam T μ) = μ :=
  Function.invFunOn_eq hμ

/-- The statistic `T` has mean `μ` under the member `ρ_η(μ)` of the exponential family. -/
lemma integral_expFamily_natParam (hμ : μ ∈ ρ.expFamilyMeans T) :
    ∫ x, T x ∂(ρ.expFamily T (ρ.natParam T μ)) = μ := by
  rw [integral_expFamily (natParam_mem_interior_integrableExpSet hμ), deriv_cgf_natParam hμ]

/-- The mean of `T` under a member `ρ_η` of the family, with `η` in the interior of
`integrableExpSet T ρ`, is a mean of the family. -/
lemma integral_mem_expFamilyMeans_of_mem_image {Q : Measure 𝓧}
    (hQ : Q ∈ ρ.expFamily T '' interior (integrableExpSet T ρ)) :
    ∫ x, T x ∂Q ∈ ρ.expFamilyMeans T := by
  obtain ⟨η, hη, rfl⟩ := hQ
  rw [integral_expFamily hη]
  exact deriv_cgf_mem_expFamilyMeans hη

/-- The member `ρ_η(μ)` of mean `μ` is a member `ρ_η` of the family, with `η` in the interior of
`integrableExpSet T ρ`. -/
lemma expFamily_natParam_mem_image (hμ : μ ∈ ρ.expFamilyMeans T) :
    ρ.expFamily T (ρ.natParam T μ) ∈ ρ.expFamily T '' interior (integrableExpSet T ρ) :=
  mem_image_of_mem _ (natParam_mem_interior_integrableExpSet hμ)

/-- The means of an exponential family form a convex set. -/
lemma convex_expFamilyMeans : Convex ℝ (ρ.expFamilyMeans T) :=
  ((convex_integrableExpSet.interior.isPreconnected).image _
    analyticOnNhd_cgf.deriv.continuousOn).ordConnected.convex

/-- The interval between two means of an exponential family consists of means of the family. -/
lemma Icc_subset_expFamilyMeans (hμ' : μ' ∈ ρ.expFamilyMeans T) (hμ : μ ∈ ρ.expFamilyMeans T) :
    Icc μ' μ ⊆ ρ.expFamilyMeans T :=
  convex_expFamilyMeans.ordConnected.out hμ' hμ

/-- An exponential family with two distinct means has a statistic `T` that is not `ρ`-almost
everywhere constant: if `T = c` almost everywhere, then every member gives `T` the mean `c`. -/
theorem not_ae_eq_const_of_mem_expFamilyMeans (hμ : μ ∈ ρ.expFamilyMeans T)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) (h : μ ≠ μ') : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c := by
  intro c hc
  rcases eq_zero_or_neZero ρ with rfl | _
  · rw [expFamilyMeans_zero_measure, mem_singleton_iff] at hμ hμ'
    exact h (hμ.trans hμ'.symm)
  have h_eq {m : ℝ} (hm : m ∈ ρ.expFamilyMeans T) : m = c := by
    have := isProbabilityMeasure_expFamily
      (interior_subset (natParam_mem_interior_integrableExpSet hm))
    rw [← integral_expFamily_natParam hm,
      integral_congr_ae ((expFamily_absolutelyContinuous ρ T _).ae_le hc)]
    simp
  exact h ((h_eq hμ).trans (h_eq hμ').symm)

/-- The natural parameter is monotone in the mean. It is strictly increasing when `T` is not
`ρ`-almost everywhere constant (`strictMonoOn_natParam`). -/
theorem monotoneOn_natParam : MonotoneOn (ρ.natParam T) (ρ.expFamilyMeans T) := by
  intro x hx y hy hxy
  by_contra! h
  have hyx := monotoneOn_deriv_cgf (natParam_mem_interior_integrableExpSet hy)
    (natParam_mem_interior_integrableExpSet hx) h.le
  rw [deriv_cgf_natParam hx, deriv_cgf_natParam hy] at hyx
  exact h.ne (congrArg (ρ.natParam T) (le_antisymm hyx hxy))

/-- The natural parameter of the mean `ψ'(η)` is `η`. -/
@[simp]
lemma natParam_deriv_cgf (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hη : η ∈ interior (integrableExpSet T ρ)) :
    ρ.natParam T (deriv (cgf T ρ) η) = η :=
  (strictMonoOn_deriv_cgf hT).injOn.leftInvOn_invFunOn hη

/-- A member `Q = ρ_η` of the family, with `η` in the interior of `integrableExpSet T ρ`, is the
member `ρ_η(μ)` of its mean `μ = ∫ T ∂Q`. -/
lemma expFamily_natParam_integral_of_mem_image (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {Q : Measure 𝓧}
    (hQ : Q ∈ ρ.expFamily T '' interior (integrableExpSet T ρ)) :
    ρ.expFamily T (ρ.natParam T (∫ x, T x ∂Q)) = Q := by
  obtain ⟨η, hη, rfl⟩ := hQ
  rw [integral_expFamily hη, natParam_deriv_cgf hT hη]

/-- The members `ρ_η` of the family, with `η` in the interior of `integrableExpSet T ρ`, are the
members `ρ_η(μ)` of the means `μ` of the family. -/
lemma mem_image_expFamily_iff (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {Q : Measure 𝓧} :
    Q ∈ ρ.expFamily T '' interior (integrableExpSet T ρ) ↔
      ∃ μ ∈ ρ.expFamilyMeans T, ρ.expFamily T (ρ.natParam T μ) = Q :=
  ⟨fun hQ ↦ ⟨_, integral_mem_expFamilyMeans_of_mem_image hQ,
    expFamily_natParam_integral_of_mem_image hT hQ⟩,
    fun ⟨_, hμ, hQ⟩ ↦ hQ ▸ expFamily_natParam_mem_image hμ⟩

lemma image_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    ρ.natParam T '' ρ.expFamilyMeans T = interior (integrableExpSet T ρ) := by
  refine MapsTo.image_subset (fun _ hμ ↦ natParam_mem_interior_integrableExpSet hμ) |>.antisymm
    fun η hη ↦ ?_
  exact ⟨_, deriv_cgf_mem_expFamilyMeans hη, natParam_deriv_cgf hT hη⟩

/-- The means of the exponential family of `ρ` and a statistic `T` which is not `ρ`-almost
everywhere constant form an open set. -/
theorem isOpen_expFamilyMeans (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) : IsOpen (ρ.expFamilyMeans T) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨η, hη, rfl⟩
  rw [← (hasStrictDerivAt_deriv_cgf hη).map_nhds_eq (iteratedDeriv_two_cgf_pos hT hη).ne']
  exact image_mem_map (isOpen_interior.mem_nhds hη)

lemma expFamilyMeans_mem_nhds (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans T) :
    ρ.expFamilyMeans T ∈ 𝓝 μ :=
  (isOpen_expFamilyMeans hT).mem_nhds hμ

/-- For finitely many arms in nondegenerate exponential families `(ρ a, T a)`, the vectors of means
of the families form a neighbourhood of each of them. -/
lemma setOf_forall_mem_expFamilyMeans_mem_nhds {α : Type*} [Finite α] {ρ : α → Measure 𝓧}
    {T : α → 𝓧 → ℝ} (hT : ∀ a c, ¬ T a =ᵐ[ρ a] fun _ ↦ c) {μ : α → ℝ}
    (hμ : ∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) :
    {μ' : α → ℝ | ∀ a, μ' a ∈ (ρ a).expFamilyMeans (T a)} ∈ 𝓝 μ :=
  eventually_all.2 fun a ↦ (continuous_apply a).continuousAt.preimage_mem_nhds
    (expFamilyMeans_mem_nhds (hT a) (hμ a))

/-- The natural parameter is strictly increasing in the mean. -/
theorem strictMonoOn_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    StrictMonoOn (ρ.natParam T) (ρ.expFamilyMeans T) := fun x hx y hy hxy ↦ by
  rwa [← (strictMonoOn_deriv_cgf hT).lt_iff_lt (natParam_mem_interior_integrableExpSet hx)
    (natParam_mem_interior_integrableExpSet hy), deriv_cgf_natParam hx, deriv_cgf_natParam hy]

/-- Distinct means of the family have distinct natural parameters. -/
lemma natParam_ne_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans T)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) (h : μ ≠ μ') : ρ.natParam T μ ≠ ρ.natParam T μ' :=
  (strictMonoOn_natParam hT).injOn.ne hμ hμ' h

lemma continuousOn_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    ContinuousOn (ρ.natParam T) (ρ.expFamilyMeans T) := fun μ hμ ↦ by
  refine ((strictMonoOn_natParam hT).continuousAt_of_image_mem_nhds
    (expFamilyMeans_mem_nhds hT hμ) ?_).continuousWithinAt
  rw [image_natParam hT]
  exact isOpen_interior.mem_nhds (natParam_mem_interior_integrableExpSet hμ)

/-- The natural parameter is differentiable in the mean, with derivative `1 / ψ''(η(μ))`, the
inverse of the variance of `T` under the member of mean `μ`. -/
theorem hasDerivAt_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans T) :
    HasDerivAt (ρ.natParam T) (iteratedDeriv 2 (cgf T ρ) (ρ.natParam T μ))⁻¹ μ :=
  (hasStrictDerivAt_deriv_cgf (natParam_mem_interior_integrableExpSet hμ)).hasDerivAt
    |>.of_local_left_inverse
    ((continuousOn_natParam hT).continuousAt (expFamilyMeans_mem_nhds hT hμ))
    (iteratedDeriv_two_cgf_pos hT (natParam_mem_interior_integrableExpSet hμ)).ne'
    (eventually_of_mem (expFamilyMeans_mem_nhds hT hμ) fun _ ↦ deriv_cgf_natParam)

/-- The log-partition function at the natural parameter of the mean `x` has derivative
`μ / ψ''(η(μ))` in `x` at `μ`. -/
private lemma hasDerivAt_cgf_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : μ ∈ ρ.expFamilyMeans T) :
    HasDerivAt (fun x ↦ cgf T ρ (ρ.natParam T x))
      (μ * (iteratedDeriv 2 (cgf T ρ) (ρ.natParam T μ))⁻¹) μ := by
  have h :=
    (analyticOnNhd_cgf _ (natParam_mem_interior_integrableExpSet hμ)).differentiableAt.hasDerivAt
  rw [deriv_cgf_natParam hμ] at h
  exact h.comp μ (hasDerivAt_natParam hT hμ)

/-! ### The divergence in the mean parametrization -/

@[simp]
lemma expFamilyDiv_self (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (μ : ℝ) : ρ.expFamilyDiv T μ μ = 0 := by
  simp [expFamilyDiv_def]

/-- The Kullback–Leibler divergence between the members of means `μ` and `μ'` of an exponential
family, as a real number, is `d(μ, μ')`. -/
theorem toReal_klDiv_expFamily_natParam (hμ : μ ∈ ρ.expFamilyMeans T)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) :
    (klDiv (ρ.expFamily T (ρ.natParam T μ)) (ρ.expFamily T (ρ.natParam T μ'))).toReal =
      ρ.expFamilyDiv T μ μ' := by
  rw [toReal_klDiv_expFamily (natParam_mem_interior_integrableExpSet hμ)
    (interior_subset (natParam_mem_interior_integrableExpSet hμ')), deriv_cgf_natParam hμ,
    expFamilyDiv_def]

/-- **Kullback–Leibler divergence in the mean parametrization.** The divergence between the
members of means `μ` and `μ'` of an exponential family is
`d(μ, μ') = ψ(η(μ')) - ψ(η(μ)) - μ (η(μ') - η(μ))`. -/
theorem klDiv_expFamily_natParam (hμ : μ ∈ ρ.expFamilyMeans T)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) :
    klDiv (ρ.expFamily T (ρ.natParam T μ)) (ρ.expFamily T (ρ.natParam T μ')) =
      ENNReal.ofReal (ρ.expFamilyDiv T μ μ') := by
  rw [klDiv_expFamily (natParam_mem_interior_integrableExpSet hμ)
    (interior_subset (natParam_mem_interior_integrableExpSet hμ')),
    deriv_cgf_natParam hμ, expFamilyDiv_def]

/-- The log-likelihood `θ ↦ θ μ - ψ(θ)` of an observation of statistic `μ`, for a mean `μ`, is its
value at the natural parameter `η(μ)` minus the divergence `d(μ, ψ'(θ))`. -/
lemma mul_sub_cgf_eq_sub_expFamilyDiv (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (μ : ℝ)
    (hη : η ∈ interior (integrableExpSet T ρ)) :
    η * μ - cgf T ρ η = ρ.natParam T μ * μ - cgf T ρ (ρ.natParam T μ) -
      ρ.expFamilyDiv T μ (deriv (cgf T ρ) η) := by
  rw [expFamilyDiv_def, natParam_deriv_cgf hT hη]
  ring

/-- The log-partition function lies above its tangent line at the natural parameter of a mean
`μ`: `ψ(η(μ)) + μ (η - η(μ)) ≤ ψ(η)` for every natural parameter `η`, since the divergence from
`ρ_η(μ)` to `ρ_η` is nonnegative. -/
lemma cgf_natParam_add_mul_sub_le_cgf (hμ : μ ∈ ρ.expFamilyMeans T)
    (hη : η ∈ integrableExpSet T ρ) :
    cgf T ρ (ρ.natParam T μ) + μ * (η - ρ.natParam T μ) ≤ cgf T ρ η := by
  have h := cgf_add_deriv_cgf_mul_sub_le_cgf (natParam_mem_interior_integrableExpSet hμ) hη
  rwa [deriv_cgf_natParam hμ] at h

lemma expFamilyDiv_nonneg (hμ : μ ∈ ρ.expFamilyMeans T) (hμ' : μ' ∈ ρ.expFamilyMeans T) :
    0 ≤ ρ.expFamilyDiv T μ μ' := by
  rw [← toReal_klDiv_expFamily_natParam hμ hμ']
  exact ENNReal.toReal_nonneg

/-- For `s ≥ 1` observations of sum `S` with an empirical mean at least a mean `μ` of the family,
replacing the natural parameter `η` by `max η η(μ)` increases the log-likelihood `η S - s ψ(η)` by
at least `d(μ, min μ ψ'(η))`. -/
lemma mul_sub_mul_cgf_le_max_natParam_sub_expFamilyDiv {s S : ℝ} (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : μ ∈ ρ.expFamilyMeans T) (hs : 1 ≤ s) (hS : s * μ ≤ S)
    (hη : η ∈ interior (integrableExpSet T ρ)) :
    η * S - s * cgf T ρ η ≤
      max η (ρ.natParam T μ) * S - s * cgf T ρ (max η (ρ.natParam T μ)) -
        ρ.expFamilyDiv T μ (min μ (deriv (cgf T ρ) η)) := by
  have hημ := natParam_mem_interior_integrableExpSet hμ
  rcases le_total (ρ.natParam T μ) η with hle | hle
  · have h := monotoneOn_deriv_cgf hημ hη hle
    rw [deriv_cgf_natParam hμ] at h
    rw [min_eq_left h, max_eq_left hle, expFamilyDiv_self, sub_zero]
  · have h := monotoneOn_deriv_cgf hη hημ hle
    rw [deriv_cgf_natParam hμ] at h
    rw [min_eq_right h, max_eq_right hle]
    have hd := expFamilyDiv_nonneg hμ (deriv_cgf_mem_expFamilyMeans hη)
    have hlik := mul_sub_cgf_eq_sub_expFamilyDiv hT μ hη
    nlinarith [mul_le_mul_of_nonneg_left hS (sub_nonneg.2 hle), mul_le_mul_of_nonneg_right hs hd]

/-- The divergence `d(μ, μ')` between two means of the family vanishes iff `μ = μ'`. -/
theorem expFamilyDiv_eq_zero_iff (hμ : μ ∈ ρ.expFamilyMeans T)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) : ρ.expFamilyDiv T μ μ' = 0 ↔ μ = μ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ expFamilyDiv_self ρ T μ⟩
  have h_eq : ρ.expFamily T (ρ.natParam T μ) = ρ.expFamily T (ρ.natParam T μ') := by
    rw [← klDiv_eq_zero_iff, klDiv_expFamily_natParam hμ hμ', h, ENNReal.ofReal_zero]
  rw [← integral_expFamily_natParam hμ, ← integral_expFamily_natParam hμ', h_eq]

lemma expFamilyDiv_pos (hμ : μ ∈ ρ.expFamilyMeans T) (hμ' : μ' ∈ ρ.expFamilyMeans T)
    (h : μ ≠ μ') : 0 < ρ.expFamilyDiv T μ μ' :=
  (expFamilyDiv_nonneg hμ hμ').lt_of_ne' fun h0 ↦ h ((expFamilyDiv_eq_zero_iff hμ hμ').1 h0)

/-- The divergence `d(μ, μ')` is continuous on the pairs of means. -/
theorem continuousOn_expFamilyDiv (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ρ.expFamilyDiv T p.1 p.2)
      (ρ.expFamilyMeans T ×ˢ ρ.expFamilyMeans T) := by
  have hη := continuousOn_natParam hT
  have hψ : ContinuousOn (fun x ↦ cgf T ρ (ρ.natParam T x)) (ρ.expFamilyMeans T) :=
    analyticOnNhd_cgf.continuousOn.comp hη fun _ hx ↦ natParam_mem_interior_integrableExpSet hx
  have h₁ : MapsTo Prod.fst (ρ.expFamilyMeans T ×ˢ ρ.expFamilyMeans T) (ρ.expFamilyMeans T) :=
    fun _ hp ↦ hp.1
  have h₂ : MapsTo Prod.snd (ρ.expFamilyMeans T ×ˢ ρ.expFamilyMeans T) (ρ.expFamilyMeans T) :=
    fun _ hp ↦ hp.2
  simp_rw [expFamilyDiv_def]
  exact ((hψ.comp continuousOn_snd h₂).sub (hψ.comp continuousOn_fst h₁)).sub
    (continuousOn_fst.mul ((hη.comp continuousOn_snd h₂).sub (hη.comp continuousOn_fst h₁)))

/-- The derivative of `x ↦ d(x, μ')` at a mean `μ` is `η(μ) - η(μ')`. -/
theorem hasDerivAt_expFamilyDiv_left (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans T)
    (μ' : ℝ) :
    HasDerivAt (fun x ↦ ρ.expFamilyDiv T x μ') (ρ.natParam T μ - ρ.natParam T μ') μ := by
  have h := ((hasDerivAt_const μ (cgf T ρ (ρ.natParam T μ'))).sub
    (hasDerivAt_cgf_natParam hT hμ)).sub
    ((hasDerivAt_id' μ).mul
      ((hasDerivAt_const μ (ρ.natParam T μ')).sub (hasDerivAt_natParam hT hμ)))
  simp_rw [expFamilyDiv_def]
  convert h using 1
  simp only [Pi.sub_apply]
  ring

/-- The derivative of `y ↦ d(μ, y)` at a mean `μ'` is `(μ' - μ) / ψ''(η(μ'))`. -/
theorem hasDerivAt_expFamilyDiv_right (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (μ : ℝ)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) :
    HasDerivAt (fun y ↦ ρ.expFamilyDiv T μ y)
      ((μ' - μ) / iteratedDeriv 2 (cgf T ρ) (ρ.natParam T μ')) μ' := by
  have h := ((hasDerivAt_cgf_natParam hT hμ').sub
    (hasDerivAt_const μ' (cgf T ρ (ρ.natParam T μ)))).sub
    (((hasDerivAt_natParam hT hμ').sub (hasDerivAt_const μ' (ρ.natParam T μ))).const_mul μ)
  simp_rw [expFamilyDiv_def]
  convert h using 1
  ring

/-- The divergence `d(·, μ')` is Lipschitz on a segment `[a, b]` of means containing `μ'`, with the
constant `η(b) - η(a)`. -/
theorem lipschitzOnWith_expFamilyDiv_left (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {a b : ℝ}
    (ha : a ∈ ρ.expFamilyMeans T) (hb : b ∈ ρ.expFamilyMeans T) (hμ' : μ' ∈ Icc a b) :
    LipschitzOnWith (Real.toNNReal (ρ.natParam T b - ρ.natParam T a))
      (fun x ↦ ρ.expFamilyDiv T x μ') (Icc a b) := by
  have hmem := Icc_subset_expFamilyMeans ha hb
  have hmono := monotoneOn_natParam (ρ := ρ) (T := T)
  refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun x hx ↦
    (hasDerivAt_expFamilyDiv_left hT (hmem hx) μ').hasDerivWithinAt) fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  rw [abs_le]
  constructor <;> linarith [hmono ha (hmem hx) hx.1, hmono (hmem hx) hb hx.2,
    hmono ha (hmem hμ') hμ'.1, hmono (hmem hμ') hb hμ'.2]

/-- The divergence `d(μ, μ')` is strictly convex in its first argument `μ` on the means of the
family. -/
theorem strictConvexOn_expFamilyDiv_left (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (μ' : ℝ) :
    StrictConvexOn ℝ (ρ.expFamilyMeans T) fun x ↦ ρ.expFamilyDiv T x μ' := by
  refine StrictMonoOn.strictConvexOn_of_deriv convex_expFamilyMeans
    (fun x hx ↦ (hasDerivAt_expFamilyDiv_left hT hx μ').continuousAt.continuousWithinAt) ?_
  rw [(isOpen_expFamilyMeans hT).interior_eq]
  intro x hx y hy hxy
  rw [(hasDerivAt_expFamilyDiv_left hT hx μ').deriv,
    (hasDerivAt_expFamilyDiv_left hT hy μ').deriv]
  exact sub_lt_sub_right (strictMonoOn_natParam hT hx hy hxy) _

/-- The divergence `d(μ, μ')` is strictly decreasing in `μ` for `μ ≤ μ'`. -/
theorem strictAntiOn_expFamilyDiv_left (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) :
    StrictAntiOn (fun x ↦ ρ.expFamilyDiv T x μ') (ρ.expFamilyMeans T ∩ Iic μ') := by
  refine strictAntiOn_of_deriv_neg (convex_expFamilyMeans.inter (convex_Iic μ'))
    (fun x hx ↦ (hasDerivAt_expFamilyDiv_left hT hx.1 μ').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_inter, (isOpen_expFamilyMeans hT).interior_eq, interior_Iic] at hx
  rw [(hasDerivAt_expFamilyDiv_left hT hx.1 μ').deriv, sub_neg]
  exact strictMonoOn_natParam hT hx.1 hμ' hx.2

/-- The divergence `d(μ, μ')` is strictly increasing in `μ` for `μ' ≤ μ`. -/
theorem strictMonoOn_expFamilyDiv_left (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) :
    StrictMonoOn (fun x ↦ ρ.expFamilyDiv T x μ') (ρ.expFamilyMeans T ∩ Ici μ') := by
  refine strictMonoOn_of_deriv_pos (convex_expFamilyMeans.inter (convex_Ici μ'))
    (fun x hx ↦ (hasDerivAt_expFamilyDiv_left hT hx.1 μ').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_inter, (isOpen_expFamilyMeans hT).interior_eq, interior_Ici] at hx
  rw [(hasDerivAt_expFamilyDiv_left hT hx.1 μ').deriv, sub_pos]
  exact strictMonoOn_natParam hT hμ' hx.1 hx.2

/-- The divergence `d(μ, μ')` is strictly decreasing in `μ'` for `μ' ≤ μ`. -/
theorem strictAntiOn_expFamilyDiv_right (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (μ : ℝ) :
    StrictAntiOn (fun y ↦ ρ.expFamilyDiv T μ y) (ρ.expFamilyMeans T ∩ Iic μ) := by
  refine strictAntiOn_of_deriv_neg (convex_expFamilyMeans.inter (convex_Iic μ))
    (fun y hy ↦ (hasDerivAt_expFamilyDiv_right hT μ hy.1).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  rw [interior_inter, (isOpen_expFamilyMeans hT).interior_eq, interior_Iic] at hy
  rw [(hasDerivAt_expFamilyDiv_right hT μ hy.1).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.2 hy.2)
    (iteratedDeriv_two_cgf_pos hT (natParam_mem_interior_integrableExpSet hy.1))

/-- The divergence `d(μ, μ')` is strictly increasing in `μ'` for `μ ≤ μ'`. -/
theorem strictMonoOn_expFamilyDiv_right (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (μ : ℝ) :
    StrictMonoOn (fun y ↦ ρ.expFamilyDiv T μ y) (ρ.expFamilyMeans T ∩ Ici μ) := by
  refine strictMonoOn_of_deriv_pos (convex_expFamilyMeans.inter (convex_Ici μ))
    (fun y hy ↦ (hasDerivAt_expFamilyDiv_right hT μ hy.1).continuousAt.continuousWithinAt)
    fun y hy ↦ ?_
  rw [interior_inter, (isOpen_expFamilyMeans hT).interior_eq, interior_Ici] at hy
  rw [(hasDerivAt_expFamilyDiv_right hT μ hy.1).deriv]
  exact div_pos (sub_pos.2 hy.2)
    (iteratedDeriv_two_cgf_pos hT (natParam_mem_interior_integrableExpSet hy.1))

/-- The divergence from `μ` grows as the second argument moves away from `μ`: for means `γ` and
`x` of the family with `γ` between `μ` and `x`, `d(μ, γ) ≤ d(μ, x)`. -/
theorem expFamilyDiv_le_expFamilyDiv_of_mem_uIcc (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {γ x : ℝ}
    (hγ : γ ∈ ρ.expFamilyMeans T) (hx : x ∈ ρ.expFamilyMeans T) (h : γ ∈ uIcc μ x) :
    ρ.expFamilyDiv T μ γ ≤ ρ.expFamilyDiv T μ x := by
  rcases le_total μ x with hμx | hxμ
  · rw [uIcc_of_le hμx] at h
    exact (strictMonoOn_expFamilyDiv_right hT μ).monotoneOn ⟨hγ, h.1⟩ ⟨hx, hμx⟩ h.2
  · rw [uIcc_of_ge hxμ] at h
    exact (strictAntiOn_expFamilyDiv_right hT μ).antitoneOn ⟨hx, hxμ⟩ ⟨hγ, h.2⟩ h.1

/-- The divergence to `μ` grows as the first argument moves away from `μ`: for means `γ` and `x` of
the family with `γ` between `μ` and `x`, `d(γ, μ) ≤ d(x, μ)`. -/
theorem expFamilyDiv_le_expFamilyDiv_left_of_mem_uIcc (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {γ x : ℝ}
    (hμ : μ ∈ ρ.expFamilyMeans T) (hγ : γ ∈ ρ.expFamilyMeans T) (hx : x ∈ ρ.expFamilyMeans T)
    (h : γ ∈ uIcc μ x) :
    ρ.expFamilyDiv T γ μ ≤ ρ.expFamilyDiv T x μ := by
  rcases le_total μ x with hμx | hxμ
  · rw [uIcc_of_le hμx] at h
    exact (strictMonoOn_expFamilyDiv_left hT hμ).monotoneOn ⟨hγ, h.1⟩ ⟨hx, hμx⟩ h.2
  · rw [uIcc_of_ge hxμ] at h
    exact (strictAntiOn_expFamilyDiv_left hT hμ).antitoneOn ⟨hx, hxμ⟩ ⟨hγ, h.2⟩ h.1

/-- For means `y₀, y₁, μ₀, μ₁` of the family ordered in opposite ways, `(y₀ - y₁) (μ₀ - μ₁) ≤ 0`,
some mean `z` is at most as far from `μ₀` as `y₀` and from `μ₁` as `y₁`:
`d(z, μ₀) ≤ d(y₀, μ₀)` and `d(z, μ₁) ≤ d(y₁, μ₁)`. The intervals between `y₀` and `μ₀` and between
`y₁` and `μ₁` meet, at `z = max (min y₀ μ₀) (min y₁ μ₁)`. -/
theorem exists_expFamilyDiv_le_and_expFamilyDiv_le (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    {y₀ y₁ μ₀ μ₁ : ℝ} (hy₀ : y₀ ∈ ρ.expFamilyMeans T) (hy₁ : y₁ ∈ ρ.expFamilyMeans T)
    (hμ₀ : μ₀ ∈ ρ.expFamilyMeans T) (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (h : (y₀ - y₁) * (μ₀ - μ₁) ≤ 0) :
    ∃ z ∈ ρ.expFamilyMeans T, ρ.expFamilyDiv T z μ₀ ≤ ρ.expFamilyDiv T y₀ μ₀ ∧
      ρ.expFamilyDiv T z μ₁ ≤ ρ.expFamilyDiv T y₁ μ₁ := by
  set z := max (min y₀ μ₀) (min y₁ μ₁)
  have h_cross : min y₁ μ₁ ≤ max y₀ μ₀ ∧ min y₀ μ₀ ≤ max y₁ μ₁ := by
    rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(min_le_left _ _).trans (le_max_of_le_left (by linarith)),
        (min_le_right _ _).trans (le_max_of_le_right (by linarith))⟩
    · exact ⟨(min_le_right _ _).trans (le_max_of_le_right (by linarith)),
        (min_le_left _ _).trans (le_max_of_le_left (by linarith))⟩
  have hz₀ : z ∈ uIcc μ₀ y₀ := by
    rw [uIcc_comm]
    exact ⟨le_max_left _ _, max_le min_le_max h_cross.1⟩
  have hz₁ : z ∈ uIcc μ₁ y₁ := by
    rw [uIcc_comm]
    exact ⟨le_max_right _ _, max_le h_cross.2 min_le_max⟩
  have hz : z ∈ ρ.expFamilyMeans T := convex_expFamilyMeans.ordConnected.uIcc_subset hμ₀ hy₀ hz₀
  exact ⟨z, hz, expFamilyDiv_le_expFamilyDiv_left_of_mem_uIcc hT hμ₀ hz hy₀ hz₀,
    expFamilyDiv_le_expFamilyDiv_left_of_mem_uIcc hT hμ₁ hz hy₁ hz₁⟩

/-- Between two means `μ' ≤ μ` of the family there is a mean `z` at the same divergence from both,
`d(μ, z) = d(μ', z)`: the divergence `d(μ, ·) - d(μ', ·)` is continuous, nonnegative at `μ'` and
nonpositive at `μ`. -/
theorem exists_mem_Icc_expFamilyDiv_eq (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : μ ∈ ρ.expFamilyMeans T) (hμ' : μ' ∈ ρ.expFamilyMeans T) (h : μ' ≤ μ) :
    ∃ z ∈ Icc μ' μ, ρ.expFamilyDiv T μ z = ρ.expFamilyDiv T μ' z := by
  have h_sub := Icc_subset_expFamilyMeans hμ' hμ
  have h_cont (x : ℝ) (hx : x ∈ ρ.expFamilyMeans T) :
      ContinuousOn (fun z ↦ ρ.expFamilyDiv T x z) (Icc μ' μ) :=
    (continuousOn_expFamilyDiv hT).comp (continuousOn_const.prodMk continuousOn_id)
      fun z hz ↦ ⟨hx, h_sub hz⟩
  have h0 : (0 : ℝ) ∈ Icc (ρ.expFamilyDiv T μ μ - ρ.expFamilyDiv T μ' μ)
      (ρ.expFamilyDiv T μ μ' - ρ.expFamilyDiv T μ' μ') := by
    rw [expFamilyDiv_self, expFamilyDiv_self, zero_sub, sub_zero]
    exact ⟨neg_nonpos.2 (expFamilyDiv_nonneg hμ' hμ), expFamilyDiv_nonneg hμ hμ'⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' h ((h_cont μ hμ).sub (h_cont μ' hμ')) h0
  exact ⟨z, hz, sub_eq_zero.1 hz0⟩

/-! ### Comparison with the Gaussian divergence -/

/-- The derivative of `x ↦ d(x, μ') - (x - μ')² / (2 v)` at a mean `μ` is
`η(μ) - η(μ') - (μ - μ') / v`. -/
private lemma hasDerivAt_expFamilyDiv_sub_sq_div (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : μ ∈ ρ.expFamilyMeans T) (v : ℝ) :
    HasDerivAt (fun x ↦ ρ.expFamilyDiv T x μ' - (x - μ') ^ 2 / (2 * v))
      (ρ.natParam T μ - ρ.natParam T μ' - (μ - μ') / v) μ := by
  convert (hasDerivAt_expFamilyDiv_left hT hμ μ').sub
    ((((hasDerivAt_id' μ).sub_const μ').pow 2).div_const (2 * v)) using 1
  field_simp
  ring

/-- The function `x ↦ η(x) - η(μ') - (x - μ') / v` is monotone on an interval `[a, b]` of means
when `T` has variance at most `v` under the members whose mean lies in `(a, b)`: its derivative is
`1 / ψ''(η(x)) - 1 / v`. -/
private lemma monotoneOn_natParam_sub_div (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {a b v : ℝ}
    (hab : Icc a b ⊆ ρ.expFamilyMeans T)
    (hv : ∀ x ∈ Ioo a b, Var[T; ρ.expFamily T (ρ.natParam T x)] ≤ v) (μ' : ℝ) :
    MonotoneOn (fun x ↦ ρ.natParam T x - ρ.natParam T μ' - (x - μ') / v) (Icc a b) := by
  have h_deriv (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun x ↦ ρ.natParam T x - ρ.natParam T μ' - (x - μ') / v)
        ((iteratedDeriv 2 (cgf T ρ) (ρ.natParam T x))⁻¹ - 1 / v) x := by
    convert ((hasDerivAt_natParam hT (hab hx)).sub_const (ρ.natParam T μ')).sub
      (((hasDerivAt_id' x).sub_const μ').div_const v) using 1
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x hx ↦ (h_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h_deriv x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hη := natParam_mem_interior_integrableExpSet (hab (Ioo_subset_Icc_self hx))
  have h_le := hv x hx
  rw [variance_expFamily hη] at h_le
  rw [sub_nonneg, one_div]
  exact inv_anti₀ (iteratedDeriv_two_cgf_pos hT hη) h_le

/-- **Sub-Gaussian comparison.** If `T` has variance at most `v` under the members of the family
whose mean lies strictly between `μ` and `μ'`, then `d(μ, μ') ≥ (μ - μ')² / (2 v)`, the divergence
between the Gaussian laws of means `μ` and `μ'` and variance `v`. -/
theorem sq_div_le_expFamilyDiv (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hμ : μ ∈ ρ.expFamilyMeans T)
    (hμ' : μ' ∈ ρ.expFamilyMeans T) {v : ℝ}
    (hv : ∀ x ∈ uIoo μ μ', Var[T; ρ.expFamily T (ρ.natParam T x)] ≤ v) :
    (μ - μ') ^ 2 / (2 * v) ≤ ρ.expFamilyDiv T μ μ' := by
  rcases le_or_gt v 0 with hv0 | hv0
  · exact (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)).trans
      (expFamilyDiv_nonneg hμ hμ')
  -- `F x = d(x, μ') - (x - μ')² / (2 v)` vanishes at `μ'`, and its derivative `g` is monotone
  -- with `g μ' = 0`, so `F` is monotone above `μ'` and antitone below `μ'`
  set F := fun x ↦ ρ.expFamilyDiv T x μ' - (x - μ') ^ 2 / (2 * v)
  have hF (x : ℝ) (hx : x ∈ ρ.expFamilyMeans T) :=
    hasDerivAt_expFamilyDiv_sub_sq_div (μ' := μ') hT hx v
  suffices F μ' ≤ F μ by simp [F] at this; linarith
  have h_means := convex_expFamilyMeans (ρ := ρ) (T := T) |>.ordConnected
  rcases le_total μ' μ with h | h
  · rw [uIoo_of_ge h] at hv
    have hg := monotoneOn_natParam_sub_div hT (h_means.out hμ' hμ) hv μ'
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc μ' μ)
      (fun x hx ↦ (hF x (h_means.out hμ' hμ hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hF x (h_means.out hμ' hμ (interior_subset hx))).hasDerivWithinAt)
      (fun x hx ↦ ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    rw [interior_Icc] at hx
    simpa using hg (left_mem_Icc.2 h) (Ioo_subset_Icc_self hx) hx.1.le
  · rw [uIoo_of_le h] at hv
    have hg := monotoneOn_natParam_sub_div hT (h_means.out hμ hμ') hv μ'
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc μ μ')
      (fun x hx ↦ (hF x (h_means.out hμ hμ' hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hF x (h_means.out hμ hμ' (interior_subset hx))).hasDerivWithinAt)
      (fun x hx ↦ ?_) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
    rw [interior_Icc] at hx
    simpa using hg (Ioo_subset_Icc_self hx) (right_mem_Icc.2 h) hx.2.le

/-- **Sub-Gaussian comparison** for the Kullback–Leibler divergence: if `T` has variance at most
`v` under the members of the family whose mean lies strictly between `μ` and `μ'`, then the
divergence between the members of means `μ` and `μ'` is at least `(μ - μ')² / (2 v)`. -/
theorem ofReal_sq_div_le_klDiv_expFamily_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ : μ ∈ ρ.expFamilyMeans T) (hμ' : μ' ∈ ρ.expFamilyMeans T) {v : ℝ}
    (hv : ∀ x ∈ uIoo μ μ', Var[T; ρ.expFamily T (ρ.natParam T x)] ≤ v) :
    ENNReal.ofReal ((μ - μ') ^ 2 / (2 * v)) ≤
      klDiv (ρ.expFamily T (ρ.natParam T μ)) (ρ.expFamily T (ρ.natParam T μ')) := by
  rw [klDiv_expFamily_natParam hμ hμ']
  exact ENNReal.ofReal_le_ofReal (sq_div_le_expFamilyDiv hT hμ hμ' hv)

/-! ### Weighted divergences and weighted means -/

/-- **Compensation identity.** If `m` is the mean of the `μ i`, `i ∈ s`, weighted by `w`, that is
`(∑ i ∈ s, w i) * m = ∑ i ∈ s, w i * μ i`, then for every `z` the weighted divergence
`∑ i ∈ s, w i d(μ i, z)` is the weighted divergence to `m` plus `(∑ i ∈ s, w i) d(m, z)`. -/
lemma sum_mul_expFamilyDiv_eq {ι : Type*} (s : Finset ι) (w μ : ι → ℝ) {m : ℝ}
    (hm : (∑ i ∈ s, w i) * m = ∑ i ∈ s, w i * μ i) (z : ℝ) :
    ∑ i ∈ s, w i * ρ.expFamilyDiv T (μ i) z =
      ∑ i ∈ s, w i * ρ.expFamilyDiv T (μ i) m + (∑ i ∈ s, w i) * ρ.expFamilyDiv T m z := by
  have h (i : ι) : w i * ρ.expFamilyDiv T (μ i) z = w i * ρ.expFamilyDiv T (μ i) m +
      w i * (cgf T ρ (ρ.natParam T z) - cgf T ρ (ρ.natParam T m)) -
        w i * μ i * (ρ.natParam T z - ρ.natParam T m) := by
    simp only [expFamilyDiv_def]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← hm, expFamilyDiv_def]
  ring

/-- The weighted mean `m` of the `μ i`, `i ∈ s`, minimizes the weighted divergence
`z ↦ ∑ i ∈ s, w i d(μ i, z)` over the means of the family, for nonnegative weights. -/
theorem sum_mul_expFamilyDiv_le {ι : Type*} (s : Finset ι) {w μ : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {m z : ℝ} (hm : (∑ i ∈ s, w i) * m = ∑ i ∈ s, w i * μ i)
    (hm_mem : m ∈ ρ.expFamilyMeans T) (hz : z ∈ ρ.expFamilyMeans T) :
    ∑ i ∈ s, w i * ρ.expFamilyDiv T (μ i) m ≤ ∑ i ∈ s, w i * ρ.expFamilyDiv T (μ i) z := by
  rw [sum_mul_expFamilyDiv_eq s w μ hm z]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg hw) (expFamilyDiv_nonneg hm_mem hz))

/-- The mean `(w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)` of two means of the family, weighted by nonnegative
weights with `w₁ + w₂ > 0`, is a mean of the family. -/
lemma div_mem_expFamilyMeans {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hW : 0 < w₁ + w₂) :
    (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂) ∈ ρ.expFamilyMeans T := by
  convert convex_iff_div.mp convex_expFamilyMeans hμ₁ hμ₂ hw₁ hw₂ hW using 1
  simp only [smul_eq_mul]
  ring

/-- For two points with nonnegative weights `w₁, w₂`, a weighted mean `m` of `μ₁` and `μ₂`, that
is `(w₁ + w₂) m = w₁ μ₁ + w₂ μ₂`, minimizes `z ↦ w₁ d(μ₁, z) + w₂ d(μ₂, z)` over the means of the
family. -/
theorem mul_expFamilyDiv_add_mul_expFamilyDiv_le_of_mul_eq {μ₁ μ₂ w₁ w₂ m z : ℝ} (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hm : (w₁ + w₂) * m = w₁ * μ₁ + w₂ * μ₂) (hm_mem : m ∈ ρ.expFamilyMeans T)
    (hz : z ∈ ρ.expFamilyMeans T) :
    w₁ * ρ.expFamilyDiv T μ₁ m + w₂ * ρ.expFamilyDiv T μ₂ m ≤
      w₁ * ρ.expFamilyDiv T μ₁ z + w₂ * ρ.expFamilyDiv T μ₂ z := by
  have h := sum_mul_expFamilyDiv_le (ρ := ρ) (T := T) Finset.univ (w := ![w₁, w₂])
    (μ := ![μ₁, μ₂]) (Fin.forall_fin_two.mpr ⟨fun _ ↦ hw₁, fun _ ↦ hw₂⟩)
    (by rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact hm) hm_mem hz
  rwa [Fin.sum_univ_two, Fin.sum_univ_two] at h

/-- The cost `w₁ d(μ₁, m) + w₂ d(μ₂, m)` of moving two means `μ₁` and `μ₂` to their mean
`m = (w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)` weighted by `w₁` and `w₂`. For nonnegative weights, it is the
minimum over the means `z` of `w₁ d(μ₁, z) + w₂ d(μ₂, z)`
(`mul_expFamilyDiv_add_mul_expFamilyDiv_le_of_mul_eq`); in best arm identification, it is the cost
of the alternatives in which the arm of mean `μ₂` beats the arm of mean `μ₁`. -/
noncomputable def expFamilyPairCost (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (μ₁ μ₂ w₁ w₂ : ℝ) : ℝ :=
  w₁ * ρ.expFamilyDiv T μ₁ ((w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)) +
    w₂ * ρ.expFamilyDiv T μ₂ ((w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂))

lemma expFamilyPairCost_def (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (μ₁ μ₂ w₁ w₂ : ℝ) :
    ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ =
      w₁ * ρ.expFamilyDiv T μ₁ ((w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)) +
        w₂ * ρ.expFamilyDiv T μ₂ ((w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)) :=
  (rfl)

/-- For means `μ₂ ≤ μ₁` and nonnegative weights `w₁, w₂`, the weighted divergence
`w₁ d(μ₁, x) + w₂ d(μ₂, y)` at a pair of means `x ≤ y` is at least its value
`expFamilyPairCost ρ T μ₁ μ₂ w₁ w₂` at `x = y = m`, where `m = (w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)` is the
mean of `μ₁` and `μ₂` weighted by `w₁` and `w₂`. When
`w₁ + w₂ > 0`, `m` is a mean of the family, so this value is the minimum over these pairs. -/
theorem expFamilyPairCost_le_mul_expFamilyDiv_add_mul_expFamilyDiv
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {μ₁ μ₂ w₁ w₂ x y : ℝ} (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hμ₂₁ : μ₂ ≤ μ₁) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hx : x ∈ ρ.expFamilyMeans T) (hy : y ∈ ρ.expFamilyMeans T) (hxy : x ≤ y) :
    ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ ≤
      w₁ * ρ.expFamilyDiv T μ₁ x + w₂ * ρ.expFamilyDiv T μ₂ y := by
  rw [expFamilyPairCost_def]
  set m := (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂) with hm_def
  rcases (add_nonneg hw₁ hw₂).eq_or_lt with hW | hW
  · obtain ⟨rfl, rfl⟩ : w₁ = 0 ∧ w₂ = 0 := ⟨by linarith, by linarith⟩
    simp
  -- The weighted mean `m` lies between `μ₂` and `μ₁` and is a mean of the family.
  have hm₂ : μ₂ ≤ m := by rw [hm_def, le_div_iff₀ hW]; nlinarith
  have hm₁ : m ≤ μ₁ := by rw [hm_def, div_le_iff₀ hW]; nlinarith
  have hm_mem : m ∈ ρ.expFamilyMeans T := div_mem_expFamilyMeans hμ₁ hμ₂ hw₁ hw₂ hW
  -- It minimizes `z ↦ w₁ d(μ₁, z) + w₂ d(μ₂, z)`.
  have hm : (w₁ + w₂) * m = w₁ * μ₁ + w₂ * μ₂ := by rw [hm_def]; field_simp
  have h_min (z : ℝ) (hz : z ∈ ρ.expFamilyMeans T) :=
    mul_expFamilyDiv_add_mul_expFamilyDiv_le_of_mul_eq hw₁ hw₂ hm hm_mem hz
  -- Move `x` and `y` towards `m` without increasing their divergences: `d(μ₁, ·)` is antitone
  -- below `μ₁` and `d(μ₂, ·)` is monotone above `μ₂`.
  have h_anti := (strictAntiOn_expFamilyDiv_right hT μ₁).antitoneOn
  have h_mono := (strictMonoOn_expFamilyDiv_right hT μ₂).monotoneOn
  rcases le_total m x with hmx | hxm
  · refine (h_min x hx).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hw₂) _)
    exact h_mono ⟨hx, hm₂.trans hmx⟩ ⟨hy, (hm₂.trans hmx).trans hxy⟩ hxy
  rcases le_total y m with hym | hmy
  · refine (h_min y hy).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hw₁) _)
    exact h_anti ⟨hx, (hxy.trans hym).trans hm₁⟩ ⟨hy, hym.trans hm₁⟩ hxy
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h_anti ⟨hx, hxm.trans hm₁⟩ ⟨hm_mem, hm₁⟩ hxm) hw₁)
    (mul_le_mul_of_nonneg_left (h_mono ⟨hm_mem, hm₂⟩ ⟨hy, hm₂.trans hmy⟩ hmy) hw₂)

/-- For nonnegative weights `w₁, w₂` and means `μ₁, μ₂` of the family, in either order, the cost of
moving `μ₁` and `μ₂` to their weighted mean is at most `w₁ d(μ₁, z) + w₂ d(μ₂, z)` for every mean
`z` of the family: it is the minimum of these weighted divergences, hence a minimum of functions
linear in the weights. -/
lemma expFamilyPairCost_le_of_mem_expFamilyMeans {μ₁ μ₂ w₁ w₂ z : ℝ}
    (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T) (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hz : z ∈ ρ.expFamilyMeans T) :
    ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ ≤
      w₁ * ρ.expFamilyDiv T μ₁ z + w₂ * ρ.expFamilyDiv T μ₂ z := by
  rcases (add_nonneg hw₁ hw₂).eq_or_lt with hW | hW
  · obtain ⟨rfl, rfl⟩ : w₁ = 0 ∧ w₂ = 0 := ⟨by linarith, by linarith⟩
    simp [expFamilyPairCost_def]
  rw [expFamilyPairCost_def]
  exact mul_expFamilyDiv_add_mul_expFamilyDiv_le_of_mul_eq hw₁ hw₂ (by field_simp)
    (div_mem_expFamilyMeans hμ₁ hμ₂ hw₁ hw₂ hW) hz

/-- For means `μ, μ₁, μ₂` of the family, the divergence `d(μ, m)` from `μ` to the weighted mean
`m = (w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)` is continuous in the weights `(w₁, w₂)` at every pair of
nonnegative weights with `w₁ + w₂ > 0`. -/
lemma continuousAt_expFamilyDiv_div (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {μ μ₁ μ₂ w₁ w₂ : ℝ}
    (hμ : μ ∈ ρ.expFamilyMeans T) (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T) (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hW : 0 < w₁ + w₂) :
    ContinuousAt (fun p : ℝ × ℝ ↦ ρ.expFamilyDiv T μ ((p.1 * μ₁ + p.2 * μ₂) / (p.1 + p.2)))
      (w₁, w₂) := by
  have hm := div_mem_expFamilyMeans hμ₁ hμ₂ hw₁ hw₂ hW
  have hd : ContinuousAt (fun q : ℝ × ℝ ↦ ρ.expFamilyDiv T q.1 q.2)
      (μ, (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)) :=
    (continuousOn_expFamilyDiv hT).continuousAt
      (prod_mem_nhds (expFamilyMeans_mem_nhds hT hμ) (expFamilyMeans_mem_nhds hT hm))
  have hf : ContinuousAt (fun p : ℝ × ℝ ↦ (μ, (p.1 * μ₁ + p.2 * μ₂) / (p.1 + p.2))) (w₁, w₂) := by
    fun_prop (disch := exact hW.ne')
  exact hd.comp_of_eq hf rfl

/-- For two distinct means `μ₁ ≠ μ₂` of the family, a positive weight `w₁` and a nonnegative
weight `w₂`, the weighted mean `m = (w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)` differs from `μ₂`, so that
`d(μ₂, m) > 0`. -/
lemma expFamilyDiv_div_pos {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hμ : μ₁ ≠ μ₂) (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) :
    0 < ρ.expFamilyDiv T μ₂ ((w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)) := by
  have hW : 0 < w₁ + w₂ := add_pos_of_pos_of_nonneg hw₁ hw₂
  refine expFamilyDiv_pos hμ₂ (div_mem_expFamilyMeans hμ₁ hμ₂ hw₁.le hw₂ hW) ?_
  -- `w₁ μ₁ + w₂ μ₂ - (w₁ + w₂) μ₂ = w₁ (μ₁ - μ₂) ≠ 0`.
  rw [Ne, eq_div_iff hW.ne']
  intro h
  exact mul_ne_zero hw₁.ne' (sub_ne_zero.2 hμ) (by linear_combination -h)

lemma expFamilyPairCost_nonneg {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    0 ≤ ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ := by
  rcases (add_nonneg hw₁ hw₂).eq_or_lt with hW | hW
  · obtain ⟨rfl, rfl⟩ : w₁ = 0 ∧ w₂ = 0 := ⟨by linarith, by linarith⟩
    simp [expFamilyPairCost_def]
  have hm := div_mem_expFamilyMeans hμ₁ hμ₂ hw₁ hw₂ hW
  exact add_nonneg (mul_nonneg hw₁ (expFamilyDiv_nonneg hμ₁ hm))
    (mul_nonneg hw₂ (expFamilyDiv_nonneg hμ₂ hm))

/-- The cost of moving two means to their weighted mean vanishes when one of the weights does. -/
lemma expFamilyPairCost_eq_zero {μ₁ μ₂ w₁ w₂ : ℝ} (h : w₁ = 0 ∨ w₂ = 0) :
    ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ = 0 := by
  rcases h with rfl | rfl
  · rcases eq_or_ne w₂ 0 with rfl | h <;> simp [expFamilyPairCost_def, *, expFamilyDiv_self]
  · rcases eq_or_ne w₁ 0 with rfl | h <;> simp [expFamilyPairCost_def, *, expFamilyDiv_self]

/-- The cost of moving two distinct means to their mean weighted by positive weights is
positive. -/
lemma expFamilyPairCost_pos {μ₁ μ₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hμ : μ₁ ≠ μ₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    0 < ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ := by
  have hW := add_pos hw₁ hw₂
  have hm := div_mem_expFamilyMeans hμ₁ hμ₂ hw₁.le hw₂.le hW
  have h := expFamilyDiv_div_pos hμ₂ hμ₁ hμ.symm hw₂ hw₁.le
  rw [add_comm (w₂ * μ₂), add_comm w₂] at h
  exact add_pos_of_pos_of_nonneg (mul_pos hw₁ h)
    (mul_nonneg hw₂.le (expFamilyDiv_nonneg hμ₂ hm))

/-- The cost of moving two means to their weighted mean is homogeneous in the weights. -/
lemma expFamilyPairCost_mul {μ₁ μ₂ w₁ w₂ t : ℝ} :
    ρ.expFamilyPairCost T μ₁ μ₂ (t * w₁) (t * w₂) = t * ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [expFamilyPairCost_def]
  have hm : (t * w₁ * μ₁ + t * w₂ * μ₂) / (t * w₁ + t * w₂) =
      (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂) := by
    rw [← mul_div_mul_left (w₁ * μ₁ + w₂ * μ₂) (w₁ + w₂) ht]
    congr 1 <;> ring
  simp only [expFamilyPairCost_def, hm]
  ring

/-- **Compensation identity** for two means: `w₁ d(μ₁, z) + w₂ d(μ₂, z)` is the cost of moving
`μ₁` and `μ₂` to their weighted mean `m` plus `(w₁ + w₂) d(m, z)`. -/
lemma mul_expFamilyDiv_add_mul_expFamilyDiv_eq {μ₁ μ₂ w₁ w₂ : ℝ} (hW : w₁ + w₂ ≠ 0) (z : ℝ) :
    w₁ * ρ.expFamilyDiv T μ₁ z + w₂ * ρ.expFamilyDiv T μ₂ z =
      ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ +
        (w₁ + w₂) * ρ.expFamilyDiv T ((w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)) z := by
  have h := sum_mul_expFamilyDiv_eq (ρ := ρ) (T := T) Finset.univ ![w₁, w₂] ![μ₁, μ₂]
    (m := (w₁ * μ₁ + w₂ * μ₂) / (w₁ + w₂)) (by simp [Fin.sum_univ_two]; field_simp) z
  simpa [Fin.sum_univ_two, expFamilyPairCost_def] using h

/-- The cost of moving two means to their weighted mean is monotone in the nonnegative weights. -/
@[gcongr]
lemma expFamilyPairCost_mono {μ₁ μ₂ v₁ v₂ w₁ w₂ : ℝ} (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (h₁ : v₁ ≤ w₁) (h₂ : v₂ ≤ w₂) :
    ρ.expFamilyPairCost T μ₁ μ₂ v₁ v₂ ≤ ρ.expFamilyPairCost T μ₁ μ₂ w₁ w₂ := by
  have hw₁ := hv₁.trans h₁
  have hw₂ := hv₂.trans h₂
  rcases (add_nonneg hw₁ hw₂).eq_or_lt with hW | hW
  · obtain rfl : v₁ = w₁ := by linarith
    obtain rfl : v₂ = w₂ := by linarith
    exact le_rfl
  -- compare the two costs at the mean weighted by `w₁` and `w₂`
  have hm := div_mem_expFamilyMeans hμ₁ hμ₂ hw₁ hw₂ hW
  refine (expFamilyPairCost_le_of_mem_expFamilyMeans hμ₁ hμ₂ hv₁ hv₂ hm).trans ?_
  rw [expFamilyPairCost_def]
  gcongr
  exacts [expFamilyDiv_nonneg hμ₁ hm, expFamilyDiv_nonneg hμ₂ hm]

/-- For two distinct means `μ₁ ≠ μ₂` of the family and a positive weight `w₁`, the cost of moving
`μ₁` and `μ₂` to their weighted mean is strictly increasing in the weight `w₂ ≥ 0` of `μ₂`. -/
theorem strictMonoOn_expFamilyPairCost {μ₁ μ₂ w₁ : ℝ} (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hμ : μ₁ ≠ μ₂) (hw₁ : 0 < w₁) :
    StrictMonoOn (ρ.expFamilyPairCost T μ₁ μ₂ w₁) (Ici 0) := by
  intro y hy y' hy' hyy'
  rw [mem_Ici] at hy hy'
  have hW : 0 < w₁ + y := by linarith
  have hW' : 0 < w₁ + y' := by linarith
  set m' := (w₁ * μ₁ + y' * μ₂) / (w₁ + y')
  have hm' : m' ∈ ρ.expFamilyMeans T := div_mem_expFamilyMeans hμ₁ hμ₂ hw₁.le hy' hW'
  -- By the compensation identity, the cost at `y` is at most `w₁ d(μ₁, m') + y d(μ₂, m')`, which
  -- is smaller than the cost `w₁ d(μ₁, m') + y' d(μ₂, m')` at `y'`.
  have h := mul_expFamilyDiv_add_mul_expFamilyDiv_eq (ρ := ρ) (T := T) (μ₁ := μ₁) (μ₂ := μ₂)
    hW.ne' m'
  have h_nonneg := mul_nonneg hW.le
    (expFamilyDiv_nonneg (div_mem_expFamilyMeans hμ₁ hμ₂ hw₁.le hy hW) hm')
  have h_lt := mul_lt_mul_of_pos_right hyy' (expFamilyDiv_div_pos hμ₁ hμ₂ hμ hw₁ hy')
  rw [expFamilyPairCost_def ρ T μ₁ μ₂ w₁ y']
  linarith

/-- If the cost of moving two distinct means to their weighted mean, at the midpoint of two pairs
of weights, equals its cost at both pairs, then the two pairs of weights are proportional. This
is a consequence of the strict concavity of the cost along the directions that change the ratio of
the weights. -/
lemma mul_eq_mul_of_expFamilyPairCost_midpoint_eq {μ₁ μ₂ x₁ y₁ x₂ y₂ : ℝ}
    (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T) (hμ₂ : μ₂ ∈ ρ.expFamilyMeans T) (hμ : μ₁ ≠ μ₂)
    (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) (h₁ : 0 < x₁ + y₁)
    (h₂ : 0 < x₂ + y₂)
    (he₁ : ρ.expFamilyPairCost T μ₁ μ₂ ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) =
      ρ.expFamilyPairCost T μ₁ μ₂ x₁ y₁)
    (he₂ : ρ.expFamilyPairCost T μ₁ μ₂ ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) =
      ρ.expFamilyPairCost T μ₁ μ₂ x₂ y₂) :
    x₁ * y₂ = x₂ * y₁ := by
  set x := (x₁ + x₂) / 2
  set y := (y₁ + y₂) / 2
  have h : 0 < x + y := by simp only [x, y]; linarith
  set m := (x * μ₁ + y * μ₂) / (x + y) with hm_def
  have hm : m ∈ ρ.expFamilyMeans T := div_mem_expFamilyMeans hμ₁ hμ₂ (by positivity)
    (by positivity) h
  have hm₁ := div_mem_expFamilyMeans hμ₁ hμ₂ hx₁ hy₁ h₁
  have hm₂ := div_mem_expFamilyMeans hμ₁ hμ₂ hx₂ hy₂ h₂
  -- By the compensation identity at `m`, the cost at the midpoint is the average of the costs at
  -- the two pairs plus nonnegative terms, which must vanish: the weighted means are all `m`.
  have e₁ := mul_expFamilyDiv_add_mul_expFamilyDiv_eq (ρ := ρ) (T := T) (μ₁ := μ₁) (μ₂ := μ₂)
    h₁.ne' m
  have e₂ := mul_expFamilyDiv_add_mul_expFamilyDiv_eq (ρ := ρ) (T := T) (μ₁ := μ₁) (μ₂ := μ₂)
    h₂.ne' m
  have e : ρ.expFamilyPairCost T μ₁ μ₂ x y =
      x * ρ.expFamilyDiv T μ₁ m + y * ρ.expFamilyDiv T μ₂ m :=
    expFamilyPairCost_def ρ T μ₁ μ₂ x y
  have hd₁ := mul_nonneg h₁.le (expFamilyDiv_nonneg hm₁ hm)
  have hd₂ := mul_nonneg h₂.le (expFamilyDiv_nonneg hm₂ hm)
  have k₁ : (x₁ + y₁) * ρ.expFamilyDiv T ((x₁ * μ₁ + y₁ * μ₂) / (x₁ + y₁)) m = 0 := by
    simp only [x, y] at e he₁ he₂
    linarith
  have k₂ : (x₂ + y₂) * ρ.expFamilyDiv T ((x₂ * μ₁ + y₂ * μ₂) / (x₂ + y₂)) m = 0 := by
    simp only [x, y] at e he₁ he₂
    linarith
  have hm₁m := (expFamilyDiv_eq_zero_iff hm₁ hm).1 ((mul_eq_zero.1 k₁).resolve_left h₁.ne')
  have hm₂m := (expFamilyDiv_eq_zero_iff hm₂ hm).1 ((mul_eq_zero.1 k₂).resolve_left h₂.ne')
  -- Equal weighted means of two distinct means have proportional weights.
  have h_eq := hm₁m.trans hm₂m.symm
  rw [div_eq_div_iff h₁.ne' h₂.ne'] at h_eq
  have : (x₁ * y₂ - x₂ * y₁) * (μ₁ - μ₂) = 0 := by linear_combination h_eq
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hμ))

/-- The cost `w₁ d(μ₁, m) + w₂ d(μ₂, m)` of moving two means to their weighted mean
`m = (w₁ μ₁ + w₂ μ₂) / (w₁ + w₂)`, the minimum over the means `z` of
`w₁ d(μ₁, z) + w₂ d(μ₂, z)`, is a continuous function of the means `(μ₁, μ₂)` of the family and of
the nonnegative weights `(w₁, w₂)`, including where both weights vanish and `m` is not defined. -/
theorem continuousOn_expFamilyPairCost (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ.expFamilyPairCost T p.1.1 p.1.2 p.2.1 p.2.2)
      ((ρ.expFamilyMeans T ×ˢ ρ.expFamilyMeans T) ×ˢ (Ici 0 ×ˢ Ici 0)) := by
  simp only [expFamilyPairCost_def]
  set S := (ρ.expFamilyMeans T ×ˢ ρ.expFamilyMeans T) ×ˢ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) with hS
  set m : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦ (p.2.1 * p.1.1 + p.2.2 * p.1.2) / (p.2.1 + p.2.2)
    with hm_def
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    p.2.1 * ρ.expFamilyDiv T p.1.1 (m p) + p.2.2 * ρ.expFamilyDiv T p.1.2 (m p) with hG
  have hd := continuousOn_expFamilyDiv hT (ρ := ρ)
  -- On `S`, `0 ≤ G p ≤ w₁ d(μ₁, μ₂)`: the weighted mean minimizes `z ↦ w₁ d(μ₁, z) + w₂ d(μ₂, z)`,
  -- in particular `G p` is at most its value at `z = μ₂`.
  have h_bounds (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ S) :
      0 ≤ G p ∧ G p ≤ p.2.1 * ρ.expFamilyDiv T p.1.1 p.1.2 := by
    obtain ⟨⟨hx₁, hx₂⟩, hv₁, hv₂⟩ := hp
    rw [mem_Ici] at hv₁ hv₂
    rcases (add_nonneg hv₁ hv₂).eq_or_lt with hV | hV
    · have h₁ : p.2.1 = 0 := by linarith
      have h₂ : p.2.2 = 0 := by linarith
      simp [hG, h₁, h₂]
    have hm := div_mem_expFamilyMeans hx₁ hx₂ hv₁ hv₂ hV
    refine ⟨add_nonneg (mul_nonneg hv₁ (expFamilyDiv_nonneg hx₁ hm))
      (mul_nonneg hv₂ (expFamilyDiv_nonneg hx₂ hm)), ?_⟩
    have h := expFamilyPairCost_le_of_mem_expFamilyMeans hx₁ hx₂ hv₁ hv₂ hx₂
    rwa [expFamilyPairCost_def, expFamilyDiv_self, mul_zero, add_zero] at h
  rintro ⟨⟨μ₁, μ₂⟩, ⟨w₁, w₂⟩⟩ ⟨⟨hμ₁, hμ₂⟩, hw₁, hw₂⟩
  rw [mem_Ici] at hw₁ hw₂
  rcases (add_nonneg hw₁ hw₂).eq_or_lt with hW | hW
  · -- Both weights vanish: `G` is squeezed between `0` and `w₁ d(μ₁, μ₂)`, which tends to `0`.
    obtain ⟨rfl, rfl⟩ : w₁ = 0 ∧ w₂ = 0 := ⟨by linarith, by linarith⟩
    have h_upper : ContinuousWithinAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        p.2.1 * ρ.expFamilyDiv T p.1.1 p.1.2) S ((μ₁, μ₂), (0, 0)) :=
      continuousWithinAt_snd.fst.mul ((hd (μ₁, μ₂) ⟨hμ₁, hμ₂⟩).comp
        (x := ((μ₁, μ₂), (0, 0))) (f := Prod.fst) continuousWithinAt_fst fun p hp ↦ hp.1)
    have h0 : G ((μ₁, μ₂), (0, 0)) = 0 := by simp [hG]
    rw [ContinuousWithinAt, h0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [ContinuousWithinAt, zero_mul] using h_upper)
      (eventually_nhdsWithin_of_forall fun p hp ↦ (h_bounds p hp).1)
      (eventually_nhdsWithin_of_forall fun p hp ↦ (h_bounds p hp).2)
  · -- A positive weight: the weighted mean is a continuous function with values in the means.
    have hm : ContinuousWithinAt m S ((μ₁, μ₂), (w₁, w₂)) :=
      ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hW.ne'))
    have hm_mem : m ((μ₁, μ₂), (w₁, w₂)) ∈ ρ.expFamilyMeans T :=
      div_mem_expFamilyMeans hμ₁ hμ₂ hw₁ hw₂ hW
    have hd_at (x : ℝ) (hx : x ∈ ρ.expFamilyMeans T) :
        ContinuousAt (fun q : ℝ × ℝ ↦ ρ.expFamilyDiv T q.1 q.2) (x, m ((μ₁, μ₂), (w₁, w₂))) :=
      hd.continuousAt (prod_mem_nhds (expFamilyMeans_mem_nhds hT hx)
        (expFamilyMeans_mem_nhds hT hm_mem))
    exact (continuousWithinAt_snd.fst.mul ((hd_at μ₁ hμ₁).comp_continuousWithinAt
      (f := fun p ↦ (p.1.1, m p)) (continuousWithinAt_fst.fst.prodMk hm))).add
      (continuousWithinAt_snd.snd.mul ((hd_at μ₂ hμ₂).comp_continuousWithinAt
        (f := fun p ↦ (p.1.2, m p)) (continuousWithinAt_fst.snd.prodMk hm)))

/-! ### Weighted divergences with the free mean first -/

/-- **Compensation identity**, with the free mean first. If the natural parameter of `x` is the
mean of the natural parameters of the `μ i`, `i ∈ s`, weighted by `w`, that is
`(∑ i ∈ s, w i) η(x) = ∑ i ∈ s, w i η(μ i)`, then for every `z`,
`∑ i ∈ s, w i d(z, μ i) = ∑ i ∈ s, w i d(x, μ i) + (∑ i ∈ s, w i) d(z, x)`. -/
lemma sum_mul_expFamilyDiv_left_eq {ι : Type*} (s : Finset ι) (w μ : ι → ℝ) {x : ℝ}
    (hx : (∑ i ∈ s, w i) * ρ.natParam T x = ∑ i ∈ s, w i * ρ.natParam T (μ i)) (z : ℝ) :
    ∑ i ∈ s, w i * ρ.expFamilyDiv T z (μ i) =
      ∑ i ∈ s, w i * ρ.expFamilyDiv T x (μ i) + (∑ i ∈ s, w i) * ρ.expFamilyDiv T z x := by
  have h (i : ι) : w i * ρ.expFamilyDiv T z (μ i) = w i * ρ.expFamilyDiv T x (μ i) +
      w i * (cgf T ρ (ρ.natParam T x) - cgf T ρ (ρ.natParam T z) + z * ρ.natParam T z -
        x * ρ.natParam T x) + (x - z) * (w i * ρ.natParam T (μ i)) := by
    simp only [expFamilyDiv_def]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, ← hx, expFamilyDiv_def]
  ring

/-- The mean `x` whose natural parameter is the mean of the natural parameters of the `μ i`,
`i ∈ s`, weighted by nonnegative weights `w`, minimizes `z ↦ ∑ i ∈ s, w i d(z, μ i)` over the
means of the family. -/
theorem sum_mul_expFamilyDiv_left_le {ι : Type*} (s : Finset ι) {w μ : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) {x z : ℝ}
    (hx : (∑ i ∈ s, w i) * ρ.natParam T x = ∑ i ∈ s, w i * ρ.natParam T (μ i))
    (hx_mem : x ∈ ρ.expFamilyMeans T) (hz : z ∈ ρ.expFamilyMeans T) :
    ∑ i ∈ s, w i * ρ.expFamilyDiv T x (μ i) ≤ ∑ i ∈ s, w i * ρ.expFamilyDiv T z (μ i) := by
  rw [sum_mul_expFamilyDiv_left_eq s w μ hx z]
  exact le_add_of_nonneg_right (mul_nonneg (Finset.sum_nonneg hw) (expFamilyDiv_nonneg hz hx_mem))

/-- For weights `w₀, w₁ ≥ 0` with `w₀ + w₁ = 1`, the combination `w₀ η(μ₀) + w₁ η(μ₁)` of the
natural parameters of two means of the family is in the interior of the natural parameters. -/
lemma mul_natParam_add_mul_natParam_mem_interior {μ₀ μ₁ w₀ w₁ : ℝ}
    (hμ₀ : μ₀ ∈ ρ.expFamilyMeans T) (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw : w₀ + w₁ = 1) :
    w₀ * ρ.natParam T μ₀ + w₁ * ρ.natParam T μ₁ ∈ interior (integrableExpSet T ρ) :=
  convex_integrableExpSet.interior (natParam_mem_interior_integrableExpSet hμ₀)
    (natParam_mem_interior_integrableExpSet hμ₁) hw₀ hw₁ hw

/-- For weights `w₀, w₁ ≥ 0` with `w₀ + w₁ = 1`, the mean `ψ'(w₀ η(μ₀) + w₁ η(μ₁))` of the member
with the interpolated natural parameter minimizes `z ↦ w₀ d(z, μ₀) + w₁ d(z, μ₁)` over the means
of the family. -/
theorem mul_expFamilyDiv_add_mul_expFamilyDiv_left_le (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    {μ₀ μ₁ w₀ w₁ z : ℝ} (hμ₀ : μ₀ ∈ ρ.expFamilyMeans T) (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw : w₀ + w₁ = 1) (hz : z ∈ ρ.expFamilyMeans T) :
    w₀ * ρ.expFamilyDiv T (deriv (cgf T ρ) (w₀ * ρ.natParam T μ₀ + w₁ * ρ.natParam T μ₁)) μ₀ +
        w₁ * ρ.expFamilyDiv T
          (deriv (cgf T ρ) (w₀ * ρ.natParam T μ₀ + w₁ * ρ.natParam T μ₁)) μ₁ ≤
      w₀ * ρ.expFamilyDiv T z μ₀ + w₁ * ρ.expFamilyDiv T z μ₁ := by
  have hη := mul_natParam_add_mul_natParam_mem_interior hμ₀ hμ₁ hw₀ hw₁ hw
  have h := sum_mul_expFamilyDiv_left_le (ρ := ρ) (T := T) Finset.univ (w := ![w₀, w₁])
    (μ := ![μ₀, μ₁]) (Fin.forall_fin_two.mpr ⟨fun _ ↦ hw₀, fun _ ↦ hw₁⟩)
    (x := deriv (cgf T ρ) (w₀ * ρ.natParam T μ₀ + w₁ * ρ.natParam T μ₁))
    (by simp [Fin.sum_univ_two, hw, natParam_deriv_cgf hT hη]) (deriv_cgf_mem_expFamilyMeans hη)
    hz
  simpa [Fin.sum_univ_two] using h

/-! ### The Chernoff point of two means -/

section Chernoff

variable {μ₀ μ₁ : ℝ}

/-- The difference `d(x, μ₀) - d(x, μ₁)` is affine in `x`:
`d(x, μ₀) - d(x, μ₁) = ψ(η(μ₀)) - ψ(η(μ₁)) - x (η(μ₀) - η(μ₁))`. -/
lemma expFamilyDiv_sub_expFamilyDiv (ρ : Measure 𝓧) (T : 𝓧 → ℝ) (x μ₀ μ₁ : ℝ) :
    ρ.expFamilyDiv T x μ₀ - ρ.expFamilyDiv T x μ₁ =
      cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁) -
        x * (ρ.natParam T μ₀ - ρ.natParam T μ₁) := by
  simp only [expFamilyDiv_def]
  ring

/-- **The Chernoff point.** For two distinct means `μ₀` and `μ₁` of the family, the slope
`x* = (ψ(η(μ₀)) - ψ(η(μ₁))) / (η(μ₀) - η(μ₁))` of the log-partition function `ψ` is the mean
`ψ'(η)` of a natural parameter `η` strictly between `η(μ₀)` and `η(μ₁)`. -/
theorem exists_mem_uIoo_deriv_cgf_eq_slope (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ₀ : μ₀ ∈ ρ.expFamilyMeans T) (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T) (h : μ₀ ≠ μ₁) :
    ∃ η ∈ uIoo (ρ.natParam T μ₀) (ρ.natParam T μ₁), η ∈ interior (integrableExpSet T ρ) ∧
      deriv (cgf T ρ) η = (cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁)) /
        (ρ.natParam T μ₀ - ρ.natParam T μ₁) := by
  have hη : ρ.natParam T μ₀ ≠ ρ.natParam T μ₁ := natParam_ne_natParam hT hμ₀ hμ₁ h
  have h_Icc : Icc (ρ.natParam T μ₀ ⊓ ρ.natParam T μ₁) (ρ.natParam T μ₀ ⊔ ρ.natParam T μ₁) ⊆
      interior (integrableExpSet T ρ) :=
    convex_integrableExpSet.interior.ordConnected.uIcc_subset
      (natParam_mem_interior_integrableExpSet hμ₀) (natParam_mem_interior_integrableExpSet hμ₁)
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_deriv_eq_slope (cgf T ρ)
    (inf_lt_sup.2 hη) (analyticOnNhd_cgf.continuousOn.mono h_Icc)
    (analyticOnNhd_cgf.differentiableOn.mono (Ioo_subset_Icc_self.trans h_Icc))
  refine ⟨η, hη_mem, h_Icc (Ioo_subset_Icc_self hη_mem), hη_eq.trans ?_⟩
  rcases le_total (ρ.natParam T μ₀) (ρ.natParam T μ₁) with h01 | h10
  · rw [inf_eq_left.2 h01, sup_eq_right.2 h01, ← neg_div_neg_eq, neg_sub, neg_sub]
  · rw [inf_eq_right.2 h10, sup_eq_left.2 h10]

/-- The slope `x* = (ψ(η(μ₀)) - ψ(η(μ₁))) / (η(μ₀) - η(μ₁))` of two distinct means of the
family is a mean of the family. -/
lemma slope_cgf_natParam_mem_expFamilyMeans (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ₀ : μ₀ ∈ ρ.expFamilyMeans T) (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T) (h : μ₀ ≠ μ₁) :
    (cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁)) /
      (ρ.natParam T μ₀ - ρ.natParam T μ₁) ∈ ρ.expFamilyMeans T := by
  obtain ⟨η, -, hη, hη_eq⟩ := exists_mem_uIoo_deriv_cgf_eq_slope hT hμ₀ hμ₁ h
  exact hη_eq ▸ deriv_cgf_mem_expFamilyMeans hη

/-- The natural parameter of the slope `x* = (ψ(η(μ₀)) - ψ(η(μ₁))) / (η(μ₀) - η(μ₁))` of two
distinct means of the family is `w η(μ₀) + (1 - w) η(μ₁)` for a weight
`w = (η(x*) - η(μ₁)) / (η(μ₀) - η(μ₁))` in `(0, 1)`. -/
lemma natParam_slope_sub_div_mem_Ioo (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hμ₀ : μ₀ ∈ ρ.expFamilyMeans T) (hμ₁ : μ₁ ∈ ρ.expFamilyMeans T) (h : μ₀ ≠ μ₁) :
    (ρ.natParam T ((cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁)) /
        (ρ.natParam T μ₀ - ρ.natParam T μ₁)) - ρ.natParam T μ₁) /
      (ρ.natParam T μ₀ - ρ.natParam T μ₁) ∈ Ioo 0 1 := by
  obtain ⟨η, hη_mem, hη, hη_eq⟩ := exists_mem_uIoo_deriv_cgf_eq_slope hT hμ₀ hμ₁ h
  rw [← hη_eq, natParam_deriv_cgf hT hη]
  rcases lt_or_gt_of_ne (natParam_ne_natParam hT hμ₀ hμ₁ h) with h01 | h10
  · rw [uIoo_of_le h01.le] at hη_mem
    exact ⟨div_pos_of_neg_of_neg (by linarith [hη_mem.2]) (by linarith),
      (div_lt_one_of_neg (by linarith)).2 (by linarith [hη_mem.1])⟩
  · rw [uIoo_of_ge h10.le] at hη_mem
    exact ⟨div_pos (by linarith [hη_mem.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [hη_mem.2])⟩

/-- The slope `x* = (ψ(η(μ₀)) - ψ(η(μ₁))) / (η(μ₀) - η(μ₁))` is at the same divergence from `μ₀`
and `μ₁`: `d(x*, μ₀) = d(x*, μ₁)`, the Chernoff information of the two members. -/
lemma expFamilyDiv_slope_eq (h : ρ.natParam T μ₀ ≠ ρ.natParam T μ₁) :
    ρ.expFamilyDiv T ((cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁)) /
      (ρ.natParam T μ₀ - ρ.natParam T μ₁)) μ₀ =
    ρ.expFamilyDiv T ((cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁)) /
      (ρ.natParam T μ₀ - ρ.natParam T μ₁)) μ₁ := by
  rw [← sub_eq_zero, expFamilyDiv_sub_expFamilyDiv, div_mul_cancel₀ _ (sub_ne_zero.2 h), sub_self]

/-- The slope `x* = (ψ(η(μ₀)) - ψ(η(μ₁))) / (η(μ₀) - η(μ₁))` is
`μ₀ - d(μ₀, μ₁) / (η(μ₀) - η(μ₁))`. -/
lemma slope_cgf_natParam_eq_sub (h : ρ.natParam T μ₀ ≠ ρ.natParam T μ₁) :
    (cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁)) /
        (ρ.natParam T μ₀ - ρ.natParam T μ₁) =
      μ₀ - ρ.expFamilyDiv T μ₀ μ₁ / (ρ.natParam T μ₀ - ρ.natParam T μ₁) := by
  have h' : ρ.natParam T μ₀ - ρ.natParam T μ₁ ≠ 0 := sub_ne_zero.2 h
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff h', expFamilyDiv_def]
  ring

/-- The slope `x* = (ψ(η(μ₀)) - ψ(η(μ₁))) / (η(μ₀) - η(μ₁))` is
`μ₁ + d(μ₁, μ₀) / (η(μ₀) - η(μ₁))`. -/
lemma slope_cgf_natParam_eq_add (h : ρ.natParam T μ₀ ≠ ρ.natParam T μ₁) :
    (cgf T ρ (ρ.natParam T μ₀) - cgf T ρ (ρ.natParam T μ₁)) /
        (ρ.natParam T μ₀ - ρ.natParam T μ₁) =
      μ₁ + ρ.expFamilyDiv T μ₁ μ₀ / (ρ.natParam T μ₀ - ρ.natParam T μ₁) := by
  have h' : ρ.natParam T μ₀ - ρ.natParam T μ₁ ≠ 0 := sub_ne_zero.2 h
  rw [← sub_eq_iff_eq_add', eq_div_iff h', sub_mul, div_mul_cancel₀ _ h', expFamilyDiv_def]

end Chernoff

end MeasureTheory.Measure
