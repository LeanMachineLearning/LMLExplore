/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.Mean
public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
import LMLExplore.Analysis.Calculus.ContDiff.RCLike
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Analytic
import LMLExplore.Data.Set.Function
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The mean parametrization of an exponential family with a vector statistic

Let `ρ` be a measure on a measurable space `𝓧` and `T : 𝓧 → E` a statistic with values in a
finite-dimensional real inner product space, with log-partition function `ψ`. The mean of `T` under
the member `ρ_η` of their exponential family is the gradient `m(η) = ∇ψ(η)`, for `η` in the interior
of the set `ρ.vecIntegrableExpSet T` (the whole set when it is open). The mean map `m` is analytic
there, and its derivative at `η` is the covariance of `T` under `ρ_η`.

The family is *minimal* when `T` is not `ρ`-almost everywhere in an affine hyperplane. The
covariances are then positive definite, and `m` is strictly monotone, hence injective. Its image,
the set of the means of the family, is open, and its inverse `m ↦ η(m)` is analytic, with derivative
the inverse of the covariance. It parametrizes the family by its means: `m ↦ ρ_η(m)` is the member
under which `T` has mean `m`. This mean-value parametrization, with the covariance as a function of
the mean, is the setting of the comparison of two exponential families in [GLHBdJ24]. For a real
statistic, it is the mean parametrization of
`LMLExplore.Probability.Distributions.ExponentialFamily.Mean`.

## Main definitions

* `MeasureTheory.Measure.IsMinimalVecExpFamily ρ T`: the exponential family of `ρ` and `T` is
  minimal.
* `MeasureTheory.Measure.vecMeanMap ρ T η`: the mean `∫ T ∂ρ_η` of the statistic.
* `MeasureTheory.Measure.vecExpFamilyMeans ρ T`: the set of the means of the members with natural
  parameter in the interior of `ρ.vecIntegrableExpSet T`.
* `MeasureTheory.Measure.vecNatParam ρ T m`: the natural parameter `η(m)` of the member of mean
  `m`.

## Main statements

In all of them, `E` is finite-dimensional.

* `MeasureTheory.Measure.hasGradientAt_vecLogPartition`,
  `MeasureTheory.Measure.analyticAt_vecMeanMap`: on the interior of `ρ.vecIntegrableExpSet T`, the
  mean map is the gradient of the log-partition function, and it is analytic.
* `MeasureTheory.Measure.toReal_klDiv_vecExpFamily_add_toReal_klDiv_vecExpFamily`,
  `MeasureTheory.Measure.exists_forall_toReal_klDiv_vecExpFamily_le_mul_sq`: on this interior, the
  symmetrized relative entropy is `⟪m(η') - m(η), η' - η⟫`, and on its compact subsets the relative
  entropy between `ρ_η` and `ρ_η'` is at most a constant times `‖η' - η‖ ^ 2`.
* `MeasureTheory.Measure.inner_fderiv_vecMeanMap`, `MeasureTheory.Measure.hasFDerivAt_vecMeanMap`:
  the derivative of the mean map at `η` is the covariance of the statistic under `ρ_η`, as the
  covariance of the real variables `⟪u, T⟫` and `⟪v, T⟫` and as the operator of the bilinear form
  `ProbabilityTheory.covarianceBilin`.
* `MeasureTheory.Measure.inner_fderiv_vecMeanMap_self_pos`: it is positive definite in a minimal
  family.
* `MeasureTheory.Measure.inner_vecMeanMap_sub_vecMeanMap_pos`,
  `MeasureTheory.Measure.injOn_vecMeanMap`: the mean map of a minimal family is strictly monotone,
  and injective, on the interior of `ρ.vecIntegrableExpSet T`.
* `MeasureTheory.Measure.bijOn_vecNatParam`, `MeasureTheory.Measure.isOpen_vecExpFamilyMeans`,
  `MeasureTheory.Measure.analyticAt_vecNatParam`, `MeasureTheory.Measure.hasFDerivAt_vecNatParam`:
  in a minimal family, the natural parameter is a bijection from the set of the means, which is
  open, to the interior of `ρ.vecIntegrableExpSet T`. It is analytic, and its derivative is the
  inverse of that of the mean map.
* `MeasureTheory.Measure.isMinimalVecExpFamily_real_iff`,
  `MeasureTheory.Measure.vecExpFamilyMeans_eq_expFamilyMeans`,
  `MeasureTheory.Measure.vecNatParam_eq_natParam`: for a real statistic, the family is minimal if
  and only if the statistic is not almost everywhere constant, and the means and the natural
  parameters are those of the one-parameter family.
* `MeasureTheory.Measure.analyticAt_natParam`, `AnalyticAt.expFamilyDiv`,
  `AnalyticAt.expFamilyPairCost`: for a real statistic that is not almost everywhere constant, the
  natural parameter is an analytic function of the mean, the divergence of the family is an analytic
  function of the two means, and so is the cost of moving two means to their weighted mean, as a
  function of the means and of the weights.

## Implementation notes

The definitions and most of the statements are adapted from the files `VectorStatistic/MeanMap.lean`
and `VectorStatistic/Real.lean` of
`EValuesResearch/ForLMLExplore/Probability/Distributions/ExponentialFamily/` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [Bro86] L. D. Brown, *Fundamentals of Statistical Exponential Families*, IMS Lecture Notes 9,
  1986, Chapters 2 and 3.
* [WJ08] M. J. Wainwright and M. I. Jordan, *Graphical models, exponential families, and variational
  inference*, Foundations and Trends in Machine Learning 1, 2008, Section 3, for minimal families.
* [GLHBdJ24] P. Grünwald, T. Lardy, Y. Hao, S. K. Bar-Lev and M. de Jong, *Optimal e-values for
  exponential families: the simple case*, arXiv:2404.19465v2.
-/

public section

open ProbabilityTheory InformationTheory InnerProductSpace Set Filter

open scoped NNReal Topology RealInnerProductSpace

namespace MeasureTheory.Measure

variable {𝓧 E : Type*} {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : Measure 𝓧} {T : 𝓧 → E} {η η' m u : E} {t : ℝ}

/-! ### Minimal families -/

/-- The exponential family generated by a measure `ρ` and a statistic `T` is minimal: `T` is not
`ρ`-almost everywhere in an affine hyperplane `{y | ⟪u, y⟫ = c}`, `u ≠ 0`. For a real statistic,
this means that `T` is not `ρ`-almost everywhere constant (`isMinimalVecExpFamily_real_iff`). -/
def IsMinimalVecExpFamily (ρ : Measure 𝓧) (T : 𝓧 → E) : Prop :=
  ∀ u : E, u ≠ 0 → ∀ c : ℝ, ¬ (fun x ↦ ⟪u, T x⟫) =ᵐ[ρ] fun _ ↦ c

lemma isMinimalVecExpFamily_iff :
    ρ.IsMinimalVecExpFamily T ↔ ∀ u : E, u ≠ 0 → ∀ c : ℝ, ¬ (fun x ↦ ⟪u, T x⟫) =ᵐ[ρ] fun _ ↦ c :=
  Iff.rfl

/-- The exponential family of a real statistic is minimal if and only if the statistic is not
almost everywhere constant. -/
lemma isMinimalVecExpFamily_real_iff {T : 𝓧 → ℝ} :
    ρ.IsMinimalVecExpFamily T ↔ ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c := by
  rw [isMinimalVecExpFamily_iff]
  refine ⟨fun h c hc ↦ h 1 one_ne_zero c (by simpa using hc), fun h u hu c hc ↦ h (c / u) ?_⟩
  filter_upwards [hc] with x hx
  rw [eq_div_iff hu, ← hx]
  simp

/-- The families generated by `ρ` and by one of its members `ρ_η` are minimal together. -/
lemma isMinimalVecExpFamily_vecExpFamily_iff (hη : η ∈ ρ.vecIntegrableExpSet T) :
    (ρ.vecExpFamily T η).IsMinimalVecExpFamily T ↔ ρ.IsMinimalVecExpFamily T := by
  have h_ae : ae (ρ.vecExpFamily T η) = ae ρ :=
    (vecExpFamily_absolutelyContinuous ρ T η).ae_le.antisymm
      (absolutelyContinuous_vecExpFamily hη).ae_le
  simp only [isMinimalVecExpFamily_iff, h_ae]

/-! ### The mean map -/

/-- The mean map of the exponential family generated by a measure `ρ` and a statistic `T`: the mean
`∫ T ∂ρ_η` of the statistic under the member with natural parameter `η`. In finite dimension, it is
the gradient of the log-partition function on the interior of `ρ.vecIntegrableExpSet T`
(`hasGradientAt_vecLogPartition`). -/
noncomputable def vecMeanMap (ρ : Measure 𝓧) (T : 𝓧 → E) (η : E) : E :=
  ∫ x, T x ∂(ρ.vecExpFamily T η)

lemma vecMeanMap_def (ρ : Measure 𝓧) (T : 𝓧 → E) (η : E) :
    ρ.vecMeanMap T η = ∫ x, T x ∂(ρ.vecExpFamily T η) := (rfl)

@[simp]
lemma vecMeanMap_zero_measure (T : 𝓧 → E) : (0 : Measure 𝓧).vecMeanMap T = 0 := by
  ext1 η
  simp [vecMeanMap_def]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The mean map is the gradient of the log-partition function on the interior of
`ρ.vecIntegrableExpSet T`. -/
theorem hasGradientAt_vecLogPartition (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    HasGradientAt (ρ.vecLogPartition T) (ρ.vecMeanMap T η) η :=
  hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_vecLogPartition hη)

/-- On the line through `η` in the direction `u`, the derivative of the cumulant generating
function of `⟪u, T⟫` under `ρ_η` is `t ↦ ⟪u, m(η + t • u)⟫`, with `m` the mean map. -/
lemma deriv_cgf_inner_vecExpFamily (hη : η ∈ ρ.vecIntegrableExpSet T)
    (hηt : η + t • u ∈ interior (ρ.vecIntegrableExpSet T)) :
    deriv (cgf (fun x ↦ ⟪u, T x⟫) (ρ.vecExpFamily T η)) t = ⟪u, ρ.vecMeanMap T (η + t • u)⟫ := by
  rw [← integral_expFamily (mem_interior_integrableExpSet_inner_vecExpFamily hη hηt),
    ← vecExpFamily_add_smul hη, integral_inner (integrable_vecExpFamily hηt), vecMeanMap_def]

/-- **The mean map is analytic** on the interior of `ρ.vecIntegrableExpSet T`. -/
theorem analyticAt_vecMeanMap (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    AnalyticAt ℝ (ρ.vecMeanMap T) η := by
  let b := stdOrthonormalBasis ℝ E
  have h : (fun η ↦ ∑ i, fderiv ℝ (ρ.vecLogPartition T) η (b i) • b i) =ᶠ[𝓝 η]
      ρ.vecMeanMap T := by
    filter_upwards [isOpen_interior.mem_nhds hη] with η' hη'
    simp_rw [fderiv_vecLogPartition hη', innerSL_apply_apply, real_inner_comm (b _)]
    exact b.sum_repr' _
  refine AnalyticAt.congr (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_) h
  exact (((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp
    (analyticAt_vecLogPartition hη).fderiv).smul analyticAt_const

/-- The sum of the relative entropies, in the two orders, between the two members of the family with
natural parameters `η` and `η'` in the interior of `ρ.vecIntegrableExpSet T`, is
`⟪m(η') - m(η), η' - η⟫`, with `m` the mean map. -/
lemma toReal_klDiv_vecExpFamily_add_toReal_klDiv_vecExpFamily
    (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) (hη' : η' ∈ interior (ρ.vecIntegrableExpSet T)) :
    (klDiv (ρ.vecExpFamily T η) (ρ.vecExpFamily T η')).toReal +
        (klDiv (ρ.vecExpFamily T η') (ρ.vecExpFamily T η)).toReal =
      ⟪ρ.vecMeanMap T η' - ρ.vecMeanMap T η, η' - η⟫ := by
  rw [toReal_klDiv_vecExpFamily hη (interior_subset hη'),
    toReal_klDiv_vecExpFamily hη' (interior_subset hη), ← vecMeanMap_def, ← vecMeanMap_def]
  rw [← neg_sub η' η, inner_neg_right, inner_sub_left]
  ring

/-- **A quadratic bound on the relative entropy.** On a compact subset of the interior of
`ρ.vecIntegrableExpSet T`, the relative entropy between two members of the family is at most a
constant times the square of the distance between their natural parameters. -/
lemma exists_forall_toReal_klDiv_vecExpFamily_le_mul_sq {K : Set E} (hK : IsCompact K)
    (hKρ : K ⊆ interior (ρ.vecIntegrableExpSet T)) :
    ∃ L : ℝ≥0, ∀ η ∈ K, ∀ η' ∈ K,
      (klDiv (ρ.vecExpFamily T η) (ρ.vecExpFamily T η')).toReal ≤ L * ‖η' - η‖ ^ 2 := by
  -- the mean map is Lipschitz on `K`
  obtain ⟨L, hL⟩ := hK.exists_lipschitzOnWith_of_contDiffAt (𝕂 := ℝ) fun η hη ↦
    (analyticAt_vecMeanMap (hKρ hη)).contDiffAt
  refine ⟨L, fun η hη η' hη' ↦ ?_⟩
  calc (klDiv (ρ.vecExpFamily T η) (ρ.vecExpFamily T η')).toReal
  _ ≤ ⟪ρ.vecMeanMap T η' - ρ.vecMeanMap T η, η' - η⟫ := by
    rw [← toReal_klDiv_vecExpFamily_add_toReal_klDiv_vecExpFamily (hKρ hη) (hKρ hη')]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  _ ≤ ‖ρ.vecMeanMap T η' - ρ.vecMeanMap T η‖ * ‖η' - η‖ := real_inner_le_norm _ _
  _ ≤ L * ‖η' - η‖ * ‖η' - η‖ := by
    gcongr
    exact hL.norm_sub_le hη' hη
  _ = L * ‖η' - η‖ ^ 2 := by ring

/-! ### The derivative of the mean map -/

/-- The second derivative of the log-partition function is the derivative of the mean map. -/
lemma fderiv_fderiv_vecLogPartition (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) (u v : E) :
    fderiv ℝ (fderiv ℝ (ρ.vecLogPartition T)) η u v = ⟪fderiv ℝ (ρ.vecMeanMap T) η u, v⟫ := by
  have h : fderiv ℝ (ρ.vecLogPartition T) =ᶠ[𝓝 η] innerSL ℝ ∘ ρ.vecMeanMap T := by
    filter_upwards [isOpen_interior.mem_nhds hη] with η' hη' using fderiv_vecLogPartition hη'
  have h' := (innerSL ℝ).hasFDerivAt.comp η (analyticAt_vecMeanMap hη).differentiableAt.hasFDerivAt
  rw [h.fderiv_eq, h'.fderiv, ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private lemma inner_fderiv_vecMeanMap_comm (hη : η ∈ interior (ρ.vecIntegrableExpSet T))
    (u v : E) :
    ⟪fderiv ℝ (ρ.vecMeanMap T) η u, v⟫ = ⟪fderiv ℝ (ρ.vecMeanMap T) η v, u⟫ := by
  rw [← fderiv_fderiv_vecLogPartition hη, ← fderiv_fderiv_vecLogPartition hη]
  exact (analyticAt_vecLogPartition hη).contDiffAt.isSymmSndFDerivAt_of_omega u v

/-- The quadratic form of the derivative of the mean map at `η` is the variance under `ρ_η` of the
linear functions of the statistic. -/
lemma inner_fderiv_vecMeanMap_self (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) (u : E) :
    ⟪fderiv ℝ (ρ.vecMeanMap T) η u, u⟫ = Var[fun x ↦ ⟪u, T x⟫; ρ.vecExpFamily T η] := by
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp
  have := isProbabilityMeasure_vecExpFamily (interior_subset hη)
  have h_line : HasDerivAt (fun t : ℝ ↦ η + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add η
  have h_mem : ∀ᶠ t : ℝ in 𝓝 0, η + t • u ∈ interior (ρ.vecIntegrableExpSet T) :=
    h_line.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa using hη))
  -- Near `0`, `t ↦ ⟪u, m(η + t u)⟫` is the derivative of the cumulant generating function.
  have h_eq : deriv (cgf (fun x ↦ ⟪u, T x⟫) (ρ.vecExpFamily T η)) =ᶠ[𝓝 0]
      fun t ↦ ⟪u, ρ.vecMeanMap T (η + t • u)⟫ := by
    filter_upwards [h_mem] with t ht using deriv_cgf_inner_vecExpFamily (interior_subset hη) ht
  have h_deriv : HasDerivAt (fun t : ℝ ↦ ⟪u, ρ.vecMeanMap T (η + t • u)⟫)
      ⟪u, fderiv ℝ (ρ.vecMeanMap T) η u⟫ 0 := by
    have h : HasFDerivAt (ρ.vecMeanMap T) (fderiv ℝ (ρ.vecMeanMap T) η) (η + (0 : ℝ) • u) := by
      simpa using (analyticAt_vecMeanMap hη).differentiableAt.hasFDerivAt
    simpa [Function.comp_def] using
      ((innerSL ℝ u).hasFDerivAt.comp _ h).comp_hasDerivAt (0 : ℝ) h_line
  have h_var := variance_expFamily (zero_mem_interior_integrableExpSet_inner_vecExpFamily hη u)
  rw [expFamily_zero, iteratedDeriv_succ, iteratedDeriv_one] at h_var
  rw [h_var, h_eq.deriv_eq, h_deriv.deriv, real_inner_comm]

/-- **The derivative of the mean map is the covariance of the statistic**: for `η` in the interior
of `ρ.vecIntegrableExpSet T`, `⟪Dm(η) u, v⟫` is the covariance of `⟪u, T⟫` and `⟪v, T⟫` under
`ρ_η`. -/
theorem inner_fderiv_vecMeanMap (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) (u v : E) :
    ⟪fderiv ℝ (ρ.vecMeanMap T) η u, v⟫ =
      cov[fun x ↦ ⟪u, T x⟫, fun x ↦ ⟪v, T x⟫; ρ.vecExpFamily T η] := by
  have h_memLp (w : E) : MemLp (fun x ↦ ⟪w, T x⟫) 2 (ρ.vecExpFamily T η) :=
    (memLp_vecExpFamily hη 2).const_inner w
  -- Both sides are symmetric in `u` and `v`, with the same quadratic form.
  have h := inner_fderiv_vecMeanMap_self hη (u + v)
  simp_rw [inner_add_left] at h
  rw [variance_fun_add (h_memLp u) (h_memLp v), ← inner_fderiv_vecMeanMap_self hη,
    ← inner_fderiv_vecMeanMap_self hη] at h
  simp only [map_add, inner_add_left, inner_add_right] at h
  linarith [inner_fderiv_vecMeanMap_comm hη u v]

/-- **The derivative of the mean map is the covariance operator of the statistic**: the operator of
the bilinear form `covarianceBilin` of the law of `T` under `ρ_η`. -/
theorem hasFDerivAt_vecMeanMap [MeasurableSpace E] [BorelSpace E]
    (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    HasFDerivAt (ρ.vecMeanMap T)
      (continuousLinearMapOfBilin (covarianceBilin ((ρ.vecExpFamily T η).map T))) η := by
  have hT := (memLp_vecExpFamily hη 2).aestronglyMeasurable.aemeasurable
  have h_memLp : MemLp id 2 ((ρ.vecExpFamily T η).map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hT).2 (memLp_vecExpFamily hη 2)
  convert (analyticAt_vecMeanMap hη).differentiableAt.hasFDerivAt using 1
  ext1 u
  refine (unique_continuousLinearMapOfBilin _ fun v ↦ ?_).symm
  rw [inner_fderiv_vecMeanMap hη, covarianceBilin_apply_eq_cov h_memLp,
    covariance_map_fun (by fun_prop) (by fun_prop) hT]

/-- **The derivative of the mean map of a minimal family is positive definite.** -/
theorem inner_fderiv_vecMeanMap_self_pos (hT : ρ.IsMinimalVecExpFamily T)
    (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) (hu : u ≠ 0) :
    0 < ⟪fderiv ℝ (ρ.vecMeanMap T) η u, u⟫ := by
  have hη₀ := interior_subset hη
  have : NeZero ρ :=
    ⟨by rintro rfl; exact isMinimalVecExpFamily_iff.1 hT u hu 0 (by simp [EventuallyEq])⟩
  have := isProbabilityMeasure_vecExpFamily hη₀
  have h0 := zero_mem_interior_integrableExpSet_inner_vecExpFamily hη u
  rw [inner_fderiv_vecMeanMap_self hη, ← expFamily_zero (ρ.vecExpFamily T η) fun x ↦ ⟪u, T x⟫,
    variance_expFamily h0]
  rw [← isMinimalVecExpFamily_vecExpFamily_iff hη₀, isMinimalVecExpFamily_iff] at hT
  exact iteratedDeriv_two_cgf_pos (hT u hu) h0

/-- The derivative of the mean map of a minimal family is invertible. -/
lemma isInvertible_fderiv_vecMeanMap (hT : ρ.IsMinimalVecExpFamily T)
    (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    (fderiv ℝ (ρ.vecMeanMap T) η).IsInvertible := by
  have h_inj : Function.Injective (fderiv ℝ (ρ.vecMeanMap T) η : E →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    by_contra hu0
    have h := inner_fderiv_vecMeanMap_self_pos hT hη hu0
    rw [ContinuousLinearMap.coe_coe] at hu
    simp [hu] at h
  exact ⟨(LinearEquiv.ofInjectiveEndo _ h_inj).toContinuousLinearEquiv, by ext; simp⟩

/-! ### Injectivity of the mean map -/

/-- **The mean map of a minimal family is strictly monotone** on the interior of
`ρ.vecIntegrableExpSet T`: `⟪m(η') - m(η), η' - η⟫ > 0` for `η ≠ η'`. -/
theorem inner_vecMeanMap_sub_vecMeanMap_pos (hT : ρ.IsMinimalVecExpFamily T)
    (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) (hη' : η' ∈ interior (ρ.vecIntegrableExpSet T))
    (h : η ≠ η') : 0 < ⟪ρ.vecMeanMap T η' - ρ.vecMeanMap T η, η' - η⟫ := by
  have hη₀ := interior_subset hη
  -- On the line through `η` and `η'`, `⟪η' - η, m⟫` is the derivative of the cumulant generating
  -- function of `⟪η' - η, T⟫` under `ρ_η`, which is strictly increasing.
  have h0 : η + (0 : ℝ) • (η' - η) ∈ interior (ρ.vecIntegrableExpSet T) := by simpa using hη
  have h1 : η + (1 : ℝ) • (η' - η) ∈ interior (ρ.vecIntegrableExpSet T) := by simpa using hη'
  rw [← isMinimalVecExpFamily_vecExpFamily_iff hη₀, isMinimalVecExpFamily_iff] at hT
  have h_lt := strictMonoOn_deriv_cgf (hT (η' - η) (sub_ne_zero.2 h.symm))
    (mem_interior_integrableExpSet_inner_vecExpFamily hη₀ h0)
    (mem_interior_integrableExpSet_inner_vecExpFamily hη₀ h1) zero_lt_one
  rw [deriv_cgf_inner_vecExpFamily hη₀ h0, deriv_cgf_inner_vecExpFamily hη₀ h1] at h_lt
  simpa [real_inner_comm (η' - η), inner_sub_right] using h_lt

/-- **The mean map of a minimal family is injective** on the interior of
`ρ.vecIntegrableExpSet T`. -/
theorem injOn_vecMeanMap (hT : ρ.IsMinimalVecExpFamily T) :
    InjOn (ρ.vecMeanMap T) (interior (ρ.vecIntegrableExpSet T)) := by
  intro η hη η' hη' h
  by_contra hne
  simpa [h] using inner_vecMeanMap_sub_vecMeanMap_pos hT hη hη' hne

end FiniteDimensional

/-! ### The means and the natural parameter of a mean -/

/-- The set of the means of the exponential family generated by a measure `ρ` and a statistic `T`:
the means `∫ T ∂ρ_η` of the members `ρ_η` with natural parameter `η` in the interior of
`ρ.vecIntegrableExpSet T`. In finite dimension, it is open when the family is minimal
(`isOpen_vecExpFamilyMeans`). -/
noncomputable def vecExpFamilyMeans (ρ : Measure 𝓧) (T : 𝓧 → E) : Set E :=
  ρ.vecMeanMap T '' interior (ρ.vecIntegrableExpSet T)

/-- The natural parameter `η(m)` of the member of mean `m` of the exponential family of `ρ` and
`T`: an inverse of the mean map on the interior of `ρ.vecIntegrableExpSet T`. The member of mean `m`
is `ρ.vecExpFamily T (ρ.vecNatParam T m)`. The value is meaningful for `m ∈ ρ.vecExpFamilyMeans T`
only. -/
noncomputable def vecNatParam (ρ : Measure 𝓧) (T : 𝓧 → E) (m : E) : E :=
  Function.invFunOn (ρ.vecMeanMap T) (interior (ρ.vecIntegrableExpSet T)) m

lemma vecExpFamilyMeans_def (ρ : Measure 𝓧) (T : 𝓧 → E) :
    ρ.vecExpFamilyMeans T = ρ.vecMeanMap T '' interior (ρ.vecIntegrableExpSet T) := (rfl)

lemma vecNatParam_def (ρ : Measure 𝓧) (T : 𝓧 → E) (m : E) :
    ρ.vecNatParam T m =
      Function.invFunOn (ρ.vecMeanMap T) (interior (ρ.vecIntegrableExpSet T)) m := (rfl)

lemma mem_vecExpFamilyMeans_iff :
    m ∈ ρ.vecExpFamilyMeans T ↔ ∃ η ∈ interior (ρ.vecIntegrableExpSet T), ρ.vecMeanMap T η = m :=
  Iff.rfl

lemma vecMeanMap_mem_vecExpFamilyMeans (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    ρ.vecMeanMap T η ∈ ρ.vecExpFamilyMeans T :=
  mem_image_of_mem _ hη

lemma vecNatParam_mem_interior_vecIntegrableExpSet (hm : m ∈ ρ.vecExpFamilyMeans T) :
    ρ.vecNatParam T m ∈ interior (ρ.vecIntegrableExpSet T) :=
  Function.invFunOn_mem hm

/-- The mean map sends the natural parameter of a mean `m` to `m`: the statistic `T` has mean `m`
under the member `ρ_η(m)` of the exponential family. -/
@[simp]
lemma vecMeanMap_vecNatParam (hm : m ∈ ρ.vecExpFamilyMeans T) :
    ρ.vecMeanMap T (ρ.vecNatParam T m) = m :=
  Function.invFunOn_eq hm

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The natural parameter of the mean of `ρ_η` is `η`, in a minimal family. -/
@[simp]
lemma vecNatParam_vecMeanMap (hT : ρ.IsMinimalVecExpFamily T)
    (hη : η ∈ interior (ρ.vecIntegrableExpSet T)) :
    ρ.vecNatParam T (ρ.vecMeanMap T η) = η :=
  (injOn_vecMeanMap hT).leftInvOn_invFunOn hη

/-- **Mean parametrization**: in a minimal family, the natural parameter `m ↦ η(m)` is a bijection
from the set of the means to the interior of `ρ.vecIntegrableExpSet T`. The members `ρ_η` with `η`
in that interior are thus the members `ρ_η(m)` of the means `m`. -/
theorem bijOn_vecNatParam (hT : ρ.IsMinimalVecExpFamily T) :
    BijOn (ρ.vecNatParam T) (ρ.vecExpFamilyMeans T) (interior (ρ.vecIntegrableExpSet T)) :=
  (injOn_vecMeanMap hT).bijOn_image.symm
    ⟨fun _ ↦ vecMeanMap_vecNatParam, fun _ ↦ vecNatParam_vecMeanMap hT⟩

/-- The mean map of a minimal family is an open map on the interior of `ρ.vecIntegrableExpSet T`. -/
private lemma isOpenMap_domRestrict_vecMeanMap (hT : ρ.IsMinimalVecExpFamily T) :
    IsOpenMap ((interior (ρ.vecIntegrableExpSet T)).domRestrict (ρ.vecMeanMap T)) := by
  refine isOpenMap_iff_nhds_le.2 fun ⟨η, hη⟩ ↦ ?_
  obtain ⟨A, hA⟩ := isInvertible_fderiv_vecMeanMap hT hη
  have h : HasStrictFDerivAt (ρ.vecMeanMap T) (A : E →L[ℝ] E) η :=
    hA ▸ (analyticAt_vecMeanMap hη).hasStrictFDerivAt
  rw [domRestrict_eq, ← Filter.map_map, map_nhds_subtypeVal_eq_nhds hη
    (isOpen_interior.mem_nhds hη), h.map_nhds_eq_of_equiv]
  exact le_rfl

/-- The mean map of a minimal family, as an open partial homeomorphism from the interior of
`ρ.vecIntegrableExpSet T` to the set of the means. Its inverse is `ρ.vecNatParam T`. -/
private noncomputable def vecMeanOpenPartialHomeomorph (hT : ρ.IsMinimalVecExpFamily T) :
    OpenPartialHomeomorph E E :=
  .ofContinuousOpenRestrict
    ((injOn_vecMeanMap hT).toPartialEquiv (ρ.vecMeanMap T) (interior (ρ.vecIntegrableExpSet T)))
    (fun _ hη ↦ (analyticAt_vecMeanMap hη).continuousAt.continuousWithinAt)
    (isOpenMap_domRestrict_vecMeanMap hT) isOpen_interior

private lemma vecMeanOpenPartialHomeomorph_target (hT : ρ.IsMinimalVecExpFamily T) :
    (vecMeanOpenPartialHomeomorph hT).target = ρ.vecExpFamilyMeans T := rfl

private lemma coe_vecMeanOpenPartialHomeomorph (hT : ρ.IsMinimalVecExpFamily T) :
    ⇑(vecMeanOpenPartialHomeomorph hT) = ρ.vecMeanMap T := rfl

private lemma coe_vecMeanOpenPartialHomeomorph_symm (hT : ρ.IsMinimalVecExpFamily T) :
    ⇑(vecMeanOpenPartialHomeomorph hT).symm = ρ.vecNatParam T := rfl

/-- **The means of a minimal family form an open set.** -/
theorem isOpen_vecExpFamilyMeans (hT : ρ.IsMinimalVecExpFamily T) :
    IsOpen (ρ.vecExpFamilyMeans T) := by
  rw [← vecMeanOpenPartialHomeomorph_target hT]
  exact (vecMeanOpenPartialHomeomorph hT).open_target

/-- **The natural parameter is an analytic function of the mean** in a minimal family. In
particular it is smooth on the open set of the means. -/
theorem analyticAt_vecNatParam (hT : ρ.IsMinimalVecExpFamily T) (hm : m ∈ ρ.vecExpFamilyMeans T) :
    AnalyticAt ℝ (ρ.vecNatParam T) m := by
  have hη := vecNatParam_mem_interior_vecIntegrableExpSet hm
  obtain ⟨A, hA⟩ := isInvertible_fderiv_vecMeanMap hT hη
  rw [← vecMeanOpenPartialHomeomorph_target hT] at hm
  rw [← coe_vecMeanOpenPartialHomeomorph_symm hT] at hη ⊢
  refine (vecMeanOpenPartialHomeomorph hT).analyticAt_symm (i := A) hm ?_ ?_ <;>
    rw [coe_vecMeanOpenPartialHomeomorph]
  exacts [analyticAt_vecMeanMap hη, hA.symm]

/-- The derivative of the natural parameter in the mean is the inverse of the derivative of the mean
map, that is of the covariance of the statistic (`hasFDerivAt_vecMeanMap`), in a minimal family. -/
theorem hasFDerivAt_vecNatParam (hT : ρ.IsMinimalVecExpFamily T)
    (hm : m ∈ ρ.vecExpFamilyMeans T) :
    HasFDerivAt (ρ.vecNatParam T) (fderiv ℝ (ρ.vecMeanMap T) (ρ.vecNatParam T m)).inverse m := by
  have hη := vecNatParam_mem_interior_vecIntegrableExpSet hm
  obtain ⟨A, hA⟩ := isInvertible_fderiv_vecMeanMap hT hη
  have h : HasFDerivAt (ρ.vecMeanMap T) (A : E →L[ℝ] E) (ρ.vecNatParam T m) := by
    rw [hA]
    exact (analyticAt_vecMeanMap hη).differentiableAt.hasFDerivAt
  rw [← hA, ContinuousLinearMap.inverse_equiv, ← coe_vecMeanOpenPartialHomeomorph_symm hT]
  rw [← vecMeanOpenPartialHomeomorph_target hT] at hm
  rw [← coe_vecMeanOpenPartialHomeomorph hT, ← coe_vecMeanOpenPartialHomeomorph_symm hT] at h
  exact (vecMeanOpenPartialHomeomorph hT).hasFDerivAt_symm hm h

end FiniteDimensional

/-! ### Real statistics -/

/-- For a real statistic, the mean map is the derivative of the cumulant generating function on the
interior of `integrableExpSet T ρ`. -/
lemma vecMeanMap_eq_deriv_cgf {T : 𝓧 → ℝ} {η : ℝ} (hη : η ∈ interior (integrableExpSet T ρ)) :
    ρ.vecMeanMap T η = deriv (cgf T ρ) η := by
  rw [vecMeanMap_def, vecExpFamily_eq_expFamily, integral_expFamily hη]

/-- For a real statistic, the set of the means is `ρ.expFamilyMeans T`. -/
lemma vecExpFamilyMeans_eq_expFamilyMeans (ρ : Measure 𝓧) (T : 𝓧 → ℝ) :
    ρ.vecExpFamilyMeans T = ρ.expFamilyMeans T := by
  rw [vecExpFamilyMeans_def, expFamilyMeans_def, vecIntegrableExpSet_eq_integrableExpSet]
  exact image_congr fun _ ↦ vecMeanMap_eq_deriv_cgf

/-- For a real statistic, the natural parameter of a mean is `ρ.natParam T`. -/
lemma vecNatParam_eq_natParam (ρ : Measure 𝓧) (T : 𝓧 → ℝ) : ρ.vecNatParam T = ρ.natParam T := by
  ext m
  rw [vecNatParam_def, natParam_def, vecIntegrableExpSet_eq_integrableExpSet,
    EqOn.invFunOn_eq fun _ ↦ vecMeanMap_eq_deriv_cgf]

section Analytic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : 𝓧 → ℝ} {f g v w : F → ℝ} {x : F}

/-- **The natural parameter is an analytic function of the mean**, for a real statistic that is not
`ρ`-almost everywhere constant. -/
theorem analyticAt_natParam (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) {μ : ℝ}
    (hμ : μ ∈ ρ.expFamilyMeans T) : AnalyticAt ℝ (ρ.natParam T) μ := by
  rw [← vecNatParam_eq_natParam]
  exact analyticAt_vecNatParam (isMinimalVecExpFamily_real_iff.2 hT)
    ((vecExpFamilyMeans_eq_expFamilyMeans ρ T).superset hμ)

/-- **The divergence `d(μ, μ')` is an analytic function of the two means**, for a real statistic
that is not `ρ`-almost everywhere constant: if `f` and `g` are analytic at `x`, and `f x` and `g x`
are means of the family, then `d(f, g)` is analytic at `x`. -/
theorem _root_.AnalyticAt.expFamilyDiv (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) (hfx : f x ∈ ρ.expFamilyMeans T)
    (hgx : g x ∈ ρ.expFamilyMeans T) : AnalyticAt ℝ (fun y ↦ ρ.expFamilyDiv T (f y) (g y)) x := by
  have hη {h : F → ℝ} (hh : AnalyticAt ℝ h x) (hhx : h x ∈ ρ.expFamilyMeans T) :
      AnalyticAt ℝ (fun y ↦ ρ.natParam T (h y)) x :=
    (analyticAt_natParam hT hhx).comp_of_eq hh rfl
  have hψ {h : F → ℝ} (hh : AnalyticAt ℝ h x) (hhx : h x ∈ ρ.expFamilyMeans T) :
      AnalyticAt ℝ (fun y ↦ cgf T ρ (ρ.natParam T (h y))) x :=
    (analyticAt_cgf (natParam_mem_interior_integrableExpSet hhx)).comp_of_eq (hη hh hhx) rfl
  simp_rw [expFamilyDiv_def]
  exact ((hψ hg hgx).sub (hψ hf hfx)).sub (hf.mul ((hη hg hgx).sub (hη hf hfx)))

/-- **The cost of moving two means to their weighted mean is an analytic function of the means and
of the weights**, for a real statistic that is not `ρ`-almost everywhere constant: if `f`, `g`, `v`
and `w` are analytic at `x`, where `f x` and `g x` are means of the family and the weights `v x` and
`w x` are nonnegative and not both zero, then `v d(f, m) + w d(g, m)` is analytic at `x`, with
`m = (v f + w g) / (v + w)`. -/
theorem _root_.AnalyticAt.expFamilyPairCost (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hv : AnalyticAt ℝ v x) (hw : AnalyticAt ℝ w x) (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c)
    (hfx : f x ∈ ρ.expFamilyMeans T) (hgx : g x ∈ ρ.expFamilyMeans T) (hvx : 0 ≤ v x)
    (hwx : 0 ≤ w x) (hvw : 0 < v x + w x) :
    AnalyticAt ℝ (fun y ↦ ρ.expFamilyPairCost T (f y) (g y) (v y) (w y)) x := by
  have hm := ((hv.fun_mul hf).fun_add (hw.fun_mul hg)).fun_div (hv.fun_add hw) hvw.ne'
  have hmx := div_mem_expFamilyMeans hfx hgx hvx hwx hvw
  simp only [expFamilyPairCost_def]
  exact (hv.mul (hf.expFamilyDiv hm hT hfx hmx)).add (hw.mul (hg.expFamilyDiv hm hT hgx hmx))

end Analytic

end MeasureTheory.Measure
