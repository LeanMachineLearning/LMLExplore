/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.Gaussian.Real
public import LMLExplore.Probability.Distributions.StudentT.Quantile
public import TauCeti.Probability.Distributions.StudentT.ChiSquared
import LMLExplore.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Independence.Map

/-!
# Sample mean and sample variance of independent Gaussian variables

Let `X i`, `i ∈ ι`, be `n` independent variables of law `𝒩(μ, v)`, with sample mean
`M = (∑ i, X i) / n` and sum of squared deviations `S = ∑ i, (X i - M)²`. By the theorem of Fisher
and Cochran, `M` and `S` are independent and, for `v ≠ 0`, `S / v` has the chi-squared law with
`n - 1` degrees of freedom. Hence, for `n ≥ 2`, the *t-statistic*
`(M - μ) / √(S / (n (n - 1)))` has Student's law with `n - 1` degrees of freedom, whatever the
variance `v ≠ 0` [Stu08]. Its tails give confidence intervals for the mean of Gaussian samples of
unknown variance.

## Main statements

* `ProbabilityTheory.iIndepFun.indepFun_sum_sum_sub_sq_gaussianReal`: the sum of the variables and
  the sum of their squared deviations from the sample mean are independent.
* `ProbabilityTheory.iIndepFun.hasLaw_sum_sub_sq_div_gaussianReal`: `S / v` has the chi-squared law
  with `n - 1` degrees of freedom.
* `ProbabilityTheory.iIndepFun.hasLaw_tStatistic_gaussianReal`: the t-statistic has Student's law
  with `n - 1` degrees of freedom.
* `ProbabilityTheory.iIndepFun.measureReal_quantile_sq_div_lt_sq_sub_div_gaussianReal`: for
  `n ≥ 2`, `v ≠ 0` and `p ∈ (0, 1 / 2]`, the ratio `(M - μ)² / (S / n)` exceeds `q² / (n - 1)` with
  probability `2 p`, where `q` is the quantile of level `1 - p` of Student's law with `n - 1`
  degrees of freedom.

## References

* [Stu08] Student, *The probable error of a mean*, Biometrika 6 (1908).
* M. L. Eaton, *Multivariate Statistics: A Vector Space Approach*, Chapter 3, for the proof by
  orthogonal projections.
-/

public section

open MeasureTheory TauCeti.Probability Finset
open scoped NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Projections on the constant vectors -/

section Projection

/-- The line of the constant vectors of `EuclideanSpace ℝ ι`. -/
private noncomputable def constLine (ι : Type*) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  ℝ ∙ (WithLp.toLp 2 fun _ ↦ 1)

/-- The orthogonal projection on the constant vectors replaces every coordinate by their mean. -/
private lemma starProjection_constLine_apply (x : EuclideanSpace ℝ ι) (i : ι) :
    (constLine ι).starProjection x i = (∑ j, x j) / Fintype.card ι := by
  rw [constLine, Submodule.starProjection_singleton]
  simp [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]

private lemma sum_starProjection_constLine (x : EuclideanSpace ℝ ι) :
    ∑ i, (constLine ι).starProjection x i = ∑ i, x i := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  simp [starProjection_constLine_apply, mul_div_cancel₀]

private lemma norm_sq_orthogonalProjectionOnto_constLine_orthogonal (x : EuclideanSpace ℝ ι) :
    ‖(constLine ι)ᗮ.orthogonalProjectionOnto x‖ ^ 2 =
      ∑ i, (x i - (∑ j, x j) / Fintype.card ι) ^ 2 := by
  rw [← Submodule.norm_coe, ← Submodule.starProjection_apply,
    Submodule.starProjection_orthogonal_val, EuclideanSpace.real_norm_sq_eq]
  simp [starProjection_constLine_apply]

private lemma finrank_constLine_orthogonal [Nonempty ι] :
    (Module.finrank ℝ (constLine ι)ᗮ : ℝ) = Fintype.card ι - 1 := by
  have h := (constLine ι).finrank_add_finrank_orthogonal
  have h1 : Module.finrank ℝ (constLine ι) = 1 := finrank_span_singleton fun h ↦ by
    simpa using congr($h (Classical.arbitrary ι))
  rw [h1, finrank_euclideanSpace] at h
  rw [← h]
  push_cast
  ring

end Projection

/-! ### Independence and laws of the sample mean and of the sample variance -/

namespace iIndepFun

variable {X : ι → Ω → ℝ} {μ : ℝ} {v : ℝ≥0}

/-- The vector of the standardized variables `(X i - μ) / √v` is a standard Gaussian vector. -/
private lemma hasLaw_toLp_standardize (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hv : v ≠ 0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ (X i ω - μ) / √v)
      (stdGaussian (EuclideanSpace ℝ ι)) P := by
  have hZ (i : ι) : HasLaw (fun ω ↦ (X i ω - μ) / √v) (gaussianReal 0 1) P := by
    have h := gaussianReal_div_const (gaussianReal_sub_const (hlaw i) μ) √v
    rwa [sub_self, zero_div, show v / NNReal.mk (√v ^ 2) (sq_nonneg _) = 1 from ?_] at h
    ext
    simp [hv]
  have h_indep : iIndepFun (fun i ω ↦ (X i ω - μ) / √v) P :=
    hX.comp (fun _ x ↦ (x - μ) / √v) fun _ ↦ by fun_prop
  rw [← map_pi_eq_stdGaussian]
  exact (HasLaw.mk (by fun_prop) rfl).fun_comp (h_indep.hasLaw_pi hZ)

/-- Standardizing the variables divides the sum of the squared deviations from the mean by `v`. -/
private lemma sum_sub_sq_standardize [Nonempty ι] (x : ι → ℝ) (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∑ i, ((x i - μ) / √v - (∑ j, (x j - μ) / √v) / Fintype.card ι) ^ 2 =
      (∑ i, (x i - (∑ j, x j) / Fintype.card ι) ^ 2) / v := by
  have hsv : √(v : ℝ) ≠ 0 := by simpa using hv
  refine (sum_congr rfl fun i _ ↦ ?_).trans (sum_div _ _ _).symm
  rw [← sum_div univ, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  have h_mean : (∑ j, x j - Fintype.card ι * μ) / √v / Fintype.card ι =
      ((∑ j, x j) / Fintype.card ι - μ) / √v := by field_simp
  rw [h_mean, ← sub_div, sub_sub_sub_cancel_right, div_pow, Real.sq_sqrt v.coe_nonneg]

/-- **Independence of the sample mean and of the sample variance** (Fisher): for independent
variables of law `𝒩(μ, v)`, the sum of the variables and the sum of their squared deviations from
the sample mean are independent. -/
theorem indepFun_sum_sum_sub_sq_gaussianReal (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ v) P) :
    IndepFun (fun ω ↦ ∑ i, X i ω)
      (fun ω ↦ ∑ i, (X i ω - (∑ j, X j ω) / Fintype.card ι) ^ 2) P := by
  have := hX.isProbabilityMeasure
  rcases eq_or_ne v 0 with rfl | hv
  · -- for `v = 0`, the sum of the variables is almost surely constant
    have h : ∀ᵐ ω ∂P, ∀ i, X i ω = μ := ae_all_iff.2 fun i ↦ by
      have hi := hlaw i
      rw [gaussianReal_zero_var] at hi
      exact hasLaw_dirac_iff.1 hi
    refine (indepFun_const_left (∑ _i : ι, μ) _).congr ?_ .rfl
    filter_upwards [h] with ω hω
    simp [hω]
  have hsv : √(v : ℝ) ≠ 0 := by simpa using hv
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using indepFun_const_left (0 : ℝ) _
  -- the two sums are functions of the projections of the standardized vector on the constant
  -- vectors and on their orthogonal
  have hZ := hasLaw_toLp_standardize hX hlaw hv
  have h_indep : IndepFun (fun x : EuclideanSpace ℝ ι ↦ √v * ∑ i, x i + Fintype.card ι * μ)
      (fun x ↦ v * ∑ i, (x i - (∑ j, x j) / Fintype.card ι) ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine (IndepFun.comp (indepFun_orthogonalProjectionOnto_orthogonal_stdGaussian (constLine ι))
      (φ := fun x : constLine ι ↦ √v * ∑ i, (x : EuclideanSpace ℝ ι) i + Fintype.card ι * μ)
      (ψ := fun x : (constLine ι)ᗮ ↦ (v : ℝ) * ‖x‖ ^ 2) (by fun_prop) (by fun_prop)).congr
        (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · simp [sum_starProjection_constLine]
    · simp only [Function.comp_apply, norm_sq_orthogonalProjectionOnto_constLine_orthogonal]
  rw [← hZ.map_eq, indepFun_map_iff_comp hZ.aemeasurable (by fun_prop) (by fun_prop)] at h_indep
  refine h_indep.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · simp only [Function.comp_apply]
    rw [← sum_div, mul_div_cancel₀ _ hsv]
    simp
  · simp only [Function.comp_apply, sum_sub_sq_standardize _ _ hv]
    exact mul_div_cancel₀ _ (by simpa using hv)

/-- **The law of the sample variance** (Fisher, Cochran): for `n` independent variables of law
`𝒩(μ, v)` with `v ≠ 0`, the sum of the squared deviations from the sample mean, divided by `v`, has
the chi-squared law with `n - 1` degrees of freedom. -/
theorem hasLaw_sum_sub_sq_div_gaussianReal [Nonempty ι]
    (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hv : v ≠ 0) :
    HasLaw (fun ω ↦ (∑ i, (X i ω - (∑ j, X j ω) / Fintype.card ι) ^ 2) / v)
      (chiSquaredMeasure (Fintype.card ι - 1)) P := by
  have h := (hasLaw_toLp_standardize hX hlaw hv).norm_sq_orthogonalProjectionOnto_stdGaussian
    (constLine ι)ᗮ
  simp_rw [finrank_constLine_orthogonal, norm_sq_orthogonalProjectionOnto_constLine_orthogonal,
    sum_sub_sq_standardize _ _ hv] at h
  exact h

/-- **The law of the t-statistic** [Stu08]: for `n ≥ 2` independent variables of law `𝒩(μ, v)` with
`v ≠ 0`, with sample mean `M` and sum of squared deviations `S = ∑ i, (X i - M)²`, the t-statistic
`(M - μ) / √(S / (n (n - 1)))` has Student's law with `n - 1` degrees of freedom. -/
theorem hasLaw_tStatistic_gaussianReal [Nontrivial ι] (hX : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hv : v ≠ 0) :
    HasLaw (fun ω ↦ ((∑ i, X i ω) / Fintype.card ι - μ) /
        √((∑ i, (X i ω - (∑ j, X j ω) / Fintype.card ι) ^ 2) /
          (Fintype.card ι * (Fintype.card ι - 1))))
      (studentTMeasure (Fintype.card ι - 1)) P := by
  have := hX.isProbabilityMeasure
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 1 < n := by simpa [n] using Fintype.one_lt_card
  have hn0 : 0 < n := by linarith
  have hsv : 0 < √(v : ℝ) := by simpa using pos_iff_ne_zero.2 hv
  -- the standardized sum of the variables is standard Gaussian
  have hN : HasLaw (fun ω ↦ (∑ i, X i ω - n * μ) / (√v * √n)) (gaussianReal 0 1) P := by
    have h := gaussianReal_div_const (gaussianReal_sub_const
      (hX.hasLaw_sum_gaussianReal (m := fun _ ↦ μ) (v := fun _ ↦ v) hlaw univ) (n * μ)) (√v * √n)
    convert h using 2
    · simp [n]
    · ext
      have hv' : (v : ℝ) ≠ 0 := by simpa using hv
      simp only [n, mul_pow, sum_const, card_univ, NNReal.coe_one, NNReal.coe_div, NNReal.coe_mul,
        NNReal.coe_natCast, nsmul_eq_mul, NNReal.coe_mk, Real.sq_sqrt, v.coe_nonneg,
        Nat.cast_nonneg]
      field_simp
  have h_indep : IndepFun (fun ω ↦ (∑ i, X i ω - n * μ) / (√v * √n))
      (fun ω ↦ (∑ i, (X i ω - (∑ j, X j ω) / n) ^ 2) / v) P := by
    have h := hX.indepFun_sum_sum_sub_sq_gaussianReal hlaw
    exact h.comp (φ := fun x : ℝ ↦ (x - n * μ) / (√v * √n)) (ψ := fun x : ℝ ↦ x / v)
      (by fun_prop) (by fun_prop)
  have hn1 : 0 < n - 1 := by linarith
  refine (hasLaw_studentT_of_gaussian_chiSquared hn1 h_indep hN
    (hX.hasLaw_sum_sub_sq_div_gaussianReal hlaw hv)).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ hn1.le, Real.sqrt_div' _ v.coe_nonneg,
    Real.sqrt_mul hn0.le]
  have h1 : 0 < √n := Real.sqrt_pos.2 hn0
  have h2 : 0 < √(n - 1) := Real.sqrt_pos.2 hn1
  have h3 : √n ^ 2 = n := Real.sq_sqrt hn0.le
  field_simp
  rw [h3]
  ring

/-- **Deviation of the sample mean relative to the sample variance.** For `n ≥ 2` independent
variables of law `𝒩(μ, v)` with `v ≠ 0`, with sample mean `M` and sample variance
`V = (∑ i, (X i - M)²) / n`, and for `p ∈ (0, 1 / 2]`, the ratio `(M - μ)² / V` exceeds
`q² / (n - 1)`, where `q` is the quantile of level `1 - p` of Student's law with `n - 1` degrees of
freedom, with probability `2 p`. -/
theorem measureReal_quantile_sq_div_lt_sq_sub_div_gaussianReal [Nontrivial ι]
    (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal μ v) P) (hv : v ≠ 0) {p : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    P.real {ω | (studentTMeasure (Fintype.card ι - 1)).quantile (1 - p) ^ 2 /
        (Fintype.card ι - 1) < ((∑ i, X i ω) / Fintype.card ι - μ) ^ 2 /
          ((∑ i, (X i ω - (∑ j, X j ω) / Fintype.card ι) ^ 2) / Fintype.card ι)} = 2 * p := by
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  have hn1 : (0 : ℝ) < Fintype.card ι - 1 := by linarith
  have hT := hX.hasLaw_tStatistic_gaussianReal hlaw hv
  rw [← measureReal_quantile_lt_abs_studentTMeasure hn1 hp hp2, ← hT.map_eq,
    map_measureReal_apply_of_aemeasurable hT.aemeasurable
      (measurableSet_lt measurable_const (by fun_prop)), hT.map_eq]
  congr 1 with ω
  -- the square of the t-statistic is `(n - 1) (M - μ)² / V`
  have h_sq (x S : ℝ) (hS : 0 ≤ S) : (x / √(S / (Fintype.card ι * (Fintype.card ι - 1)))) ^ 2 =
      x ^ 2 / (S / Fintype.card ι) * (Fintype.card ι - 1) := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_ofPred_eq, ← sq_lt_sq₀
    (quantile_studentTMeasure_nonneg hn1 (by linarith) (by linarith)) (abs_nonneg _), sq_abs,
    h_sq _ _ (sum_nonneg fun _ _ ↦ sq_nonneg _), div_lt_iff₀ hn1]

end iIndepFun

end ProbabilityTheory
