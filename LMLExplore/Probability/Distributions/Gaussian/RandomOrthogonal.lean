/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.Analysis.Calculus.FDeriv.Measurable
import LMLExplore.Analysis.InnerProductSpace.Dual
import LMLExplore.Analysis.InnerProductSpace.Projection.Orthogonal
import LMLExplore.Analysis.SpecialFunctions.JapaneseBracket
import LMLExplore.Analysis.SpecialFunctions.Pow.Real
import LMLExplore.MeasureTheory.Function.SpecialFunctions.Projection
import LMLExplore.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.MeasureTheory.Integral.Pi.Basic
import LMLExplore.Probability.Distributions.Gaussian.Density
import LMLExplore.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.Probability.Distributions.Gaussian.Projection
import LMLExplore.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Gaussian vectors in the orthogonal complement of random vectors

Let `b j`, `j ∈ κ`, be independent standard Gaussian vectors of a Euclidean space `E` of dimension
`n`. Given them, let `z i`, `i ∈ ι`, be independent standard Gaussian vectors of the orthogonal
complement of their span. For nonempty `ι` and `κ`, the law of the `z i` given the `b j` is singular
with respect to the law of independent standard Gaussian vectors of `E`. But the law of the `z i`
alone, averaged over the `b j`, tends in total variation to the law of independent standard Gaussian
vectors of `E`, as `n → ∞` with `ι` and `κ` fixed.

For one vector `b`, the proof uses an identity between two measures on `ι → E`, which holds as soon
as the number of the `z i` is less than `n`: the law of independent standard Gaussian vectors `x i`
of `E` with the density `∫ exp (-‖∑ i, s i • x i‖² / 2) ds` is the average over `b`, with the weight
`∫ exp (-(∑ i, s i ^ 2) ‖b‖² / 2) ds`, of the law of the `z i`. The two measures have the same
characteristic function. The direction of `b` is independent of its norm, hence the weight of `b`
gives a constant factor. For large `n`, the density is close to its mean for the `s` that count,
those of norm of order `n ^ (-1/2)`. The case of several vectors follows by induction, since the
law of the projection of `b j` on the orthogonal complement of the others is a standard Gaussian law
of this subspace.

## Main statements

* `ProbabilityTheory.exists_forall_etvDist_bind_stdGaussian_orthogonal_span_le`: the total variation
  distance between the law of standard Gaussian vectors of the orthogonal complement of independent
  standard Gaussian vectors, and the law of independent standard Gaussian vectors, is small in large
  dimension.
* `ProbabilityTheory.exists_forall_etvDist_map_starProjection_orthogonal_span_le`: the same for the
  projections of independent standard Gaussian vectors on this orthogonal complement.
* `ProbabilityTheory.map_snd_withDensity_eq_map_starProjection`: the identity for one vector.
* `ProbabilityTheory.lintegral_exp_neg_norm_sum_smul_sq`: the mean of `exp (-‖∑ i, s i • x i‖² / 2)`
  for independent standard Gaussian vectors `x i`.

## Implementation notes

The law of independent standard Gaussian vectors of a subspace is the law of the projections of
independent standard Gaussian vectors of the whole space
(`Submodule.map_coe_pi_stdGaussian`), so the proofs work with projections and measures on the fixed
space `ι → E`.

Adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which states the limit for integrals of
functions with values in `[0, 1]`.
-/

public section

open MeasureTheory Filter Module Real Fintype
open scoped ENNReal Topology InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-! ### The identity -/

/-- The integral of a character against the weight `exp (-‖∑ i, s i • x i‖² / 2)`, for independent
standard Gaussian vectors `x i`. -/
private lemma integral_cexp_mul_exp_neg_norm_sum_smul_sq (v : ι → E) (s : ι → ℝ) :
    ∫ x, Complex.exp ((∑ i, ⟪x i, v i⟫ : ℝ) * Complex.I) *
        ((exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)) : ℝ) : ℂ) ∂Measure.pi (fun _ : ι ↦ stdGaussian E) =
      ∫ b, ((exp (-(∑ i, ‖v i + s i • b‖ ^ 2) / 2) : ℝ) : ℂ) ∂stdGaussian E := by
  have h1 (y : E) : ((exp (-(‖y‖ ^ 2 / 2)) : ℝ) : ℂ) =
      ∫ b, Complex.exp ((⟪b, y⟫ : ℝ) * Complex.I) ∂stdGaussian E := by
    rw [← charFun_apply, charFun_stdGaussian]
    push_cast
    ring_nf
  calc _ = ∫ x, ∫ b, Complex.exp ((∑ i, ⟪x i, v i⟫ : ℝ) * Complex.I) *
        Complex.exp ((⟪b, ∑ i, s i • x i⟫ : ℝ) * Complex.I) ∂stdGaussian E
          ∂Measure.pi (fun _ : ι ↦ stdGaussian E) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [h1]
        rw [integral_const_mul]
    _ = ∫ b, ∫ x, Complex.exp ((∑ i, ⟪x i, v i⟫ : ℝ) * Complex.I) *
        Complex.exp ((⟪b, ∑ i, s i • x i⟫ : ℝ) * Complex.I)
          ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ∂stdGaussian E := by
        refine integral_integral_swap (Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun p ↦ ?_))
        · exact Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)
        · rw [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I,
            Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun b ↦ ?_)
        have h2 (x : ι → E) :
            ∑ i, ⟪x i, v i⟫ + ⟪b, ∑ i, s i • x i⟫ = ∑ i, ⟪x i, v i + s i • b⟫ := by
          rw [inner_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm b]
        simp only [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, h2]
        exact integral_cexp_sum_inner_pi_stdGaussian _

/-- The weight `exp (-‖∑ i, s i • x i‖² / 2)` is integrable, for independent standard Gaussian
vectors `x i`. -/
private lemma integrable_exp_neg_norm_sum_smul_sq (s : ι → ℝ) :
    Integrable (fun x ↦ exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)))
      (Measure.pi fun _ : ι ↦ stdGaussian E) := by
  simpa only [div_one] using LMLExplore.integrable_exp_neg_div_of_le (c := 0)
    (L := fun x : ι → E ↦ ‖∑ i, s i • x i‖ ^ 2 / 2) (Measurable.aemeasurable (by fun_prop))
    one_pos (ae_of_all _ fun x ↦ by positivity)

/-- The real form of `ProbabilityTheory.lintegral_exp_neg_norm_sum_smul_sq`. -/
private lemma integral_exp_neg_norm_sum_smul_sq (s : ι → ℝ) :
    ∫ x, exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)) ∂Measure.pi (fun _ : ι ↦ stdGaussian E) =
      (1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) := by
  have hs : -1 < ∑ i, s i ^ 2 := neg_one_lt_zero.trans_le (by positivity)
  have h := integral_cexp_mul_exp_neg_norm_sum_smul_sq (0 : ι → E) s
  simp only [Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, zero_add] at h
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h
  have h2 (b : E) : -(∑ i, ‖s i • b‖ ^ 2) / 2 = -((∑ i, s i ^ 2) * ‖b‖ ^ 2 / 2) := by
    simp only [norm_smul, mul_pow, norm_eq_abs, sq_abs]
    rw [← Finset.sum_mul, neg_div]
  simp only [h2] at h
  rw [h, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun b ↦ (exp_pos _).le)
    (Measurable.aestronglyMeasurable (by fun_prop)), lintegral_exp_neg_mul_norm_sq_stdGaussian hs,
    ENNReal.toReal_ofReal (by positivity)]

/-- The weight `exp (-‖∑ i, s i • x i‖² / 2)` has mean `(1 + ∑ i, s i ^ 2) ^ (-n / 2)`, for
independent standard Gaussian vectors `x i` in dimension `n`. -/
theorem lintegral_exp_neg_norm_sum_smul_sq (s : ι → ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) =
      ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)) := by
  rw [← integral_exp_neg_norm_sum_smul_sq, ofReal_integral_eq_lintegral_ofReal
    (integrable_exp_neg_norm_sum_smul_sq s) (ae_of_all _ fun x ↦ (exp_pos _).le)]

/-- The integral over `s` of the means of the weights is finite in dimension `n` larger than the
number of the `s i`. -/
private lemma lintegral_rpow_neg_natCast_lt_top {n : ℕ} (hk : card ι < n) :
    ∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(n : ℝ) / 2)) < ∞ :=
  (LMLExplore.integrable_rpow_neg_one_add_sum_sq (Nat.cast_lt.2 hk)).lintegral_lt_top

/-- The weight `(b, s) ↦ exp (-(∑ i, s i ^ 2) ‖b‖² / 2)` is integrable when the dimension of the
space is larger than the number of the `s i`. -/
private lemma integrable_prod_exp_neg_sum_sq_mul_norm_sq (hk : card ι < finrank ℝ E) :
    Integrable (fun p : E × (ι → ℝ) ↦ exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)))
      ((stdGaussian E).prod volume) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (exp_pos _).le),
    lintegral_prod_symm _ (by fun_prop)]
  refine (lintegral_congr fun s ↦ ?_).trans_lt (lintegral_rpow_neg_natCast_lt_top hk)
  exact lintegral_exp_neg_mul_norm_sq_stdGaussian (t := ∑ i, s i ^ 2)
    (neg_one_lt_zero.trans_le (by positivity))

/-- The weight `(s, x) ↦ exp (-‖∑ i, s i • x i‖² / 2)` is integrable when the dimension of the space
is larger than the number of the `s i`. -/
private lemma integrable_prod_exp_neg_norm_sum_smul_sq (hk : card ι < finrank ℝ E) :
    Integrable (fun p : (ι → ℝ) × (ι → E) ↦ exp (-(‖∑ i, p.1 i • p.2 i‖ ^ 2 / 2)))
      (volume.prod (Measure.pi fun _ : ι ↦ stdGaussian E)) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (exp_pos _).le),
    lintegral_prod _ (by fun_prop)]
  simpa only [lintegral_exp_neg_norm_sum_smul_sq] using lintegral_rpow_neg_natCast_lt_top hk

/-- The characteristic function of the first measure of
`ProbabilityTheory.map_snd_withDensity_eq_map_starProjection`. -/
private lemma integral_cexp_withDensity_exp_neg_norm_sum_smul_sq (hk : card ι < finrank ℝ E)
    (v : ι → E) :
    ∫ p, Complex.exp ((∑ i, ⟪p.2 i, v i⟫ : ℝ) * Complex.I)
      ∂((volume : Measure (ι → ℝ)).prod (Measure.pi fun _ : ι ↦ stdGaussian E)).withDensity
        (fun p ↦ ENNReal.ofReal (exp (-(‖∑ i, p.1 i • p.2 i‖ ^ 2 / 2)))) =
      ∫ s : ι → ℝ, ∫ b, ((exp (-(∑ i, ‖v i + s i • b‖ ^ 2) / 2) : ℝ) : ℂ) ∂stdGaussian E := by
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
    (ae_of_all _ fun p ↦ (exp_pos _).le), integral_prod]
  · simp only [← integral_cexp_mul_exp_neg_norm_sum_smul_sq, Complex.real_smul, mul_comm]
  · refine (integrable_prod_exp_neg_norm_sum_smul_sq hk).smul_bdd 1
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

/-- The characteristic function of the second measure of
`ProbabilityTheory.map_snd_withDensity_eq_map_starProjection`. -/
private lemma integral_cexp_withDensity_starProjection (hk : card ι < finrank ℝ E) (v : ι → E) :
    ∫ p, Complex.exp ((∑ i, ⟪(ℝ ∙ p.1.1)ᗮ.starProjection (p.2 i), v i⟫ : ℝ) * Complex.I)
      ∂(((stdGaussian E).prod (volume : Measure (ι → ℝ))).withDensity
        fun p ↦ ENNReal.ofReal (exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)))).prod
          (Measure.pi fun _ : ι ↦ stdGaussian E) =
      ∫ p : E × (ι → ℝ), ((exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)) *
        exp (-(∑ i, ‖(ℝ ∙ p.1)ᗮ.starProjection (v i)‖ ^ 2) / 2) : ℝ) : ℂ)
          ∂(stdGaussian E).prod volume := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_prod_exp_neg_sum_sq_mul_norm_sq hk).2
  rw [integral_prod]
  · have h (p : E × (ι → ℝ)) := integral_cexp_sum_inner_pi_stdGaussian (E := fun _ : ι ↦ E)
      fun i ↦ (ℝ ∙ p.1)ᗮ.starProjection (v i)
    simp only [Submodule.inner_starProjection_left_eq_right, h]
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun p ↦ (exp_pos _).le)]
    simp only [Complex.real_smul, Complex.ofReal_mul]
  · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun p ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]

/-- For each `b`, the translation of the `s i` by `⟪b, v i⟫ / ‖b‖²` splits the squared norms of the
`v i + s i • b` between `b` and its orthogonal complement. -/
private lemma integral_exp_neg_sum_norm_add_smul_sq (hk : card ι < finrank ℝ E) (v : ι → E) :
    ∫ s : ι → ℝ, ∫ b, ((exp (-(∑ i, ‖v i + s i • b‖ ^ 2) / 2) : ℝ) : ℂ) ∂stdGaussian E =
      ∫ p : E × (ι → ℝ), ((exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)) *
        exp (-(∑ i, ‖(ℝ ∙ p.1)ᗮ.starProjection (v i)‖ ^ 2) / 2) : ℝ) : ℂ)
          ∂(stdGaussian E).prod volume := by
  set G : E × (ι → ℝ) → ℝ := fun p ↦ exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)) *
    exp (-(∑ i, ‖(ℝ ∙ p.1)ᗮ.starProjection (v i)‖ ^ 2) / 2) with hGdef
  have hG : Integrable G ((stdGaussian E).prod volume) := by
    refine (integrable_prod_exp_neg_sum_sq_mul_norm_sq hk).mul_bdd (c := 1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
    rw [norm_eq_abs, abs_exp, neg_div]
    exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  -- the translation preserves the measure
  set T : E × (ι → ℝ) → E × (ι → ℝ) :=
    fun p ↦ (p.1, fun i ↦ p.2 i + ⟪p.1, v i⟫ / ‖p.1‖ ^ 2) with hT
  have hTm : MeasurePreserving T ((stdGaussian E).prod volume) ((stdGaussian E).prod volume) := by
    refine MeasurePreserving.skew_product (f := id)
      (g := fun b s ↦ s + fun i ↦ ⟪b, v i⟫ / ‖b‖ ^ 2) (MeasurePreserving.id _)
      (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun b ↦ ?_)
    exact map_add_right_eq_self volume _
  have hGT (b : E) (s : ι → ℝ) : exp (-(∑ i, ‖v i + s i • b‖ ^ 2) / 2) = G (T (b, s)) := by
    simp only [hGdef, hT, Submodule.norm_add_smul_sq_eq_norm_sq_starProjection_orthogonal_add b,
      RCLike.ofReal_real_eq_id, id_eq, norm_eq_abs, sq_abs]
    rw [← exp_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    ring
  simp only [hGT]
  rw [← integral_prod_symm (fun p ↦ ((G (T p) : ℝ) : ℂ))
    (hTm.integrable_comp_of_integrable hG).ofReal]
  conv_rhs => rw [← hTm.map_eq]
  rw [integral_map hTm.measurable.aemeasurable
    (by rw [hTm.map_eq]; exact hG.ofReal.aestronglyMeasurable)]

/-- **Independent Gaussian vectors in a random hyperplane.** Suppose that `ι` has fewer elements
than the dimension of `E`. Let `b` and `x i`, `i ∈ ι`, be independent standard Gaussian vectors of
`E`. The law of the family `x` with the density `∫ exp (-‖∑ i, s i • x i‖² / 2) ds` is the law of
the projections of the `x i` on the orthogonal complement of `b`, with the weight
`∫ exp (-(∑ i, s i ^ 2) ‖b‖² / 2) ds` for `b`. The integrals are over `s ∈ ι → ℝ`, and the two
measures are written as images of measures on spaces which contain the variable `s`. -/
theorem map_snd_withDensity_eq_map_starProjection (hk : card ι < finrank ℝ E) :
    (((volume : Measure (ι → ℝ)).prod (Measure.pi fun _ : ι ↦ stdGaussian E)).withDensity
      fun p ↦ ENNReal.ofReal (exp (-(‖∑ i, p.1 i • p.2 i‖ ^ 2 / 2)))).map Prod.snd =
    ((((stdGaussian E).prod (volume : Measure (ι → ℝ))).withDensity
      fun p ↦ ENNReal.ofReal (exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)))).prod
        (Measure.pi fun _ : ι ↦ stdGaussian E)).map
          fun p i ↦ (ℝ ∙ p.1.1)ᗮ.starProjection (p.2 i) := by
  have := isFiniteMeasure_withDensity_ofReal (integrable_prod_exp_neg_norm_sum_smul_sq hk).2
  have := isFiniteMeasure_withDensity_ofReal (integrable_prod_exp_neg_sum_sq_mul_norm_sq hk).2
  refine Measure.ext_of_charFunDual ?_
  ext L
  obtain ⟨v, hv⟩ := L.exists_forall_eq_sum_inner
  have hv' (x : ι → E) : L x = ∑ i, ⟪x i, v i⟫ :=
    (hv x).trans (Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _)
  rw [charFunDual_apply, charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
  simp only [hv']
  rw [integral_cexp_withDensity_exp_neg_norm_sum_smul_sq hk,
    integral_exp_neg_sum_norm_add_smul_sq hk, integral_cexp_withDensity_starProjection hk]

/-- Suppose that `ι` has fewer elements than the dimension `n` of `E`, and let `f ≥ 0` be a
measurable function on `ι → E`. The integral over `s ∈ ι → ℝ` of the mean of
`exp (-‖∑ i, s i • x i‖² / 2) * f x`, for independent standard Gaussian vectors `x i`, is
`∫ (1 + ∑ i, s i ^ 2) ^ (-n / 2) ds` times the mean of `f` at the projections of the `x i` on the
orthogonal complement of an independent standard Gaussian vector `b`. -/
theorem lintegral_exp_mul_eq_mul_lintegral_starProjection (hk : card ι < finrank ℝ E)
    {f : (ι → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s : ι → ℝ, ∫⁻ x, ENNReal.ofReal (exp (-(‖∑ i, s i • x i‖ ^ 2 / 2))) * f x
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) =
      (∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2))) *
        ∫⁻ b, ∫⁻ z, f (fun i ↦ (ℝ ∙ b)ᗮ.starProjection (z i))
          ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ∂stdGaussian E := by
  have h := congrArg (fun ν ↦ ∫⁻ x, f x ∂ν) (map_snd_withDensity_eq_map_starProjection (E := E) hk)
  obtain ⟨g, hg⟩ : ∃ g : E → ℝ≥0∞, ∀ b, ∫⁻ z, f (fun i ↦ (ℝ ∙ b)ᗮ.starProjection (z i))
      ∂Measure.pi (fun _ : ι ↦ stdGaussian E) = g b := ⟨_, fun b ↦ rfl⟩
  have hgm : Measurable g := by
    rw [← funext hg]
    exact Measurable.lintegral_prod_right' (f := fun p : E × (ι → E) ↦
      f fun i ↦ (ℝ ∙ p.1)ᗮ.starProjection (p.2 i)) (hf.comp (by fun_prop))
  simp only at h
  rw [lintegral_map hf measurable_snd, lintegral_map hf (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun p : (ι → ℝ) × (ι → E) ↦ f p.2) (hf.comp measurable_snd),
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop)),
    lintegral_prod (fun p : (E × (ι → ℝ)) × (ι → E) ↦
      f fun i ↦ (ℝ ∙ p.1.1)ᗮ.starProjection (p.2 i))
      (Measurable.aemeasurable (hf.comp (by fun_prop)))] at h
  simp only [hg] at h ⊢
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun p : E × (ι → ℝ) ↦ g p.1) (hgm.comp measurable_fst),
    lintegral_prod_symm _ (Measurable.aemeasurable (by fun_prop))] at h
  simp only [Pi.mul_apply] at h
  rw [h, ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun s ↦ ?_
  refine lintegral_exp_neg_mul_norm_sq_mul_stdGaussian (neg_one_lt_zero.trans_le (by positivity))
    hgm fun r hr b ↦ ?_
  have h1 : (ℝ ∙ r • b) = ℝ ∙ b := Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr.ne') b
  simp only [← hg, h1]

/-! ### The weight is close to its mean -/

/-- The second moment of the weight `exp (-‖∑ i, s i • x i‖² / 2)`. -/
private lemma integral_exp_neg_norm_sum_smul_sq_sq (s : ι → ℝ) :
    ∫ x, exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)) ^ 2 ∂Measure.pi (fun _ : ι ↦ stdGaussian E) =
      (1 + 2 * ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) := by
  have h1 := integral_exp_neg_norm_sum_smul_sq (E := E) (√2 • s)
  have h2 (x : ι → E) :
      exp (-(‖∑ i, (√2 • s) i • x i‖ ^ 2 / 2)) = exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [← Finset.smul_sum, norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt zero_le_two,
      ← exp_natCast_mul]
    push_cast
    ring_nf
  simp only [h2] at h1
  simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt zero_le_two, ← Finset.mul_sum] using h1

/-- The ratio of the second moment of the weight to the square of its mean is at most
`exp (n u² / 2)`. -/
private lemma one_add_two_mul_rpow_le_sq_mul_exp {u n : ℝ} (hu : 0 ≤ u) (hn : 0 ≤ n) :
    (1 + 2 * u) ^ (-n / 2) ≤ ((1 + u) ^ (-n / 2)) ^ 2 * exp (n * u ^ 2 / 2) := by
  have h1 : (1 + u) ^ 2 ≤ (1 + 2 * u) * exp (u ^ 2) := by
    have h2 := add_one_le_exp (u ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 2 * u by linarith), mul_nonneg hu
      (sq_nonneg u)]
  have h2 : ((1 + 2 * u) * exp (u ^ 2)) ^ (-n / 2) ≤ ((1 + u) ^ 2) ^ (-n / 2) :=
    rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul] at h2
  have h3 : ((1 + u) ^ 2) ^ (-n / 2) = ((1 + u) ^ (-n / 2)) ^ 2 := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity),
      ← rpow_mul (by positivity), mul_comm]
  rw [h3] at h2
  calc (1 + 2 * u) ^ (-n / 2)
      = (1 + 2 * u) ^ (-n / 2) * exp (u ^ 2 * (-n / 2)) * exp (n * u ^ 2 / 2) := by
        rw [mul_assoc, ← exp_add, show u ^ 2 * (-n / 2) + n * u ^ 2 / 2 = 0 by ring, exp_zero,
          mul_one]
    _ ≤ _ := by gcongr

/-- A bound of the variance of the weight `exp (-‖∑ i, s i • x i‖² / 2)`, divided by a multiple of
its mean `a`. -/
private lemma lintegral_sub_exp_neg_norm_sum_smul_sq_le (s : ι → ℝ) {η a : ℝ} (hη : 0 < η)
    (ha : a = (1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)) :
    ∫⁻ x, ENNReal.ofReal ((a - exp (-(‖∑ i, s i • x i‖ ^ 2 / 2))) ^ 2 / (4 * η * a))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ≤
      ENNReal.ofReal a *
        ENNReal.ofReal ((exp (finrank ℝ E * (∑ i, s i ^ 2) ^ 2 / 2) - 1) / (4 * η)) := by
  set μ := Measure.pi (fun _ : ι ↦ stdGaussian E)
  set W : (ι → E) → ℝ := fun x ↦ exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)) with hW
  have ha0 : 0 < a := by rw [ha]; positivity
  -- Step 1: the square is integrable
  have hW2 : Integrable (fun x ↦ W x ^ 2) μ := by
    have h (x : ι → E) : W x ^ 2 = exp (-‖∑ i, s i • x i‖ ^ 2) := by
      rw [hW, ← exp_natCast_mul]
      push_cast
      ring_nf
    simpa only [h, div_one] using LMLExplore.integrable_exp_neg_div_of_le (c := 0)
      (L := fun x : ι → E ↦ ‖∑ i, s i • x i‖ ^ 2) (Measurable.aemeasurable (by fun_prop))
      one_pos (ae_of_all _ fun x ↦ by positivity)
  have hsub : Integrable (fun x ↦ a ^ 2 - 2 * a * W x) μ :=
    (integrable_const _).sub ((integrable_exp_neg_norm_sum_smul_sq s).const_mul _)
  have hsq : (fun x ↦ (a - W x) ^ 2) = fun x ↦ a ^ 2 - 2 * a * W x + W x ^ 2 := by ext x; ring
  have hint : Integrable (fun x ↦ (a - W x) ^ 2) μ := by
    rw [hsq]
    exact hsub.add hW2
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
    (ae_of_all _ fun x ↦ by positivity), ← ENNReal.ofReal_mul ha0.le, integral_div]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Step 2: the variance is the difference of the second moment and of `a ^ 2`
  have h1 : ∫ x, (a - W x) ^ 2 ∂μ =
      (1 + 2 * ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) - a ^ 2 := by
    rw [hsq, integral_add hsub hW2, integral_sub (integrable_const _)
      ((integrable_exp_neg_norm_sum_smul_sq s).const_mul _), integral_const_mul,
      integral_exp_neg_norm_sum_smul_sq, integral_exp_neg_norm_sum_smul_sq_sq, ← ha]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have h2 := one_add_two_mul_rpow_le_sq_mul_exp (u := ∑ i, s i ^ 2) (by positivity)
    (Nat.cast_nonneg (finrank ℝ E))
  rw [h1, div_le_iff₀ (by positivity)]
  calc _ ≤ a ^ 2 * exp (finrank ℝ E * (∑ i, s i ^ 2) ^ 2 / 2) - a ^ 2 := by
        rw [ha]
        linarith
    _ = _ := by field_simp

/-- The weight `exp (-‖∑ i, s i • x i‖² / 2)` is close to its mean, in mean square, when
`n (∑ i, s i ^ 2) ^ 2` is small. -/
private lemma mul_lintegral_le_lintegral_exp_mul_add {f : (ι → E) → ℝ≥0∞} (hf : Measurable f)
    (hf1 : ∀ x, f x ≤ 1) (s : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x, f x ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ≤
      ∫⁻ x, ENNReal.ofReal (exp (-(‖∑ i, s i • x i‖ ^ 2 / 2))) * f x
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) +
      ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)) * (ENNReal.ofReal η +
        min 1 (ENNReal.ofReal ((exp (finrank ℝ E * (∑ i, s i ^ 2) ^ 2 / 2) - 1) / (4 * η)))) := by
  set μ := Measure.pi (fun _ : ι ↦ stdGaussian E) with hμ
  set a : ℝ := (1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2) with ha
  have ha0 : 0 < a := by positivity
  set W : (ι → E) → ℝ := fun x ↦ exp (-(‖∑ i, s i • x i‖ ^ 2 / 2))
  have hW0 (x : ι → E) : 0 < W x := exp_pos _
  -- Step 1: if the minimum is `1`, use that `f ≤ 1`
  have hfint : ∫⁻ x, f x ∂μ ≤ 1 := (lintegral_mono hf1).trans_eq (by simp)
  rcases le_total 1
    (ENNReal.ofReal ((exp (finrank ℝ E * (∑ i, s i ^ 2) ^ 2 / 2) - 1) / (4 * η))) with h | h
  · rw [min_eq_left h]
    exact le_add_left (mul_le_mul_right (hfint.trans le_add_self) _)
  rw [min_eq_right h, mul_add, ← add_assoc]
  -- Step 2: `a ≤ W x + a η + (a - W x)² / (4 η a)` for every `x`
  have hpt (x : ι → E) : ENNReal.ofReal a ≤ ENNReal.ofReal (W x) +
      (ENNReal.ofReal a * ENNReal.ofReal η +
        ENNReal.ofReal ((a - W x) ^ 2 / (4 * η * a))) := by
    rw [← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (hW0 x).le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : a * η + (a - W x) ^ 2 / (4 * η * a) - (a - W x) =
        (2 * η * a - (a - W x)) ^ 2 / (4 * η * a) := by
      field_simp
      ring
    have h2 : 0 ≤ (2 * η * a - (a - W x)) ^ 2 / (4 * η * a) := by positivity
    linarith
  -- Step 3: multiply by `f x ≤ 1` and integrate
  calc ENNReal.ofReal a * ∫⁻ x, f x ∂μ = ∫⁻ x, ENNReal.ofReal a * f x ∂μ :=
        (lintegral_const_mul _ hf).symm
    _ ≤ ∫⁻ x, (ENNReal.ofReal (W x) * f x + ENNReal.ofReal a * ENNReal.ofReal η +
          ENNReal.ofReal ((a - W x) ^ 2 / (4 * η * a))) ∂μ := by
        refine lintegral_mono fun x ↦ (mul_le_mul_left (hpt x) (f x)).trans ?_
        rw [add_mul, add_assoc]
        gcongr
        exact mul_le_of_le_one_right' (hf1 x)
    _ ≤ _ := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ measurable_const,
          lintegral_const, hμ, measure_univ, mul_one]
        gcongr
        exact lintegral_sub_exp_neg_norm_sum_smul_sq_le s hη ha

/-! ### The limit in large dimension -/

/-- The weight `(1 + q / n) ^ (-n / 2)` as a power of `(1 + q / n) ^ n`, increasing in `n`. -/
private lemma one_add_div_rpow_neg_div_two {q n : ℝ} (hq : 0 ≤ q) (hn : 0 ≤ n) :
    (1 + q / n) ^ (-n / 2) = ((1 + q / n) ^ n) ^ (-1 / 2 : ℝ) := by
  rw [← rpow_mul (by positivity)]
  ring_nf

/-- The sum of the squares after the change of variables `s = t / √n`. -/
private lemma sum_inv_sqrt_smul_sq (t : ι → ℝ) {n : ℝ} (hn : 0 ≤ n) :
    ∑ i, ((√n)⁻¹ • t) i ^ 2 = (∑ i, t i ^ 2) / n := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, sq_sqrt hn, ← Finset.mul_sum]
  rw [div_eq_inv_mul]

/-- After the change of variables `s = t / √n`, the weights `(1 + ∑ i, s i ^ 2) ^ (-n / 2)` are
dominated by an integrable function, and `n (∑ i, s i ^ 2) ^ 2` tends to `0`. -/
private lemma tendsto_lintegral_rpow_mul_min (ι : Type*) [Fintype ι] (η : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫⁻ t : ι → ℝ,
      ENNReal.ofReal ((1 + (∑ i, t i ^ 2) / n) ^ (-(n : ℝ) / 2)) *
        min 1 (ENNReal.ofReal ((exp (n * ((∑ i, t i ^ 2) / n) ^ 2 / 2) - 1) / (4 * η))))
      atTop (𝓝 0) := by
  set m : ℝ := card ι + 1 with hm
  have hm0 : 0 < m := by positivity
  rw [← lintegral_zero (μ := (volume : Measure (ι → ℝ)))]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun t ↦ ENNReal.ofReal ((1 + (∑ i, t i ^ 2) / m) ^ (-m / 2)))
    (.of_forall fun n ↦ by fun_prop) ?_ ?_ (ae_of_all _ fun t ↦ ?_)
  · -- the domination
    filter_upwards [eventually_ge_atTop (card ι + 1)] with n hn
    refine ae_of_all _ fun t ↦ ?_
    refine (mul_le_of_le_one_right' (min_le_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmn : m ≤ n := by rw [hm]; exact_mod_cast hn
    have hq : 0 ≤ ∑ i, t i ^ 2 := by positivity
    rw [one_add_div_rpow_neg_div_two hq n.cast_nonneg, one_add_div_rpow_neg_div_two hq hm0.le]
    exact rpow_le_rpow_of_nonpos (by positivity)
      (one_add_div_rpow_le_one_add_div_rpow hm0.le hmn (by linarith)) (by norm_num)
  · -- the dominating function is integrable
    have h := (LMLExplore.integrable_rpow_neg_one_add_sum_sq (ι := ι) (r := m)
      (by simp [hm])).comp_smul (inv_ne_zero (sqrt_pos.2 hm0).ne')
    simp only [sum_inv_sqrt_smul_sq _ hm0.le] at h
    exact h.lintegral_lt_top.ne
  · -- the pointwise limit
    set q := ∑ i, t i ^ 2
    have hq : 0 ≤ q := by positivity
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((exp (n * (q / n) ^ 2 / 2) - 1) / (4 * η)))
        atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ ↦ (q ^ 2 / 2) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h3 : Tendsto (fun n : ℕ ↦ (exp (n * (q / n) ^ 2 / 2) - 1) / (4 * η)) atTop
          (𝓝 ((exp 0 - 1) / (4 * η))) := by
        refine (((continuous_exp.tendsto 0).comp (h2.congr' ?_)).sub_const 1).div_const _
        filter_upwards [eventually_gt_atTop 0] with n hn
        field_simp
      simpa using ENNReal.tendsto_ofReal h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n ↦ zero_le)
      fun n ↦ (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)).trans (min_le_right _ _)
    exact rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 n.cast_nonneg) zero_le_two)

/-- For a large exponent `n`, the weight `(1 + ∑ i, s i ^ 2) ^ (-n / 2)` is concentrated on the `s`
such that `n (∑ i, s i ^ 2) ^ 2` is small. -/
private lemma eventually_lintegral_mul_min_le (ι : Type*) [Fintype ι] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(n : ℝ) / 2)) *
          min 1 (ENNReal.ofReal ((exp (n * (∑ i, s i ^ 2) ^ 2 / 2) - 1) / (4 * η))) ≤
        ENNReal.ofReal η *
          ∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(n : ℝ) / 2)) := by
  set B : ℝ≥0∞ := ∫⁻ t : ι → ℝ, ENNReal.ofReal (exp (∑ i, t i ^ 2) ^ (-1 / 2 : ℝ))
  have hB0 : B ≠ 0 := lintegral_ne_zero_of_ae_ne_zero (Measurable.aemeasurable (by fun_prop))
    (ae_of_all _ fun t ↦ (ENNReal.ofReal_pos.2 (by positivity)).ne')
  have hη' : ENNReal.ofReal η * B ≠ 0 := mul_ne_zero (by simpa using hη) hB0
  filter_upwards [(tendsto_lintegral_rpow_mul_min ι η).eventually_lt_const
    (pos_iff_ne_zero.2 hη'), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  -- Step 1: the rescaled weights are at least the Gaussian weight
  have hBn : B ≤ ∫⁻ t : ι → ℝ, ENNReal.ofReal ((1 + (∑ i, t i ^ 2) / n) ^ (-(n : ℝ) / 2)) := by
    refine lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
    have hq : 0 ≤ ∑ i, t i ^ 2 := by positivity
    rw [one_add_div_rpow_neg_div_two hq hn'.le]
    exact rpow_le_rpow_of_nonpos (by positivity)
      (one_add_div_rpow_le_exp hn'.le (by linarith)) (by norm_num)
  have h := hn.le.trans (mul_le_mul_right hBn _)
  -- Step 2: the change of variables `s = t / √n`
  have hr : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 hn').ne'
  simp only [← sum_inv_sqrt_smul_sq _ hn'.le] at h
  rw [Measure.lintegral_comp_smul volume (fun s : ι → ℝ ↦
      ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(n : ℝ) / 2)) *
        min 1 (ENNReal.ofReal ((exp (n * (∑ i, s i ^ 2) ^ 2 / 2) - 1) / (4 * η)))) hr,
    Measure.lintegral_comp_smul volume (fun s : ι → ℝ ↦
      ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(n : ℝ) / 2))) hr, mul_left_comm] at h
  refine (ENNReal.mul_le_mul_iff_right ?_ ENNReal.ofReal_ne_top).1 h
  exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero (pow_ne_zero _ hr)))).ne'

/-- **Gaussian vectors in a random hyperplane, in large dimension**: the law of a finite family of
independent standard Gaussian vectors of the orthogonal complement of a Gaussian vector `b`,
averaged over `b`, is close in total variation to that of independent standard Gaussian vectors of
the space. -/
private lemma exists_forall_lintegral_le_starProjection_singleton (ι : Type*) [Fintype ι]
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ N : ℕ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], N ≤ finrank ℝ E →
      ∀ f : (ι → E) → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
        ∫⁻ x, f x ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ≤
          ∫⁻ b, ∫⁻ z, f (fun i ↦ (ℝ ∙ b)ᗮ.starProjection (z i))
            ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ∂stdGaussian E + ε := by
  obtain ⟨η, hη0, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 2 * ENNReal.ofReal η ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hε'
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ε.toReal / 2, half_pos (ENNReal.toReal_pos hε hε'), ?_⟩
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero,
        ENNReal.ofReal_toReal hε']
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lintegral_mul_min_le ι hη0)
  refine ⟨max N (card ι + 1), fun E _ _ _ _ _ hE f hf hf1 ↦ ?_⟩
  have hk : card ι < finrank ℝ E := (le_max_right N (card ι + 1)).trans hE
  have hN' := hN (finrank ℝ E) ((le_max_left _ _).trans hE)
  set den : ℝ≥0∞ :=
    ∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)) with hden
  have hden0 : den ≠ 0 := lintegral_ne_zero_of_ae_ne_zero (Measurable.aemeasurable (by fun_prop))
    (ae_of_all _ fun s ↦ (ENNReal.ofReal_pos.2 (by positivity)).ne')
  have hdentop : den ≠ ∞ := (lintegral_rpow_neg_natCast_lt_top hk).ne
  refine (ENNReal.mul_le_mul_iff_right hden0 hdentop).1 ?_
  calc den * ∫⁻ x, f x ∂Measure.pi (fun _ : ι ↦ stdGaussian E)
      = ∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)) *
          ∫⁻ x, f x ∂Measure.pi (fun _ : ι ↦ stdGaussian E) :=
        (lintegral_mul_const _ (by fun_prop)).symm
    _ ≤ _ := lintegral_mono fun s ↦ mul_lintegral_le_lintegral_exp_mul_add hf hf1 s hη0
    _ = _ := lintegral_add_right _ (by fun_prop)
    _ = _ := by rw [lintegral_exp_mul_eq_mul_lintegral_starProjection hk hf]
    _ ≤ _ := by
        rw [mul_add]
        refine add_le_add le_rfl ?_
        simp only [mul_add]
        rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop)]
        calc _ ≤ den * ENNReal.ofReal η + ENNReal.ofReal η * den := add_le_add le_rfl hN'
          _ = den * (2 * ENNReal.ofReal η) := by ring
          _ ≤ _ := by gcongr

/-! ### Several vectors -/

/-- The law of Gaussian vectors of a random hyperplane of a subspace `W`, from Gaussian vectors of
the whole space. -/
private lemma lintegral_starProjection_singleton_submodule (W : Submodule ℝ E) {f : (ι → E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ c, ∫⁻ w, f (fun i ↦ (((ℝ ∙ c)ᗮ.starProjection (w i) : W) : E))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian W) ∂stdGaussian W =
      ∫⁻ c, ∫⁻ z, f (fun i ↦ (ℝ ∙ W.starProjection c)ᗮ.starProjection (W.starProjection (z i)))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ∂stdGaussian E := by
  have h2 (c w : W) : (((ℝ ∙ c)ᗮ.starProjection w : W) : E) =
      (ℝ ∙ (c : E))ᗮ.starProjection (w : E) := by
    rw [Submodule.starProjection_orthogonal_singleton,
      Submodule.starProjection_orthogonal_singleton]
    simp
  have h3 (c : W) : ∫⁻ w, f (fun i ↦ (((ℝ ∙ c)ᗮ.starProjection (w i) : W) : E))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian W) =
      ∫⁻ z, f (fun i ↦ (ℝ ∙ (c : E))ᗮ.starProjection (W.starProjection (z i)))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) := by
    have h5 : Measurable fun w : ι → E ↦ f fun i ↦ (ℝ ∙ (c : E))ᗮ.starProjection (w i) :=
      hf.comp (by fun_prop)
    simp only [h2]
    rw [← lintegral_map h5 (g := fun (w : ι → W) i ↦ (w i : E)) (by fun_prop),
      W.map_coe_pi_stdGaussian, lintegral_map h5 (by fun_prop)]
  have h4 : Measurable fun c : W ↦
      ∫⁻ z, f (fun i ↦ (ℝ ∙ (c : E))ᗮ.starProjection (W.starProjection (z i)))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) :=
    Measurable.lintegral_prod_right' (f := fun p : W × (ι → E) ↦
      f fun i ↦ (ℝ ∙ (p.1 : E))ᗮ.starProjection (W.starProjection (p.2 i)))
      (hf.comp (by fun_prop))
  simp only [h3]
  rw [← W.map_orthogonalProjectionOnto_stdGaussian, lintegral_map h4 (by fun_prop)]
  simp only [Submodule.coe_orthogonalProjectionOnto_apply]

/-- **Gaussian vectors in the orthogonal complement of random vectors, in large dimension**: the law
of a finite family of independent standard Gaussian vectors of the orthogonal complement of `M`
independent Gaussian vectors, averaged over these vectors, is close in total variation to that of
independent standard Gaussian vectors of the space. -/
private lemma exists_forall_lintegral_le_starProjection_span_range (ι : Type*) [Fintype ι] (M : ℕ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ N : ℕ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], N ≤ finrank ℝ E →
      ∀ f : (ι → E) → ℝ≥0∞, Measurable f → (∀ x, f x ≤ 1) →
        ∫⁻ x, f x ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ≤
          ∫⁻ b, ∫⁻ z, f (fun i ↦ (Submodule.span ℝ (Set.range b))ᗮ.starProjection (z i))
            ∂Measure.pi (fun _ : ι ↦ stdGaussian E)
              ∂Measure.pi (fun _ : Fin M ↦ stdGaussian E) + ε := by
  induction M generalizing ε with
  | zero =>
    refine ⟨0, fun E _ _ _ _ _ _ f hf hf1 ↦ ?_⟩
    have h1 (b : Fin 0 → E) (z : E) :
        (Submodule.span ℝ (Set.range b))ᗮ.starProjection z = z :=
      Submodule.starProjection_eq_self_iff.2 (by simp [Set.range_eq_empty])
    simp only [h1]
    simp
  | succ M ih =>
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    obtain ⟨N₁, hN₁⟩ := ih hε2
    obtain ⟨N₂, hN₂⟩ := exists_forall_lintegral_le_starProjection_singleton.{u} ι hε2
    refine ⟨max N₁ (N₂ + M), fun E _ _ _ _ _ hE f hf hf1 ↦ ?_⟩
    -- Step 1: add the vector `c` to the family `b`, inside the orthogonal complement of the `b i`
    have hstep (b : Fin M → E) :
        ∫⁻ z, f (fun i ↦ (Submodule.span ℝ (Set.range b))ᗮ.starProjection (z i))
          ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ≤
        ∫⁻ c, ∫⁻ z, f (fun i ↦ (Submodule.span ℝ
            (Set.range (Fin.cons c b : Fin (M + 1) → E)))ᗮ.starProjection (z i))
          ∂Measure.pi (fun _ : ι ↦ stdGaussian E) ∂stdGaussian E + ε / 2 := by
      set W := (Submodule.span ℝ (Set.range b))ᗮ with hW
      have hWdim : N₂ ≤ finrank ℝ W := by
        have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range b))
        have h2 : finrank ℝ (Submodule.span ℝ (Set.range b)) ≤ M :=
          (finrank_range_le_card (R := ℝ) b).trans_eq (by simp)
        have h3 := (le_max_right N₁ (N₂ + M)).trans hE
        rw [← hW] at h1
        lia
      have h1 := hN₂ W hWdim (fun w ↦ f fun i ↦ (w i : E)) (hf.comp (by fun_prop)) fun w ↦ hf1 _
      rw [← lintegral_map hf (g := fun (w : ι → W) i ↦ (w i : E)) (by fun_prop),
        W.map_coe_pi_stdGaussian, lintegral_map hf (by fun_prop),
        lintegral_starProjection_singleton_submodule W hf] at h1
      simpa only [Fin.range_cons, Submodule.starProjection_orthogonal_span_insert] using h1
    -- Step 2: integrate over `b`, and use the induction hypothesis
    have hm : Measurable fun b : Fin (M + 1) → E ↦
        ∫⁻ z, f (fun i ↦ (Submodule.span ℝ (Set.range b))ᗮ.starProjection (z i))
          ∂Measure.pi (fun _ : ι ↦ stdGaussian E) :=
      Measurable.lintegral_prod_right' (f := fun p : (Fin (M + 1) → E) × (ι → E) ↦
        f fun i ↦ (Submodule.span ℝ (Set.range p.1))ᗮ.starProjection (p.2 i))
        (hf.comp (.of_eval fun i ↦
          measurable_fst.starProjection_orthogonal_span_range.clm_apply (by fun_prop)))
    rw [lintegral_pi_fin_succ _ hm.aemeasurable]
    calc _ ≤ _ := hN₁ E ((le_max_left _ _).trans hE) f hf hf1
      _ ≤ _ := add_le_add (lintegral_mono hstep) le_rfl
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          add_assoc, ENNReal.add_halves]

/-- **The projections of Gaussian vectors on the orthogonal complement of random vectors, in large
dimension.** For independent standard Gaussian vectors `b j`, `j ∈ κ`, and `x i`, `i ∈ ι`, of `E`,
the law of the family of the projections of the `x i` on the orthogonal complement of the span of
the `b j` tends in total variation to the law of the `x i`, uniformly over the spaces `E` of large
dimension. -/
theorem exists_forall_etvDist_map_starProjection_orthogonal_span_le (ι κ : Type*) [Fintype ι]
    [Fintype κ] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ N : ℕ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], N ≤ finrank ℝ E →
      etvDist (((Measure.pi fun _ : κ ↦ stdGaussian E).prod
          (Measure.pi fun _ : ι ↦ stdGaussian E)).map
            fun p i ↦ (Submodule.span ℝ (Set.range p.1))ᗮ.starProjection (p.2 i))
        (Measure.pi fun _ : ι ↦ stdGaussian E) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_forall_lintegral_le_starProjection_span_range.{u} ι (card κ)
    (ENNReal.half_pos hε).ne'
  refine ⟨N, fun E _ _ _ _ _ hE ↦ ?_⟩
  have hm : Measurable fun (p : (κ → E) × (ι → E)) i ↦
      (Submodule.span ℝ (Set.range p.1))ᗮ.starProjection (p.2 i) :=
    .of_eval fun i ↦ measurable_fst.starProjection_orthogonal_span_range.clm_apply (by fun_prop)
  have := (Measure.isProbabilityMeasure_map_iff (μ := (Measure.pi fun _ : κ ↦ stdGaussian E).prod
    (Measure.pi fun _ : ι ↦ stdGaussian E)) hm.aemeasurable).2 inferInstance
  rw [etvDist_comm, ← ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top (b := ε)]
  refine (etvDist_le_two_mul_iff (by simp only [measure_univ])).2 fun A hA ↦ ?_
  have h := hN E hE (A.indicator 1) (measurable_one.indicator hA)
    (Set.indicator_le_self' fun _ _ ↦ zero_le_one)
  rw [lintegral_indicator_one hA] at h
  refine h.trans (add_le_add (le_of_eq ?_) le_rfl)
  -- the vectors `b j` are indexed by `κ` instead of `Fin (card κ)`
  have he := measurePreserving_piCongrLeft (fun _ : κ ↦ stdGaussian E) (equivFin κ).symm
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA),
    ← he.lintegral_comp (measurable_measure_prodMk_left (hm hA))]
  refine lintegral_congr fun b ↦ ?_
  have hb : Set.range (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ E) (equivFin κ).symm b) =
      Set.range b := by
    rw [← (equivFin κ).symm.surjective.range_comp]
    simp only [Function.comp_def, MeasurableEquiv.piCongrLeft_apply_apply]
  rw [← lintegral_indicator_one (measurable_prodMk_left (hm hA))]
  classical
  refine lintegral_congr fun z ↦ ?_
  simp only [Set.indicator_apply, Set.mem_preimage, hb, Pi.one_apply]

/-- **Gaussian vectors in the orthogonal complement of random vectors, in large dimension.** Let
`b j`, `j ∈ κ`, be independent standard Gaussian vectors of `E`. The law of independent standard
Gaussian vectors `z i`, `i ∈ ι`, of the orthogonal complement of the span of the `b j`, averaged
over the `b j`, tends in total variation to the law of independent standard Gaussian vectors of `E`,
uniformly over the spaces `E` of large dimension. -/
theorem exists_forall_etvDist_bind_stdGaussian_orthogonal_span_le (ι κ : Type*) [Fintype ι]
    [Fintype κ] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ N : ℕ, ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E], N ≤ finrank ℝ E →
      etvDist ((Measure.pi fun _ : κ ↦ stdGaussian E).bind fun b ↦
          (Measure.pi fun _ : ι ↦ stdGaussian (Submodule.span ℝ (Set.range b))ᗮ).map
            fun (w : ι → (Submodule.span ℝ (Set.range b))ᗮ) i ↦ (w i : E))
        (Measure.pi fun _ : ι ↦ stdGaussian E) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_forall_etvDist_map_starProjection_orthogonal_span_le.{u} ι κ hε
  refine ⟨N, fun E _ _ _ _ _ hE ↦ ?_⟩
  exact (congrArg (etvDist · _) (bind_map_coe_pi_stdGaussian_submodule _
    measurable_id.starProjection_orthogonal_span_range)).trans_le (hN E hE)

end ProbabilityTheory
