/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.Analysis.InnerProductSpace.Projection.Orthogonal
import LMLExplore.Probability.Distributions.Gaussian.Density
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.MeasureTheory.Function.SpecialFunctions.Projection
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Projection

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
(`ProbabilityTheory.map_coe_pi_stdGaussian_submodule`), so the proofs work with projections and
measures on the fixed space `ι → E`.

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
      ∫ b, ((∏ i, exp (-(‖v i + s i • b‖ ^ 2 / 2)) : ℝ) : ℂ) ∂stdGaussian E := by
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
        have h2 (x : ι → E) : Complex.exp ((∑ i, ⟪x i, v i⟫ : ℝ) * Complex.I) *
            Complex.exp ((⟪b, ∑ i, s i • x i⟫ : ℝ) * Complex.I) =
              ∏ i, Complex.exp ((⟪x i, v i + s i • b⟫ : ℝ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_sum, ← add_mul, ← Finset.sum_mul]
          congr 2
          rw [← Complex.ofReal_add, ← Complex.ofReal_sum]
          congr 1
          rw [inner_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm b]
        simp only [h2]
        rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
          (f := fun i (y : E) ↦ Complex.exp ((⟪y, v i + s i • b⟫ : ℝ) * Complex.I))]
        simp only [← h1]
        push_cast
        rfl

/-- The weight `exp (-‖∑ i, s i • x i‖² / 2)` has mean `(1 + ∑ i, s i ^ 2) ^ (-n / 2)`, for
independent standard Gaussian vectors `x i` in dimension `n`. -/
theorem lintegral_exp_neg_norm_sum_smul_sq (s : ι → ℝ) :
    ∫⁻ x, ENNReal.ofReal (exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) =
      ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2)) := by
  have h := integral_cexp_mul_exp_neg_norm_sum_smul_sq (0 : ι → E) s
  simp only [Pi.zero_apply, inner_zero_right, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, zero_add] at h
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h
  have h2 (b : E) : ∏ i, exp (-(‖s i • b‖ ^ 2 / 2)) =
      exp (-((∑ i, s i ^ 2) * ‖b‖ ^ 2 / 2)) := by
    rw [← exp_sum]
    congr 1
    simp only [norm_smul, mul_pow, norm_eq_abs, sq_abs]
    rw [Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
  simp only [h2] at h
  rw [← lintegral_exp_neg_mul_norm_sq_stdGaussian (E := E)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (s i)),
    ← ofReal_integral_eq_lintegral_ofReal, ← ofReal_integral_eq_lintegral_ofReal, h]
  · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_eq_abs, abs_exp, exp_le_one_iff]
    have : 0 ≤ (∑ i, s i ^ 2) * ‖x‖ ^ 2 / 2 := by positivity
    linarith
  · exact ae_of_all _ fun x ↦ (exp_pos _).le
  · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_eq_abs, abs_exp, exp_le_one_iff]
    have : 0 ≤ ‖∑ i, s i • x i‖ ^ 2 / 2 := by positivity
    linarith
  · exact ae_of_all _ fun x ↦ (exp_pos _).le

/-- The projection on the orthogonal complement of a vector is measurable in this vector and in the
point. -/
@[fun_prop]
private lemma measurable_starProjection_orthogonal_singleton {α : Type*} [MeasurableSpace α]
    {f g : α → E} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ (ℝ ∙ f a)ᗮ.starProjection (g a) := by
  simp only [Submodule.starProjection_orthogonal_singleton, RCLike.ofReal_real_eq_id, id_eq]
  fun_prop

/-- The squared supremum norm is at most the sum of the squares. -/
private lemma norm_sq_le_sum_sq (s : ι → ℝ) : ‖s‖ ^ 2 ≤ ∑ i, s i ^ 2 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [Subsingleton.elim s 0]
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ ‖s i‖
    have h2 : ‖s‖ ≤ ‖s i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi
    calc ‖s‖ ^ 2 ≤ ‖s i‖ ^ 2 := by gcongr
      _ = s i ^ 2 := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun i ↦ s i ^ 2) (fun i _ ↦ sq_nonneg _)
        (Finset.mem_univ i)

/-- The weight `(b, s) ↦ exp (-(∑ i, s i ^ 2) ‖b‖² / 2)` is integrable when the dimension of the
space is larger than the number of the `s i`. -/
private lemma integrable_exp_neg_sum_sq_mul_norm_sq (hk : card ι < finrank ℝ E) :
    Integrable (fun p : E × (ι → ℝ) ↦ exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)))
      ((stdGaussian E).prod volume) := by
  refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (exp_pos _).le),
    lintegral_prod_symm _ (by fun_prop)]
  simp only [lintegral_exp_neg_mul_norm_sq_stdGaussian (E := E)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
  have h1 := (integrable_rpow_neg_one_add_norm_sq (E := ι → ℝ) (μ := volume)
    (r := finrank ℝ E) (by simpa using hk)).lintegral_lt_top
  refine (lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt h1
  refine rpow_le_rpow_of_nonpos (by positivity) ?_
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
  exact add_le_add le_rfl (norm_sq_le_sum_sq s)

/-- **Independent Gaussian vectors in a random hyperplane**. With weights, the law of `k`
independent standard Gaussian vectors of the orthogonal complement of a Gaussian vector `b` is that
of `k` independent standard Gaussian vectors `x i` of the whole space. The weights are the integrals
over `s` of `exp (-‖∑ i, s i • x i‖² / 2)` and `exp (-(∑ i, s i ^ 2) ‖b‖² / 2)`. The two measures
have the same characteristic function. -/
theorem map_snd_withDensity_eq_map_starProjection (hk : card ι < finrank ℝ E) :
    (((volume : Measure (ι → ℝ)).prod (Measure.pi fun _ : ι ↦ stdGaussian E)).withDensity
      fun p ↦ ENNReal.ofReal (exp (-(‖∑ i, p.1 i • p.2 i‖ ^ 2 / 2)))).map Prod.snd =
    ((((stdGaussian E).prod (volume : Measure (ι → ℝ))).withDensity
      fun p ↦ ENNReal.ofReal (exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)))).prod
        (Measure.pi fun _ : ι ↦ stdGaussian E)).map
          fun p i ↦ (ℝ ∙ p.1.1)ᗮ.starProjection (p.2 i) := by
  classical
  have hK := integrable_exp_neg_sum_sq_mul_norm_sq (E := E) hk
  have hH : Integrable (fun p : (ι → ℝ) × (ι → E) ↦
      exp (-(‖∑ i, p.1 i • p.2 i‖ ^ 2 / 2)))
        (volume.prod (Measure.pi fun _ : ι ↦ stdGaussian E)) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    have h1 := hK.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (exp_pos _).le),
      lintegral_prod_symm _ (by fun_prop)] at h1
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (exp_pos _).le),
      lintegral_prod _ (by fun_prop)]
    simp only [lintegral_exp_neg_norm_sum_smul_sq]
    simpa only [lintegral_exp_neg_mul_norm_sq_stdGaussian (E := E)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] using h1
  have : IsFiniteMeasure (((volume : Measure (ι → ℝ)).prod
      (Measure.pi fun _ : ι ↦ stdGaussian E)).withDensity
        fun p ↦ ENNReal.ofReal (exp (-(‖∑ i, p.1 i • p.2 i‖ ^ 2 / 2)))) :=
    isFiniteMeasure_withDensity_ofReal hH.2
  have : IsFiniteMeasure (((stdGaussian E).prod (volume : Measure (ι → ℝ))).withDensity
      fun p ↦ ENNReal.ofReal (exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)))) :=
    isFiniteMeasure_withDensity_ofReal hK.2
  refine Measure.ext_of_charFunDual ?_
  ext L
  -- the vectors that represent the linear form
  obtain ⟨v, hv⟩ : ∃ v : ι → E, ∀ x, L x = ∑ i, ⟪x i, v i⟫ := by
    refine ⟨fun i ↦ (InnerProductSpace.toDual ℝ E).symm
      (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i)), fun x ↦ ?_⟩
    have h1 (i : ι) : ⟪x i, (InnerProductSpace.toDual ℝ E).symm
        (L.comp (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i))⟫ = L (Pi.single i (x i)) := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
      rfl
    simp only [h1]
    rw [← map_sum, Finset.univ_sum_single]
  rw [charFunDual_apply, charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  simp only [hv]
  -- the left side
  have hleft : ∫ p, Complex.exp ((∑ i, ⟪p.2 i, v i⟫ : ℝ) * Complex.I)
      ∂((volume : Measure (ι → ℝ)).prod (Measure.pi fun _ : ι ↦ stdGaussian E)).withDensity
        (fun p ↦ ENNReal.ofReal (exp (-(‖∑ i, p.1 i • p.2 i‖ ^ 2 / 2)))) =
      ∫ s : ι → ℝ, ∫ b, ((∏ i, exp (-(‖v i + s i • b‖ ^ 2 / 2)) : ℝ) : ℂ) ∂stdGaussian E := by
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integral_prod]
    · refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp only
      rw [← integral_cexp_mul_exp_neg_norm_sum_smul_sq]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only
      rw [ENNReal.toReal_ofReal (exp_pos _).le, Complex.real_smul, mul_comm]
    · refine hH.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
      rw [ENNReal.toReal_ofReal (exp_pos _).le, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
        norm_eq_abs, abs_exp]
  -- the right side
  set K : E × (ι → ℝ) → ℝ := fun p ↦ exp (-((∑ i, p.2 i ^ 2) * ‖p.1‖ ^ 2 / 2)) with hKdef
  set R : E × (ι → ℝ) → ℝ :=
    fun p ↦ ∏ i, exp (-(‖(ℝ ∙ p.1)ᗮ.starProjection (v i)‖ ^ 2 / 2)) with hRdef
  have hRm : Measurable R := by fun_prop
  have hKR : Integrable (fun p ↦ K p * R p) ((stdGaussian E).prod volume) := by
    refine hK.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_exp]
    refine mul_le_of_le_one_right (exp_pos _).le ?_
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (exp_pos _).le)]
    exact Finset.prod_le_one₀ (fun i _ ↦ (exp_pos _).le) fun i _ ↦ exp_le_one_iff.2 (by
      have : 0 ≤ ‖(ℝ ∙ p.1)ᗮ.starProjection (v i)‖ ^ 2 / 2 := by positivity
      linarith)
  have hright : ∫ p, Complex.exp ((∑ i, ⟪(ℝ ∙ p.1.1)ᗮ.starProjection (p.2 i), v i⟫ : ℝ) * Complex.I)
      ∂(((stdGaussian E).prod (volume : Measure (ι → ℝ))).withDensity
        fun p ↦ ENNReal.ofReal (K p)).prod (Measure.pi fun _ : ι ↦ stdGaussian E) =
      ∫ p, ((K p * R p : ℝ) : ℂ) ∂(stdGaussian E).prod volume := by
    rw [integral_prod]
    · have h1 (p : E × (ι → ℝ)) :
          ∫ z, Complex.exp ((∑ i, ⟪(ℝ ∙ p.1)ᗮ.starProjection (z i), v i⟫ : ℝ) * Complex.I)
            ∂Measure.pi (fun _ : ι ↦ stdGaussian E) = ((R p : ℝ) : ℂ) := by
        have h2 (z : ι → E) :
            Complex.exp ((∑ i, ⟪(ℝ ∙ p.1)ᗮ.starProjection (z i), v i⟫ : ℝ) * Complex.I) =
              ∏ i, Complex.exp ((⟪z i, (ℝ ∙ p.1)ᗮ.starProjection (v i)⟫ : ℝ) * Complex.I) := by
          rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
          simp only [Submodule.inner_starProjection_left_eq_right]
        simp only [h2]
        rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun i (y : E) ↦
          Complex.exp ((⟪y, (ℝ ∙ p.1)ᗮ.starProjection (v i)⟫ : ℝ) * Complex.I)), hRdef,
          Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← charFun_apply, charFun_stdGaussian]
        push_cast
        ring_nf
      simp only [h1]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      simp only
      rw [ENNReal.toReal_ofReal (exp_pos _).le, Complex.real_smul, Complex.ofReal_mul]
    · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun p ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
  -- the two sides are equal by a translation of `s`
  set T : E × (ι → ℝ) → E × (ι → ℝ) :=
    fun p ↦ (p.1, fun i ↦ p.2 i + ⟪p.1, v i⟫ / ‖p.1‖ ^ 2) with hT
  have hTm : MeasurePreserving T ((stdGaussian E).prod volume) ((stdGaussian E).prod volume) := by
    refine MeasurePreserving.skew_product (f := id)
      (g := fun b s ↦ s + fun i ↦ ⟪b, v i⟫ / ‖b‖ ^ 2) (MeasurePreserving.id _)
      (by unfold Function.uncurry; fun_prop) (ae_of_all _ fun b ↦ ?_)
    exact map_add_right_eq_self volume _
  have hG (p : E × (ι → ℝ)) :
      ∏ i, exp (-(‖v i + p.2 i • p.1‖ ^ 2 / 2)) = K (T p) * R (T p) := by
    simp only [hKdef, hRdef, hT, Submodule.norm_add_smul_sq_eq p.1, RCLike.ofReal_real_eq_id, id_eq,
      norm_eq_abs, sq_abs]
    rw [← exp_sum, ← exp_sum, ← exp_add]
    congr 1
    simp only [Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div, add_div,
      Finset.sum_add_distrib]
    ring
  have hKR' : Integrable (fun p : E × (ι → ℝ) ↦
      ((∏ i, exp (-(‖v i + p.2 i • p.1‖ ^ 2 / 2)) : ℝ) : ℂ)) ((stdGaussian E).prod volume) := by
    simp only [hG]
    exact (hTm.integrable_comp_of_integrable hKR).ofReal
  rw [hleft, hright, ← integral_prod_symm (fun p : E × (ι → ℝ) ↦
    ((∏ i, exp (-(‖v i + p.2 i • p.1‖ ^ 2 / 2)) : ℝ) : ℂ)) hKR']
  simp only [hG]
  conv_rhs => rw [← hTm.map_eq]
  rw [integral_map hTm.measurable.aemeasurable]
  rw [hTm.map_eq]
  exact hKR.ofReal.aestronglyMeasurable

/-- The identity `ProbabilityTheory.map_snd_withDensity_eq_map_starProjection` for the integral of a
function. As the direction of `b` is independent of its norm, the weight of `b` gives a factor. -/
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
  refine lintegral_exp_neg_mul_norm_sq_mul_stdGaussian (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hgm
    fun r hr b ↦ ?_
  have h1 : (ℝ ∙ r • b) = ℝ ∙ b := Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr.ne') b
  simp only [← hg, h1]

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
  set u : ℝ := ∑ i, s i ^ 2 with hu
  set n : ℝ := (finrank ℝ E : ℝ) with hn
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set a : ℝ := (1 + u) ^ (-n / 2) with ha
  have ha0 : 0 < a := rpow_pos_of_pos (by linarith) _
  set W : (ι → E) → ℝ := fun x ↦ exp (-(‖∑ i, s i • x i‖ ^ 2 / 2)) with hW
  have hWm : Measurable W := by fun_prop
  have hW0 (x : ι → E) : 0 < W x := exp_pos _
  have hW1 (x : ι → E) : W x ≤ 1 := exp_le_one_iff.2 (by
    have : 0 ≤ ‖∑ i, s i • x i‖ ^ 2 / 2 := by positivity
    linarith)
  have hWint : Integrable W μ := Integrable.of_bound (C := 1) hWm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [norm_eq_abs, abs_of_pos (hW0 x)]; exact hW1 x)
  have hW2int : Integrable (fun x ↦ W x ^ 2) μ := Integrable.of_bound (C := 1)
    (hWm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [norm_eq_abs, abs_of_pos (pow_pos (hW0 x) 2)]
      exact pow_le_one₀ (hW0 x).le (hW1 x))
  have hEW : ∫ x, W x ∂μ = a := by
    have h1 := lintegral_exp_neg_norm_sum_smul_sq (E := E) s
    rw [← ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ fun x ↦ (hW0 x).le)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hW0 x).le) ha0.le).1 h1
  have hEW2 : ∫ x, W x ^ 2 ∂μ = (1 + 2 * u) ^ (-n / 2) := by
    have h1 := lintegral_exp_neg_norm_sum_smul_sq (E := E) (√2 • s)
    have h2 (x : ι → E) : exp (-(‖∑ i, (√2 • s) i • x i‖ ^ 2 / 2)) = W x ^ 2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
      rw [← Finset.smul_sum, norm_smul, mul_pow, norm_eq_abs, sq_abs, sq_sqrt zero_le_two, hW,
        ← exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h3 : ∑ i, (√2 • s) i ^ 2 = 2 * u := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt zero_le_two]
      rw [← Finset.mul_sum]
    simp only [h2, h3] at h1
    rw [← ofReal_integral_eq_lintegral_ofReal hW2int (ae_of_all _ fun x ↦ sq_nonneg _)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ sq_nonneg _)
      (by positivity)).1 h1
  -- the relative variance of the weight
  have hvar : (1 + 2 * u) ^ (-n / 2) ≤ a ^ 2 * exp (n * u ^ 2 / 2) := by
    have h1 : (1 + u) ^ 2 ≤ (1 + 2 * u) * exp (u ^ 2) := by
      have h2 := add_one_le_exp (u ^ 2)
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + 2 * u by linarith), mul_nonneg hu0
        (sq_nonneg u)]
    have h2 : ((1 + 2 * u) * exp (u ^ 2)) ^ (-n / 2) ≤ ((1 + u) ^ 2) ^ (-n / 2) :=
      rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
    rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul] at h2
    have h3 : ((1 + u) ^ 2) ^ (-n / 2) = a ^ 2 := by
      rw [ha, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by positivity),
        ← rpow_mul (by positivity), mul_comm]
    rw [h3] at h2
    calc (1 + 2 * u) ^ (-n / 2)
        = (1 + 2 * u) ^ (-n / 2) * exp (u ^ 2 * (-n / 2)) * exp (n * u ^ 2 / 2) := by
          rw [mul_assoc, ← exp_add, show u ^ 2 * (-n / 2) + n * u ^ 2 / 2 = 0 by ring, exp_zero,
            mul_one]
      _ ≤ _ := by gcongr
  have hbound : ∫⁻ x, ENNReal.ofReal ((a - W x) ^ 2 / (4 * η * a)) ∂μ ≤
      ENNReal.ofReal a * ENNReal.ofReal ((exp (n * u ^ 2 / 2) - 1) / (4 * η)) := by
    have hsub : Integrable (fun x ↦ a ^ 2 - 2 * a * W x) μ :=
      (integrable_const _).sub (hWint.const_mul _)
    have hint : Integrable (fun x ↦ (a - W x) ^ 2) μ := by
      have : (fun x ↦ (a - W x) ^ 2) = fun x ↦ a ^ 2 - 2 * a * W x + W x ^ 2 := by ext x; ring
      rw [this]
      exact hsub.add hW2int
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun x ↦ by positivity), ← ENNReal.ofReal_mul ha0.le, integral_div]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ x, (a - W x) ^ 2 ∂μ = (1 + 2 * u) ^ (-n / 2) - a ^ 2 := by
      have : (fun x ↦ (a - W x) ^ 2) = fun x ↦ a ^ 2 - 2 * a * W x + W x ^ 2 := by ext x; ring
      rw [this, integral_add hsub hW2int,
        integral_sub (integrable_const _) (hWint.const_mul _), integral_const_mul, hEW, hEW2]
      simp
      ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : a * ((exp (n * u ^ 2 / 2) - 1) / (4 * η)) * (4 * η * a) =
        a ^ 2 * exp (n * u ^ 2 / 2) - a ^ 2 := by
      field_simp
    rw [h2]
    linarith
  have hfint : ∫⁻ x, f x ∂μ ≤ 1 := (lintegral_mono hf1).trans_eq (by simp)
  rcases le_total 1 (ENNReal.ofReal ((exp (n * u ^ 2 / 2) - 1) / (4 * η))) with h | h
  · rw [min_eq_left h]
    refine le_add_left (mul_le_mul_right (hfint.trans le_add_self) _)
  rw [min_eq_right h, mul_add, ← add_assoc]
  calc ENNReal.ofReal a * ∫⁻ x, f x ∂μ = ∫⁻ x, ENNReal.ofReal a * f x ∂μ :=
        (lintegral_const_mul _ hf).symm
    _ ≤ ∫⁻ x, (ENNReal.ofReal (W x) * f x + ENNReal.ofReal a * ENNReal.ofReal η +
          ENNReal.ofReal ((a - W x) ^ 2 / (4 * η * a))) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        have h1 : a ≤ W x + a * η + (a - W x) ^ 2 / (4 * η * a) := by
          have h2 : a - W x ≤ a * η + (a - W x) ^ 2 / (4 * η * a) := by
            rw [← sub_nonneg]
            have : a * η + (a - W x) ^ 2 / (4 * η * a) - (a - W x) =
                (2 * η * a - (a - W x)) ^ 2 / (4 * η * a) := by
              field_simp
              ring
            rw [this]
            positivity
          linarith
        have h3 : ENNReal.ofReal a ≤ ENNReal.ofReal (W x) + (ENNReal.ofReal a * ENNReal.ofReal η +
            ENNReal.ofReal ((a - W x) ^ 2 / (4 * η * a))) := by
          rw [← ENNReal.ofReal_mul ha0.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (hW0 x).le (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        calc ENNReal.ofReal a * f x ≤ (ENNReal.ofReal (W x) + (ENNReal.ofReal a * ENNReal.ofReal η +
              ENNReal.ofReal ((a - W x) ^ 2 / (4 * η * a)))) * f x := by gcongr
          _ ≤ ENNReal.ofReal (W x) * f x + (ENNReal.ofReal a * ENNReal.ofReal η +
              ENNReal.ofReal ((a - W x) ^ 2 / (4 * η * a))) := by
              rw [add_mul]
              gcongr
              exact mul_le_of_le_one_right' (hf1 x)
          _ = _ := by rw [add_assoc]
    _ ≤ _ := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ measurable_const,
          lintegral_const, hμ, measure_univ, mul_one]
        gcongr

/-! ### The limit in large dimension -/

/-- For a large exponent `n`, the weight `(1 + ∑ i, s i ^ 2) ^ (-n / 2)` is concentrated on the `s`
such that `n (∑ i, s i ^ 2) ^ 2` is small. -/
private lemma eventually_lintegral_mul_min_le (ι : Type*) [Fintype ι] {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(n : ℝ) / 2)) *
          min 1 (ENNReal.ofReal ((exp (n * (∑ i, s i ^ 2) ^ 2 / 2) - 1) / (4 * η))) ≤
        ENNReal.ofReal η *
          ∫⁻ s : ι → ℝ, ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(n : ℝ) / 2)) := by
  -- after the change of variables `s = t / √n`
  have hscale (n : ℕ) (hn : 0 < n) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
      ∫⁻ t : ι → ℝ, φ ((∑ i, t i ^ 2) / n) =
        ENNReal.ofReal |(((√n)⁻¹) ^ finrank ℝ (ι → ℝ))⁻¹| *
          ∫⁻ s : ι → ℝ, φ (∑ i, s i ^ 2) := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hr : (√(n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.2 hn').ne'
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.map_addHaar_smul volume hr,
      lintegral_map (f := fun s : ι → ℝ ↦ φ (∑ i, s i ^ 2)) (hφ.comp (by fun_prop))
        (by fun_prop)]
    refine lintegral_congr fun t ↦ ?_
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, sq_sqrt hn'.le]
    rw [← Finset.mul_sum]
    field_simp
  set q : (ι → ℝ) → ℝ := fun t ↦ ∑ i, t i ^ 2 with hq
  have hq0 (t : ι → ℝ) : 0 ≤ q t := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hqm : Measurable q := by fun_prop
  -- the rescaled weights are at least the Gaussian weight
  set B : ℝ≥0∞ := ∫⁻ t : ι → ℝ, ENNReal.ofReal (exp (-(q t) / 2)) with hB
  have hB0 : B ≠ 0 := by
    rw [← pos_iff_ne_zero, hB, lintegral_pos_iff_support (by fun_prop)]
    have h1 : (Function.support fun t : ι → ℝ ↦ ENNReal.ofReal (exp (-(q t) / 2))) =
        Set.univ := Set.eq_univ_of_forall fun t ↦ by simp [exp_pos]
    rw [h1]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  have hBn (n : ℕ) (hn : 0 < n) :
      B ≤ ∫⁻ t : ι → ℝ, ENNReal.ofReal ((1 + q t / n) ^ (-(n : ℝ) / 2)) := by
    refine lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : 0 < 1 + q t / n := by have := hq0 t; positivity
    rw [rpow_def_of_pos h1]
    refine exp_le_exp.2 ?_
    have h2 : log (1 + q t / n) ≤ q t / n := by linarith [log_le_sub_one_of_pos h1]
    calc -(q t) / 2 = q t / n * (-(n : ℝ) / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonpos_right h2 (by linarith)
  -- dominated convergence
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ t : ι → ℝ,
      ENNReal.ofReal ((1 + q t / n) ^ (-(n : ℝ) / 2)) *
      min 1 (ENNReal.ofReal ((exp (n * (q t / n) ^ 2 / 2) - 1) / (4 * η)))) atTop (𝓝 0) := by
    set m : ℝ := card ι + 1 with hm
    have hm0 : 0 < m := by positivity
    have h0 : ∫⁻ _ : ι → ℝ, (0 : ℝ≥0∞) = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun t ↦ ENNReal.ofReal ((1 + q t / m) ^ (-m / 2)))
      (.of_forall fun n ↦ by fun_prop) ?_ ?_ (ae_of_all _ fun t ↦ ?_)
    · filter_upwards [eventually_ge_atTop (card ι + 1)] with n hn
      refine ae_of_all _ fun t ↦ ?_
      refine (mul_le_of_le_one_right' (min_le_left _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hn' : m ≤ n := by rw [hm]; exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := hm0.trans_le hn'
      have h1 := one_add_mul_self_le_rpow_one_add (s := q t / n) (p := n / m)
        (by have := hq0 t; have : 0 ≤ q t / n := by positivity
            linarith) ((one_le_div hm0).2 hn')
      have h2 : (n : ℝ) / m * (q t / n) = q t / m := by field_simp
      rw [h2] at h1
      have h3 : 0 < 1 + q t / m := by have := hq0 t; positivity
      calc (1 + q t / n) ^ (-(n : ℝ) / 2) = ((1 + q t / n) ^ ((n : ℝ) / m)) ^ (-m / 2) := by
            rw [← rpow_mul (by have := hq0 t; positivity)]
            congr 1
            field_simp
        _ ≤ _ := rpow_le_rpow_of_nonpos h3 h1 (by linarith)
    · have h1 := (integrable_rpow_neg_one_add_norm_sq (E := ι → ℝ) (μ := volume)
        (r := m) (by simp [hm])).const_mul (m ^ (m / 2))
      refine ((lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal ?_).trans_lt h1.lintegral_lt_top).ne
      have h2 : (1 + ‖t‖ ^ 2) / m ≤ 1 + q t / m := by
        rw [add_div]
        have h3 : 1 / m ≤ 1 := (div_le_one hm0).2 (by
          rw [hm]; linarith [Nat.cast_nonneg (α := ℝ) (card ι)])
        have h4 := norm_sq_le_sum_sq t
        gcongr
      calc (1 + q t / m) ^ (-m / 2) ≤ ((1 + ‖t‖ ^ 2) / m) ^ (-m / 2) :=
            rpow_le_rpow_of_nonpos (by positivity) h2 (by linarith)
        _ = _ := by
            rw [div_rpow (by positivity) hm0.le, neg_div, rpow_neg hm0.le, div_inv_eq_mul, mul_comm]
    · have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((exp (n * (q t / n) ^ 2 / 2) - 1) / (4 * η)))
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ ↦ (q t ^ 2 / 2) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat _
        have h3 : Tendsto (fun n : ℕ ↦ (exp (n * (q t / n) ^ 2 / 2) - 1) / (4 * η)) atTop
            (𝓝 ((exp 0 - 1) / (4 * η))) := by
          refine (((continuous_exp.tendsto 0).comp (h2.congr' ?_)).sub_const 1).div_const _
          filter_upwards [eventually_gt_atTop 0] with n hn
          have : (0 : ℝ) < n := Nat.cast_pos.2 hn
          field_simp
        simpa using ENNReal.tendsto_ofReal h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n ↦ zero_le)
        fun n ↦ ?_
      refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)).trans (min_le_right _ _)
      exact rpow_le_one_of_one_le_of_nonpos (by have := hq0 t; have : 0 ≤ q t / n := by positivity
                                                linarith)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg _)) zero_le_two)
  have hη' : ENNReal.ofReal η * B ≠ 0 := mul_ne_zero (by simpa using hη) hB0
  filter_upwards [hlim.eventually_lt_const (pos_iff_ne_zero.2 hη'), eventually_gt_atTop 0]
    with n hn hn0
  have h1 := hscale n hn0 (fun u ↦ ENNReal.ofReal ((1 + u) ^ (-(n : ℝ) / 2)) *
    min 1 (ENNReal.ofReal ((exp (n * u ^ 2 / 2) - 1) / (4 * η)))) (by fun_prop)
  have h2 := hscale n hn0 (fun u ↦ ENNReal.ofReal ((1 + u) ^ (-(n : ℝ) / 2))) (by fun_prop)
  have h3 := hn.le.trans (mul_le_mul_right (hBn n hn0) _)
  rw [h1, h2, mul_left_comm] at h3
  refine (ENNReal.mul_le_mul_iff_right ?_ ENNReal.ofReal_ne_top).1 h3
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, abs_pos]
  positivity

/-- **Gaussian vectors in a random hyperplane, in large dimension**: the law of `k` independent
standard Gaussian vectors of the orthogonal complement of a Gaussian vector `b`, averaged over `b`,
is close in total variation to that of `k` independent standard Gaussian vectors of the space. -/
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
  have hpos (s : ι → ℝ) : 0 < 1 + ∑ i, s i ^ 2 := by positivity
  have hden0 : den ≠ 0 := by
    rw [← pos_iff_ne_zero, hden, lintegral_pos_iff_support (by fun_prop)]
    have h1 : (Function.support fun s : ι → ℝ ↦
        ENNReal.ofReal ((1 + ∑ i, s i ^ 2) ^ (-(finrank ℝ E : ℝ) / 2))) = Set.univ :=
      Set.eq_univ_of_forall fun s ↦ by simpa using rpow_pos_of_pos (hpos s) _
    rw [h1]
    exact Measure.measure_univ_pos.2 (NeZero.ne _)
  have hdentop : den ≠ ∞ := by
    have h1 := (integrable_exp_neg_sum_sq_mul_norm_sq (E := E) hk).2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ (exp_pos _).le),
      lintegral_prod_symm _ (by fun_prop)] at h1
    simp only [lintegral_exp_neg_mul_norm_sq_stdGaussian (E := E)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at h1
    exact h1.ne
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

omit [MeasurableSpace E] [BorelSpace E] in
/-- The projection on the orthogonal complement of the span of `c` and of the `b i`, as a projection
on the orthogonal complement of the span of the `b i`, followed by a projection on the orthogonal
complement of one vector. -/
private lemma starProjection_span_range_cons_orthogonal {M : ℕ} (c : E) (b : Fin M → E) (z : E) :
    (Submodule.span ℝ (Set.range (Fin.cons c b : Fin (M + 1) → E)))ᗮ.starProjection z =
      (ℝ ∙ (Submodule.span ℝ (Set.range b))ᗮ.starProjection c)ᗮ.starProjection
        ((Submodule.span ℝ (Set.range b))ᗮ.starProjection z) := by
  have h : Submodule.span ℝ (Set.range (Fin.cons c b : Fin (M + 1) → E)) =
      Submodule.span ℝ (Set.range b) ⊔ ℝ ∙ c := by
    rw [Fin.range_cons, Submodule.span_insert, sup_comm]
  simp only [h, Submodule.starProjection_orthogonal_sup, Submodule.map_span, Set.image_singleton]
  rfl

private lemma measurable_starProjection_orthogonal_span {α κ : Type*} [MeasurableSpace α] [Finite κ]
    {f : α → κ → E} (hf : Measurable f) :
    Measurable fun a ↦ (Submodule.span ℝ (Set.range (f a)))ᗮ.starProjection := by
  have h := TauCeti.measurable_starProjection_span (𝕜 := ℝ) (v := fun i a ↦ f a i)
    (fun i ↦ (measurable_pi_apply i).comp hf) fun _ ↦ rfl
  simp only [Submodule.starProjection_orthogonal]
  exact measurable_const.sub h

omit [Fintype ι] in
private lemma measurable_clm_apply_pi {α : Type*} [MeasurableSpace α]
    {L : α → E →L[ℝ] E} (hL : Measurable L) :
    Measurable fun (p : α × (ι → E)) i ↦ L p.1 (p.2 i) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h : Measurable fun p : α × (ι → E) ↦ p.2 i := by fun_prop
  exact ContinuousLinearMap.measurable_apply₂.comp ((hL.comp measurable_fst).prodMk h)

/-- Integral with respect to the law of `n + 1` independent variables with the same law, with the
first one integrated first. -/
private lemma lintegral_pi_const_succ_eq_lintegral_lintegral_cons {𝓧 : Type*} [MeasurableSpace 𝓧]
    (μ : Measure 𝓧) [SigmaFinite μ] {n : ℕ} {f : (Fin (n + 1) → 𝓧) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) =
      ∫⁻ y, ∫⁻ a, f (Fin.cons a y) ∂μ ∂Measure.pi (fun _ : Fin n ↦ μ) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
  rw [← h.lintegral_comp hf, lintegral_prod_symm
    (fun p ↦ f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ 𝓧) 0).symm p))
    (hf.comp (by fun_prop)).aemeasurable]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

/-- The law of independent standard Gaussian vectors of a subspace, as vectors of the whole space,
is the law of the projections of independent standard Gaussian vectors. -/
theorem map_coe_pi_stdGaussian_submodule (W : Submodule ℝ E) :
    (Measure.pi fun _ : ι ↦ stdGaussian W).map (fun w i ↦ (w i : E)) =
      (Measure.pi fun _ : ι ↦ stdGaussian E).map fun z i ↦ W.starProjection (z i) := by
  have h1 : MeasurePreserving (fun z : E ↦ W.orthogonalProjectionOnto z) (stdGaussian E)
      (stdGaussian W) := ⟨by fun_prop, W.map_orthogonalProjectionOnto_stdGaussian⟩
  rw [← (measurePreserving_pi (fun _ : ι ↦ stdGaussian E) (fun _ ↦ stdGaussian W)
    fun _ ↦ h1).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private lemma lintegral_pi_stdGaussian_submodule (W : Submodule ℝ E) {f : (ι → E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w, f (fun i ↦ (w i : E)) ∂Measure.pi (fun _ : ι ↦ stdGaussian W) =
      ∫⁻ z, f (fun i ↦ W.starProjection (z i)) ∂Measure.pi (fun _ : ι ↦ stdGaussian E) := by
  have h1 : MeasurePreserving (fun z : E ↦ W.orthogonalProjectionOnto z) (stdGaussian E)
      (stdGaussian W) := ⟨by fun_prop, W.map_orthogonalProjectionOnto_stdGaussian⟩
  have h2 := measurePreserving_pi (fun _ : ι ↦ stdGaussian E) (fun _ ↦ stdGaussian W)
    fun _ ↦ h1
  rw [← h2.lintegral_comp (f := fun w : ι → W ↦ f fun i ↦ (w i : E)) (hf.comp (by fun_prop))]
  rfl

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
    have h5 : Measurable fun w : ι → E ↦ fun i ↦ (ℝ ∙ (c : E))ᗮ.starProjection (w i) := by
      fun_prop
    refine (lintegral_congr fun w ↦ ?_).trans
      (lintegral_pi_stdGaussian_submodule W (hf.comp h5))
    simp only [h2, Function.comp_apply]
  have h6 (i : ι) : Measurable fun p : W × (ι → E) ↦
      (ℝ ∙ (p.1 : E))ᗮ.starProjection (W.starProjection (p.2 i)) :=
    measurable_starProjection_orthogonal_singleton (measurable_subtypeVal.comp measurable_fst)
      (W.starProjection.continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  have h4 : Measurable fun c : W ↦
      ∫⁻ z, f (fun i ↦ (ℝ ∙ (c : E))ᗮ.starProjection (W.starProjection (z i)))
        ∂Measure.pi (fun _ : ι ↦ stdGaussian E) :=
    Measurable.lintegral_prod_right' (f := fun p : W × (ι → E) ↦
      f fun i ↦ (ℝ ∙ (p.1 : E))ᗮ.starProjection (W.starProjection (p.2 i)))
      (hf.comp (Measurable.of_eval fun i ↦ h6 i))
  simp only [h3]
  rw [← W.map_orthogonalProjectionOnto_stdGaussian, lintegral_map h4 (by fun_prop)]
  rfl

/-- **Gaussian vectors in the orthogonal complement of random vectors, in large dimension**: the law
of `k` independent standard Gaussian vectors of the orthogonal complement of `M` independent
Gaussian vectors, averaged over these vectors, is close in total variation to that of `k`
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
      rw [lintegral_pi_stdGaussian_submodule W hf] at h1
      refine h1.trans_eq ?_
      rw [lintegral_starProjection_singleton_submodule W hf]
      simp only [starProjection_span_range_cons_orthogonal, hW]
    have hm : Measurable fun b : Fin (M + 1) → E ↦
        ∫⁻ z, f (fun i ↦ (Submodule.span ℝ (Set.range b))ᗮ.starProjection (z i))
          ∂Measure.pi (fun _ : ι ↦ stdGaussian E) :=
      Measurable.lintegral_prod_right' (f := fun p : (Fin (M + 1) → E) × (ι → E) ↦
        f fun i ↦ (Submodule.span ℝ (Set.range p.1))ᗮ.starProjection (p.2 i))
        (hf.comp (measurable_clm_apply_pi
          (measurable_starProjection_orthogonal_span measurable_id)))
    rw [lintegral_pi_const_succ_eq_lintegral_lintegral_cons _ hm]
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
    measurable_clm_apply_pi (measurable_starProjection_orthogonal_span measurable_id)
  have := (Measure.isProbabilityMeasure_map_iff (μ := (Measure.pi fun _ : κ ↦ stdGaussian E).prod
    (Measure.pi fun _ : ι ↦ stdGaussian E)) hm.aemeasurable).2 inferInstance
  rw [etvDist_comm, ← ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top (b := ε)]
  refine (etvDist_le_two_mul_iff (by simp only [measure_univ])).2 fun A hA ↦ ?_
  have h := hN E hE (A.indicator 1) (measurable_one.indicator hA)
    (Set.indicator_le_self' fun _ _ ↦ zero_le_one)
  rw [lintegral_indicator_one hA] at h
  refine h.trans (add_le_add (le_of_eq ?_) le_rfl)
  -- the vectors `b j` are indexed by `κ` instead of `Fin (card κ)`
  have he := measurePreserving_arrowCongr' (fun _ : Fin (card κ) ↦ stdGaussian E)
    (fun _ : κ ↦ stdGaussian E) (equivFin κ).symm (MeasurableEquiv.refl E)
    fun _ ↦ MeasurePreserving.id _
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA),
    ← he.lintegral_comp (measurable_measure_prodMk_left (hm hA))]
  refine lintegral_congr fun b ↦ ?_
  have hb : Set.range (MeasurableEquiv.arrowCongr' (equivFin κ).symm (MeasurableEquiv.refl E) b) =
      Set.range b := (equivFin κ).surjective.range_comp b
  rw [← lintegral_indicator_one (measurable_prodMk_left (hm hA))]
  classical
  refine lintegral_congr fun z ↦ ?_
  simp only [Set.indicator_apply, Set.mem_preimage, hb, Pi.one_apply]

private lemma bind_map_prodMk_left {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} (μ : Measure α) (ν : Measure β) [SFinite ν] {F : α × β → γ}
    (hF : Measurable F) :
    μ.bind (fun a ↦ ν.map fun b ↦ F (a, b)) = (μ.prod ν).map F := by
  have hF' (a : α) : Measurable fun b ↦ F (a, b) := hF.comp measurable_prodMk_left
  have hκ : Measurable fun a ↦ ν.map fun b ↦ F (a, b) :=
    Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp only [Measure.map_apply (hF' _) hs]
      exact measurable_measure_prodMk_left (hF hs)
  ext s hs
  rw [Measure.bind_apply hs hκ.aemeasurable, Measure.map_apply hF hs, Measure.prod_apply (hF hs)]
  exact lintegral_congr fun a ↦ Measure.map_apply (hF' a) hs

/-- The law of independent standard Gaussian vectors of a random subspace is that of the projections
of independent standard Gaussian vectors of the whole space. -/
theorem bind_map_coe_pi_stdGaussian_submodule {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {V : α → Submodule ℝ E} (hV : Measurable fun a ↦ (V a).starProjection) :
    μ.bind (fun a ↦ (Measure.pi fun _ : ι ↦ stdGaussian (V a)).map
        fun (w : ι → V a) i ↦ (w i : E)) =
      (μ.prod (Measure.pi fun _ : ι ↦ stdGaussian E)).map
        fun p i ↦ (V p.1).starProjection (p.2 i) := by
  rw [funext fun a ↦ map_coe_pi_stdGaussian_submodule (ι := ι) (V a)]
  exact bind_map_prodMk_left μ _ (measurable_clm_apply_pi (ι := ι) hV)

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
    (measurable_starProjection_orthogonal_span measurable_id))).trans_le (hN E hE)

end ProbabilityTheory
