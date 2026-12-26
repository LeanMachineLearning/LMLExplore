/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import LMLExplore.Probability.Moments.Variance

/-!
# Regression of a Gaussian vector on a linear form

Let `P` be a Gaussian law on a separable Banach space, and `L` a continuous linear form. The
covariances of `L` with the continuous linear forms are represented by a vector `h`:
`M h = cov[L, M]` for every `M`. For the standard Gaussian law of a Euclidean space and
`L = ⟪a, ·⟫`, this vector is `a`. The regression of `x` on `L x` is `(L x - P[L]) / Var[L] • h`, up
to a constant, and the residual is independent of `L`. This writes `P` as a mixture of Gaussian laws
on the lines of direction `h`.

The variance of `L` can be zero. In this case `h = 0`, and with the convention `x / 0 = 0` the
regression is zero.

## Main statements

* `ProbabilityTheory.apply_eq_variance_of_apply_eq_covariance`: `L h = Var[L]`, for any measure.
* `ProbabilityTheory.IsGaussian.eq_zero_of_variance_eq_zero`: if `Var[L] = 0`, then `h = 0`.
* `ProbabilityTheory.IsGaussian.indepFun_sub_smul`: `L` is independent of the residual
  `x - (L x - P[L]) / Var[L] • h`.
* `ProbabilityTheory.IsGaussian.exists_measurePreserving_add_smul`: `P` is the law of `Y + T • h`,
  for a random vector `Y` on which `L` is constant and an independent real Gaussian variable `T` of
  law `N(0, Var[L]⁻¹)`.

## Implementation notes

The vector `h` is an argument of the statements, and its existence is not proved here. For the
multivariate Gaussian laws, Tau Ceti has a criterion of independence of two linear images,
`TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff`.

Adapted from `EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/StdGaussian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the law is standard and `L` is the scalar
product with a unit vector.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure E} {L : StrongDual ℝ E} {h : E}

/-- Let `h` be the vector such that `M h` is the covariance of the continuous linear forms `L` and
`M` for a measure `P`, for all `M`. Then `L h` is the variance of `L`. -/
lemma apply_eq_variance_of_apply_eq_covariance (hh : ∀ M : StrongDual ℝ E, M h = cov[L, M; P]) :
    L h = Var[L; P] := by
  rw [hh, covariance_self (by fun_prop)]

namespace IsGaussian

variable [IsGaussian P]

/-- Let `h` be the vector such that `M h` is the covariance of the continuous linear forms `L` and
`M` for the Gaussian law `P`, for all `M`. If `L` has variance zero, then `h = 0`. -/
lemma eq_zero_of_variance_eq_zero (hh : ∀ M : StrongDual ℝ E, M h = cov[L, M; P])
    (hL : Var[L; P] = 0) : h = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun M ↦ ?_
  have h1 := sq_covariance_le_variance_mul_variance
    (memLp_dual P L 2 (by simp)) (memLp_dual P M 2 (by simp))
  rw [hL, zero_mul, ← hh] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (h1.antisymm (sq_nonneg _))

variable [CompleteSpace E] [SecondCountableTopology E]

/-- Let `L` be a continuous linear form and `h` the vector such that `M h` is the covariance of `L`
and `M` for the Gaussian law `P`, for all the continuous linear forms `M`. Then `L` is independent
of the residual `x - (L x - P[L]) / Var[L] • h`. -/
theorem indepFun_sub_smul (hh : ∀ M : StrongDual ℝ E, M h = cov[L, M; P]) :
    IndepFun L (fun x ↦ x - ((L x - P[L]) / Var[L; P]) • h) P := by
  set m := P[L]
  set c := Var[L; P]
  have hch (M : StrongDual ℝ E) : c⁻¹ * M h * c = M h := by
    by_cases hc0 : c = 0
    · simp [eq_zero_of_variance_eq_zero hh hc0]
    · field_simp
  -- the pair is a continuous linear map of `x`, by unfolding the operations on these maps
  have hG : HasGaussianLaw (fun x ↦ (L x, x - (c⁻¹ * L x) • h)) P :=
    (hasGaussianLaw_id (μ := P)).map_fun (L.prod (.id ℝ E - (c⁻¹ • L).smulRight h))
  have hcov (a : StrongDual ℝ ℝ) (M : StrongDual ℝ E) :
      cov[a ∘ L, M ∘ fun x ↦ x - (c⁻¹ * L x) • h; P] = 0 := by
    have h1 : a ∘ L = fun x ↦ a 1 * L x := by
      ext x
      simpa [mul_comm] using a.map_smul (L x) 1
    have h2 : (M ∘ fun x ↦ x - (c⁻¹ * L x) • h) = fun x ↦ M x - (c⁻¹ * M h) * L x := by
      ext x
      simp only [Function.comp_apply, map_sub, map_smul, smul_eq_mul]
      ring
    have hL2 := memLp_dual P L 2 (by simp)
    rw [h1, h2, covariance_const_mul_left, covariance_fun_sub_right hL2
      (memLp_dual P M 2 (by simp)) (hL2.const_mul _)]
    rw [covariance_const_mul_right, ← hh, ← hh, apply_eq_variance_of_apply_eq_covariance hh, hch]
    simp
  have h3 := (hG.indepFun_of_covariance_strongDual hcov).comp
    (φ := id) (ψ := fun y ↦ y + (m / c) • h) (by fun_prop) (by fun_prop)
  convert! h3 using 1
  ext x
  simp only [Function.comp_apply]
  module

/-- **Disintegration of a Gaussian law along a direction.** Let `L` be a continuous linear form and
`h` the vector such that `M h` is the covariance of `L` and `M` for the Gaussian law `P`, for all
the continuous linear forms `M`. Then `P` is the law of `Y + T • h` for a centred real Gaussian
variable `T` of variance `Var[L]⁻¹` and an independent random vector `Y` such that `L Y` is almost
surely the mean of `L`. If `Var[L] = 0`, then `T = 0` with the convention `0⁻¹ = 0`. -/
theorem exists_measurePreserving_add_smul (hh : ∀ M : StrongDual ℝ E, M h = cov[L, M; P]) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, L y = P[L]) ∧
      MeasurePreserving (fun p : ℝ × E ↦ p.2 + p.1 • h)
        ((gaussianReal 0 Var[L; P].toNNReal⁻¹).prod ν) P := by
  have hind := indepFun_sub_smul hh
  have hconst : Var[L; P] = 0 → ∀ᵐ x ∂P, L x = P[L] :=
    ae_eq_integral_of_variance_eq_zero (memLp_dual P L 2 (by simp))
  have hLh := apply_eq_variance_of_apply_eq_covariance hh
  have hc : 0 ≤ Var[L; P] := variance_nonneg _ _
  set m := P[L]
  set c := Var[L; P]
  have hlaw : HasLaw (fun x ↦ (L x - m) / c) (gaussianReal 0 c.toNNReal⁻¹) P := by
    have h1 : HasLaw L (gaussianReal m c.toNNReal) P := ⟨by fun_prop, map_eq_gaussianReal L⟩
    convert! gaussianReal_div_const (gaussianReal_sub_const h1 m) c using 2
    · simp
    · ext
      by_cases hc0 : c = 0
      · simp [hc0]
      · simp only [NNReal.coe_inv, NNReal.coe_div, NNReal.coe_mk, Real.coe_toNNReal _ hc]
        field_simp
  refine ⟨P.map fun x ↦ x - ((L x - m) / c) • h,
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance, ?_, by fun_prop, ?_⟩
  · refine (ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))).2 ?_
    by_cases hc0 : c = 0
    · simpa [hc0] using hconst hc0
    · refine ae_of_all _ fun x ↦ ?_
      simp only [map_sub, map_smul, hLh, smul_eq_mul]
      field_simp
      ring
  · have h1 : IndepFun (fun x ↦ (L x - m) / c) (fun x ↦ x - ((L x - m) / c) • h) P :=
      hind.comp (φ := fun t ↦ (t - m) / c) (ψ := id) (by fun_prop) measurable_id
    rw [← hlaw.map_eq, ← (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 h1,
      Measure.map_map (by fun_prop) (by fun_prop)]
    convert! Measure.map_id
    ext x
    simp

end IsGaussian

end ProbabilityTheory
