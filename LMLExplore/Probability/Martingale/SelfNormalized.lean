/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.InnerProductSpace.DesignOperator
public import LMLExplore.Analysis.Matrix.DesignMatrix
public import LMLExplore.Analysis.SpecialFunctions.Gaussian.QuadraticForm
public import LMLExplore.Probability.Martingale.Mixture
public import LMLExplore.Probability.Martingale.SubGaussian
public import LMLExplore.Probability.Martingale.Ville.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The self-normalized bound for vector-valued martingales

Let `𝓕` be a filtration on a standard Borel space, `x` a sequence of features in a
finite-dimensional real inner product space `E` with `x t` `𝓕 t`-measurable (predictable), and
`η` a real noise with `η t` `𝓕 (t + 1)`-measurable and conditionally `σ²`-sub-Gaussian given
`𝓕 t`. Let `S_t = ∑_{s < t} η s • x s` and, for a regularizer `V₀`,
`V_t = designOp V₀ x t = V₀ + ∑_{s < t} x s ⊗ x s`.

* For every `θ : E`, `exp (⟪θ, S_t⟫ - σ² ‖θ‖²_{V_t(0)} / 2)` is a supermartingale
  [LS, Lemma 20.2], and so is `exp (⟪θ, S_t⟫ - σ² ⟪θ, V_t θ⟫ / 2)`.
* For a positive definite `V₀`, the mixture of the latter over the Lebesgue measure of `E` is a
  supermartingale (the method of mixtures, [LS, Lemma 20.3]). Up to a constant factor, it is the
  mixture of the supermartingales of [LS, Lemma 20.2] over the centered Gaussian measure with
  covariance `(σ² V₀)⁻¹`. A Gaussian integral computes it:
  `√((2π / σ²) ^ d / det V_t) * exp (‖S_t‖²_{V_t⁻¹} / (2σ²))`.
* Ville's inequality then gives **the self-normalized bound** [AYPS, Theorem 1]: with probability
  at least `1 - δ`, for all `t`, `‖S_t‖²_{V_t⁻¹} < 2σ² log (1 / δ) + σ² log (det V_t / det V₀)`.
  The ridge regularizer `V₀ = λ • 1`, with `det V₀ = λ ^ d`, gives [LS, Theorem 20.4].

## Main statements

* `LMLExplore.supermartingale_exp_inner_sum_smul_sub`: [LS, Lemma 20.2], with `σ²`.
* `LMLExplore.supermartingale_integral_exp_inner_sum_smul_sub_designOp`: the mixture is a
  supermartingale.
* `LMLExplore.measure_exists_inner_ringInverse_designOp_ge_le`: the self-normalized bound for a
  positive definite regularizer `V₀` [AYPS, Theorem 1], as an upper bound on the probability of
  the bad event, and `LMLExplore.le_measureReal_forall_inner_ringInverse_designOp_lt` the same,
  as a lower bound on the probability of the good event.
* `LMLExplore.measure_exists_inner_ringInverse_designOp_smul_one_ge_le`,
  `LMLExplore.le_measureReal_forall_inner_ringInverse_designOp_smul_one_lt`: the case of the ridge
  regularizer `λ • 1` [LS, Theorem 20.4].
* `LMLExplore.measure_exists_dotProduct_inv_designMatrix_mulVec_ge_le`,
  `LMLExplore.le_measureReal_forall_dotProduct_inv_designMatrix_mulVec_lt` and their ridge cases
  `…_smul_one_…`: the same bounds for features `y t : ι → ℝ` and the design matrices
  `LMLExplore.designMatrix W₀ y t`, with `S_t ⬝ᵥ V_t⁻¹ S_t` and the matrix determinant, through
  the action of matrices on `EuclideanSpace ℝ ι`.

## Implementation notes

The structure of the proof (method of mixtures, then Ville's inequality) follows the matrix
version `LMLPapers/LeanMachineLearning/SelfNormalized.lean` in the LMLPapers project
(Rémy Degenne, <https://github.com/LeanMachineLearning/LMLPapers>). The statements for operators
on an inner product space, the eigenbasis Gaussian integral computing the mixture and the `σ²`
scaling are new here.

## References

* [AYPS] Y. Abbasi-Yadkori, D. Pál and Cs. Szepesvári, *Improved algorithms for linear stochastic
  bandits*, NeurIPS 2011, Theorem 1.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Lemmas 20.2, 20.3 and Theorem 20.4.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real Module
open scoped ENNReal NNReal InnerProductSpace

namespace LMLExplore

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {𝓕 : Filtration ℕ mΩ} {x : ℕ → Ω → E} {η : ℕ → Ω → ℝ} {σ2 : ℝ≥0} {V₀ : E →L[ℝ] E}

section SecondCountable

variable [SecondCountableTopology E]

/-- **Exponential supermartingale of a vector-valued sum** [LS, Lemma 20.2]: for predictable
features `x` and a conditionally `σ²`-sub-Gaussian noise `η`, for every `θ`,
`t ↦ exp (⟪θ, ∑_{s < t} η s • x s⟫ - σ² (∑_{s < t} ⟪θ, x s⟫²) / 2)` is a supermartingale. -/
theorem supermartingale_exp_inner_sum_smul_sub [IsFiniteMeasure P]
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (θ : E) :
    Supermartingale (fun t ω ↦ exp (⟪θ, ∑ s ∈ range t, η s ω • x s ω⟫_ℝ -
      σ2 * (∑ s ∈ range t, ⟪θ, x s ω⟫_ℝ ^ 2) / 2)) 𝓕 P := by
  have h := supermartingale_exp_sum_mul_of_hasCondSubgaussianMGF
    (w := fun t ω ↦ ⟪θ, x t ω⟫_ℝ) hη hsub (fun t ↦ measurable_const.inner (hx t)) 1
  have heq : (fun t ω ↦ exp (⟪θ, ∑ s ∈ range t, η s ω • x s ω⟫_ℝ -
      σ2 * (∑ s ∈ range t, ⟪θ, x s ω⟫_ℝ ^ 2) / 2)) = fun t ω ↦
      exp (1 * ∑ k ∈ range t, ⟪θ, x k ω⟫_ℝ * η k ω - σ2 * 1 ^ 2 *
        (∑ k ∈ range t, ⟪θ, x k ω⟫_ℝ ^ 2) / 2) := by
    funext t ω
    simp [inner_sum, inner_smul_right, mul_comm]
  rw [heq]
  exact h

/-- For every regularizer `V₀` and every `θ`, `t ↦ exp (⟪θ, S_t⟫ - σ² ⟪θ, V_t θ⟫ / 2)` is a
supermartingale, where `S_t = ∑_{s < t} η s • x s` and `V_t = designOp V₀ x t`: it is the
supermartingale of `supermartingale_exp_inner_sum_smul_sub` times the constant
`exp (-σ² ⟪θ, V₀ θ⟫ / 2)`. -/
theorem supermartingale_exp_inner_sum_smul_sub_designOp [IsFiniteMeasure P]
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (V₀ : E →L[ℝ] E) (θ : E) :
    Supermartingale (fun t ω ↦ exp (⟪θ, ∑ s ∈ range t, η s ω • x s ω⟫_ℝ -
      σ2 * ⟪θ, designOp V₀ (fun s ↦ x s ω) t θ⟫_ℝ / 2)) 𝓕 P := by
  have h := (supermartingale_exp_inner_sum_smul_sub hx hη hsub θ).smul_nonneg
    (exp_pos (-(σ2 * ⟪θ, V₀ θ⟫_ℝ / 2))).le
  have heq : (fun t ω ↦ exp (⟪θ, ∑ s ∈ range t, η s ω • x s ω⟫_ℝ -
      σ2 * ⟪θ, designOp V₀ (fun s ↦ x s ω) t θ⟫_ℝ / 2)) =
      exp (-(σ2 * ⟪θ, V₀ θ⟫_ℝ / 2)) • fun t ω ↦ exp (⟪θ, ∑ s ∈ range t, η s ω • x s ω⟫_ℝ -
        σ2 * (∑ s ∈ range t, ⟪θ, x s ω⟫_ℝ ^ 2) / 2) := by
    funext t ω
    simp only [Pi.smul_apply, smul_eq_mul, ← exp_add, inner_designOp_apply_self,
      real_inner_comm θ]
    congr 1
    ring
  rw [heq]
  exact h

end SecondCountable

variable [FiniteDimensional ℝ E]

/-- **Method of mixtures** [LS, Lemma 20.3]: for a positive definite regularizer `V₀` and
`σ² ≠ 0`, the mixture over the Lebesgue measure of `E` of the supermartingales
`exp (⟪θ, S_t⟫ - σ² ⟪θ, V_t θ⟫ / 2)` is a supermartingale. -/
theorem supermartingale_integral_exp_inner_sum_smul_sub_designOp [IsFiniteMeasure P]
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) :
    Supermartingale (fun t ω ↦ ∫ θ : E, exp (⟪θ, ∑ s ∈ range t, η s ω • x s ω⟫_ℝ -
      σ2 * ⟪θ, designOp V₀ (fun s ↦ x s ω) t θ⟫_ℝ / 2)) 𝓕 P := by
  have hσpos : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  refine supermartingale_integral_of_integrable
    (fun θ ↦ supermartingale_exp_inner_sum_smul_sub_designOp hx hη hsub V₀ θ)
    (fun _ _ _ ↦ (exp_pos _).le) (fun t ↦ ?_) ?_
  · -- joint measurability in `(θ, ω)`, for the σ-algebra `𝓕 t` on `Ω`
    let : MeasurableSpace Ω := 𝓕 t
    have hxs : ∀ s ∈ range t, Measurable (x s) := fun s hs ↦
      (hx s).mono (𝓕.mono (mem_range.1 hs).le) le_rfl
    have hηs : ∀ s ∈ range t, Measurable (η s) := fun s hs ↦
      (hη s).mono (𝓕.mono (mem_range.1 hs)) le_rfl
    have hS : Measurable fun p : E × Ω ↦ ∑ s ∈ range t, η s p.2 • x s p.2 :=
      Finset.measurable_fun_sum _ fun s hs ↦ by have := hxs s hs; have := hηs s hs; fun_prop
    have hQ : Measurable fun p : E × Ω ↦ ∑ s ∈ range t, ⟪x s p.2, p.1⟫_ℝ ^ 2 :=
      Finset.measurable_fun_sum _ fun s hs ↦ by have := hxs s hs; fun_prop
    simp only [inner_designOp_apply_self]
    fun_prop
  · -- integrability of the initial expectations, a Gaussian integral
    refine ((integrable_exp_inner_sub_inner_apply hV₀ hV₀u hσpos 0).const_mul
      (P.real Set.univ)).congr (ae_of_all _ fun θ ↦ ?_)
    simp

/-- **The self-normalized bound** [AYPS, Theorem 1]: for predictable features `x`, a
conditionally `σ²`-sub-Gaussian noise `η` with `σ² ≠ 0`, a positive definite regularizer `V₀`
and `δ > 0`, the probability that for some `t`,
`2σ² log (1 / δ) + σ² log (det V_t / det V₀) ≤ ‖S_t‖²_{V_t⁻¹}` is at most `δ`, where
`S_t = ∑_{s < t} η s • x s` and `V_t = designOp V₀ x t`. -/
theorem measure_exists_inner_ringInverse_designOp_ge_le [IsProbabilityMeasure P]
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ t, 2 * σ2 * log (1 / δ) +
        σ2 * log (LinearMap.det (designOp V₀ (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
          LinearMap.det (V₀ : E →ₗ[ℝ] E)) ≤
      ⟪∑ s ∈ range t, η s ω • x s ω,
        Ring.inverse (designOp V₀ (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ} ≤
      ENNReal.ofReal δ := by
  have hσpos : (0 : ℝ) < σ2 := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hσ)
  set d := finrank ℝ E
  set D₀ := LinearMap.det (V₀ : E →ₗ[ℝ] E)
  have hD₀ : 0 < D₀ := by
    simpa only [designOp_zero] using det_designOp_pos hV₀ hV₀u (fun _ ↦ (0 : E)) 0
  have hKd : 0 < (2 * π / σ2) ^ d := by positivity
  -- the mixture in closed form
  have hclosed (t : ℕ) (ω : Ω) : ∫ θ : E, exp (⟪θ, ∑ s ∈ range t, η s ω • x s ω⟫_ℝ -
      σ2 * ⟪θ, designOp V₀ (fun s ↦ x s ω) t θ⟫_ℝ / 2) =
      √((2 * π / σ2) ^ d / LinearMap.det (designOp V₀ (fun s ↦ x s ω) t : E →ₗ[ℝ] E)) *
        exp (⟪∑ s ∈ range t, η s ω • x s ω, Ring.inverse (designOp V₀ (fun s ↦ x s ω) t)
          (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ / (2 * σ2)) :=
    integral_exp_inner_sub_inner_apply (isPositive_designOp hV₀ _ t)
      (isUnit_designOp hV₀ hV₀u _ t) hσpos _
  have hM0 (ω : Ω) : ∫ θ : E, exp (⟪θ, ∑ s ∈ range 0, η s ω • x s ω⟫_ℝ -
      σ2 * ⟪θ, designOp V₀ (fun s ↦ x s ω) 0 θ⟫_ℝ / 2) = √((2 * π / σ2) ^ d / D₀) := by
    rw [hclosed, designOp_zero]
    simp [D₀]
  have hK : 0 < √((2 * π / σ2) ^ d / D₀) := Real.sqrt_pos.2 (div_pos hKd hD₀)
  have hville := (supermartingale_integral_exp_inner_sum_smul_sub_designOp hx hη hsub hσ
    hV₀ hV₀u).measure_exists_le_le
    (fun t ↦ ae_of_all _ fun ω ↦ integral_nonneg fun θ ↦ (exp_pos _).le) (div_pos hK hδ)
  simp only [hM0, integral_const, probReal_univ, one_smul] at hville
  rw [div_div_cancel₀ hK.ne'] at hville
  refine (measure_mono fun ω hω ↦ ?_).trans hville
  obtain ⟨t, ht⟩ := hω
  refine ⟨t, ?_⟩
  rw [hclosed]
  set D := LinearMap.det (designOp V₀ (fun s ↦ x s ω) t : E →ₗ[ℝ] E)
  set Q := ⟪∑ s ∈ range t, η s ω • x s ω,
    Ring.inverse (designOp V₀ (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ
  have hD : 0 < D := det_designOp_pos hV₀ hV₀u _ t
  have hlog : log (1 / δ) + log (D / D₀) / 2 ≤ Q / (2 * σ2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsqrt : √(D / D₀) = exp (log (D / D₀) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hD hD₀)]
    ring_nf
  have hmul : (2 * π / σ2) ^ d / D * (D / D₀) = (2 * π / σ2) ^ d / D₀ := by
    field_simp
  calc √((2 * π / σ2) ^ d / D₀) / δ
      = √((2 * π / σ2) ^ d / D) * (1 / δ * √(D / D₀)) := by
        rw [mul_left_comm, ← Real.sqrt_mul (div_nonneg hKd.le hD.le), hmul, one_div_mul_eq_div]
    _ ≤ √((2 * π / σ2) ^ d / D) * exp (Q / (2 * σ2)) := by
        gcongr
        rw [hsqrt, ← exp_log (one_div_pos.2 hδ), ← exp_add]
        exact exp_le_exp.2 hlog

/-- **The self-normalized bound** [AYPS, Theorem 1], good-event form: under the assumptions of
`measure_exists_inner_ringInverse_designOp_ge_le`, with probability at least `1 - δ`, for all `t`,
`‖S_t‖²_{V_t⁻¹} < 2σ² log (1 / δ) + σ² log (det V_t / det V₀)`. -/
theorem le_measureReal_forall_inner_ringInverse_designOp_lt [IsProbabilityMeasure P]
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    (hV₀ : V₀.IsPositive) (hV₀u : IsUnit V₀) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t, ⟪∑ s ∈ range t, η s ω • x s ω,
        Ring.inverse (designOp V₀ (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ <
      2 * σ2 * log (1 / δ) + σ2 * log (LinearMap.det (designOp V₀ (fun s ↦ x s ω) t :
        E →ₗ[ℝ] E) / LinearMap.det (V₀ : E →ₗ[ℝ] E))} := by
  set G := {ω | ∀ t, ⟪∑ s ∈ range t, η s ω • x s ω,
      Ring.inverse (designOp V₀ (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ <
    2 * σ2 * log (1 / δ) + σ2 * log (LinearMap.det (designOp V₀ (fun s ↦ x s ω) t :
      E →ₗ[ℝ] E) / LinearMap.det (V₀ : E →ₗ[ℝ] E))}
  have hbad : P.real Gᶜ ≤ δ := by
    refine ENNReal.toReal_le_of_le_ofReal hδ.le ((measure_mono fun ω hω ↦ ?_).trans
      (measure_exists_inner_ringInverse_designOp_ge_le hx hη hsub hσ hV₀ hV₀u hδ))
    simpa [G] using hω
  have h1 : P.real Set.univ ≤ P.real G + P.real Gᶜ := by
    rw [← Set.union_compl_self G]
    exact measureReal_union_le _ _
  rw [probReal_univ] at h1
  linarith

/-- **The self-normalized bound** with the ridge regularizer [LS, Theorem 20.4]: for predictable
features `x`, a conditionally `σ²`-sub-Gaussian noise `η` with `σ² ≠ 0`, `λ > 0` and `δ > 0`, the
probability that for some `t`, `2σ² log (1 / δ) + σ² log (det V_t / λ ^ d) ≤ ‖S_t‖²_{V_t⁻¹}` is at
most `δ`, where `S_t = ∑_{s < t} η s • x s` and `V_t = designOp (λ • 1) x t`. -/
theorem measure_exists_inner_ringInverse_designOp_smul_one_ge_le [IsProbabilityMeasure P]
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | ∃ t, 2 * σ2 * log (1 / δ) +
        σ2 * log (LinearMap.det (designOp (lam • 1) (fun s ↦ x s ω) t : E →ₗ[ℝ] E) /
          lam ^ finrank ℝ E) ≤
      ⟪∑ s ∈ range t, η s ω • x s ω,
        Ring.inverse (designOp (lam • 1) (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ} ≤
      ENNReal.ofReal δ := by
  simpa only [ContinuousLinearMap.det_smul_one] using
    measure_exists_inner_ringInverse_designOp_ge_le hx hη hsub hσ
      (ContinuousLinearMap.isPositive_smul_one hlam.le)
      (ContinuousLinearMap.isUnit_smul_one hlam.ne') hδ

/-- **The self-normalized bound** with the ridge regularizer [LS, Theorem 20.4], good-event form:
under the assumptions of `measure_exists_inner_ringInverse_designOp_smul_one_ge_le`, with
probability at least `1 - δ`, for all `t`,
`‖S_t‖²_{V_t⁻¹} < 2σ² log (1 / δ) + σ² log (det V_t / λ ^ d)`. -/
theorem le_measureReal_forall_inner_ringInverse_designOp_smul_one_lt [IsProbabilityMeasure P]
    (hx : ∀ t, Measurable[𝓕 t] (x t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t, ⟪∑ s ∈ range t, η s ω • x s ω,
        Ring.inverse (designOp (lam • 1) (fun s ↦ x s ω) t) (∑ s ∈ range t, η s ω • x s ω)⟫_ℝ <
      2 * σ2 * log (1 / δ) + σ2 * log (LinearMap.det (designOp (lam • 1) (fun s ↦ x s ω) t :
        E →ₗ[ℝ] E) / lam ^ finrank ℝ E)} := by
  simpa only [ContinuousLinearMap.det_smul_one] using
    le_measureReal_forall_inner_ringInverse_designOp_lt hx hη hsub hσ
      (ContinuousLinearMap.isPositive_smul_one hlam.le)
      (ContinuousLinearMap.isUnit_smul_one hlam.ne') hδ

section Matrix

open Matrix WithLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ℕ → Ω → ι → ℝ} {W₀ : Matrix ι ι ℝ}

/-- **The self-normalized bound** for matrices [AYPS, Theorem 1]: for predictable features
`y t : ι → ℝ`, a conditionally `σ²`-sub-Gaussian noise `η` with `σ² ≠ 0`, a positive definite
regularizer `W₀` and `δ > 0`, the probability that for some `t`,
`2σ² log (1 / δ) + σ² log (det V_t / det W₀) ≤ S_t ⬝ᵥ V_t⁻¹ S_t` is at most `δ`, where
`S_t = ∑_{s < t} η s • y s` and `V_t = designMatrix W₀ y t`. -/
theorem measure_exists_dotProduct_inv_designMatrix_mulVec_ge_le [IsProbabilityMeasure P]
    (hy : ∀ t, Measurable[𝓕 t] (y t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    (hW₀ : W₀.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    P {ω | ∃ t, 2 * σ2 * log (1 / δ) +
        σ2 * log ((designMatrix W₀ (fun s ↦ y s ω) t).det / W₀.det) ≤
      (∑ s ∈ range t, η s ω • y s ω) ⬝ᵥ
        (designMatrix W₀ (fun s ↦ y s ω) t)⁻¹ *ᵥ ∑ s ∈ range t, η s ω • y s ω} ≤
      ENNReal.ofReal δ := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_inner_ringInverse_designOp_ge_le (x := fun s ω ↦ toLp 2 (y s ω))
      (fun t ↦ (measurable_toLp 2 _).comp (hy t)) hη hsub hσ
      hW₀.isPositive_toEuclideanCLM hW₀.isUnit_toEuclideanCLM hδ)
  obtain ⟨t, ht⟩ := hω
  refine ⟨t, ?_⟩
  simp_rw [← toEuclideanCLM_designMatrix, det_toEuclideanCLM, ← toLp_smul, ← toLp_sum,
    inner_ringInverse_toEuclideanCLM]
  exact ht

/-- **The self-normalized bound** for matrices [AYPS, Theorem 1], good-event form: under the
assumptions of `measure_exists_dotProduct_inv_designMatrix_mulVec_ge_le`, with probability at
least `1 - δ`, for all `t`, `S_t ⬝ᵥ V_t⁻¹ S_t < 2σ² log (1 / δ) + σ² log (det V_t / det W₀)`. -/
theorem le_measureReal_forall_dotProduct_inv_designMatrix_mulVec_lt [IsProbabilityMeasure P]
    (hy : ∀ t, Measurable[𝓕 t] (y t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    (hW₀ : W₀.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t, (∑ s ∈ range t, η s ω • y s ω) ⬝ᵥ
        (designMatrix W₀ (fun s ↦ y s ω) t)⁻¹ *ᵥ ∑ s ∈ range t, η s ω • y s ω <
      2 * σ2 * log (1 / δ) + σ2 * log ((designMatrix W₀ (fun s ↦ y s ω) t).det / W₀.det)} := by
  refine (le_measureReal_forall_inner_ringInverse_designOp_lt (x := fun s ω ↦ toLp 2 (y s ω))
      (fun t ↦ (measurable_toLp 2 _).comp (hy t)) hη hsub hσ
      hW₀.isPositive_toEuclideanCLM hW₀.isUnit_toEuclideanCLM hδ).trans_eq ?_
  congr 1
  ext ω
  simp_rw [Set.mem_ofPred_eq, ← toEuclideanCLM_designMatrix, det_toEuclideanCLM, ← toLp_smul,
    ← toLp_sum, inner_ringInverse_toEuclideanCLM]

/-- **The self-normalized bound** for matrices with the ridge regularizer [LS, Theorem 20.4]: for
predictable features `y t : ι → ℝ`, a conditionally `σ²`-sub-Gaussian noise `η` with `σ² ≠ 0`,
`λ > 0` and `δ > 0`, the probability that for some `t`,
`2σ² log (1 / δ) + σ² log (det V_t / λ ^ d) ≤ S_t ⬝ᵥ V_t⁻¹ S_t` is at most `δ`, where
`S_t = ∑_{s < t} η s • y s`, `V_t = designMatrix (λ • 1) y t` and `d = Fintype.card ι`. -/
theorem measure_exists_dotProduct_inv_designMatrix_smul_one_mulVec_ge_le [IsProbabilityMeasure P]
    (hy : ∀ t, Measurable[𝓕 t] (y t)) (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    P {ω | ∃ t, 2 * σ2 * log (1 / δ) +
        σ2 * log ((designMatrix (lam • 1) (fun s ↦ y s ω) t).det / lam ^ Fintype.card ι) ≤
      (∑ s ∈ range t, η s ω • y s ω) ⬝ᵥ
        (designMatrix (lam • 1) (fun s ↦ y s ω) t)⁻¹ *ᵥ ∑ s ∈ range t, η s ω • y s ω} ≤
      ENNReal.ofReal δ := by
  simpa only [det_smul, det_one, mul_one] using
    measure_exists_dotProduct_inv_designMatrix_mulVec_ge_le hy hη hsub hσ
      (PosDef.one.smul hlam) hδ

/-- **The self-normalized bound** for matrices with the ridge regularizer [LS, Theorem 20.4],
good-event form: under the assumptions of
`measure_exists_dotProduct_inv_designMatrix_smul_one_mulVec_ge_le`, with probability at least
`1 - δ`, for all `t`, `S_t ⬝ᵥ V_t⁻¹ S_t < 2σ² log (1 / δ) + σ² log (det V_t / λ ^ d)`. -/
theorem le_measureReal_forall_dotProduct_inv_designMatrix_smul_one_mulVec_lt
    [IsProbabilityMeasure P] (hy : ∀ t, Measurable[𝓕 t] (y t))
    (hη : ∀ t, Measurable[𝓕 (t + 1)] (η t))
    (hsub : ∀ t, HasCondSubgaussianMGF (𝓕 t) (𝓕.le t) (η t) σ2 P) (hσ : σ2 ≠ 0)
    {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ t, (∑ s ∈ range t, η s ω • y s ω) ⬝ᵥ
        (designMatrix (lam • 1) (fun s ↦ y s ω) t)⁻¹ *ᵥ ∑ s ∈ range t, η s ω • y s ω <
      2 * σ2 * log (1 / δ) +
        σ2 * log ((designMatrix (lam • 1) (fun s ↦ y s ω) t).det / lam ^ Fintype.card ι)} := by
  simpa only [det_smul, det_one, mul_one] using
    le_measureReal_forall_dotProduct_inv_designMatrix_mulVec_lt hy hη hsub hσ
      (PosDef.one.smul hlam) hδ

end Matrix

end LMLExplore
