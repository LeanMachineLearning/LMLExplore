/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin

/-!
# The covariance of a law, and laws with a degenerate covariance

Complements to Mathlib's `ProbabilityTheory.covarianceBilin`, the covariance of a law on a real
Hilbert space as a continuous bilinear form. For `x ≠ 0`, the covariance of a law with a finite
second moment vanishes at `(x, x)` exactly when the law is carried by the hyperplane orthogonal to
`x` through its mean. Hence the covariance is degenerate (singular, in finite dimension) exactly
when the law is carried by an affine hyperplane. The second moment is finite for a Gaussian law
(`ProbabilityTheory.IsGaussian.memLp_two_id`). For a Gaussian law with a covariance bounded below,
`ProbabilityTheory.IsGaussian.le_withDensity_of_le_covarianceBilin` bounds the density.

The covariance of the law of a random vector `Y` at `(s, t)` is the covariance of `⟪Y, s⟫` and
`⟪Y, t⟫`, and the covariance is transported by the linear isometric equivalences.

## Main statements

* `ProbabilityTheory.covarianceBilin_map_apply_eq_cov`: the covariance of the law of a square
  integrable random vector `Y` at `(s, t)` is the covariance of `⟪Y, s⟫` and `⟪Y, t⟫`.
* `ProbabilityTheory.covarianceBilin_map_self`: the covariance of the law of a square integrable
  random vector `Y` at `(t, t)` is the variance of `⟪Y, t⟫`.
* `ProbabilityTheory.covarianceBilin_map_linearIsometryEquiv`: the covariance of the image of a law
  with a finite second moment by a linear isometric equivalence.
* `ProbabilityTheory.covarianceBilin_self_eq_zero_iff`: for a finite measure `μ` with a finite
  second moment, `covarianceBilin μ x x = 0` if and only if `⟪x, z⟫ = ⟪x, ∫ y, y ∂μ⟫` for
  `μ`-almost every `z`.
* `ProbabilityTheory.not_nondegenerate_covarianceBilin_iff`: the covariance of such a measure is
  degenerate if and only if there is a unit vector `u` with `⟪u, z⟫ = ⟪u, ∫ y, y ∂μ⟫` for
  `μ`-almost every `z`.

## Implementation notes

Generalized to any law with a finite second moment from the Gaussian case, adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/SmallestEigenvalue.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- The covariance of a square integrable random vector `Y` at `(s, t)` is the covariance of the
projections `⟪Y, s⟫` and `⟪Y, t⟫`. -/
lemma covarianceBilin_map_apply_eq_cov [SecondCountableTopology E] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → E} (hY : MemLp Y 2 P)
    (s t : E) :
    covarianceBilin (P.map Y) s t = cov[fun ω ↦ ⟪Y ω, s⟫, fun ω ↦ ⟪Y ω, t⟫; P] := by
  have hYm : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  rw [covarianceBilin_apply_eq_cov ((memLp_map_measure_iff (by fun_prop) hYm).2 hY),
    covariance_map_fun (by fun_prop) (by fun_prop) hYm]
  simp only [real_inner_comm]

/-- The covariance of a square integrable random vector `Y` at `(t, t)` is the variance of the
projection `⟪Y, t⟫`. -/
lemma covarianceBilin_map_self [SecondCountableTopology E] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → E} (hY : MemLp Y 2 P)
    (t : E) :
    covarianceBilin (P.map Y) t t = Var[fun ω ↦ ⟪Y ω, t⟫; P] := by
  have hYm : AEMeasurable Y P := hY.aestronglyMeasurable.aemeasurable
  rw [covarianceBilin_map_apply_eq_cov hY, covariance_self (by fun_prop)]

/-- The covariance of the image of a law by a linear isometric equivalence `e` is the covariance of
the law at the preimages. -/
lemma covarianceBilin_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F] [MeasurableSpace F]
    [BorelSpace F] {μ : Measure E} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (e : E ≃ₗᵢ[ℝ] F)
    (x y : F) :
    covarianceBilin (μ.map e) x y = covarianceBilin μ (e.symm x) (e.symm y) := by
  have h := covarianceBilin_map hμ (e.toContinuousLinearEquiv : E →L[ℝ] F) x y
  rwa [LinearIsometryEquiv.adjoint_eq_symm] at h

variable [IsFiniteMeasure μ]

/-- The covariance of a finite measure `μ` with a finite second moment vanishes at `(x, x)` if and
only if `μ` is carried by the set of the points `z` with `⟪x, z⟫ = ⟪x, m⟫`, where `m` is the
integral of the identity (the mean of `μ` if `μ` is a probability measure). For `x ≠ 0` this set is
an affine hyperplane. -/
theorem covarianceBilin_self_eq_zero_iff (h : MemLp id 2 μ) (x : E) :
    covarianceBilin μ x x = 0 ↔ ∀ᵐ z ∂μ, ⟪x, z⟫ = ⟪x, ∫ y, y ∂μ⟫ := by
  have hx : MemLp (fun z ↦ ⟪x, z⟫) 2 μ := h.const_inner x
  have hint : ∫ z, ⟪x, z⟫ ∂μ = ⟪x, ∫ y, y ∂μ⟫ := integral_inner (h.integrable one_le_two) x
  rw [covarianceBilin_self h, ← hint]
  refine ⟨ae_eq_integral_of_variance_eq_zero hx, fun hz ↦ ?_⟩
  rw [variance, (evariance_eq_zero_iff hx.aemeasurable).2 hz, ENNReal.toReal_zero]

/-- **A law with a degenerate covariance is carried by an affine hyperplane**, and conversely: the
covariance of a finite measure `μ` with a finite second moment is degenerate if and only if there is
a unit vector `u` with `⟪u, z⟫ = ⟪u, m⟫` for `μ`-almost every `z`, where `m` is the integral of the
identity (the mean of `μ` if `μ` is a probability measure). -/
theorem not_nondegenerate_covarianceBilin_iff (h : MemLp id 2 μ) :
    ¬ (covarianceBilin μ).toBilinForm.Nondegenerate ↔
      ∃ u : E, ‖u‖ = 1 ∧ ∀ᵐ z ∂μ, ⟪u, z⟫ = ⟪u, ∫ y, y ∂μ⟫ := by
  have hpos := isPosSemidef_covarianceBilin (μ := μ)
  refine (LinearMap.BilinForm.nondegenerate_iff _ hpos.nonneg
    (LinearMap.BilinForm.isSymm_iff.1 hpos.isSymm)).not.trans ?_
  simp_rw [← covarianceBilin_self_eq_zero_iff h, ContinuousLinearMap.toBilinForm_apply]
  refine ⟨fun hdeg ↦ ?_, fun ⟨u, hu, hu0⟩ hnd ↦ ?_⟩
  · obtain ⟨x, hx, hx0⟩ : ∃ x : E, covarianceBilin μ x x = 0 ∧ x ≠ 0 := by
      by_contra! hne
      exact hdeg fun x ↦ ⟨hne x, fun hx ↦ by simp [hx]⟩
    exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx0, by simp [hx]⟩
  · simp [(hnd u).1 hu0] at hu

end ProbabilityTheory
