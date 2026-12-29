/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.ExtendedVille.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Equivariance of the extended Ville sets, and the change of scale for Gaussian observations

Let `e` and `g` be measurable embeddings of the parameters and of the observations such that the
image by `g` of the law of density `f θ` is the law of density `f' (e θ)`, for every `θ`, with
`f' (e θ) (g z) = J z * f θ z` for a factor `J` with values in `(0, ∞)`. For the densities `f'`, the
image of the prior by `e` and the sample `g ∘ y`, the extended Ville set contains `e θ` if and only
if the set of the sample `y`, for the densities `f` and the prior, contains `θ`.

For Gaussian observations of variance `v` and unknown mean, multiplying the prior and the
observations by the same constant `c ≠ 0`, and the variance by `c ^ 2`, multiplies the extended
Ville sets by `c`. So the shape of the sets depends on the scale of the prior and on the standard
deviation of the observations only through their ratio.

## Main statements

* `ProbabilityTheory.extendedVilleCalibration_map` and
  `ProbabilityTheory.preimage_extendedVilleSet_map`: the equivariance of the calibration and of the
  sets, for measurable embeddings `e` and `g` as above.
* `ProbabilityTheory.extendedVilleSet_gaussianPDF_map_const_mul`: the sets of a Gaussian mean under
  the multiplication of the prior and of the observations by `c ≠ 0`, and of the variance by
  `c ^ 2`.
* `ProbabilityTheory.ordConnected_extendedVilleSet_gaussianPDF_map_const_mul_iff`: whether the set
  is an interval does not change under this change of scale.

## Implementation notes

The statements for Gaussian observations are adapted from
`EValuesResearch/Results/ExtendedVille/Scaling.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Map

variable {Θ Θ' 𝓨 𝓨' ι : Type*} {mΘ : MeasurableSpace Θ} {mΘ' : MeasurableSpace Θ'}
  {m𝓨 : MeasurableSpace 𝓨} {m𝓨' : MeasurableSpace 𝓨'} {ρ : Measure 𝓨} {ρ' : Measure 𝓨'}
  {f : Θ → 𝓨 → ℝ≥0∞} {f' : Θ' → 𝓨' → ℝ≥0∞} {e : Θ → Θ'} {g : 𝓨 → 𝓨'} {J : 𝓨 → ℝ≥0∞} {θ₀ : Θ}

/-- **Equivariance of the calibration.** Let `e` and `g` be measurable embeddings such that
`f' (e θ) (g z) = J z * f θ z`, with `J z` neither `0` nor `∞`, and such that the image by `g` of
the law of density `f θ₀` is the law of density `f' (e θ₀)`. Then the calibration at `e θ₀`, for the
densities `f'` and the image by `e` of the prior, is the calibration at `θ₀`. -/
theorem extendedVilleCalibration_map (he : MeasurableEmbedding e) (hg : MeasurableEmbedding g)
    (hJ0 : ∀ z, J z ≠ 0) (hJ : ∀ z, J z ≠ ∞) (hf : ∀ θ z, f' (e θ) (g z) = J z * f θ z)
    (hρ : (ρ.withDensity (f θ₀)).map g = ρ'.withDensity (f' (e θ₀))) (π : Measure Θ) (c : ℝ≥0∞) :
    extendedVilleCalibration ρ' f' (π.map e) (e θ₀) c = extendedVilleCalibration ρ f π θ₀ c := by
  simp only [extendedVilleCalibration_def, ← hρ, hg.lintegral_map]
  refine lintegral_congr fun z ↦ ?_
  rw [mixtureLikelihoodRatio_map (g := g) (y := fun _ : Fin 1 ↦ z) he (fun _ ↦ hJ0 z)
    (fun _ ↦ hJ z) fun θ _ ↦ hf θ z]

/-- **Equivariance of the extended Ville sets.** Let `e` and `g` be measurable embeddings such that
`f' (e θ) (g z) = J z * f θ z`, with `J z` neither `0` nor `∞`, and such that the image by `g` of
the law of density `f θ` is the law of density `f' (e θ)`, for every `θ`. Then the extended Ville
set of the finite sample `y` is the preimage by `e` of the set of the sample `g ∘ y`, for the
densities `f'` and the image by `e` of the prior. -/
theorem preimage_extendedVilleSet_map [Fintype ι] (he : MeasurableEmbedding e)
    (hg : MeasurableEmbedding g) (hJ0 : ∀ z, J z ≠ 0) (hJ : ∀ z, J z ≠ ∞)
    (hf : ∀ θ z, f' (e θ) (g z) = J z * f θ z)
    (hρ : ∀ θ, (ρ.withDensity (f θ)).map g = ρ'.withDensity (f' (e θ))) (π : Measure Θ)
    (α : ℝ≥0∞) (y : ι → 𝓨) :
    e ⁻¹' extendedVilleSet ρ' f' (π.map e) α (fun i ↦ g (y i)) = extendedVilleSet ρ f π α y := by
  ext θ
  simp only [mem_preimage, mem_extendedVilleSet_iff]
  rw [mixtureLikelihoodRatio_map he (fun _ ↦ hJ0 _) (fun _ ↦ hJ _) fun θ _ ↦ hf θ _,
    extendedVilleCalibration_map he hg hJ0 hJ hf (hρ θ)]

end Map

section Gaussian

variable {ι : Type*} [Fintype ι] {c : ℝ}

/-- **Change of scale for Gaussian observations.** If the prior and the observations are
multiplied by `c ≠ 0` and the variance `v` by `c ^ 2`, then the extended Ville set of every finite
sample is multiplied by `c`. -/
theorem extendedVilleSet_gaussianPDF_map_const_mul (hc : c ≠ 0) (v : ℝ≥0) (π : Measure ℝ)
    (α : ℝ≥0∞) (y : ι → ℝ) :
    extendedVilleSet volume (fun θ ↦ gaussianPDF θ (.mk (c ^ 2) (sq_nonneg _) * v))
        (π.map (c * ·)) α (fun i ↦ c * y i) =
      (c * ·) '' extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) π α y := by
  have he := measurableEmbedding_mulLeft₀ hc
  have hf (θ z : ℝ) : gaussianPDF (c * θ) (.mk (c ^ 2) (sq_nonneg _) * v) (c * z) =
      ENNReal.ofReal |c|⁻¹ * gaussianPDF θ v z := by
    have h := gaussianPDFReal_inv_mul (μ := θ) (v := v) hc (c * z)
    rw [inv_mul_cancel_left₀ hc] at h
    simp only [gaussianPDF_def]
    rw [h, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel_left₀ (by positivity)]
  have hρ (θ : ℝ) : (volume.withDensity (gaussianPDF θ v)).map (c * ·) =
      volume.withDensity (gaussianPDF (c * θ) (.mk (c ^ 2) (sq_nonneg _) * v)) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hcv : .mk (c ^ 2) (sq_nonneg _) * v ≠ 0 :=
        mul_ne_zero (NNReal.coe_ne_zero.1 (pow_ne_zero 2 hc)) hv
      rw [← gaussianReal_of_var_ne_zero _ hv, gaussianReal_map_const_mul,
        gaussianReal_of_var_ne_zero _ hcv]
  have h := preimage_extendedVilleSet_map (ι := ι) (ρ := volume) (ρ' := volume)
    (f := fun θ ↦ gaussianPDF θ v) (f' := fun θ ↦ gaussianPDF θ (.mk (c ^ 2) (sq_nonneg _) * v))
    (J := fun _ ↦ ENNReal.ofReal |c|⁻¹) he he (by simpa using hc) (by simp)
  rw [← h hf hρ π α y]
  exact (image_preimage_eq _ (mul_left_surjective₀ hc)).symm

/-- For Gaussian observations, multiplying the prior and the observations by `c ≠ 0`, and the
variance by `c ^ 2`, does not change whether the extended Ville set of a finite sample is an
interval. -/
theorem ordConnected_extendedVilleSet_gaussianPDF_map_const_mul_iff (hc : c ≠ 0) (v : ℝ≥0)
    (π : Measure ℝ) (α : ℝ≥0∞) (y : ι → ℝ) :
    (extendedVilleSet volume (fun θ ↦ gaussianPDF θ (.mk (c ^ 2) (sq_nonneg _) * v))
        (π.map (c * ·)) α (fun i ↦ c * y i)).OrdConnected ↔
      (extendedVilleSet volume (fun θ ↦ gaussianPDF θ v) π α y).OrdConnected := by
  rw [extendedVilleSet_gaussianPDF_map_const_mul hc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← preimage_image_eq (extendedVilleSet _ _ π α y) (mul_right_injective₀ hc)]
    exact ((h.convex (𝕜 := ℝ)).linear_preimage (LinearMap.mulLeft ℝ c)).ordConnected
  · exact ((h.convex (𝕜 := ℝ)).linear_image (LinearMap.mulLeft ℝ c)).ordConnected

end Gaussian

end ProbabilityTheory
