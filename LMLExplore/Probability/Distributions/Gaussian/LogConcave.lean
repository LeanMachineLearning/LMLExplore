/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Basic
import LMLExplore.MeasureTheory.Integral.PrekopaLeindler.Basic
import LMLExplore.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.Probability.Distributions.Gaussian.Polar
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Prod

/-!
# Log-concavity of Gaussian laws

The density of the real Gaussian law `𝒩(m, v)` at `x` is a log-concave function of the pair
`(m, x)`. Every Gaussian law on a finite-dimensional real normed space, with any covariance,
singular ones included, has the Prékopa–Leindler property
(`MeasureTheory.Measure.HasPrekopaLeindler`), as Lebesgue measure does. Hence the Gaussian measure
of the sections of a convex set is a log-concave function of the section.

No set is assumed to be measurable: a convex set of a finite-dimensional space is null-measurable
for every Gaussian law. With
`MeasureTheory.Measure.HasPrekopaLeindler.measure_rpow_mul_measure_rpow_le`, a Gaussian law `P` thus
satisfies `P A ^ (1 - θ) * P B ^ θ ≤ P ((1 - θ) • A + θ • B)` for all convex sets `A` and `B` and
`0 < θ < 1`.

## Main statements

* `ProbabilityTheory.logConcave_uncurry_gaussianPDF`: the real Gaussian density of a given variance
  is a log-concave function of the pair of the mean and the point.
* `ProbabilityTheory.IsGaussian.hasPrekopaLeindler`: the Prékopa–Leindler inequality for a Gaussian
  law on a finite-dimensional real normed space, at every weight `0 ≤ θ ≤ 1`.
* `Convex.nullMeasurableSet_of_isGaussian`: a convex set of a finite-dimensional real normed space
  is null-measurable for every Gaussian law.
* `Convex.logConcave_measure_preimage_prodMk_of_isGaussian`: for a convex set `s ⊆ E × F` and a
  Gaussian law `P` on the finite-dimensional real normed space `F`, `x ↦ P {y | (x, y) ∈ s}` is
  log-concave.

## Implementation notes

A Gaussian law is the image of a standard one by an affine map
(`ProbabilityTheory.IsGaussian.exists_eq_map_stdGaussian`). This covers the singular covariances,
for which the law has no density. The preimage of a convex set by the affine map is convex, so its
frontier is null for Lebesgue measure and for the standard Gaussian law.

The log-concavity of the density and the Prékopa–Leindler inequality for real Gaussian laws are
adapted from `EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/LogConcave.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The Gaussian density of variance `v` is a log-concave function of the pair of the mean and the
point. For `v = 0` it is the zero function. -/
theorem logConcave_uncurry_gaussianPDF (v : ℝ≥0) :
    TauCeti.LogConcave fun p : ℝ × ℝ ↦ gaussianPDF p.1 v p.2 := by
  have h := (TauCeti.logConcave_ofReal_exp_neg_mul_sq_norm (G := ℝ) (c := (2 * (v : ℝ))⁻¹)
    (by positivity)).comp_linearMap (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ)
  convert (TauCeti.logConcave_const (ENNReal.ofReal (√(2 * Real.pi * v))⁻¹)).mul h using 1
  ext p
  simp only [gaussianPDF_def, gaussianPDFReal_def, Pi.mul_apply, Function.comp_apply,
    LinearMap.sub_apply, LinearMap.snd_apply, LinearMap.fst_apply, Real.norm_eq_abs, sq_abs]
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 3
  ring

/-- The Gaussian density is a log-concave function of the point. -/
theorem logConcave_gaussianPDF (m : ℝ) (v : ℝ≥0) : TauCeti.LogConcave (gaussianPDF m v) := by
  refine TauCeti.logConcave_def.2 fun x y a b ha hb hab ↦ ?_
  simpa [← add_mul, hab] using
    (logConcave_uncurry_gaussianPDF v).rpow_mul_rpow_le (x := (m, x)) (y := (m, y)) ha hb hab

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Prékopa–Leindler inequality for Gaussian laws**: every Gaussian law on a
finite-dimensional real normed space, with any covariance, has the Prékopa–Leindler property at
every weight `0 ≤ θ ≤ 1`. -/
theorem IsGaussian.hasPrekopaLeindler (P : Measure E) [IsGaussian P] {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) : P.HasPrekopaLeindler θ := by
  have hreal : (gaussianReal 0 1).HasPrekopaLeindler θ := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact (TauCeti.Real.hasPrekopaLeindler_volume hθ₀ hθ₁).withDensity hθ₀ hθ₁
      (measurable_gaussianPDF 0 1) (logConcave_gaussianPDF 0 1)
  obtain ⟨f, hf⟩ := IsGaussian.exists_eq_map_stdGaussian P
  have hstd := (Measure.HasPrekopaLeindler.pi fun _ : Fin (Module.finrank ℝ E) ↦ hreal).map
    (WithLp.toLp 2) ⟨by fun_prop, map_pi_eq_stdGaussian⟩ fun x y ↦ by simp
  exact hstd.map f ⟨f.continuous.measurable, hf.symm⟩ fun x y ↦
    Convex.combo_affine_apply (f := f.toAffineMap) (sub_add_cancel 1 θ)

end ProbabilityTheory

open ProbabilityTheory

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A convex set of a finite-dimensional real normed space is null-measurable for every Gaussian
law, with any covariance. -/
theorem Convex.nullMeasurableSet_of_isGaussian {s : Set F} (hs : Convex ℝ s) (P : Measure F)
    [IsGaussian P] : NullMeasurableSet s P := by
  obtain ⟨f, hf⟩ := IsGaussian.exists_eq_map_stdGaussian P
  rw [hf]
  exact nullMeasurableSet_map_of_null_frontier_preimage f.continuous <|
    LMLExplore.stdGaussian_absolutelyContinuous_volume _ <|
      (hs.affine_preimage f.toAffineMap).addHaar_frontier volume

/-- **The Gaussian measure of the sections of a convex set is log-concave**: for a convex set
`s ⊆ E × F` and a Gaussian law `P` on the finite-dimensional space `F`, with any covariance,
`x ↦ P {y | (x, y) ∈ s}` is log-concave. The set `s` need not be measurable. -/
theorem Convex.logConcave_measure_preimage_prodMk_of_isGaussian {s : Set (E × F)}
    (hs : Convex ℝ s) (P : Measure F) [IsGaussian P] :
    TauCeti.LogConcave fun x ↦ P (Prod.mk x ⁻¹' s) :=
  hs.logConcave_measure_preimage_prodMk₀ (fun _ ↦ IsGaussian.hasPrekopaLeindler P) fun x ↦
    (hs.preimage_prodMk x).nullMeasurableSet_of_isGaussian P
