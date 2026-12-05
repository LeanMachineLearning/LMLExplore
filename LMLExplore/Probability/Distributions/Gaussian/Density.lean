/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The density of an isotropic Gaussian law with any mean

Tau Ceti's `TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm` gives the density of
the centred isotropic Gaussian law `N(0, c² I)` on a finite-dimensional real inner product space.
This file translates it to the law `N(m, c² I)` of `c Z + m`, for a standard Gaussian vector `Z`.
It gives the densities of the Gaussian laws that the t-test mixes
(`ProbabilityTheory.tTestAlt_eq_withDensity`).

## Main statements

* `LMLExplore.map_smul_add_stdGaussian_eq_withDensity_norm`: for `c ≠ 0`, the law of `c Z + m`
  has density `(2π c²)^(-d/2) exp (-‖x - m‖² / (2 c²))` with respect to the volume, where `d` is
  the dimension.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace LMLExplore

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The density of `N(m, c² I)`.** For a nonzero scalar `c` and `m : E`, the law of `c Z + m`,
for a standard Gaussian vector `Z`, has density `(2π c²)^(-d/2) exp (-‖x - m‖² / (2 c²))` with
respect to the volume, where `d` is the dimension of `E`. -/
theorem map_smul_add_stdGaussian_eq_withDensity_norm {c : ℝ} (hc : c ≠ 0) (m : E) :
    (stdGaussian E).map (fun z ↦ c • z + m) =
      volume.withDensity fun x ↦ ENNReal.ofReal
        ((2 * π * c ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x - m‖ ^ 2 / (2 * c ^ 2))) := by
  have h := Measure.map_map (μ := stdGaussian E) (measurable_add_const m) (measurable_const_smul c)
  rw [Function.comp_def] at h
  rw [← h, TauCeti.Probability.map_smul_stdGaussian_eq_withDensity_norm E hc,
    Measure.map_add_right_withDensity]

end LMLExplore
