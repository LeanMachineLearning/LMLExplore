/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.Mean
public import LMLExplore.Probability.Distributions.ExponentialFamily.Posterior.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Jeffreys prior of an exponential family in the mean parametrization

Let `ρ` be a measure on `𝓧` and `T : 𝓧 → ℝ` a statistic which is not `ρ`-almost everywhere
constant, with log-partition function `ψ = cgf T ρ` and set of means `M`. The Jeffreys prior of the
exponential family has the density `√ψ''` on the natural parameters (`Measure.jeffreysPrior`). This
file computes its image by the mean map `ψ'`: it has the density `1 / √V(x)` on the means `x ∈ M`,
where `V(x) = ψ''(η(x))` is the variance of `T` under the member of mean `x`, the *variance
function* of the family. An integral of a function of the mean against the Jeffreys prior is thus an
explicit integral over the means.

## Main statements

* `MeasureTheory.Measure.map_deriv_cgf_jeffreysPrior`: the image of the Jeffreys prior by the mean
  map has the density `x ↦ (√ψ''(η(x)))⁻¹` on `M`.

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013, Section 2.
-/

public section

open ProbabilityTheory Real Set

open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} {T : 𝓧 → ℝ}

/-- **The Jeffreys prior on the means.** For a statistic that is not almost everywhere constant, the
image of the Jeffreys prior by the mean map `ψ'` is the measure `dx / √V(x)` on the set of means of
the family, where `V(x) = ψ''(η(x))` is the variance of the statistic under the member of mean
`x`. -/
theorem map_deriv_cgf_jeffreysPrior (hT : ∀ c, ¬ T =ᵐ[ρ] fun _ ↦ c) :
    (ρ.jeffreysPrior T).map (deriv (cgf T ρ)) = (volume.restrict (ρ.expFamilyMeans T)).withDensity
      fun x ↦ ENNReal.ofReal (√(iteratedDeriv 2 (cgf T ρ) (ρ.natParam T x)))⁻¹ := by
  have hΘ : MeasurableSet (interior (integrableExpSet T ρ)) := isOpen_interior.measurableSet
  rw [expFamilyMeans_def, ← TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul hΘ
    (fun θ hθ ↦ (hasStrictDerivAt_deriv_cgf hθ).hasDerivAt.hasDerivWithinAt)
    (strictMonoOn_deriv_cgf hT).injOn, jeffreysPrior_def]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hΘ] with θ hθ
  -- `√V = V / √V`
  have hpos := iteratedDeriv_two_cgf_pos hT hθ
  rw [natParam_deriv_cgf hT hθ, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos hpos,
    ← div_eq_mul_inv, div_sqrt]

end MeasureTheory.Measure
