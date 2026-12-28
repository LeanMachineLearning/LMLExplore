/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Posterior

import LMLExplore.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.MeasureTheory.Measure.WithDensity

/-!
# Bayes' formula for kernels with densities

Let `κ : Kernel Ω 𝓧` be a kernel whose measures have densities `p ω` with respect to a fixed
s-finite measure `μ`, for `π`-almost every `ω`, with `p` jointly measurable, and let `π` be a
finite prior on `Ω`. Then the marginal `κ ∘ₘ π` of the data has the density
`p_π x = ∫⁻ ω, p ω x ∂π` with respect to `μ`, and the posterior `(κ†π) x` has the density
`ω ↦ p ω x / p_π x` with respect to the prior, for `κ ∘ₘ π`-almost every `x`: this is Bayes'
formula, in the form used by statisticians.

Mathlib's `ProbabilityTheory.posterior_eq_withDensity` states Bayes' formula with the
Radon-Nikodym derivative of `κ` with respect to the constant kernel of the marginal, which requires
`κ ω ≪ κ ∘ₘ π` and countable or countably generated spaces. With densities, neither is needed.

Multiplied by the marginal density, a posterior expectation is a joint integral:
`p_π x * ∫⁻ ω, g ω ∂(κ†π) x = ∫⁻ ω, p ω x * g ω ∂π`, `μ`-almost everywhere, for every function
`g` of the parameter. For `κ ∘ₘ π`-almost every `x`, where `p_π x` is positive and finite, the
posterior expectation is therefore the ratio `(∫⁻ ω, p ω x * g ω ∂π) / p_π x`, the form in which
`ProbabilityTheory.posteriorPredictive` defines the posterior predictive densities of sequential
predictors (`ProbabilityTheory.posteriorPredictive_eq_lintegral_posterior` makes the link). The
identity is the computation behind the Bayesian updating of Bayes factors in [GdHK24, Example 1].

Throughout, the parameter space `Ω` is a nonempty standard Borel space, as Mathlib's posterior
requires.

## Main statements

* `ProbabilityTheory.comp_eq_withDensity_lintegral`: the marginal `κ ∘ₘ π` has the density
  `x ↦ ∫⁻ ω, p ω x ∂π` with respect to `μ`.
* `ProbabilityTheory.lintegral_lintegral_eq_lintegral_withDensity`: the joint law of the parameter
  and the data, integrated in the other order: `∫⁻ ω, ∫⁻ x, f ω x ∂κ ω ∂π` is the integral over
  `μ` in `x` of `∫⁻ ω, f ω x` for the measure of density `ω ↦ p ω x` with respect to `π`.
* `ProbabilityTheory.ae_lintegral_ne_top_of_eq_withDensity`: for a finite kernel and a finite
  prior, that density is finite `μ`-almost everywhere.
* `ProbabilityTheory.posterior_eq_withDensity_of_eq_withDensity`: **Bayes' formula with
  densities**, for `κ ∘ₘ π`-almost every `x`.
* `ProbabilityTheory.lintegral_mul_lintegral_posterior`: for `μ`-almost every `x` and every
  function `g`, `(∫⁻ ω, p ω x ∂π) * ∫⁻ ω, g ω ∂(κ†π) x = ∫⁻ ω, p ω x * g ω ∂π`. It holds also
  where the marginal density vanishes, which is why it is stated `μ`-almost everywhere.
* `ProbabilityTheory.lintegral_posterior_eq_div`: for `κ ∘ₘ π`-almost every `x` and every
  function `g`, `∫⁻ ω, g ω ∂(κ†π) x = (∫⁻ ω, p ω x * g ω ∂π) / ∫⁻ ω, p ω x ∂π`.

## Implementation notes

Adapted from `Grunwald2024Safe/ForLMLExplore/Probability/Kernel/Posterior.lean` in
`RemyDegenne/Grunwald2024Safe` at commit `046a93988376a4016d41d3884eb620bd6a1cb1e5`, with the
densities required only for `π`-almost every parameter.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
  {κ : Kernel Ω 𝓧} {π : Measure Ω} {μ : Measure 𝓧} {p : Ω → 𝓧 → ℝ≥0∞}

/-- If, for `π`-almost every `ω`, the measure `κ ω` has the density `p ω` with respect to `μ`,
with `p` jointly measurable, then the marginal `κ ∘ₘ π` has the density `x ↦ ∫⁻ ω, p ω x ∂π` with
respect to `μ`. -/
theorem comp_eq_withDensity_lintegral [SFinite μ] [SFinite π]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ᵐ ω ∂π, κ ω = μ.withDensity (p ω)) :
    κ ∘ₘ π = μ.withDensity (fun x ↦ ∫⁻ ω, p ω x ∂π) := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs,
    lintegral_congr_ae (g := fun ω ↦ ∫⁻ x in s, p ω x ∂μ)
      (hκ.mono fun ω hω ↦ by rw [hω, withDensity_apply _ hs])]
  exact lintegral_lintegral_swap hp.aemeasurable

/-- **Bayes' formula without normalization.** If, for `π`-almost every `ω`, the measure `κ ω` has
the density `p ω` with respect to `μ`, with `p` jointly measurable, then the integral of a
measurable function under the joint law of `ω` and `x`, drawn from `π` and then from `κ ω`, is its
integral over `μ` in `x`, and in `ω` over the measure of density `ω ↦ p ω x` with respect to
`π`. -/
theorem lintegral_lintegral_eq_lintegral_withDensity [SFinite μ] [SFinite π]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ᵐ ω ∂π, κ ω = μ.withDensity (p ω))
    {f : Ω → 𝓧 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, ∫⁻ x, f ω x ∂κ ω ∂π = ∫⁻ x, ∫⁻ ω, f ω x ∂(π.withDensity fun ω ↦ p ω x) ∂μ := by
  calc ∫⁻ ω, ∫⁻ x, f ω x ∂κ ω ∂π
  _ = ∫⁻ ω, ∫⁻ x, p ω x * f ω x ∂μ ∂π := by
    refine lintegral_congr_ae (hκ.mono fun ω hω ↦ ?_)
    dsimp only
    rw [hω]
    exact lintegral_withDensity_eq_lintegral_mul _ hp.of_uncurry_left hf.of_uncurry_left
  _ = ∫⁻ x, ∫⁻ ω, p ω x * f ω x ∂π ∂μ := lintegral_lintegral_swap (hp.mul hf).aemeasurable
  _ = ∫⁻ x, ∫⁻ ω, f ω x ∂(π.withDensity fun ω ↦ p ω x) ∂μ := lintegral_congr fun x ↦
    (lintegral_withDensity_eq_lintegral_mul _ hp.of_uncurry_right hf.of_uncurry_right).symm

/-- If, for `π`-almost every `ω`, the measure `κ ω` of the finite kernel `κ` has the density
`p ω` with respect to `μ`, with `p` jointly measurable, then the marginal density
`x ↦ ∫⁻ ω, p ω x ∂π` of a finite prior `π` is finite `μ`-almost everywhere. -/
theorem ae_lintegral_ne_top_of_eq_withDensity [SFinite μ] [IsFiniteMeasure π] [IsFiniteKernel κ]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ᵐ ω ∂π, κ ω = μ.withDensity (p ω)) :
    ∀ᵐ x ∂μ, ∫⁻ ω, p ω x ∂π ≠ ∞ := by
  have h := measure_ne_top (κ ∘ₘ π) Set.univ
  rw [comp_eq_withDensity_lintegral hp hκ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at h
  exact (ae_lt_top hp.lintegral_prod_left' h).mono fun x hx ↦ hx.ne

/-- **Bayes' formula with densities.** If, for `π`-almost every `ω`, the measure `κ ω` of the
finite kernel `κ` has the density `p ω` with respect to an s-finite measure `μ`, with `p` jointly
measurable, then for every finite prior `π` and `κ ∘ₘ π`-almost every `x`, the posterior `(κ†π) x`
has the density `ω ↦ p ω x / ∫⁻ ω', p ω' x ∂π` with respect to `π`. -/
theorem posterior_eq_withDensity_of_eq_withDensity [StandardBorelSpace Ω] [Nonempty Ω]
    [IsFiniteMeasure π] [IsFiniteKernel κ] [SFinite μ]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ᵐ ω ∂π, κ ω = μ.withDensity (p ω)) :
    ∀ᵐ x ∂(κ ∘ₘ π), (κ†π) x = π.withDensity (fun ω ↦ p ω x / ∫⁻ ω', p ω' x ∂π) := by
  set q : 𝓧 → ℝ≥0∞ := fun x ↦ ∫⁻ ω, p ω x ∂π
  have hq : Measurable q := hp.lintegral_prod_left'
  -- Step 1: the candidate posterior is a finite kernel `η`, of mass at most `1`.
  let η : Kernel 𝓧 Ω := (Kernel.const 𝓧 π).withDensity (fun x ω ↦ p ω x / q x)
  have hη (x : 𝓧) : η x = π.withDensity (fun ω ↦ p ω x / q x) := by
    rw [Kernel.withDensity_apply _ ((hp.comp measurable_swap).div (hq.comp measurable_fst)),
      Kernel.const_apply]
  have : IsFiniteKernel η := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩⟩
    rw [hη, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hp.of_uncurry_right]
    exact ENNReal.mul_inv_le_one _
  -- Step 2: `η` is a posterior: both joint laws integrate a function `f` of (data, parameter) to
  -- `∫⁻ x, ∫⁻ ω, f (x, ω) ∂(π.withDensity fun ω ↦ p ω x) ∂μ`.
  have h_eq : (κ ∘ₘ π) ⊗ₘ η = (π ⊗ₘ κ).map Prod.swap := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    calc ∫⁻ z, f z ∂((κ ∘ₘ π) ⊗ₘ η)
    _ = ∫⁻ x, q x * ∫⁻ ω, f (x, ω) ∂η x ∂μ := by
      rw [Measure.lintegral_compProd hf, comp_eq_withDensity_lintegral hp hκ,
        lintegral_withDensity_eq_lintegral_mul _ hq (hf.lintegral_kernel_prod_right' (κ := η))]
      simp only [Pi.mul_apply]
    _ = ∫⁻ x, ∫⁻ ω, f (x, ω) ∂(π.withDensity fun ω ↦ p ω x) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_lintegral_ne_top_of_eq_withDensity hp hκ] with x hx
      rw [hη]
      exact (lintegral_mul_lintegral_withDensity_div hp.of_uncurry_right.aemeasurable hx).trans
        (lintegral_withDensity_eq_lintegral_mul _ hp.of_uncurry_right
          (hf.comp measurable_prodMk_left)).symm
    _ = ∫⁻ ω, ∫⁻ x, f (Prod.swap (ω, x)) ∂κ ω ∂π :=
      (lintegral_lintegral_eq_lintegral_withDensity hp hκ (f := fun ω x ↦ f (x, ω))
        (hf.comp measurable_swap)).symm
    _ = ∫⁻ z, f z ∂((π ⊗ₘ κ).map Prod.swap) := by
      rw [lintegral_map hf measurable_swap,
        Measure.lintegral_compProd (f := fun z ↦ f z.swap) (hf.comp measurable_swap)]
  -- Step 3: the posterior is unique almost everywhere.
  filter_upwards [ae_eq_posterior_of_compProd_eq h_eq] with x hx
  rw [← hx, hη]

/-- **The marginal density times a posterior expectation is a joint integral.** If, for
`π`-almost every `ω`, the measure `κ ω` of the finite kernel `κ` has the density `p ω` with
respect to an s-finite measure `μ`, with `p` jointly measurable, then for every finite prior `π`,
`μ`-almost every `x` and every function `g`,
`(∫⁻ ω, p ω x ∂π) * ∫⁻ ω, g ω ∂(κ†π) x = ∫⁻ ω, p ω x * g ω ∂π`. -/
theorem lintegral_mul_lintegral_posterior [StandardBorelSpace Ω] [Nonempty Ω]
    [IsFiniteMeasure π] [IsFiniteKernel κ] [SFinite μ]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ᵐ ω ∂π, κ ω = μ.withDensity (p ω)) :
    ∀ᵐ x ∂μ, ∀ g : Ω → ℝ≥0∞,
      (∫⁻ ω, p ω x ∂π) * ∫⁻ ω, g ω ∂(κ†π) x = ∫⁻ ω, p ω x * g ω ∂π := by
  have h_post := posterior_eq_withDensity_of_eq_withDensity hp hκ
  have hq : Measurable fun x ↦ ∫⁻ ω, p ω x ∂π := hp.lintegral_prod_left'
  rw [comp_eq_withDensity_lintegral hp hκ, ae_withDensity_iff hq] at h_post
  filter_upwards [h_post, ae_lintegral_ne_top_of_eq_withDensity hp hκ] with x hx hx_fin g
  rcases eq_or_ne (∫⁻ ω, p ω x ∂π) 0 with h0 | h0
  · rw [h0, zero_mul,
      lintegral_mul_eq_zero_of_lintegral_eq_zero hp.of_uncurry_right.aemeasurable h0]
  · rw [hx h0, lintegral_mul_lintegral_withDensity_div hp.of_uncurry_right.aemeasurable hx_fin]

/-- **Posterior expectations with densities.** If, for `π`-almost every `ω`, the measure `κ ω` of
the finite kernel `κ` has the density `p ω` with respect to an s-finite measure `μ`, with `p`
jointly measurable, then for every finite prior `π`, `κ ∘ₘ π`-almost every `x` and every function
`g`, `∫⁻ ω, g ω ∂(κ†π) x = (∫⁻ ω, p ω x * g ω ∂π) / ∫⁻ ω, p ω x ∂π`. -/
theorem lintegral_posterior_eq_div [StandardBorelSpace Ω] [Nonempty Ω]
    [IsFiniteMeasure π] [IsFiniteKernel κ] [SFinite μ]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ᵐ ω ∂π, κ ω = μ.withDensity (p ω)) :
    ∀ᵐ x ∂(κ ∘ₘ π), ∀ g : Ω → ℝ≥0∞,
      ∫⁻ ω, g ω ∂(κ†π) x = (∫⁻ ω, p ω x * g ω ∂π) / ∫⁻ ω, p ω x ∂π := by
  have hq : Measurable fun x ↦ ∫⁻ ω, p ω x ∂π := hp.lintegral_prod_left'
  rw [comp_eq_withDensity_lintegral hp hκ, ae_withDensity_iff hq]
  filter_upwards [lintegral_mul_lintegral_posterior hp hκ,
    ae_lintegral_ne_top_of_eq_withDensity hp hκ] with x hx hx_fin h0 g
  rw [ENNReal.eq_div_iff h0 hx_fin, hx g]

end ProbabilityTheory
