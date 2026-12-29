/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Process.ConditionalLaws
public import LMLExplore.Probability.Process.Filtration
public import TauCeti.Analysis.Convex.LogConcave

import LMLExplore.Analysis.Convex.LogConcave
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Probability.Martingale.LikelihoodRatio.Mixture.Basic

/-!
# The mixture likelihood ratio of a family of densities

Let `f θ : 𝓨 → ℝ≥0∞` be densities with respect to a measure `ρ`, and let `π` be a prior on the
parameters, possibly of infinite mass. The mixture likelihood ratio of a finite sample `y` against
the parameter `θ₀` is `(∫⁻ θ, ∏ i, f θ (y i) ∂π) / ∏ i, f θ₀ (y i)`. If the conditional law of every
observation given the past has the density `f θ₀`, then the mixture likelihood ratio of the first
`n` observations is an `ℝ≥0∞`-valued supermartingale. Its initial value is the mass of the prior, so
that for a prior of infinite mass it is a nonintegrable supermartingale, as in [WR23].

The statistic `LMLExplore.mixLikelihoodRatio`, for bandits with arms in exponential families,
divides a mixture of likelihoods by a maximum likelihood over a set of parameters, and not by the
likelihood of one parameter.

## Main definitions

* `ProbabilityTheory.mixtureLikelihoodRatio f π y θ₀`: the mixture likelihood ratio of the sample
  `y : ι → 𝓨`, indexed by a finite type, against the parameter `θ₀`.

## Main statements

* `ProbabilityTheory.mixtureLikelihoodRatio_eq_lintegral`: where the likelihood of `θ₀` does not
  vanish, the ratio is the mixture of the likelihood ratios `∏ i, f θ (y i) / f θ₀ (y i)`.
* `ProbabilityTheory.mixtureLikelihoodRatio_map`: the ratio does not change under a measurable
  embedding of the parameters and a map of the observations that multiply the densities at the
  points of the sample by a factor in `(0, ∞)` that does not depend on the parameter.
* `ProbabilityTheory.logConcave_inv_mixtureLikelihoodRatio`: if the densities at the points of the
  sample are finite and log-concave functions of the parameter, then the inverse of the ratio is a
  log-concave function of `θ₀`.
* `ProbabilityTheory.isENNSupermartingale_mixtureLikelihoodRatio`: for densities of total mass at
  most `1`, jointly measurable in the parameter and the observation, and an s-finite prior, the
  ratio of the first `n` observations is an `ℝ≥0∞`-valued supermartingale when the conditional law
  of every observation given the past has the density `f θ₀`.

## References

* [WR23] H. Wang and A. Ramdas, *The extended Ville's inequality for nonintegrable nonnegative
  supermartingales*, arXiv:2304.01163v3.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω Θ 𝓨 ι : Type*} {mΩ : MeasurableSpace Ω} {mΘ : MeasurableSpace Θ}
  {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓨}
  {ρ : Measure 𝓨} {f : Θ → 𝓨 → ℝ≥0∞} {π : Measure Θ} {θ₀ : Θ} [Fintype ι]

/-- The **mixture likelihood ratio** of a finite sample `y : ι → 𝓨` against the parameter `θ₀`, for
the family of densities `f θ : 𝓨 → ℝ≥0∞` and the prior `π`, possibly of infinite mass: the mixture
`∫⁻ θ, ∏ i, f θ (y i) ∂π` of the likelihoods divided by the likelihood `∏ i, f θ₀ (y i)` of `θ₀`. -/
noncomputable def mixtureLikelihoodRatio (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ) (y : ι → 𝓨) (θ₀ : Θ) :
    ℝ≥0∞ :=
  (∫⁻ θ, ∏ i, f θ (y i) ∂π) / ∏ i, f θ₀ (y i)

/-- The mixture likelihood ratio is the mixture of the likelihoods over the likelihood of `θ₀`. -/
theorem mixtureLikelihoodRatio_def (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ) (y : ι → 𝓨) (θ₀ : Θ) :
    mixtureLikelihoodRatio f π y θ₀ = (∫⁻ θ, ∏ i, f θ (y i) ∂π) / ∏ i, f θ₀ (y i) := (rfl)

/-- The mixture likelihood ratio of the empty sample is the mass of the prior. -/
@[simp]
theorem mixtureLikelihoodRatio_of_isEmpty [IsEmpty ι] (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ)
    (y : ι → 𝓨) (θ₀ : Θ) : mixtureLikelihoodRatio f π y θ₀ = π univ := by
  simp [mixtureLikelihoodRatio_def]

/-- The mixture likelihood ratio of one observation is the marginal density `∫⁻ θ, f θ y ∂π` divided
by the density of `θ₀`. -/
@[simp]
theorem mixtureLikelihoodRatio_unique [Unique ι] (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ)
    (y : ι → 𝓨) (θ₀ : Θ) :
    mixtureLikelihoodRatio f π y θ₀ = (∫⁻ θ, f θ (y default) ∂π) / f θ₀ (y default) := by
  simp [mixtureLikelihoodRatio_def]

/-- For a sample at which the likelihood of `θ₀` does not vanish, the mixture likelihood ratio is
the mixture of the likelihood ratios `∏ i, f θ (y i) / f θ₀ (y i)`. -/
theorem mixtureLikelihoodRatio_eq_lintegral (π : Measure Θ) {y : ι → 𝓨}
    (hy : ∀ i, f θ₀ (y i) ≠ 0) :
    mixtureLikelihoodRatio f π y θ₀ = ∫⁻ θ, ∏ i, f θ (y i) / f θ₀ (y i) ∂π := by
  rw [mixtureLikelihoodRatio_def,
    ← lintegral_div_const _ (Finset.prod_ne_zero_iff.2 fun i _ ↦ hy i)]
  exact lintegral_congr fun θ ↦ (ENNReal.prod_div_distrib_of_ne_zero fun i _ ↦ hy i).symm

/-- **Equivariance of the mixture likelihood ratio.** Let `e` be a measurable embedding of the
parameters and `g` a map of the observations such that `f' (e θ) (g z) = J z * f θ z` at the points
`z` of the sample `y`, for a factor `J` that is neither `0` nor `∞` at these points. The mixture
likelihood ratio of the sample `g ∘ y` against `e θ₀`, for the densities `f'` and the image by `e`
of the prior, is the mixture likelihood ratio of `y` against `θ₀`. -/
theorem mixtureLikelihoodRatio_map {Θ' 𝓨' : Type*} {mΘ' : MeasurableSpace Θ'}
    {f' : Θ' → 𝓨' → ℝ≥0∞} {e : Θ → Θ'} {g : 𝓨 → 𝓨'} {J : 𝓨 → ℝ≥0∞} (he : MeasurableEmbedding e)
    {y : ι → 𝓨} (hJ0 : ∀ i, J (y i) ≠ 0) (hJ : ∀ i, J (y i) ≠ ∞)
    (hf : ∀ θ i, f' (e θ) (g (y i)) = J (y i) * f θ (y i)) (π : Measure Θ) (θ₀ : Θ) :
    mixtureLikelihoodRatio f' (π.map e) (fun i ↦ g (y i)) (e θ₀) =
      mixtureLikelihoodRatio f π y θ₀ := by
  have h0 : ∏ i, J (y i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hJ0 i
  have h1 : ∏ i, J (y i) ≠ ∞ := ENNReal.prod_ne_top fun i _ ↦ hJ i
  simp only [mixtureLikelihoodRatio_def, he.lintegral_map, hf, Finset.prod_mul_distrib,
    lintegral_const_mul' _ _ h1, ENNReal.mul_div_mul_left _ _ h0 h1]

/-- For densities that are jointly measurable in the parameter and the observation and an s-finite
prior, the mixture likelihood ratio is a measurable function of the sample. -/
@[fun_prop]
theorem measurable_mixtureLikelihoodRatio [SFinite π] (hf : Measurable (uncurry f)) (θ₀ : Θ) :
    Measurable fun y : ι → 𝓨 ↦ mixtureLikelihoodRatio f π y θ₀ := by
  have h : Measurable fun p : Θ × (ι → 𝓨) ↦ ∏ i, f p.1 (p.2 i) :=
    Finset.measurable_fun_prod _ fun i _ ↦
      hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  simp_rw [mixtureLikelihoodRatio_def]
  exact h.lintegral_prod_left'.div (h.comp measurable_prodMk_left)

/-- For densities that are measurable functions of the parameter at the points of a sample, the
mixture likelihood ratio of this sample is a measurable function of the parameter `θ₀`. -/
@[fun_prop]
theorem measurable_mixtureLikelihoodRatio_right {y : ι → 𝓨}
    (hf : ∀ i, Measurable fun θ ↦ f θ (y i)) (π : Measure Θ) :
    Measurable (mixtureLikelihoodRatio f π y) := by
  simp_rw [funext (mixtureLikelihoodRatio_def f π y)]
  exact measurable_const.div (Finset.measurable_fun_prod _ fun i _ ↦ hf i)

/-- If the densities at the points of a sample `y` are finite and log-concave functions of the
parameter, then the inverse of the mixture likelihood ratio of `y` against `θ₀` is a log-concave
function of `θ₀`. -/
theorem logConcave_inv_mixtureLikelihoodRatio [AddCommGroup Θ] [Module ℝ Θ] (π : Measure Θ)
    {y : ι → 𝓨} (hf_top : ∀ θ i, f θ (y i) ≠ ∞)
    (hf : ∀ i, TauCeti.LogConcave fun θ ↦ f θ (y i)) :
    TauCeti.LogConcave fun θ₀ ↦ (mixtureLikelihoodRatio f π y θ₀)⁻¹ := by
  by_cases h0 : ∫⁻ θ, ∏ i, f θ (y i) ∂π = 0
  · simpa [mixtureLikelihoodRatio_def, h0] using TauCeti.logConcave_const ∞
  have h (θ₀ : Θ) : (mixtureLikelihoodRatio f π y θ₀)⁻¹ =
      (∏ i, f θ₀ (y i)) * (∫⁻ θ, ∏ i, f θ (y i) ∂π)⁻¹ := by
    rw [mixtureLikelihoodRatio_def,
      ENNReal.inv_div (.inl (ENNReal.prod_ne_top fun i _ ↦ hf_top θ₀ i)) (.inr h0),
      div_eq_mul_inv]
  simp_rw [h]
  exact (TauCeti.LogConcave.finsetProd fun i _ ↦ hf i).mul (TauCeti.logConcave_const _)

/-- **The mixture likelihood ratio is a supermartingale** [WR23]. Let the densities `f θ` be jointly
measurable in the parameter and the observation, with total mass at most `1` for `ρ`, and let the
prior `π` be s-finite, possibly of infinite mass. If the conditional law of every observation `X k`
given the past `ℱ k` has the density `f θ₀`, then the mixture likelihood ratio of the first `n`
observations against `θ₀` is an `ℝ≥0∞`-valued supermartingale, of initial value `π univ`. -/
theorem isENNSupermartingale_mixtureLikelihoodRatio [SFinite π] (hf : Measurable (uncurry f))
    (hf1 : ∀ θ, ∫⁻ y, f θ y ∂ρ ≤ 1) (hX : HasCondLaws X (fun _ _ ↦ ρ.withDensity (f θ₀)) ℱ P) :
    IsENNSupermartingale
      (fun n ω ↦ mixtureLikelihoodRatio f π (initSeg n (X · ω)) θ₀) ℱ {P} := by
  have hf₀ : Measurable (f θ₀) := hf.of_uncurry_left
  have hr : Measurable fun p : Θ × 𝓨 ↦ f p.1 p.2 / f θ₀ p.2 := hf.div (hf₀.comp measurable_snd)
  have : IsFiniteMeasure (ρ.withDensity (f θ₀)) :=
    isFiniteMeasure_withDensity ((hf1 θ₀).trans_lt ENNReal.one_lt_top).ne
  -- the mixture of the likelihood ratios is a supermartingale
  have hM := isENNSupermartingale_lintegral_prod_of_hasCondLaw (π := π)
    (q := fun θ _ _ y ↦ f θ y / f θ₀ y) hX.measurable
    (fun _ ↦ hr.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))) hX.hasCondLaw
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun θ ↦ by
      have hrθ : Measurable fun y ↦ f θ y / f θ₀ y := hr.comp measurable_prodMk_left
      rw [lintegral_withDensity_eq_lintegral_mul _ hf₀ hrθ]
      exact (lintegral_mono fun y ↦ ENNReal.mul_div_le).trans (hf1 θ)
  -- the observations are almost surely points at which the density of `θ₀` does not vanish
  have h0 : ∀ᵐ ω ∂P, ∀ k, f θ₀ (X k ω) ≠ 0 := ae_all_iff.2 fun k ↦
    (hX.ae_comp_iff (p := fun _ y ↦ f θ₀ y ≠ 0)
      ((hf₀.comp measurable_snd) (measurableSet_singleton 0).compl)).2
        (ae_of_all _ fun _ ↦ (ae_withDensity_iff hf₀).2 (ae_of_all _ fun _ h ↦ h))
  refine hM.congr (fun n ↦ ?_) fun n ↦ ?_
  · exact (measurable_mixtureLikelihoodRatio hf θ₀).comp
      (Filtration.measurable_initSeg_comp hX.measurable le_rfl)
  · rw [quasiSure_singleton]
    filter_upwards [h0] with ω hω
    rw [mixtureLikelihoodRatio_eq_lintegral π fun i ↦ by simpa using hω i]
    simp only [initSeg_apply]
    exact lintegral_congr fun θ ↦
      (Fin.prod_univ_eq_prod_range (fun k ↦ f θ (X k ω) / f θ₀ (X k ω)) n).symm

end ProbabilityTheory
