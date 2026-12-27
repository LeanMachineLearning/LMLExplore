/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.Sequence
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.Probability.Martingale.LikelihoodRatio.Mixture.Density

import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Martingale.ExactVille

/-!
# Extended Ville confidence sequences

Let `f θ` be densities with respect to a measure `ρ` and let `π` be a prior on the parameters,
possibly of infinite mass. The mixture likelihood ratio of a sample `y` of size `n` against `θ₀` is
`L n θ₀ = (∫⁻ θ, ∏ i, f θ (y i) ∂π) / ∏ i, f θ₀ (y i)`. For a prior of infinite mass its initial
value is infinite, but it is an `ℝ≥0∞`-valued supermartingale, to which the extended Ville
inequality from the time `1` applies [WR23]. The bound of this inequality at the level `c` is the
calibration `g θ₀ c`, the mean of `min (L 1 θ₀ / c) 1` for one observation of density `f θ₀`. The
*extended Ville set* at level `α` of the sample is the set of the parameters `θ₀` with
`α ≤ g θ₀ (L n θ₀)` [CKC25]. Over the sample sizes `n ≥ 1`, these sets form a confidence sequence.

## Main definitions

* `ProbabilityTheory.extendedVilleCalibration ρ f π θ₀ c`: the calibration `g θ₀ c`.
* `ProbabilityTheory.extendedVilleSet ρ f π α y`: the extended Ville set at level `α` of the finite
  sample `y`.

## Main statements

* `ProbabilityTheory.extendedVilleCalibration_eq_lintegral_min`: for a density `f θ₀` that is
  almost everywhere measurable and almost everywhere finite for `ρ`, the calibration is
  `∫⁻ z, min (f θ₀ z) (c⁻¹ * ∫⁻ θ, f θ z ∂π) ∂ρ`.
* `ProbabilityTheory.measure_exists_notMem_extendedVilleSet_le`: let the densities be jointly
  measurable in the parameter and the observation, with total mass at most `1`, let the prior be
  s-finite, and let the marginal density `∫⁻ θ, f θ z ∂π` of one observation be positive and finite
  almost everywhere under `θ₀`. If the conditional law of every observation given the past has the
  density `f θ₀`, then the probability that the set of the first `n` observations misses `θ₀` for
  some `n ≥ 1` is at most `α`.
* `ProbabilityTheory.isConfSeq_extendedVilleSet`: under these assumptions on the densities, the
  prior and the marginal density, the latter for every parameter `θ₀`, and for an adapted sequence
  of observations, the sets of the first `n` observations, with the set of all the parameters at
  `n = 0`, are a confidence sequence at level `α`.

## Implementation notes

In [CKC25] the sets are defined through the level `c` at which `g θ₀ c = α`. The definition used
here does not need the existence of this level.

`ProbabilityTheory.extendedVilleCalibration` and `ProbabilityTheory.extendedVilleSet` are adapted
from `EValuesResearch/Results/ExtendedVille/Basic.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`. The proof of coverage there is for independent Gaussian observations.

## References

* [CKC25] S. Cortinovis, V. Kilian and F. Caron, *Confidence sequences with informative,
  bounded-influence priors*, arXiv:2506.22925v3.
* [WR23] H. Wang and A. Ramdas, *The extended Ville's inequality for nonintegrable nonnegative
  supermartingales*, arXiv:2304.01163v3.
-/

public section

open MeasureTheory Function Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω Θ 𝓨 ι : Type*} {mΩ : MeasurableSpace Ω} {mΘ : MeasurableSpace Θ}
  {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝓨}
  {ρ : Measure 𝓨} {f : Θ → 𝓨 → ℝ≥0∞} {π : Measure Θ} {θ₀ : Θ} {α β c : ℝ≥0∞} [Fintype ι]

/-! ### The calibration -/

/-- The **calibration** of the extended Ville sets, for the densities `f θ` with respect to `ρ` and
the prior `π`: the mean of `min (L / c) 1`, where `L` is the mixture likelihood ratio against `θ₀`
of one observation of density `f θ₀`. It is the bound of the extended Ville inequality from the time
`1` on the probability that the mixture likelihood ratio reaches `c`. -/
noncomputable def extendedVilleCalibration (ρ : Measure 𝓨) (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ)
    (θ₀ : Θ) (c : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, min (mixtureLikelihoodRatio f π (fun _ : Fin 1 ↦ z) θ₀ / c) 1 ∂ρ.withDensity (f θ₀)

/-- The calibration is the mean under `θ₀` of the truncated ratio `min (L / c) 1`. -/
theorem extendedVilleCalibration_def (ρ : Measure 𝓨) (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ) (θ₀ : Θ)
    (c : ℝ≥0∞) :
    extendedVilleCalibration ρ f π θ₀ c =
      ∫⁻ z, min (mixtureLikelihoodRatio f π (fun _ : Fin 1 ↦ z) θ₀ / c) 1 ∂ρ.withDensity (f θ₀) :=
  (rfl)

/-- The calibration is a nonincreasing function of the level. -/
theorem antitone_extendedVilleCalibration (ρ : Measure 𝓨) (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ)
    (θ₀ : Θ) : Antitone (extendedVilleCalibration ρ f π θ₀) :=
  fun _ _ h ↦ lintegral_mono fun _ ↦ min_le_min_right 1 (ENNReal.div_le_div_left h _)

/-- The calibration is a measurable function of the level. -/
@[fun_prop]
theorem measurable_extendedVilleCalibration (ρ : Measure 𝓨) (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ)
    (θ₀ : Θ) : Measurable (extendedVilleCalibration ρ f π θ₀) :=
  (antitone_extendedVilleCalibration ρ f π θ₀).measurable

/-- The calibration vanishes at the level `∞`. -/
@[simp]
theorem extendedVilleCalibration_top (ρ : Measure 𝓨) (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ) (θ₀ : Θ) :
    extendedVilleCalibration ρ f π θ₀ ∞ = 0 := by
  simp [extendedVilleCalibration_def]

/-- For densities that are jointly measurable in the parameter and the observation and an s-finite
prior, the calibration at the level `0` is the measure under `θ₀` of the points at which the mixture
likelihood ratio is not `0`. -/
theorem extendedVilleCalibration_zero [SFinite π] (hf : Measurable (uncurry f)) (ρ : Measure 𝓨)
    (θ₀ : Θ) :
    extendedVilleCalibration ρ f π θ₀ 0 =
      ρ.withDensity (f θ₀) {z | mixtureLikelihoodRatio f π (fun _ : Fin 1 ↦ z) θ₀ ≠ 0} :=
  lintegral_min_div_zero (by fun_prop)

/-- For a density `f θ₀` that is almost everywhere measurable and almost everywhere finite for `ρ`,
the calibration is the integral with respect to `ρ` of the minimum of `f θ₀` and of the marginal
density divided by the level. -/
theorem extendedVilleCalibration_eq_lintegral_min (hf : AEMeasurable (f θ₀) ρ)
    (hf_top : ∀ᵐ z ∂ρ, f θ₀ z ≠ ∞) (π : Measure Θ) (c : ℝ≥0∞) :
    extendedVilleCalibration ρ f π θ₀ c = ∫⁻ z, min (f θ₀ z) (c⁻¹ * ∫⁻ θ, f θ z ∂π) ∂ρ := by
  rw [extendedVilleCalibration_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hf
    (hf_top.mono fun _ hz ↦ hz.lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [hf_top] with z hz
  rcases eq_or_ne (f θ₀ z) 0 with h0 | h0
  · simp [h0]
  · simp only [Pi.mul_apply, mixtureLikelihoodRatio_unique, mul_min, mul_one]
    rw [min_comm, ← mul_div_assoc, ENNReal.mul_div_cancel h0 hz, div_eq_mul_inv, mul_comm]

/-! ### The sets -/

/-- The **extended Ville set** at level `α` of the finite sample `y`, for the densities `f θ` with
respect to `ρ` and the prior `π`, possibly of infinite mass: the set of the parameters `θ₀` for
which the calibration `ProbabilityTheory.extendedVilleCalibration`, evaluated at the mixture
likelihood ratio of the sample against `θ₀`, is at least `α` [CKC25]. -/
def extendedVilleSet (ρ : Measure 𝓨) (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ) (α : ℝ≥0∞) (y : ι → 𝓨) :
    Set Θ :=
  {θ₀ | α ≤ extendedVilleCalibration ρ f π θ₀ (mixtureLikelihoodRatio f π y θ₀)}

/-- Membership in the extended Ville set. -/
@[simp]
theorem mem_extendedVilleSet_iff {y : ι → 𝓨} :
    θ₀ ∈ extendedVilleSet ρ f π α y ↔
      α ≤ extendedVilleCalibration ρ f π θ₀ (mixtureLikelihoodRatio f π y θ₀) := Iff.rfl

/-- The extended Ville sets are nonincreasing in the level. -/
@[gcongr]
theorem extendedVilleSet_subset_of_le (hαβ : α ≤ β) (y : ι → 𝓨) :
    extendedVilleSet ρ f π β y ⊆ extendedVilleSet ρ f π α y := fun θ₀ h ↦ by
  rw [mem_extendedVilleSet_iff] at h ⊢
  exact hαβ.trans h

/-- At level `0`, the extended Ville set contains every parameter. -/
@[simp]
theorem extendedVilleSet_zero (ρ : Measure 𝓨) (f : Θ → 𝓨 → ℝ≥0∞) (π : Measure Θ) (y : ι → 𝓨) :
    extendedVilleSet ρ f π 0 y = univ := by
  ext
  simp

/-- For densities that are jointly measurable in the parameter and the observation and an s-finite
prior, the samples whose extended Ville set contains `θ₀` form a measurable set. -/
theorem measurableSet_setOf_mem_extendedVilleSet [SFinite π] (hf : Measurable (uncurry f))
    (ρ : Measure 𝓨) (α : ℝ≥0∞) (θ₀ : Θ) :
    MeasurableSet {y : ι → 𝓨 | θ₀ ∈ extendedVilleSet ρ f π α y} := by
  simp only [mem_extendedVilleSet_iff]
  exact measurableSet_le measurable_const ((measurable_extendedVilleCalibration ρ f π θ₀).comp
    (measurable_mixtureLikelihoodRatio hf θ₀))

/-! ### Coverage -/

/-- **Coverage of the extended Ville sets** [CKC25, WR23]. Let the densities `f θ` be jointly
measurable in the parameter and the observation, with total mass at most `1` for `ρ`, let the prior
`π` be s-finite, possibly of infinite mass, and let the marginal density `∫⁻ θ, f θ z ∂π` be
positive and finite for almost every `z` under `θ₀`. If the conditional law of every observation
given the past has the density `f θ₀`, then the probability that the extended Ville set at level `α`
of the first `n` observations misses `θ₀` for some `n ≥ 1` is at most `α`. -/
theorem measure_exists_notMem_extendedVilleSet_le [SFinite π] (hf : Measurable (uncurry f))
    (hf1 : ∀ θ, ∫⁻ z, f θ z ∂ρ ≤ 1)
    (hπ : ∀ᵐ z ∂ρ.withDensity (f θ₀), ∫⁻ θ, f θ z ∂π ≠ 0 ∧ ∫⁻ θ, f θ z ∂π ≠ ∞)
    (hX : HasCondLaws X (fun _ _ ↦ ρ.withDensity (f θ₀)) ℱ P) (α : ℝ≥0∞) :
    P {ω | ∃ n ≥ 1, θ₀ ∉ extendedVilleSet ρ f π α (initSeg n (X · ω))} ≤ α := by
  have := hX.isProbabilityMeasure
  have hf₀ : Measurable (f θ₀) := hf.of_uncurry_left
  have hm : Measurable fun z ↦ ∫⁻ θ, f θ z ∂π := hf.lintegral_prod_left'
  -- the likelihood ratio of one observation is almost surely positive and finite
  have hM₁ : ∀ᵐ ω ∂P, mixtureLikelihoodRatio f π (initSeg 1 (X · ω)) θ₀ ≠ 0 ∧
      mixtureLikelihoodRatio f π (initSeg 1 (X · ω)) θ₀ ≠ ∞ := by
    have hae : ∀ᵐ z ∂ρ.withDensity (f θ₀),
        (∫⁻ θ, f θ z ∂π) / f θ₀ z ≠ 0 ∧ (∫⁻ θ, f θ z ∂π) / f θ₀ z ≠ ∞ := by
      filter_upwards [hπ, ae_withDensity_ne_zero_and_ne_top hf₀.aemeasurable
        ((hf1 θ₀).trans_lt ENNReal.one_lt_top).ne] with z hz hz'
      exact ⟨by simp [ENNReal.div_eq_zero_iff, hz.1, hz'.2], ENNReal.div_ne_top hz.2 hz'.1⟩
    have hs : MeasurableSet {z | (∫⁻ θ, f θ z ∂π) / f θ₀ z ≠ 0 ∧ (∫⁻ θ, f θ z ∂π) / f θ₀ z ≠ ∞} :=
      ((hm.div hf₀) (measurableSet_singleton 0).compl).inter
        ((hm.div hf₀) (measurableSet_singleton ∞).compl)
    simpa using (hX.ae_comp_iff (n := 0) (measurable_snd hs)).2 (ae_of_all _ fun _ ↦ hae)
  -- the calibration is the bound of the extended Ville inequality
  have hg (c : ℝ≥0∞) : ∫⁻ ω, min (mixtureLikelihoodRatio f π (initSeg 1 (X · ω)) θ₀ / c) 1 ∂P =
      extendedVilleCalibration ρ f π θ₀ c := by
    have hF : Measurable fun z ↦ min ((∫⁻ θ, f θ z ∂π) / f θ₀ z / c) 1 :=
      ((hm.div hf₀).div_const c).min measurable_const
    simpa [extendedVilleCalibration_def] using (hX.hasCondLaw 0).lintegral_comp
      (fun _ z ↦ min ((∫⁻ θ, f θ z ∂π) / f θ₀ z / c) 1) (hF.comp measurable_snd)
  have h := (isENNSupermartingale_mixtureLikelihoodRatio (π := π) hf hf1 hX
    ).measure_exists_lintegral_min_div_le_le (mem_singleton P) (hM₁.mono fun _ h ↦ h.1)
      (hM₁.mono fun _ h ↦ h.2) α
  simp only [hg] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨n, hn, h⟩
  rw [mem_extendedVilleSet_iff, not_le] at h
  exact ⟨n, hn, h.le⟩

/-- **The extended Ville sets are a confidence sequence** [CKC25, WR23]. Let the densities `f θ` be
jointly measurable in the parameter and the observation, with total mass at most `1` for `ρ`, let
the prior `π` be s-finite, possibly of infinite mass, and let the marginal density `∫⁻ θ, f θ z ∂π`
be positive and finite for almost every `z` under every parameter. For an adapted sequence of
observations, `X k` being `ℱ (k + 1)`-measurable for every `k`, the extended Ville sets at level `α`
of the first `n` observations, with the set of all the parameters at `n = 0`, are a confidence
sequence at level `α` for the parameter `θ` of the laws under which the conditional law of every
observation given the past has the density `f θ`. -/
theorem isConfSeq_extendedVilleSet [SFinite π] (hf : Measurable (uncurry f))
    (hf1 : ∀ θ, ∫⁻ z, f θ z ∂ρ ≤ 1)
    (hπ : ∀ θ₀, ∀ᵐ z ∂ρ.withDensity (f θ₀), ∫⁻ θ, f θ z ∂π ≠ 0 ∧ ∫⁻ θ, f θ z ∂π ≠ ∞)
    (hX : ∀ k, Measurable[ℱ (k + 1)] (X k)) (α : ℝ≥0∞) :
    IsConfSeq
      (fun n ω ↦ if n = 0 then univ else extendedVilleSet ρ f π α (initSeg n (X · ω))) ℱ
      (fun θ ↦ sequentialNull (fun _ _ ↦ {ρ.withDensity (f θ)}) X ℱ) α := by
  refine ⟨fun θ n ↦ ?_, fun θ P hP ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simpa [hn] using Filtration.measurable_initSeg_comp hX le_rfl
        (measurableSet_setOf_mem_extendedVilleSet hf ρ α θ)
  · refine (measure_mono ?_).trans (measure_exists_notMem_extendedVilleSet_le hf hf1 (hπ θ)
      ((mem_sequentialNull_singleton_iff hX).1 hP) α)
    rintro ω ⟨n, h⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp at h
    · exact ⟨n, Nat.one_le_iff_ne_zero.2 hn, by simpa only [hn, ↓reduceIte] using h⟩

end ProbabilityTheory
