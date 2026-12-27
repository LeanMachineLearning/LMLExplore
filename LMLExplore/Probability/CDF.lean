/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf

/-!
# Distribution functions: measurability, values at the rationals, maxima, and the mean

The distribution function `cdf μ` of a probability measure `μ` on `ℝ`, at a fixed point, is a
measurable function of `μ`.

Conversely, `μ` is a measurable function of the values of `cdf μ` at the rational numbers, which are
a point of the standard Borel space `ℚ → ℝ`. So a random probability measure on `ℝ` can be replaced
by a random variable with values in a standard Borel space. The function is Mathlib's
`stieltjesOfMeasurableRat`, which extends a function on `ℚ` that has the properties of a
distribution function to a function on `ℝ`: it gives back `cdf μ` from its values at the rationals.

The distribution function of the maximum of finitely many real random variables `Z_j` is
`u ↦ P(∀ j, Z_j ≤ u)`, without any independence.

The mean of an integrable real random variable `Z` with distribution function `F`, under a
probability measure, is `∫ (𝟙{0 < u} - F u) du`. Mathlib's layer cake formula
`MeasureTheory.Integrable.integral_eq_integral_meas_lt` is for nonnegative variables.

## Main statements

* `Measurable.cdf`: the distribution function at a point of a measurable family of probability
  measures is measurable.
* `ProbabilityTheory.stieltjesOfMeasurableRat_eq_cdf`: `stieltjesOfMeasurableRat` extends the
  restriction of a distribution function to the rationals to this distribution function.
* `ProbabilityTheory.exists_isMarkovKernel_cdf_ratCast_eq`: a Markov kernel from `ℚ → ℝ` to `ℝ`
  that maps the restriction to the rationals of the distribution function of every probability
  measure to this measure.
* `ProbabilityTheory.cdf_map_iSup`: the distribution function of the maximum of finitely many almost
  everywhere measurable real random variables, at least one, under a probability measure.
* `ProbabilityTheory.integral_indicator_sub_cdf_map`: the mean of an integrable real random variable
  under a probability measure, as an integral of its distribution function. The integrand is
  integrable by `ProbabilityTheory.integrable_indicator_sub_cdf_map`.

## Implementation notes

The Markov kernel is adapted from `EValuesResearch/ForLMLExplore/Probability/Kernel/RatCDF.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and the formula for the mean from
`EValuesResearch/ForLMLExplore/MeasureTheory/Integral/DistributionFunction.lean` there.
-/

public section

open MeasureTheory Set Filter

variable {α : Type*} {mα : MeasurableSpace α}

/-- The distribution function at a point `x` of a measurable family of probability measures is
measurable. -/
@[fun_prop]
theorem Measurable.cdf {μ : α → Measure ℝ} [∀ a, IsProbabilityMeasure (μ a)] (hμ : Measurable μ)
    (x : ℝ) : Measurable fun a ↦ ProbabilityTheory.cdf (μ a) x := by
  simp_rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  exact ((Measure.measurable_coe measurableSet_Iic).comp hμ).ennreal_toReal

namespace ProbabilityTheory

/-- The restriction to the rationals of a distribution function has the properties that are asked of
a distribution function on the rationals. -/
theorem isRatStieltjesPoint_of_eq_cdf {f : α → ℚ → ℝ} {a : α} {μ : Measure ℝ}
    (h : ∀ q : ℚ, f a q = cdf μ q) : IsRatStieltjesPoint f a := by
  have hfa : f a = fun q : ℚ ↦ cdf μ q := funext h
  refine ⟨?_, ?_, ?_, fun q ↦ ?_⟩ <;> rw [hfa]
  · exact (monotone_cdf μ).comp Rat.cast_mono
  · exact (tendsto_cdf_atTop μ).comp (tendsto_ratCast_atTop_iff.2 tendsto_id)
  · exact (tendsto_cdf_atBot μ).comp (tendsto_ratCast_atBot_iff.2 tendsto_id)
  · -- `q < r` in `ℚ` or in `ℝ`: the infimum is over the same rationals
    refine Eq.trans ?_ ((cdf μ).iInf_rat_gt_eq q)
    exact (Equiv.subtypeEquivRight fun r ↦ (Rat.cast_lt (K := ℝ)).symm).iInf_congr fun _ ↦ rfl

/-- **A distribution function is determined by its values at the rationals**: Mathlib's
`stieltjesOfMeasurableRat` extends these values to the distribution function. -/
theorem stieltjesOfMeasurableRat_eq_cdf {f : α → ℚ → ℝ} (hf : Measurable f) {a : α}
    {μ : Measure ℝ} (h : ∀ q : ℚ, f a q = cdf μ q) :
    stieltjesOfMeasurableRat f hf a = cdf μ := by
  ext x
  rw [← StieltjesFunction.iInf_rat_gt_eq, ← StieltjesFunction.iInf_rat_gt_eq]
  refine iInf_congr fun r ↦ ?_
  rw [stieltjesOfMeasurableRat_eq,
    toRatCDF_of_isRatStieltjesPoint (isRatStieltjesPoint_of_eq_cdf h), h]

/-- **Probability measures from their distribution functions at the rationals.** There is a Markov
kernel `γ` from `ℚ → ℝ` to `ℝ` with `γ (fun q ↦ cdf μ q) = μ` for every probability measure `μ` on
the line: a probability measure on the line is a measurable function of the values of its
distribution function at the rationals. -/
theorem exists_isMarkovKernel_cdf_ratCast_eq : ∃ γ : Kernel (ℚ → ℝ) ℝ, IsMarkovKernel γ ∧
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], γ (fun q ↦ cdf μ q) = μ := by
  have hid : Measurable (id : (ℚ → ℝ) → ℚ → ℝ) := measurable_id
  refine ⟨⟨fun y ↦ (stieltjesOfMeasurableRat id hid y).measure,
    measurable_measure_stieltjesOfMeasurableRat hid⟩,
    ⟨fun y ↦ instIsProbabilityMeasure_stieltjesOfMeasurableRat hid y⟩, fun μ _ ↦ ?_⟩
  rw [Kernel.coe_mk, stieltjesOfMeasurableRat_eq_cdf (μ := μ) hid (by simp), measure_cdf]

/-! ### The distribution function of a maximum -/

/-- For almost everywhere measurable real random variables `Z j` under a probability measure,
indexed by a nonempty finite type, the distribution function of `max_j Z_j` is
`u ↦ P(∀ j, Z_j ≤ u)`. -/
theorem cdf_map_iSup {ι : Type*} [Finite ι] [Nonempty ι] {P : Measure α} [IsProbabilityMeasure P]
    {Z : ι → α → ℝ} (hZ : ∀ j, AEMeasurable (Z j) P) (u : ℝ) :
    cdf (P.map fun ω ↦ ⨆ j, Z j ω) u = P.real {ω | ∀ j, Z j ω ≤ u} := by
  rw [Measure.cdf_map P _ (.iSup hZ)]
  congr 1
  ext ω
  simp [ciSup_le_iff (finite_range _).bddAbove]

/-! ### The mean from the distribution function -/

/-- For every real number `z`, the function `u ↦ 𝟙{0 < u} - 𝟙{z ≤ u}` is integrable, its integral
is `z`, and the integral of its absolute value is `|z|`. -/
private lemma integral_indicator_Ioi_sub_indicator_Ici (z : ℝ) :
    Integrable (fun u : ℝ ↦ (Ioi 0).indicator (1 : ℝ → ℝ) u - (Ici z).indicator 1 u) ∧
      ∫ u : ℝ, ((Ioi 0).indicator (1 : ℝ → ℝ) u - (Ici z).indicator 1 u) = z ∧
      ∫ u : ℝ, ‖(Ioi 0).indicator (1 : ℝ → ℝ) u - (Ici z).indicator 1 u‖ = ‖z‖ := by
  rcases lt_or_ge 0 z with hz | hz
  · have h (u : ℝ) : (Ioi 0).indicator (1 : ℝ → ℝ) u - (Ici z).indicator 1 u =
        (Ioo 0 z).indicator 1 u := by
      simp only [indicator_apply, mem_Ioi, mem_Ici, mem_Ioo, Pi.one_apply]
      grind
    simp_rw [h, norm_indicator_eq_indicator_norm]
    refine ⟨?_, ?_, ?_⟩
    · exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
    · simp [integral_indicator_one measurableSet_Ioo, hz.le]
    · simp [integral_indicator measurableSet_Ioo, hz.le, abs_of_pos hz]
  · have h (u : ℝ) : (Ioi 0).indicator (1 : ℝ → ℝ) u - (Ici z).indicator 1 u =
        -(Icc z 0).indicator 1 u := by
      simp only [indicator_apply, mem_Ioi, mem_Ici, mem_Icc, Pi.one_apply]
      grind
    simp_rw [h, norm_neg, norm_indicator_eq_indicator_norm]
    refine ⟨?_, ?_, ?_⟩
    · exact ((integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))).neg
    · simp [integral_neg, integral_indicator_one measurableSet_Icc, hz]
    · simp [integral_indicator measurableSet_Icc, hz, abs_of_nonpos hz]

variable {P : Measure α} {Z : α → ℝ}

/-- For an integrable `Z`, the function `(ω, u) ↦ 𝟙{0 < u} - 𝟙{Z ω ≤ u}` is integrable for the
product of the measure with the Lebesgue measure. -/
private lemma integrable_prod_indicator_sub_indicator (hZ : Integrable Z P) :
    Integrable (fun p : α × ℝ ↦ (Ioi 0).indicator (1 : ℝ → ℝ) p.2 - (Ici (Z p.1)).indicator 1 p.2)
      (P.prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨ae_of_all _ fun ω ↦
    (integral_indicator_Ioi_sub_indicator_Ici (Z ω)).1, ?_⟩
  · refine ((measurable_one.indicator measurableSet_Ioi).comp
      measurable_snd).aestronglyMeasurable.sub ?_
    exact aestronglyMeasurable_const.indicator₀ (s := {p : α × ℝ | Z p.1 ≤ p.2})
      (f := fun _ ↦ (1 : ℝ))
      (nullMeasurableSet_le hZ.aemeasurable.comp_fst measurable_snd.aemeasurable)
  · simp_rw [(integral_indicator_Ioi_sub_indicator_Ici _).2.2]
    exact hZ.norm

/-- Under a probability measure, the mean of `𝟙{0 < u} - 𝟙{Z ≤ u}` is `𝟙{0 < u} - F u`, where `F`
is the distribution function of `Z`. -/
private lemma integral_indicator_sub_indicator [IsProbabilityMeasure P] (hZ : AEMeasurable Z P)
    (u : ℝ) :
    ∫ ω, ((Ioi 0).indicator (1 : ℝ → ℝ) u - (Ici (Z ω)).indicator 1 u) ∂P =
      (Ioi 0).indicator 1 u - cdf (P.map Z) u := by
  have h : NullMeasurableSet (Z ⁻¹' Iic u) P := hZ.nullMeasurable measurableSet_Iic
  have h1 (ω : α) : (Ici (Z ω)).indicator (1 : ℝ → ℝ) u = (Z ⁻¹' Iic u).indicator 1 ω := by
    simp only [indicator, mem_Ici, mem_preimage, mem_Iic, Pi.one_apply]
  have h2 : Integrable ((Z ⁻¹' Iic u).indicator (1 : α → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator₀ h
  simp_rw [h1]
  rw [integral_sub (integrable_const _) h2, integral_indicator₀ h, Measure.cdf_map P Z hZ]
  simp

/-- For an integrable real random variable `Z` under a probability measure, with distribution
function `F`, the function `u ↦ 𝟙{0 < u} - F u` is integrable. Its integral is the mean of `Z`: see
`ProbabilityTheory.integral_indicator_sub_cdf_map`. -/
theorem integrable_indicator_sub_cdf_map [IsProbabilityMeasure P] (hZ : Integrable Z P) :
    Integrable fun u ↦ (Ioi 0).indicator 1 u - cdf (P.map Z) u := by
  simpa only [integral_indicator_sub_indicator hZ.aemeasurable] using
    (integrable_prod_indicator_sub_indicator hZ).integral_prod_right

/-- **The mean from the distribution function**: an integrable real random variable `Z` under a
probability measure, with distribution function `F`, has mean `∫ (𝟙{0 < u} - F u) du`. -/
theorem integral_indicator_sub_cdf_map [IsProbabilityMeasure P] (hZ : Integrable Z P) :
    ∫ u, ((Ioi 0).indicator 1 u - cdf (P.map Z) u) = ∫ ω, Z ω ∂P := by
  simp_rw [← integral_indicator_sub_indicator hZ.aemeasurable]
  rw [← integral_integral_swap (integrable_prod_indicator_sub_indicator hZ)]
  simp_rw [(integral_indicator_Ioi_sub_indicator_Ici _).2.1]

end ProbabilityTheory
