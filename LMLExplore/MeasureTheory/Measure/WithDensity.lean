/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import LMLExplore.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Measures with density: comparisons on a sub-σ-algebra and normalization

For a sub-σ-algebra `m` and two densities `f g : Ω → ℝ≥0∞`, the inequality
`∫⁻ ω in s, f ω ∂μ ≤ ∫⁻ ω in s, g ω ∂μ` for every `m`-measurable `s` says that `f` is at most `g`
"conditionally on `m`", with no integrability assumption and no conditional expectation. It is the
inequality `(μ.withDensity f).trim hm ≤ (μ.withDensity g).trim hm` between the restrictions of the
two measures with densities to `m`, and it extends from indicators to every `m`-measurable weight
`Y : Ω → ℝ≥0∞`: `∫⁻ Y * f ≤ ∫⁻ Y * g`. This is how a known factor is pulled out of a conditional
expectation in `ℝ≥0∞`, the step behind every bound on a product of a predictable factor and a
conditionally bounded increment. In the same way, if the measure of density `f` with respect to `ν`
is at most `μ` on `m`, then `∫⁻ Y * f ∂ν ≤ ∫⁻ Y ∂μ` for every `m`-measurable `Y`: this is a change
of measure for the functions known at `m`.

The file also collects integration identities against measures with density: exchanging the
density and the integrand, inverting a density, and normalizing a density by its integral when
that integral is finite, which holds whether or not that integral vanishes (the form of Bayes'
formula, where the normalizing constant is the marginal density of the data).

For two measures `μ ≤ ν`, a density with the same finite integral against both shows that they agree
where it does not vanish. So a measure `μ.withDensity f ≤ ν` is equal to `ν` as soon as the integral
of `f⁻¹` against `ν` is at most the mass of `μ`, which is its integral against `μ.withDensity f`.

## Main statements

* `MeasureTheory.withDensity_trim_le_withDensity_trim_iff`,
  `MeasureTheory.withDensity_trim_eq_withDensity_trim_iff`: the set-integral comparisons over the
  `m`-measurable sets are the comparisons of the trimmed measures with densities.
* `MeasureTheory.lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le`,
  `MeasureTheory.lintegral_mul_eq_lintegral_mul_of_forall_setLIntegral_eq`: they extend to
  `m`-measurable weights.
* `MeasureTheory.setLIntegral_mul_le_setLIntegral_mul_of_forall_setLIntegral_le`,
  `MeasureTheory.setLIntegral_mul_eq_setLIntegral_mul_of_forall_setLIntegral_eq`: the same over an
  `m`-measurable set.
* `MeasureTheory.lintegral_mul_le_lintegral_of_trim_withDensity_le`,
  `MeasureTheory.lintegral_mul_eq_lintegral_of_trim_withDensity_eq`: if the restriction to `m` of
  the measure of density `f` with respect to `ν` is at most that of `μ`, then
  `∫⁻ Y * f ∂ν ≤ ∫⁻ Y ∂μ` for every `m`-measurable `Y`, and the same with equalities.
* `MeasureTheory.lintegral_mul_setLIntegral_le_lintegral_setLIntegral`: if the measures `P u` have
  densities at least `ℓ u` with respect to `ν` on `m`, then on `m` the mixture
  `∫ P u (· ∩ A u) ρ(du)` of their restrictions to events `A u` of `m` has a density at least
  `ω ↦ ∫⁻ u in {u | ω ∈ A u}, ℓ u ω ∂ρ`, for s-finite `ν` and `ρ` and jointly measurable `ℓ` and
  `A`.
* `MeasureTheory.lintegral_withDensity_inv_eq_lintegral_div`: integrating against the measure of
  density `X⁻¹` is integrating `Y / X`.
* `MeasureTheory.lintegral_withDensity_comm`: integrating `f` against the measure of density `g`
  is integrating `g` against the measure of density `f`.
* `MeasureTheory.withDensity_add_withDensity_one_sub`: the densities `h ≤ 1` and `1 - h` split a
  measure into two.
* `MeasureTheory.isFiniteMeasure_withDensity_of_le_one`: a density at most `1` with respect to a
  finite measure defines a finite measure.
* `MeasureTheory.withDensity_apply_univ`: the total mass of the measure of density `f` is the
  integral of `f`.
* `MeasureTheory.ae_withDensity_ne_zero_and_ne_top`: an almost everywhere measurable density `f`
  with a finite integral is positive and finite almost everywhere for the measure of density `f`.
* `MeasureTheory.isProbabilityMeasure_withDensity_ofReal_div_integral`: a real function that is
  almost everywhere nonnegative and has a nonzero integral, divided by this integral, is the density
  of a probability measure.
* `MeasureTheory.integral_smul_integral_withDensity_ofReal_div_integral`: for `q` integrable and
  almost everywhere nonnegative, the Bochner integral of `g` against the measure of density
  `q / ∫ q`, times `∫ q`, is `∫ q • g`. This holds also when `∫ q = 0`.
* `MeasureTheory.withDensity_inv_div`: for `f` finite almost everywhere, the measure of density
  `(f / g)⁻¹` with respect to `μ.withDensity f` has density `g` on the support of `f` with respect
  to `μ`.
* `MeasureTheory.withDensity_inv_same_eq_restrict_support`: for `f` finite almost everywhere, the
  measure of density `f⁻¹` with respect to `μ.withDensity f` is the restriction of `μ` to the
  support of `f`.
* `MeasureTheory.restrict_support_eq_of_le_of_lintegral_le`: if `μ ≤ ν` and
  `∫⁻ f ∂ν ≤ ∫⁻ f ∂μ < ∞`, then `μ` and `ν` have the same restriction to the support of `f`.
* `MeasureTheory.withDensity_eq_of_le_of_lintegral_inv_le`: if `μ.withDensity f ≤ ν` with `μ`
  finite, `μ ≪ ν` and `f` finite `ν`-almost everywhere, and `∫⁻ f⁻¹ ∂ν ≤ μ univ`, then
  `μ.withDensity f = ν`.
* `MeasureTheory.MeasurePreserving.map_withDensity_of_involutive`: for a measure-preserving
  involution `T`, the image of the measure of density `f` is the measure of density `f ∘ T`.
* `MeasureTheory.MeasurePreserving.withDensity_add_comp_div_two`: for a measure-preserving
  involution `T`, the measure of density `(f + f ∘ T) / 2` is the average of the measure of density
  `f` and its image under `T`.
* `MeasureTheory.lintegral_mul_lintegral_withDensity_div`: normalizing an almost everywhere
  measurable density `f` by its integral `c`, assumed finite, the integral of `g` against the
  normalized measure, times `c`, is `∫⁻ f * g`. This holds also when `c = 0`.

## Implementation notes

`MeasureTheory.lintegral_mul_lintegral_withDensity_div` is adapted from
`Grunwald2024Safe/ForLMLExplore/Probability/Kernel/Posterior.lean` in
`RemyDegenne/Grunwald2024Safe` at commit `046a93988376a4016d41d3884eb620bd6a1cb1e5`.
`MeasureTheory.MeasurePreserving.map_withDensity_of_involutive` and
`MeasureTheory.MeasurePreserving.withDensity_add_comp_div_two` are adapted from
`Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/Involution.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `98e5f2c17dfcde007e5117c635f041ae1c762c94`.
`MeasureTheory.lintegral_mul_setLIntegral_le_lintegral_setLIntegral` is adapted from
`EValuesResearch/Results/Atlas/PriceLowerBound.lean` in `RemyDegenne/evalues_research` at commit
`7eebb86`.
-/

public section

open Set Function
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g Y : Ω → ℝ≥0∞}

/-- The restrictions to a sub-σ-algebra `m` of `μ.withDensity f` and `μ.withDensity g` compare
exactly when the set integrals of `f` and `g` over the `m`-measurable sets do. -/
theorem withDensity_trim_le_withDensity_trim_iff (hm : m ≤ mΩ) :
    (μ.withDensity f).trim hm ≤ (μ.withDensity g).trim hm ↔
      ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂μ ≤ ∫⁻ ω in s, g ω ∂μ := by
  refine (@Measure.le_iff Ω m _ _).trans (forall₂_congr fun s hs ↦ ?_)
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
    withDensity_apply _ (hm s hs)]

/-- The restrictions to a sub-σ-algebra `m` of `μ.withDensity f` and `μ.withDensity g` are equal
exactly when the set integrals of `f` and `g` over the `m`-measurable sets are. -/
theorem withDensity_trim_eq_withDensity_trim_iff (hm : m ≤ mΩ) :
    (μ.withDensity f).trim hm = (μ.withDensity g).trim hm ↔
      ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂μ = ∫⁻ ω in s, g ω ∂μ := by
  refine (@Measure.ext_iff Ω m _ _).trans (forall₂_congr fun s hs ↦ ?_)
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs),
    withDensity_apply _ (hm s hs)]

/-- The integral of `Y * f` against an `m`-measurable weight `Y` is the integral of `Y` against the
restriction of `μ.withDensity f` to `m`. -/
theorem lintegral_mul_eq_lintegral_trim_withDensity (hm : m ≤ mΩ) (hf : AEMeasurable f μ)
    (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * f ω ∂μ = ∫⁻ ω, Y ω ∂(μ.withDensity f).trim hm := by
  rw [lintegral_trim hm hY, lintegral_withDensity_eq_lintegral_mul₀ hf
    (hY.mono hm le_rfl).aemeasurable]
  simp_rw [Pi.mul_apply, mul_comm]

/-- If the set integrals of `f` are at most those of `g` over the `m`-measurable sets, then
`∫⁻ Y * f ≤ ∫⁻ Y * g` for every `m`-measurable `Y : Ω → ℝ≥0∞`: the factor `Y`, known given `m`,
can be pulled out. -/
theorem lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (hm : m ≤ mΩ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂μ ≤ ∫⁻ ω in s, g ω ∂μ)
    (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * f ω ∂μ ≤ ∫⁻ ω, Y ω * g ω ∂μ := by
  rw [lintegral_mul_eq_lintegral_trim_withDensity hm hf hY,
    lintegral_mul_eq_lintegral_trim_withDensity hm hg hY]
  exact lintegral_mono' ((withDensity_trim_le_withDensity_trim_iff hm).2 h) le_rfl

/-- If the set integrals of `f` and `g` agree over the `m`-measurable sets, then
`∫⁻ Y * f = ∫⁻ Y * g` for every `m`-measurable `Y : Ω → ℝ≥0∞`. -/
theorem lintegral_mul_eq_lintegral_mul_of_forall_setLIntegral_eq (hm : m ≤ mΩ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂μ = ∫⁻ ω in s, g ω ∂μ)
    (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * f ω ∂μ = ∫⁻ ω, Y ω * g ω ∂μ := by
  rw [lintegral_mul_eq_lintegral_trim_withDensity hm hf hY,
    lintegral_mul_eq_lintegral_trim_withDensity hm hg hY,
    (withDensity_trim_eq_withDensity_trim_iff hm).2 h]

/-- If the set integrals of `f` are at most those of `g` over the `m`-measurable sets, then
`∫⁻ ω in s, Y ω * f ω ∂μ ≤ ∫⁻ ω in s, Y ω * g ω ∂μ` for every `m`-measurable `Y : Ω → ℝ≥0∞` and
`m`-measurable set `s`. -/
theorem setLIntegral_mul_le_setLIntegral_mul_of_forall_setLIntegral_le (hm : m ≤ mΩ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂μ ≤ ∫⁻ ω in s, g ω ∂μ)
    (hY : Measurable[m] Y) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, Y ω * f ω ∂μ ≤ ∫⁻ ω in s, Y ω * g ω ∂μ := by
  rw [← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs)]
  simp_rw [indicator_mul_left]
  exact lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le hm hf hg h (hY.indicator hs)

/-- If the set integrals of `f` and `g` agree over the `m`-measurable sets, then
`∫⁻ ω in s, Y ω * f ω ∂μ = ∫⁻ ω in s, Y ω * g ω ∂μ` for every `m`-measurable `Y : Ω → ℝ≥0∞` and
`m`-measurable set `s`. -/
theorem setLIntegral_mul_eq_setLIntegral_mul_of_forall_setLIntegral_eq (hm : m ≤ mΩ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂μ = ∫⁻ ω in s, g ω ∂μ)
    (hY : Measurable[m] Y) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, Y ω * f ω ∂μ = ∫⁻ ω in s, Y ω * g ω ∂μ := by
  rw [← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs)]
  simp_rw [indicator_mul_left]
  exact lintegral_mul_eq_lintegral_mul_of_forall_setLIntegral_eq hm hf hg h (hY.indicator hs)

/-- **Change of measure on a sub-σ-algebra, without absolute continuity.** If on the σ-algebra `m`
the measure of density `f` with respect to `ν` is at most `μ`, then `∫⁻ Y * f ∂ν ≤ ∫⁻ Y ∂μ` for
every `m`-measurable `Y : Ω → ℝ≥0∞`. -/
theorem lintegral_mul_le_lintegral_of_trim_withDensity_le {ν : Measure Ω} (hm : m ≤ mΩ)
    (hf : AEMeasurable f ν) (h : (ν.withDensity f).trim hm ≤ μ.trim hm) (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * f ω ∂ν ≤ ∫⁻ ω, Y ω ∂μ := by
  rw [lintegral_mul_eq_lintegral_trim_withDensity hm hf hY, ← lintegral_trim hm hY]
  exact lintegral_mono' h le_rfl

/-- **Change of measure on a sub-σ-algebra.** If on the σ-algebra `m` the measure of density `f`
with respect to `ν` is `μ`, then `∫⁻ Y * f ∂ν = ∫⁻ Y ∂μ` for every `m`-measurable
`Y : Ω → ℝ≥0∞`. -/
theorem lintegral_mul_eq_lintegral_of_trim_withDensity_eq {ν : Measure Ω} (hm : m ≤ mΩ)
    (hf : AEMeasurable f ν) (h : (ν.withDensity f).trim hm = μ.trim hm) (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * f ω ∂ν = ∫⁻ ω, Y ω ∂μ := by
  rw [lintegral_mul_eq_lintegral_trim_withDensity hm hf hY, h, lintegral_trim hm hY]

/-- **Densities of a mixture of restrictions.** If the measures `P u` have densities at least `ℓ u`
with respect to `ν` on a sub-σ-algebra `m`, then on `m` the measure `∫ P u (· ∩ A u) ρ(du)` has a
density at least `ω ↦ ∫ ℓ u ω 𝟙{ω ∈ A u} ρ(du)`, for s-finite `ν` and `ρ`, events `A u` of `m`, and
jointly measurable `ℓ` and `A`. -/
theorem lintegral_mul_setLIntegral_le_lintegral_setLIntegral {Θ : Type*} {mΘ : MeasurableSpace Θ}
    (hm : m ≤ mΩ) {ν : Measure Ω} [SFinite ν] {P : Θ → Measure Ω} {ρ : Measure Θ} [SFinite ρ]
    {A : Θ → Set Ω} (hAm : MeasurableSet {p : Θ × Ω | p.2 ∈ A p.1})
    (hA : ∀ u, MeasurableSet[m] (A u)) {ℓ : Θ → Ω → ℝ≥0∞} (hℓm : Measurable (uncurry ℓ))
    (hℓ : ∀ u s, MeasurableSet[m] s → ∫⁻ ω in s, ℓ u ω ∂ν ≤ P u s) (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * ∫⁻ u in {u | ω ∈ A u}, ℓ u ω ∂ρ ∂ν ≤ ∫⁻ u, ∫⁻ ω in A u, Y ω ∂(P u) ∂ρ := by
  classical
  have htrim (u : Θ) : (ν.withDensity (ℓ u)).trim hm ≤ (P u).trim hm := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs, withDensity_apply _ (hm s hs)]
    exact hℓ u s hs
  have hAω (ω : Ω) : MeasurableSet {u | ω ∈ A u} := measurable_prodMk_right hAm
  have hℓω (ω : Ω) : Measurable (ℓ · ω) := hℓm.comp measurable_prodMk_right
  have hind : (fun p : Ω × Θ ↦ (A p.2).indicator Y p.1) =
      {p : Ω × Θ | p.1 ∈ A p.2}.indicator fun p ↦ Y p.1 := by
    ext p
    simp [indicator_apply]
  calc ∫⁻ ω, Y ω * ∫⁻ u in {u | ω ∈ A u}, ℓ u ω ∂ρ ∂ν
      = ∫⁻ ω, ∫⁻ u, (A u).indicator Y ω * ℓ u ω ∂ρ ∂ν := by
        refine lintegral_congr fun ω ↦ ?_
        rw [← lintegral_const_mul _ (hℓω ω), ← lintegral_indicator (hAω ω)]
        simp [indicator_apply]
    _ = ∫⁻ u, ∫⁻ ω, (A u).indicator Y ω * ℓ u ω ∂ν ∂ρ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine Measurable.mul ?_ (hℓm.comp measurable_swap)
        rw [hind]
        exact ((hY.mono hm le_rfl).comp measurable_fst).indicator (measurable_swap hAm)
    _ ≤ ∫⁻ u, ∫⁻ ω in A u, Y ω ∂(P u) ∂ρ := by
        refine lintegral_mono fun u ↦ ?_
        rw [← lintegral_indicator (hm _ (hA u))]
        exact lintegral_mul_le_lintegral_of_trim_withDensity_le hm
          (hℓm.comp measurable_prodMk_left).aemeasurable (htrim u) (hY.indicator (hA u))

/-- The integral of `Y` against the measure of density `X⁻¹` with respect to `μ` is the integral of
`Y / X` against `μ`. -/
theorem lintegral_withDensity_inv_eq_lintegral_div {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ)
    (hY : AEMeasurable Y μ) :
    ∫⁻ ω, Y ω ∂(μ.withDensity fun ω ↦ (X ω)⁻¹) = ∫⁻ ω, Y ω / X ω ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ (f := fun ω ↦ (X ω)⁻¹) hX.inv hY]
  simp_rw [Pi.mul_apply, mul_comm _ (Y _), ← div_eq_mul_inv]

/-- Integrating `f` against the measure of density `g` with respect to `μ` is integrating `g`
against the measure of density `f`: both are `∫⁻ ω, f ω * g ω ∂μ`. -/
theorem lintegral_withDensity_comm (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ ω, f ω ∂(μ.withDensity g) = ∫⁻ ω, g ω ∂(μ.withDensity f) := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ hg hf, lintegral_withDensity_eq_lintegral_mul₀ hf hg,
    mul_comm]

/-- A measurable density `h`, at most `1` almost everywhere, and the density `1 - h` split the
measure `μ` into two. -/
theorem withDensity_add_withDensity_one_sub {h : Ω → ℝ≥0∞} (hh : Measurable h) (hh1 : h ≤ᵐ[μ] 1) :
    μ.withDensity h + μ.withDensity (1 - h) = μ := by
  rw [← withDensity_add_left hh]
  refine (withDensity_congr_ae ?_).trans withDensity_one
  filter_upwards [hh1] with ω hω using add_tsub_cancel_of_le hω

/-- The measure of a density at most `1` almost everywhere, with respect to a finite measure, is
finite. -/
theorem isFiniteMeasure_withDensity_of_le_one [IsFiniteMeasure μ] {h : Ω → ℝ≥0∞}
    (hh1 : h ≤ᵐ[μ] 1) : IsFiniteMeasure (μ.withDensity h) :=
  isFiniteMeasure_of_le μ ((withDensity_mono hh1).trans_eq withDensity_one)

/-- The total mass of the measure of density `f` with respect to `μ` is the integral of `f`. -/
theorem withDensity_apply_univ : μ.withDensity f univ = ∫⁻ ω, f ω ∂μ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- An almost everywhere measurable density `f` with a finite integral is positive and finite almost
everywhere for the measure of density `f`. -/
theorem ae_withDensity_ne_zero_and_ne_top (hf : AEMeasurable f μ) (hf_top : ∫⁻ ω, f ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ.withDensity f, f ω ≠ 0 ∧ f ω ≠ ∞ := by
  rw [ae_withDensity_iff' hf]
  filter_upwards [ae_lt_top' hf hf_top] with ω hω h0 using ⟨h0, hω.ne⟩

/-- If a real function `q` is almost everywhere nonnegative and has a nonzero integral, the measure
of density `q / ∫ q` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal_div_integral {q : Ω → ℝ} (hq : 0 ≤ᵐ[μ] q)
    (hI : ∫ ω, q ω ∂μ ≠ 0) :
    IsProbabilityMeasure (μ.withDensity fun ω ↦ ENNReal.ofReal (q ω / ∫ ω', q ω' ∂μ)) := by
  constructor
  have hq' : 0 ≤ᵐ[μ] fun ω ↦ q ω / ∫ ω', q ω' ∂μ :=
    hq.mono fun ω hω ↦ div_nonneg hω (integral_nonneg_of_ae hq)
  rw [withDensity_apply_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((Integrable.of_integral_ne_zero hI).div_const _) hq',
    integral_div, div_self hI, ENNReal.ofReal_one]

/-- Normalizing an integrable and almost everywhere nonnegative real function `q` by its integral,
the integral of `g` against the measure of density `q / ∫ q`, multiplied by `∫ q`, is the integral
of `q • g`. This holds also when `∫ q = 0`, where both sides vanish. -/
theorem integral_smul_integral_withDensity_ofReal_div_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : Ω → ℝ} (hq : 0 ≤ᵐ[μ] q) (hqi : Integrable q μ) (g : Ω → E) :
    (∫ ω, q ω ∂μ) • ∫ ω, g ω ∂(μ.withDensity fun ω ↦ ENNReal.ofReal (q ω / ∫ ω', q ω' ∂μ)) =
      ∫ ω, q ω • g ω ∂μ := by
  rcases eq_or_ne (∫ ω, q ω ∂μ) 0 with hI | hI
  · rw [hI, zero_smul, integral_eq_zero_of_ae]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hq hqi).1 hI] with ω hω
    simp [hω]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hqi.aemeasurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun ω ↦ ENNReal.ofReal_lt_top), ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hq] with ω hω
  rw [ENNReal.toReal_ofReal (div_nonneg hω (integral_nonneg_of_ae hq)), smul_smul,
    mul_div_cancel₀ _ hI]

/-- For a density `f` finite `μ`-almost everywhere, the measure of density `(f / g)⁻¹` with respect
to `μ.withDensity f` is the measure of density `g` on the support of `f`, and `0` elsewhere, with
respect to `μ`. -/
theorem withDensity_inv_div (hf : AEMeasurable f μ) (hf_top : ∀ᵐ ω ∂μ, f ω < ∞)
    (hfg : AEMeasurable (fun ω ↦ f ω / g ω) μ) :
    (μ.withDensity f).withDensity (fun ω ↦ (f ω / g ω)⁻¹) =
      μ.withDensity ((support f).indicator g) := by
  rw [← withDensity_mul₀ (g := fun ω ↦ (f ω / g ω)⁻¹) hf hfg.inv]
  refine withDensity_congr_ae ?_
  filter_upwards [hf_top] with ω hω
  rcases eq_or_ne (f ω) 0 with h₀ | h₀
  · simp [h₀]
  rw [indicator_of_mem h₀, Pi.mul_apply, ENNReal.inv_div (.inr hω.ne) (.inr h₀),
    ENNReal.mul_div_cancel h₀ hω.ne]

/-- For a density `f` finite `μ`-almost everywhere, the measure of density `f⁻¹` with respect to
`μ.withDensity f` is the restriction of `μ` to the support of `f`. If `f` vanishes almost nowhere,
this is `MeasureTheory.withDensity_inv_same₀`. -/
theorem withDensity_inv_same_eq_restrict_support (hf : AEMeasurable f μ)
    (hf_ne_top : ∀ᵐ ω ∂μ, f ω ≠ ∞) :
    (μ.withDensity f).withDensity (fun ω ↦ (f ω)⁻¹) = μ.restrict (support f) := by
  have hsupp : support (hf.mk f) =ᵐ[μ] support f := by
    filter_upwards [hf.ae_eq_mk] with ω hω
    simp [support, hω]
  rw [← withDensity_mul₀ hf hf.fun_inv, ← Measure.restrict_congr_set hsupp,
    ← withDensity_indicator_one (measurableSet_support hf.measurable_mk)]
  refine withDensity_congr_ae ?_
  filter_upwards [hf.ae_eq_mk, hf_ne_top] with ω hω hω_top
  rcases eq_or_ne (f ω) 0 with h₀ | h₀
  · simp [h₀, ← hω]
  · simp [h₀, ← hω, ENNReal.mul_inv_cancel h₀ hω_top]

/-- If `μ ≤ ν` and the integral of `f` against `ν` is at most its integral against `μ`, which is
finite, then `μ` and `ν` have the same restriction to the support of `f`. With `f = 1` this is
`MeasureTheory.Measure.eq_of_le_of_measure_univ_eq`. -/
theorem restrict_support_eq_of_le_of_lintegral_le {ν : Measure Ω} (h : μ ≤ ν)
    (hf : AEMeasurable f ν) (hfμ : ∫⁻ ω, f ω ∂μ ≠ ∞) (hle : ∫⁻ ω, f ω ∂ν ≤ ∫⁻ ω, f ω ∂μ) :
    μ.restrict (support f) = ν.restrict (support f) := by
  have : IsFiniteMeasure (μ.withDensity f) := isFiniteMeasure_withDensity hfμ
  have hdens : μ.withDensity f = ν.withDensity f := by
    refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun s hs ↦ ?_) ?_
    · rw [withDensity_apply _ hs, withDensity_apply _ hs]
      exact lintegral_mono' (Measure.restrict_mono_measure h s) le_rfl
    · rw [withDensity_apply_univ, withDensity_apply_univ]
      exact (lintegral_mono' h le_rfl).antisymm hle
  rw [← withDensity_inv_same_eq_restrict_support (hf.mono_measure h)
      ((ae_lt_top' (hf.mono_measure h) hfμ).mono fun _ ↦ LT.lt.ne),
    ← withDensity_inv_same_eq_restrict_support hf
      ((ae_lt_top' hf (ne_top_of_le_ne_top hfμ hle)).mono fun _ ↦ LT.lt.ne), hdens]

/-- **A density read off the mass of its inverse.** Let `μ` be a finite measure with `μ ≪ ν` and let
`f` be finite `ν`-almost everywhere, with `μ.withDensity f ≤ ν`. If the integral of `f⁻¹` against
`ν` is at most the mass of `μ`, then `ν` is the measure of density `f` with respect to `μ`. -/
theorem withDensity_eq_of_le_of_lintegral_inv_le {ν : Measure Ω} [IsFiniteMeasure μ] (hμν : μ ≪ ν)
    (hf : AEMeasurable f ν) (hf_top : ∀ᵐ ω ∂ν, f ω ≠ ∞) (hle : μ.withDensity f ≤ ν)
    (h_inv : ∫⁻ ω, (f ω)⁻¹ ∂ν ≤ μ univ) : μ.withDensity f = ν := by
  have h0 : ∀ᵐ ω ∂ν, f ω ≠ 0 := by
    filter_upwards [ae_lt_top' hf.fun_inv (ne_top_of_le_ne_top (measure_ne_top μ _) h_inv)]
      with ω hω h
    simp [h] at hω
  have h_univ : ∫⁻ ω, (f ω)⁻¹ ∂μ.withDensity f = μ univ := by
    rw [← withDensity_apply_univ, withDensity_inv_same₀ (hf.mono_ac hμν) (hμν.ae_le h0)
      (hμν.ae_le hf_top)]
  have h_supp : ∀ᵐ ω ∂ν, ω ∈ support fun ω ↦ (f ω)⁻¹ :=
    hf_top.mono fun ω hω ↦ ENNReal.inv_ne_zero.2 hω
  have h := restrict_support_eq_of_le_of_lintegral_le hle hf.fun_inv
    (h_univ.trans_ne (measure_ne_top μ _)) (h_inv.trans_eq h_univ.symm)
  rwa [Measure.restrict_eq_self_of_ae_mem h_supp, Measure.restrict_eq_self_of_ae_mem
    ((Measure.absolutelyContinuous_of_le hle).ae_le h_supp)] at h

/-- Normalizing an almost everywhere measurable density `f` with finite integral
`c = ∫⁻ f ∂μ` by `c`, the integral of `g` against the normalized measure `μ.withDensity (f / c)`,
multiplied by `c`, is the integral of `f * g`. This holds also when `c = 0`, where both sides
vanish. -/
theorem lintegral_mul_lintegral_withDensity_div (hf : AEMeasurable f μ)
    (hf_fin : ∫⁻ ω, f ω ∂μ ≠ ∞) :
    (∫⁻ ω, f ω ∂μ) * ∫⁻ ω, g ω ∂(μ.withDensity fun ω ↦ f ω / ∫⁻ ω', f ω' ∂μ) =
      ∫⁻ ω, f ω * g ω ∂μ := by
  set c := ∫⁻ ω, f ω ∂μ
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, zero_mul, lintegral_mul_eq_zero_of_lintegral_eq_zero hf hc]
  have h_fin : ∀ᵐ ω ∂μ, f ω < ∞ := ae_lt_top' hf hf_fin
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (hf.div_const c)
    (h_fin.mono fun ω hω ↦ ENNReal.div_lt_top hω.ne hc), ← lintegral_const_mul' _ _ hf_fin]
  refine lintegral_congr fun ω ↦ ?_
  rw [Pi.mul_apply, ← mul_assoc, ENNReal.mul_div_cancel hc hf_fin]

/-! ### Images under measure-preserving maps -/

/-- For a measure-preserving involution `T` of `μ`, the image under `T` of the measure of density
`f` with respect to `μ` is the measure of density `f ∘ T`. -/
theorem MeasurePreserving.map_withDensity_of_involutive {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (hTT : Involutive T) (hf : Measurable f) :
    (μ.withDensity f).map T = μ.withDensity fun ω ↦ f (T ω) := by
  have hfT : Measurable fun ω ↦ f (T ω) := hf.comp hT.measurable
  -- Tau Ceti's `Measure.map_withDensity_comp` for the density `f ∘ T`, read with `T ∘ T = id`
  simpa [Function.comp_def, hTT _, hT.map_eq] using
    Measure.map_withDensity_comp (μ := μ) hT.measurable hfT

/-- For a measure-preserving involution `T` of `μ`, the measure of density `(f + f ∘ T) / 2` with
respect to `μ` is the average of `μ.withDensity f` and its image under `T`. -/
theorem MeasurePreserving.withDensity_add_comp_div_two {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) (hTT : Involutive T) (hf : Measurable f) :
    μ.withDensity (fun ω ↦ (f ω + f (T ω)) / 2) =
      (2⁻¹ : ℝ≥0∞) • (μ.withDensity f + (μ.withDensity f).map T) := by
  have hfT : Measurable fun ω ↦ f (T ω) := hf.comp hT.measurable
  rw [hT.map_withDensity_of_involutive hTT hf, ← withDensity_add_left hf,
    ← withDensity_smul _ (hf.add hfT)]
  congr 1 with ω
  simp [div_eq_mul_inv, mul_comm]

end MeasureTheory
