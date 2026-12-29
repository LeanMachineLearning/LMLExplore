/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.Analysis.Convex.SpecificFunctions.Pow
import LMLExplore.Analysis.SpecialFunctions.Pow.NNReal
import LMLExplore.MeasureTheory.Measure.CompleteLattice
import LMLExplore.MeasureTheory.Measure.WithDensity
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.IntegralRPowRNDeriv

/-!
# Radon–Nikodym derivatives as ratios of densities, bounded densities, and affinities

For an s-finite measure `μ` and σ-finite measures `ν` and `ξ` with `ν ≪ ξ`, the Radon–Nikodym
derivative `μ.rnDeriv ν` is `ν`-almost everywhere the ratio `μ.rnDeriv ξ / ν.rnDeriv ξ` of the
densities of `μ` and `ν` with respect to `ξ`. Mathlib's `MeasureTheory.Measure.rnDeriv_eq_div` also
assumes `μ ≪ ξ`; this is not needed, since the part of `μ` that is singular with respect to `ξ` is
also singular with respect to `ν`. This is the form in which likelihood ratios are computed from
densities with respect to a reference measure that need not dominate the alternative.

Dividing instead by an upper envelope `f` of the density of `ν` can only decrease the ratio: it is
`ν`-almost everywhere at most `μ.rnDeriv ν`. This is the domination behind universal inference,
where `f` is the maximal likelihood of a composite null, an envelope of the densities of all its
members.

For σ-finite measures, the density `ν.rnDeriv ξ` is monotone in `ν`, and the density `μ.rnDeriv ν`
is antitone in the reference measure `ν`. Along an increasing sequence of measures `νs n` with a
σ-finite setwise limit `ν`, the densities `(νs n).rnDeriv ξ` with respect to a σ-finite measure `ξ`
converge `ξ`-almost everywhere to `ν.rnDeriv ξ`, and the densities `μ.rnDeriv (νs n)` of a measure
`μ` that has a Lebesgue decomposition with respect to `ν` (always, for an s-finite `μ`) converge
`ν`-almost everywhere to `μ.rnDeriv ν`.

Let `μ` have a Lebesgue decomposition with respect to `ν` and let `A` be a measurable set with
`μ A ≤ 1`. If the measurable subsets of `A` that are small for `ν` are small for `μ`, then `μ` has a
bounded density with respect to `ν` on `A`, outside of a set that is small for `μ`: the singular
part of `μ` and the points where the density is large are in such a set, by Markov's inequality.

The affinity of order `a` between `μ` and `ν` is `∫⁻ (dμ/dν) ^ a dν`. For `a < 1` and
`ν = μ.withDensity f` with `f` almost everywhere finite, it is `∫⁻ f ^ (1 - a) dμ`. For
`a ∈ (0, 1)` and σ-finite measures it is symmetric, `∫⁻ (dμ/dν) ^ a dν = ∫⁻ (dν/dμ) ^ (1 - a) dμ`,
and, for a finite `ν`, by the strict concavity of `x ↦ x ^ a`, the map `ρ ↦ ∫⁻ (dρ/dν) ^ a dν` has
at most one maximizer over a convex set of measures among its finite members absolutely continuous
with respect to `ν`. This gives the uniqueness of the reverse Rényi projection for the power
utility of e-variables (`LMLExplore/EValues/Utility/Power.lean`).

## Main statements

* `MeasureTheory.Measure.absolutelyContinuous_of_ae_rnDeriv_ne_zero`: for `μ ≪ ξ`, if the density
  of `ν` with respect to `ξ` is `μ`-almost everywhere nonzero, then `μ ≪ ν`.
* `MeasureTheory.Measure.ae_toReal_rnDeriv_pos`: for `μ ≪ ν` and `μ ≪ ξ`, with `ν` σ-finite with a
  Lebesgue decomposition with respect to `ξ`, the density of `ν` with respect to `ξ`, as a real
  number, is `μ`-almost everywhere positive.
* `MeasureTheory.Measure.rnDeriv_eq_div'`: for σ-finite `ν` and `ξ` with `ν ≪ ξ` and a `μ`
  that has a Lebesgue decomposition with respect to `ξ`, `μ.rnDeriv ν` is `ν`-a.e. equal to
  `μ.rnDeriv ξ / ν.rnDeriv ξ`.
* `MeasureTheory.Measure.rnDeriv_div_ae_le_rnDeriv`: for the same measures and
  `ν.rnDeriv ξ ≤ f` `ξ`-a.e., `μ.rnDeriv ξ / f` is `ν`-a.e. at most `μ.rnDeriv ν`.
* `MeasureTheory.Measure.restrict_setOf_rnDeriv_le_le_smul`: for `μ ≪ ν` with a Lebesgue
  decomposition, the restriction of `μ` to `{x | μ.rnDeriv ν x ≤ c}` is at most `c • ν`.
* `MeasureTheory.Measure.rnDeriv_le_of_le_withDensity`: for a σ-finite `ν` and
  `μ ≤ ν.withDensity f`, `μ.rnDeriv ν` is `ν`-a.e. at most `f`.
* `MeasureTheory.Measure.le_rnDeriv_of_withDensity_le`: for a σ-finite `ν` and a `ν`-a.e.
  measurable `f` with `ν.withDensity f ≤ μ`, where `μ` has a Lebesgue decomposition with respect to
  `ν`, `f` is `ν`-a.e. at most `μ.rnDeriv ν`.
* `MeasureTheory.Measure.exists_measure_sdiff_le_restrict_eq_withDensity`: for `μ` with a
  Lebesgue decomposition with respect to `ν` and a measurable set `A` with `μ A ≤ 1`, if the
  measurable subsets of `A` of `ν`-measure at most `θ` have `μ`-measure at most `η`, then `μ` has a
  density with respect to `ν` that is at most `θ⁻¹` on a measurable subset `D` of `A` with
  `μ (A \ D) ≤ η`.
* `MeasureTheory.Measure.rnDeriv_add_right_of_mutuallySingular_left`: for `μ ≪ ν` and `μ ⟂ₘ ν'`,
  `μ.rnDeriv (ν + ν')` is `μ`-a.e. equal to `μ.rnDeriv ν`.
* `MeasureTheory.Measure.exists_withDensity_eq_and_withDensity_one_sub_eq`: the two terms of a
  σ-finite sum `μ + ν` have densities `h` and `1 - h` with respect to it.
* `MeasureTheory.Measure.rnDeriv_add_rnDeriv_ae_eq_one`: the densities of two σ-finite measures with
  respect to their sum add up to `1`.
* `MeasureTheory.Measure.rnDeriv_le_rnDeriv_of_le`: the density with respect to a σ-finite
  measure `ξ` is monotone in the measure, below a measure that has a Lebesgue decomposition with
  respect to `ξ`.
* `MeasureTheory.Measure.rnDeriv_anti_right`: the density of `μ` is antitone in the reference
  measure, below a σ-finite measure `ξ` with respect to which `μ` has a Lebesgue decomposition.
* `MeasureTheory.Measure.tendsto_rnDeriv_of_monotone`: along an increasing sequence of measures
  `νs n` with a σ-finite setwise limit `ν`, and for a σ-finite `ξ`, `(νs n).rnDeriv ξ` tends to
  `ν.rnDeriv ξ`, `ξ`-a.e.
* `MeasureTheory.Measure.tendsto_rnDeriv_right_of_monotone`: along the same sequence, for a
  `μ` that has a Lebesgue decomposition with respect to `ν`, `μ.rnDeriv (νs n)` tends to
  `μ.rnDeriv ν`, `ν`-a.e.
* `MeasureTheory.Measure.rnDeriv_smul_add_smul`: the density of a mixture `a • μ + b • ν` of
  finite measures, with finite weights, is the mixture of the densities.
* `MeasureTheory.Measure.rnDeriv_smul_add_smul_self`: the density of a mixture `a • ν + b • μ` of
  finite measures with respect to its component `ν` is `a + b * μ.rnDeriv ν`.
* `MeasureTheory.Measure.lintegral_rpow_rnDeriv_withDensity`: for a σ-finite `μ`, an almost
  everywhere measurable and finite density `f` and `a < 1`,
  `∫⁻ (dμ/dν) ^ a dν = ∫⁻ f ^ (1 - a) dμ` with `ν = μ.withDensity f`, the affinity of order `a`
  between `μ` and a measure with a density with respect to it.
* `MeasureTheory.Measure.lintegral_rpow_rnDeriv_symm`: for σ-finite `μ` and `ν` and `a ∈ (0, 1)`,
  `∫⁻ (dμ/dν) ^ a dν = ∫⁻ (dν/dμ) ^ (1 - a) dμ`, the symmetry of the affinity.
* `MeasureTheory.Measure.eq_of_isMaxOn_lintegral_rpow_rnDeriv`: for `a ∈ (0, 1)` and a finite
  measure `ν`, the affinity `ρ ↦ ∫⁻ (dρ/dν) ^ a dν` has at most one maximizer over a convex set of
  measures among its finite members absolutely continuous with respect to `ν`.

## Implementation notes

`rnDeriv_le_of_le_withDensity` is adapted from the lemma of the same name in
`EValuesResearch/Results/TTestGrowAux.lean` (commit `562b62e`) of the paper project
`RemyDegenne/evalues_research`. `exists_measure_sdiff_le_restrict_eq_withDensity` is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Constructions/PiSmallSets.lean` (commit `6db2ef6`) of
the same paper project. `rnDeriv_smul_add_smul_self` generalizes `rnDeriv_midpoint_left`
of `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/Duality.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `ba7355f`. `lintegral_rpow_rnDeriv_symm` is the
`ℝ≥0∞`-valued form of Statlib's `MeasureTheory.integral_rpow_rnDeriv_symm`, with no integrability
condition: both sides are the integral of `p ^ a q ^ (1 - a)` with respect to `μ + ν`, for the
densities `p` and `q` of `μ` and `ν` with respect to `μ + ν`. It and
`eq_of_isMaxOn_lintegral_rpow_rnDeriv` are adapted from
`Larsson2025Numeraire/ForLMLExplore/MeasureTheory/Measure/Decomposition/RadonNikodym.lean`
and `Larsson2025Numeraire/ForLMLExplore/EValues/Utility/Power.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `1421fd8`. The uniqueness of the maximizer of the
affinity is the strict concavity of `x ↦ x ^ a` on `[0, ∞)`, at the midpoint of two maximizers,
through the strict Jensen inequality `StrictConcaveOn.lt_lintegral_comp_mul_add_mul`.

`tendsto_rnDeriv_of_monotone` is adapted from a step of the proof of
`tendsto_klIntegral_of_monotone` in
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Monotone.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which is the case of a finite `ν` and `ξ = ν`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {α : Type*} {mα : MeasurableSpace α} {μ ν ξ : Measure α}

/-- **The two terms of a sum of measures have complementary densities.** If `μ + ν` is σ-finite,
then for some measurable `h ≤ 1`, `μ` has density `h` and `ν` has density `1 - h` with respect to
`μ + ν`. -/
theorem exists_withDensity_eq_and_withDensity_one_sub_eq (μ ν : Measure α)
    [SigmaFinite (μ + ν)] : ∃ h : α → ℝ≥0∞, Measurable h ∧ h ≤ 1 ∧
      (μ + ν).withDensity h = μ ∧ (μ + ν).withDensity (1 - h) = ν := by
  have hle : μ ≤ μ + ν := Measure.le_add_right le_rfl
  have : SigmaFinite μ := sigmaFinite_of_le _ hle
  have hh : Measurable fun x ↦ min (μ.rnDeriv (μ + ν) x) 1 := by fun_prop
  have hh1 : (fun x ↦ min (μ.rnDeriv (μ + ν) x) 1) ≤ 1 := fun _ ↦ min_le_right _ _
  have h1 : ((μ + ν).withDensity fun x ↦ min (μ.rnDeriv (μ + ν) x) 1) = μ := by
    refine (withDensity_congr_ae ?_).trans (withDensity_rnDeriv_eq _ _ hle.absolutelyContinuous)
    filter_upwards [rnDeriv_le_one_of_le hle] with x hx using min_eq_left hx
  have h_add := withDensity_add_withDensity_one_sub (μ := μ + ν) hh (.of_forall hh1)
  rw [h1] at h_add
  exact ⟨_, hh, hh1, h1, (Measure.add_right_inj μ _ _).1 h_add⟩

/-- The densities of two σ-finite measures with respect to their sum add up to `1`, almost
everywhere under both. -/
theorem rnDeriv_add_rnDeriv_ae_eq_one (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    ∀ᵐ x ∂(μ + ν), μ.rnDeriv (μ + ν) x + ν.rnDeriv (μ + ν) x = 1 := by
  filter_upwards [rnDeriv_add' μ ν (μ + ν), rnDeriv_self (μ + ν)] with x h1 h2
  rw [← h2, h1, Pi.add_apply]

/-- If `μ ≪ ξ` and the density of `ν` with respect to `ξ` is `μ`-almost everywhere nonzero, then
`μ ≪ ν`. -/
theorem absolutelyContinuous_of_ae_rnDeriv_ne_zero (hμξ : μ ≪ ξ)
    (h : ∀ᵐ x ∂μ, ν.rnDeriv ξ x ≠ 0) : μ ≪ ν := by
  refine AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  -- the density of `ν` vanishes `ξ`-almost everywhere on the `ν`-null set `s`
  have h0 : ∫⁻ x in s, ν.rnDeriv ξ x ∂ξ = 0 :=
    nonpos_iff_eq_zero.mp ((setLIntegral_rnDeriv_le s).trans_eq hνs)
  rw [lintegral_eq_zero_iff (measurable_rnDeriv ν ξ), Filter.EventuallyEq,
    ae_restrict_iff' hs] at h0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hμξ.ae_le h0, h] with x hx hne hxs
  exact hne (hx hxs)

/-- If `μ` is absolutely continuous with respect to a σ-finite measure `ν` and to `ξ`, and `ν` has a
Lebesgue decomposition with respect to `ξ`, the density of `ν` with respect to `ξ`, as a real
number, is `μ`-almost everywhere positive. -/
theorem ae_toReal_rnDeriv_pos [SigmaFinite ν] [ν.HaveLebesgueDecomposition ξ] (hμν : μ ≪ ν)
    (hμξ : μ ≪ ξ) : ∀ᵐ x ∂μ, 0 < (ν.rnDeriv ξ x).toReal := by
  have hpos : ∀ᵐ x ∂ξ.withDensity (ν.rnDeriv ξ), ν.rnDeriv ξ x ≠ 0 :=
    (ae_withDensity_iff (measurable_rnDeriv ν ξ)).2 (ae_of_all _ fun _ hx ↦ hx)
  filter_upwards [(hμν.withDensity_rnDeriv hμξ).ae_le hpos, hμξ.ae_le (rnDeriv_ne_top ν ξ)]
    with x h0 htop using ENNReal.toReal_pos h0 htop

/-- For a measure `ξ` dominating `ν`, the Radon–Nikodym derivative of `μ` with respect to `ν` is
`ν`-almost everywhere the ratio of the Radon–Nikodym derivatives of `μ` and `ν` with respect to
`ξ`. Unlike in `MeasureTheory.Measure.rnDeriv_eq_div`, `μ` need not be absolutely continuous with
respect to `ξ`, nor σ-finite: it only needs a Lebesgue decomposition with respect to `ξ`, which
every s-finite measure has. -/
theorem rnDeriv_eq_div' [μ.HaveLebesgueDecomposition ξ] [SigmaFinite ν] [SigmaFinite ξ]
    (hν : ν ≪ ξ) : μ.rnDeriv ν =ᵐ[ν] fun x ↦ μ.rnDeriv ξ x / ν.rnDeriv ξ x := by
  set s : Set α := {x | ν.rnDeriv ξ x = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  -- the parts of `μ` that are singular with respect to `ξ` or carried by `s` are singular
  -- with respect to `ν`
  have h_sing : μ.singularPart ξ + (ξ.withDensity (μ.rnDeriv ξ)).restrict s ⟂ₘ ν := by
    refine ((μ.mutuallySingular_singularPart ξ).mono_ac .rfl hν).add_left ⟨sᶜ, hs.compl, ?_, ?_⟩
    · rw [restrict_apply hs.compl, Set.compl_inter_self, measure_empty]
    · rw [compl_compl]
      exact measure_eq_zero_iff_ae_notMem.2 ((rnDeriv_pos hν).mono fun x hx ↦ hx.ne')
  -- the rest of `μ` has the ratio as density with respect to `ν`
  have h_ratio : ν.withDensity (fun x ↦ μ.rnDeriv ξ x / ν.rnDeriv ξ x) =
      (ξ.withDensity (μ.rnDeriv ξ)).restrict sᶜ := by
    nth_rw 1 [← withDensity_rnDeriv_eq ν ξ hν]
    rw [← withDensity_mul ξ (by fun_prop) (by fun_prop), restrict_withDensity hs.compl,
      ← withDensity_indicator hs.compl]
    refine withDensity_congr_ae ?_
    filter_upwards [ν.rnDeriv_ne_top ξ] with x hx
    by_cases h0 : ν.rnDeriv ξ x = 0
    · simp [s, h0]
    · simp [s, h0, ENNReal.mul_div_cancel h0 hx]
  refine (eq_rnDeriv (by fun_prop) h_sing ?_).symm
  rw [h_ratio, add_assoc, restrict_add_restrict_compl hs, singularPart_add_rnDeriv]

/-- For a measure `ξ` dominating `ν` and a function `f` that is `ξ`-almost everywhere at least the
density of `ν` with respect to `ξ`, the density of `μ` with respect to `ξ` divided by `f` is
`ν`-almost everywhere at most the Radon–Nikodym derivative of `μ` with respect to `ν`. The measure
`μ` only needs a Lebesgue decomposition with respect to `ξ`, which every s-finite measure has. -/
theorem rnDeriv_div_ae_le_rnDeriv [μ.HaveLebesgueDecomposition ξ] [SigmaFinite ν] [SigmaFinite ξ]
    (hν : ν ≪ ξ) {f : α → ℝ≥0∞} (hf : ν.rnDeriv ξ ≤ᵐ[ξ] f) :
    (fun x ↦ μ.rnDeriv ξ x / f x) ≤ᵐ[ν] μ.rnDeriv ν := by
  filter_upwards [hν.ae_le hf, rnDeriv_eq_div' (μ := μ) hν] with x h1 h2
  rw [h2]
  exact ENNReal.div_le_div_left h1 _

/-- For an s-finite measure `μ` and σ-finite measures `ν` and `ν'` with `μ ≪ ν` and `μ ⟂ₘ ν'`, the
Radon–Nikodym derivatives of `μ` with respect to `ν + ν'` and to `ν` are equal `μ`-almost
everywhere. Unlike in `MeasureTheory.Measure.rnDeriv_add_right_of_mutuallySingular`, `ν` and `ν'`
need not be mutually singular. -/
theorem rnDeriv_add_right_of_mutuallySingular_left {ν' : Measure α} [SFinite μ] [SigmaFinite ν]
    [SigmaFinite ν'] (hμν : μ ≪ ν) (hμν' : μ ⟂ₘ ν') : μ.rnDeriv (ν + ν') =ᵐ[μ] μ.rnDeriv ν := by
  -- `s` carries `μ` and is `ν'`-null
  set s := hμν'.nullSetᶜ
  have hs : MeasurableSet s := hμν'.measurableSet_nullSet.compl
  have hμs : ∀ᵐ x ∂μ, x ∈ s := compl_mem_ae_iff.2 hμν'.measure_nullSet
  have hμ : (ν + ν').withDensity (s.indicator (μ.rnDeriv ν)) = μ := by
    rw [withDensity_indicator hs, restrict_add, restrict_eq_zero.2 hμν'.measure_compl_nullSet,
      add_zero]
    rw [← restrict_withDensity hs, withDensity_rnDeriv_eq _ _ hμν, restrict_eq_self_of_ae_mem hμs]
  have h := rnDeriv_withDensity (ν + ν') ((μ.measurable_rnDeriv ν).indicator hs)
  rw [hμ] at h
  filter_upwards [(hμν.add_right ν').ae_le h, hμs] with x hx hxs
  rw [hx, Set.indicator_of_mem hxs]

/-- **Change of measure where the density is bounded.** If `μ ≪ ν` and `μ` has a Lebesgue
decomposition with respect to `ν` (always, for an s-finite `μ` and a σ-finite `ν`), the restriction
of `μ` to the set where its density with respect to `ν` is at most `c` is at most `c • ν`. -/
theorem restrict_setOf_rnDeriv_le_le_smul [μ.HaveLebesgueDecomposition ν] (hμν : μ ≪ ν)
    (c : ℝ≥0∞) : μ.restrict {x | μ.rnDeriv ν x ≤ c} ≤ c • ν := by
  have hs : MeasurableSet {x | μ.rnDeriv ν x ≤ c} :=
    measurableSet_le (measurable_rnDeriv μ ν) measurable_const
  calc μ.restrict {x | μ.rnDeriv ν x ≤ c}
  _ = (ν.restrict {x | μ.rnDeriv ν x ≤ c}).withDensity (μ.rnDeriv ν) := by
    rw [← restrict_withDensity hs, withDensity_rnDeriv_eq μ ν hμν]
  _ ≤ (ν.restrict {x | μ.rnDeriv ν x ≤ c}).withDensity fun _ ↦ c :=
    withDensity_mono (ae_restrict_of_forall_mem hs fun _ hx ↦ hx)
  _ ≤ c • ν := by
    rw [withDensity_const]
    gcongr
    exact restrict_le_self

/-- A measure below `ν.withDensity f` has a Radon–Nikodym derivative with respect to `ν` that is
`ν`-almost everywhere at most `f`. Mathlib's `MeasureTheory.Measure.rnDeriv_le_one_of_le` is the
case `f = 1`. -/
theorem rnDeriv_le_of_le_withDensity [SigmaFinite ν] {f : α → ℝ≥0∞} (h : μ ≤ ν.withDensity f) :
    μ.rnDeriv ν ≤ᵐ[ν] f :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s hs _ ↦
    (setLIntegral_rnDeriv_le s).trans ((h s).trans_eq (withDensity_apply _ hs))

/-- If the measure of density `f` with respect to a σ-finite measure `ν` is at most `μ`, then `f`
is `ν`-almost everywhere at most the density of `μ`. The measure `μ` need not be absolutely
continuous with respect to `ν`: it only needs a Lebesgue decomposition. -/
theorem le_rnDeriv_of_withDensity_le [μ.HaveLebesgueDecomposition ν] [SigmaFinite ν]
    {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) (h : ν.withDensity f ≤ μ) : f ≤ᵐ[ν] μ.rnDeriv ν := by
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hf fun s hs _ ↦ ?_
  -- `ν` is carried by a set `t` that is null for the singular part of `μ`
  have hμν := mutuallySingular_singularPart μ ν
  set t := hμν.nullSet
  have ht : MeasurableSet t := hμν.measurableSet_nullSet
  have h_eq (g : α → ℝ≥0∞) : ∫⁻ x in s, g x ∂ν = ν.withDensity g (s ∩ t) := by
    rw [withDensity_apply _ (hs.inter ht)]
    exact (setLIntegral_congr
      (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 hμν.measure_compl_nullSet))).symm
  rw [h_eq, h_eq]
  calc ν.withDensity f (s ∩ t) ≤ μ (s ∩ t) := h _
    _ = μ.singularPart ν (s ∩ t) + ν.withDensity (μ.rnDeriv ν) (s ∩ t) := by
        rw [← add_apply, ← μ.haveLebesgueDecomposition_add ν]
    _ = ν.withDensity (μ.rnDeriv ν) (s ∩ t) := by
        rw [measure_mono_null Set.inter_subset_right hμν.measure_nullSet, zero_add]

/-- **Small sets and bounded densities.** Let `μ` be a measure with a Lebesgue decomposition with
respect to `ν` and let `A` be a measurable set with `μ A ≤ 1`. If every measurable subset of `A` of
`ν`-measure at most `θ` has `μ`-measure at most `η`, then `A` has a measurable subset `D` with
`μ (A \ D) ≤ η` such that `μ` has on `D` a density with respect to `ν` that is at most `θ⁻¹`. -/
theorem exists_measure_sdiff_le_restrict_eq_withDensity [μ.HaveLebesgueDecomposition ν] {A : Set α}
    (hA : MeasurableSet A) (hμA : μ A ≤ 1) {θ η : ℝ≥0∞}
    (h : ∀ B ⊆ A, MeasurableSet B → ν B ≤ θ → μ B ≤ η) :
    ∃ D ⊆ A, MeasurableSet D ∧ μ (A \ D) ≤ η ∧
      ∃ g : α → ℝ≥0∞, Measurable g ∧ (∀ x, g x ≤ θ⁻¹) ∧ μ.restrict D = ν.withDensity g := by
  have hf : Measurable (μ.rnDeriv ν) := μ.measurable_rnDeriv ν
  -- `N` is null for the singular part of `μ`, and its complement is null for `ν`.
  obtain ⟨N, hN, hμN, hνN⟩ := μ.mutuallySingular_singularPart ν
  have hD : MeasurableSet (A ∩ N ∩ {x | μ.rnDeriv ν x ≤ θ⁻¹}) :=
    (hA.inter hN).inter (measurableSet_le hf measurable_const)
  refine ⟨_, Set.inter_subset_left.trans Set.inter_subset_left, hD, ?_, _, hf.indicator hD,
    fun x ↦ ?_, ?_⟩
  · refine h _ Set.sdiff_subset (hA.diff hD) ?_
    have hsub : A \ (A ∩ N ∩ {x | μ.rnDeriv ν x ≤ θ⁻¹}) ⊆
        Nᶜ ∪ {x | θ⁻¹ ≤ μ.rnDeriv ν x} ∩ A := by grind
    have hmarkov : θ⁻¹ * ν ({x | θ⁻¹ ≤ μ.rnDeriv ν x} ∩ A) ≤ 1 := by
      rw [← restrict_apply' hA]
      exact (mul_meas_ge_le_lintegral hf _).trans ((μ.setLIntegral_rnDeriv_le A).trans hμA)
    calc ν (A \ (A ∩ N ∩ {x | μ.rnDeriv ν x ≤ θ⁻¹}))
    _ ≤ ν Nᶜ + ν ({x | θ⁻¹ ≤ μ.rnDeriv ν x} ∩ A) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = ν ({x | θ⁻¹ ≤ μ.rnDeriv ν x} ∩ A) := by rw [hνN, zero_add]
    _ ≤ θ := by simpa using ENNReal.le_inv_iff_mul_le.2 ((mul_comm _ _).trans_le hmarkov)
  · exact Set.indicator_apply_le' (fun hx ↦ by simpa using hx.2) fun _ ↦ zero_le
  · have hsing : (μ.singularPart ν).restrict (A ∩ N ∩ {x | μ.rnDeriv ν x ≤ θ⁻¹}) = 0 :=
      restrict_eq_zero.2 (measure_mono_null (fun x hx ↦ hx.1.2) hμN)
    calc μ.restrict (A ∩ N ∩ {x | μ.rnDeriv ν x ≤ θ⁻¹})
    _ = (μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)).restrict
        (A ∩ N ∩ {x | μ.rnDeriv ν x ≤ θ⁻¹}) := by rw [← μ.haveLebesgueDecomposition_add ν]
    _ = ν.withDensity ((A ∩ N ∩ {x | μ.rnDeriv ν x ≤ θ⁻¹}).indicator (μ.rnDeriv ν)) := by
      rw [restrict_add, hsing, zero_add, restrict_withDensity hD, withDensity_indicator hD]

/-- The density with respect to a σ-finite measure `ξ` is monotone in the measure: a measure below
a measure `ν` that has a Lebesgue decomposition with respect to `ξ` (always, for an s-finite `ν`)
has, `ξ`-almost everywhere, a density below that of `ν`. -/
theorem rnDeriv_le_rnDeriv_of_le [SigmaFinite ξ] [ν.HaveLebesgueDecomposition ξ] (h : μ ≤ ν) :
    μ.rnDeriv ξ ≤ᵐ[ξ] ν.rnDeriv ξ :=
  le_rnDeriv_of_withDensity_le (μ.measurable_rnDeriv ξ).aemeasurable
    ((withDensity_rnDeriv_le μ ξ).trans h)

/-- The density of `μ` is antitone in the reference measure: for `ν ≤ ξ` with a σ-finite measure `ξ`
with respect to which `μ` has a Lebesgue decomposition (always, for an s-finite `μ`), the density of
`μ` with respect to `ξ` is `ν`-almost everywhere at most its density with respect to `ν`. -/
theorem rnDeriv_anti_right [μ.HaveLebesgueDecomposition ξ] [SigmaFinite ξ] (h : ν ≤ ξ) :
    μ.rnDeriv ξ ≤ᵐ[ν] μ.rnDeriv ν := by
  have : SigmaFinite ν := sigmaFinite_of_le ξ h
  filter_upwards [rnDeriv_div_ae_le_rnDeriv (μ := μ) h.absolutelyContinuous
    (rnDeriv_le_one_of_le h)] with x hx
  simpa using hx

/-- **The densities along an increasing sequence of measures.** If the measures `νs n` increase and
converge on every measurable set to a σ-finite measure `ν`, then for a σ-finite measure `ξ` the
densities `(νs n).rnDeriv ξ` converge `ξ`-almost everywhere to `ν.rnDeriv ξ`. -/
theorem tendsto_rnDeriv_of_monotone [SigmaFinite ν] [SigmaFinite ξ] {νs : ℕ → Measure α}
    (hνs : Monotone νs) (hν : ∀ s, MeasurableSet s → Tendsto (fun n ↦ νs n s) atTop (𝓝 (ν s))) :
    ∀ᵐ x ∂ξ, Tendsto (fun n ↦ (νs n).rnDeriv ξ x) atTop (𝓝 (ν.rnDeriv ξ x)) := by
  have hle (n : ℕ) : νs n ≤ ν := le_of_monotone_of_tendsto hνs hν n
  have (n : ℕ) : SigmaFinite (νs n) := sigmaFinite_of_le ν (hle n)
  -- the densities with respect to `ν` increase, and their supremum is `1`
  have h_sup : 1 ≤ᵐ[ν] fun x ↦ ⨆ n, (νs n).rnDeriv ν x := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_one fun s hs _ ↦ ?_
    simp only [Pi.one_apply, setLIntegral_one]
    refine le_of_tendsto' (hν s hs) fun n ↦ ?_
    rw [← setLIntegral_rnDeriv (hle n).absolutelyContinuous s]
    exact lintegral_mono fun x ↦ le_iSup (fun n ↦ (νs n).rnDeriv ν x) n
  have h_one : ∀ᵐ x ∂ν, Tendsto (fun n ↦ (νs n).rnDeriv ν x) atTop (𝓝 1) := by
    filter_upwards [h_sup, ae_all_iff.2 fun n ↦ rnDeriv_le_one_of_le (hle n),
      ae_all_iff.2 fun n ↦ rnDeriv_le_rnDeriv_of_le (ξ := ν) (hνs (Nat.le_succ n))]
      with x h1 h2 h3
    have h_eq : ⨆ n, (νs n).rnDeriv ν x = 1 := (iSup_le h2).antisymm h1
    rw [← h_eq]
    exact tendsto_atTop_iSup (monotone_nat_of_le_succ h3)
  -- the densities with respect to `ξ` are given by the chain rule
  filter_upwards [ae_all_iff.2 fun n ↦ rnDeriv_mul_rnDeriv (κ := ξ) (hle n).absolutelyContinuous,
    ae_rnDeriv_ne_zero_imp_of_ae ξ h_one] with x hx h1
  simp only [← hx, Pi.mul_apply]
  rcases eq_or_ne (ν.rnDeriv ξ x) 0 with h0 | h0
  · simp [h0]
  · simpa using ENNReal.Tendsto.mul_const (b := ν.rnDeriv ξ x) (h1 h0) (.inl one_ne_zero)

/-- **The densities with respect to an increasing sequence of measures.** If the measures `νs n`
increase and converge on every measurable set to a σ-finite measure `ν`, then the densities
`μ.rnDeriv (νs n)` converge `ν`-almost everywhere to `μ.rnDeriv ν`, for a measure `μ` that has a
Lebesgue decomposition with respect to `ν` (always, for an s-finite `μ`). -/
theorem tendsto_rnDeriv_right_of_monotone [μ.HaveLebesgueDecomposition ν] [SigmaFinite ν]
    {νs : ℕ → Measure α} (hνs : Monotone νs)
    (hν : ∀ s, MeasurableSet s → Tendsto (fun n ↦ νs n s) atTop (𝓝 (ν s))) :
    ∀ᵐ x ∂ν, Tendsto (fun n ↦ μ.rnDeriv (νs n) x) atTop (𝓝 (μ.rnDeriv ν x)) := by
  have hle (n : ℕ) : νs n ≤ ν := le_of_monotone_of_tendsto hνs hν n
  have (n : ℕ) : SigmaFinite (νs n) := sigmaFinite_of_le ν (hle n)
  -- where the density of `νs n` is not zero, `μ.rnDeriv (νs n)` is a ratio of densities
  filter_upwards [tendsto_rnDeriv_of_monotone (ξ := ν) hνs hν, rnDeriv_self ν, ae_all_iff.2 fun n ↦
    ae_rnDeriv_ne_zero_imp_of_ae ν (rnDeriv_eq_div' (μ := μ) (hle n).absolutelyContinuous)]
    with x h1 h_self h_div
  rw [h_self] at h1
  have h := ENNReal.Tendsto.const_div (a := μ.rnDeriv ν x) h1 (.inl ENNReal.one_ne_top)
  rw [div_one] at h
  exact h.congr' ((h1.eventually_ne one_ne_zero).mono fun n hn ↦ (h_div n hn).symm)

/-- The density of a mixture is the mixture of the densities: for finite measures `μ` and `ν` and
finite weights `a b : ℝ≥0∞`, the density of `a • μ + b • ν` with respect to `ξ` is `ξ`-almost
everywhere `a • μ.rnDeriv ξ + b • ν.rnDeriv ξ`. -/
theorem rnDeriv_smul_add_smul [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.HaveLebesgueDecomposition ξ] [ν.HaveLebesgueDecomposition ξ] {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (hb : b ≠ ∞) :
    (a • μ + b • ν).rnDeriv ξ =ᵐ[ξ] a • μ.rnDeriv ξ + b • ν.rnDeriv ξ := by
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  simp_rw [← ENNReal.smul_def]
  filter_upwards [rnDeriv_add (a • μ) (b • ν) ξ, rnDeriv_smul_left μ ξ a,
    rnDeriv_smul_left ν ξ b] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]

/-- The density of a mixture `a • ν + b • μ` of finite measures with respect to its component `ν`,
for finite weights `a` and `b`, is `ν`-almost everywhere `a + b * μ.rnDeriv ν`. -/
theorem rnDeriv_smul_add_smul_self [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≠ ∞) :
    (a • ν + b • μ).rnDeriv ν =ᵐ[ν] fun x ↦ a + b * μ.rnDeriv ν x := by
  filter_upwards [rnDeriv_smul_add_smul (μ := ν) (ν := μ) (ξ := ν) ha hb, rnDeriv_self ν]
    with x h h_self
  simp [h, h_self]

/-- For a measure `ν = μ.withDensity f` with an almost everywhere finite density and `a < 1`, the
integral `∫⁻ (dμ/dν) ^ a dν`, the affinity of order `a` between `μ` and `ν`, is
`∫⁻ f ^ (1 - a) dμ`. Where `f` vanishes, `ν` charges nothing and `f ^ (1 - a) = 0`. -/
theorem lintegral_rpow_rnDeriv_withDensity [SigmaFinite μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hf_top : ∀ᵐ x ∂μ, f x ≠ ∞) {a : ℝ} (ha : a < 1) :
    ∫⁻ x, μ.rnDeriv (μ.withDensity f) x ^ a ∂(μ.withDensity f) = ∫⁻ x, f x ^ (1 - a) ∂μ := by
  have : SigmaFinite (μ.withDensity f) := SigmaFinite.withDensity_of_ne_top hf_top
  have hac : μ.withDensity f ≪ μ := withDensity_absolutelyContinuous _ _
  calc ∫⁻ x, μ.rnDeriv (μ.withDensity f) x ^ a ∂(μ.withDensity f)
  _ = ∫⁻ x, ((μ.withDensity f).rnDeriv μ x)⁻¹ ^ a ∂(μ.withDensity f) := by
    refine lintegral_congr_ae ?_
    filter_upwards [inv_rnDeriv hac] with x hx
    rw [← hx, Pi.inv_apply]
  _ = ∫⁻ x, (μ.withDensity f).rnDeriv μ x * ((μ.withDensity f).rnDeriv μ x)⁻¹ ^ a ∂μ :=
    (lintegral_rnDeriv_mul hac (by fun_prop)).symm
  _ = ∫⁻ x, f x ^ (1 - a) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_withDensity₀ μ hf, hf_top] with x hx hx_top
    rw [hx]
    rcases eq_or_ne (f x) 0 with h0 | h0
    · rw [h0, zero_mul, ENNReal.zero_rpow_of_pos (by linarith)]
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, sub_eq_neg_add, ENNReal.rpow_add_one h0 hx_top,
      mul_comm]

/-- **Symmetry of the affinity**: for σ-finite measures `μ` and `ν` and `a ∈ (0, 1)`,
`∫⁻ (dμ/dν) ^ a dν = ∫⁻ (dν/dμ) ^ (1 - a) dμ`. -/
theorem lintegral_rpow_rnDeriv_symm [SigmaFinite μ] [SigmaFinite ν] {a : ℝ} (ha₀ : 0 < a)
    (ha₁ : a < 1) :
    ∫⁻ x, μ.rnDeriv ν x ^ a ∂ν = ∫⁻ x, ν.rnDeriv μ x ^ (1 - a) ∂μ := by
  rw [← lintegral_rpow_rnDeriv_add_mul_rpow_rnDeriv_add ha₀.le ha₁,
    ← lintegral_rpow_rnDeriv_add_mul_rpow_rnDeriv_add (μ := ν) (ν := μ) (by linarith)
      (by linarith), sub_sub_cancel, add_comm ν μ]
  simp_rw [mul_comm]

/-- **Uniqueness of the maximizer of an affinity.** For `a ∈ (0, 1)` and a finite measure `ν`,
two finite measures `μ₁` and `μ₂` of a convex set `C`, absolutely continuous with respect to `ν`,
that both maximize the affinity `ρ ↦ ∫⁻ (dρ/dν) ^ a dν` over `C` are equal. -/
theorem eq_of_isMaxOn_lintegral_rpow_rnDeriv [IsFiniteMeasure ν] {C : Set (Measure α)}
    (hC : Convex ℝ≥0∞ C) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {μ₁ μ₂ : Measure α}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (hμ₁ : μ₁ ∈ C) (hμ₁ν : μ₁ ≪ ν)
    (hmax₁ : IsMaxOn (fun ρ ↦ ∫⁻ x, ρ.rnDeriv ν x ^ a ∂ν) C μ₁) (hμ₂ : μ₂ ∈ C) (hμ₂ν : μ₂ ≪ ν)
    (hmax₂ : IsMaxOn (fun ρ ↦ ∫⁻ x, ρ.rnDeriv ν x ^ a ∂ν) C μ₂) :
    μ₁ = μ₂ := by
  have h_eq : ∫⁻ x, μ₂.rnDeriv ν x ^ a ∂ν = ∫⁻ x, μ₁.rnDeriv ν x ^ a ∂ν :=
    le_antisymm (isMaxOn_iff.1 hmax₁ μ₂ hμ₂) (isMaxOn_iff.1 hmax₂ μ₁ hμ₁)
  have h_top : ∫⁻ x, μ₁.rnDeriv ν x ^ a ∂ν ≠ ∞ :=
    (integrable_rpow_rnDeriv_iff_lintegral_ne_top ha₀.le).1
      (integrable_rpow_rnDeriv_of_lt_one ha₀.le ha₁)
  -- Step 1: the midpoint `ρ` of the two maximizers is in `C`, with the midpoint density
  set ρ : Measure α := (2⁻¹ : ℝ≥0∞) • μ₁ + (2⁻¹ : ℝ≥0∞) • μ₂ with hρ_def
  have hρ : ρ ∈ C := hC hμ₁ hμ₂ zero_le zero_le ENNReal.inv_two_add_inv_two
  have hρ_rnDeriv : ∫⁻ x, ρ.rnDeriv ν x ^ a ∂ν
      = ∫⁻ x, (2⁻¹ * μ₁.rnDeriv ν x + 2⁻¹ * μ₂.rnDeriv ν x) ^ a ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_smul_add_smul (μ := μ₁) (ν := μ₂) (ξ := ν)
      (ENNReal.inv_ne_top.mpr two_ne_zero) (ENNReal.inv_ne_top.mpr two_ne_zero)] with x hx
    simp [hρ_def, hx]
  -- Step 2: by strict concavity, the affinity of `ρ` exceeds the mean of the two affinities
  by_contra h_ne
  have h_ae_ne : ¬μ₁.rnDeriv ν =ᵐ[ν] μ₂.rnDeriv ν := fun h ↦ h_ne <| by
    rw [← withDensity_rnDeriv_eq μ₁ ν hμ₁ν, ← withDensity_rnDeriv_eq μ₂ ν hμ₂ν]
    exact withDensity_congr_ae h
  have h_lt := (ENNReal.strictConcaveOn_rpow ha₀ ha₁).lt_lintegral_comp_mul_add_mul
    (by fun_prop) (by fun_prop) (by fun_prop) ((μ₁.rnDeriv_lt_top ν).mono fun _ h ↦ h.ne)
    ((μ₂.rnDeriv_lt_top ν).mono fun _ h ↦ h.ne) h_ae_ne (a := 2⁻¹) (b := 2⁻¹) (by norm_num)
    (by norm_num) (by norm_num) h_top (h_eq ▸ h_top)
  rw [ENNReal.coe_inv_two, h_eq, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul,
    ← hρ_rnDeriv] at h_lt
  exact (h_lt.trans_le (isMaxOn_iff.1 hmax₁ ρ hρ)).false

end MeasureTheory.Measure
