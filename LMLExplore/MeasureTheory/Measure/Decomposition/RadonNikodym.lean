/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Sub
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.Analysis.Convex.SpecificFunctions.Pow
import LMLExplore.Analysis.SpecialFunctions.Pow.NNReal
import LMLExplore.MeasureTheory.Measure.WithDensity
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.IntegralRPowRNDeriv

/-!
# Radon–Nikodym derivatives as ratios of densities, bounded densities, and affinities

For measures `μ`, `ν` and `ξ` with `ν ≪ ξ`, the Radon–Nikodym derivative `μ.rnDeriv ν` is
`ν`-almost everywhere the ratio `μ.rnDeriv ξ / ν.rnDeriv ξ` of the densities of `μ` and `ν` with
respect to `ξ`. Mathlib's `MeasureTheory.Measure.rnDeriv_eq_div` also assumes `μ ≪ ξ`; this is
not needed, since the part of `μ` that is singular with respect to `ξ` is also singular with
respect to `ν`. This is the form in which likelihood ratios are computed from densities with
respect to a reference measure that need not dominate the alternative.

Dividing instead by an upper envelope `f` of the density of `ν` can only decrease the ratio: it is
`ν`-almost everywhere at most `μ.rnDeriv ν`. This is the domination behind universal inference,
where `f` is the maximal likelihood of a composite null, an envelope of the densities of all its
members.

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
* `MeasureTheory.Measure.rnDeriv_eq_div'`: for `ν ≪ ξ`, `μ.rnDeriv ν` is `ν`-a.e. equal to
  `μ.rnDeriv ξ / ν.rnDeriv ξ`.
* `MeasureTheory.Measure.rnDeriv_div_ae_le_rnDeriv`: for `ν ≪ ξ` and `ν.rnDeriv ξ ≤ f`
  `ξ`-a.e., `μ.rnDeriv ξ / f` is `ν`-a.e. at most `μ.rnDeriv ν`.
* `MeasureTheory.Measure.rnDeriv_le_of_le_withDensity`: for `μ ≤ ν.withDensity f`,
  `μ.rnDeriv ν` is `ν`-a.e. at most `f`.
* `MeasureTheory.Measure.exists_measure_sdiff_le_restrict_eq_withDensity`: for `μ` with a
  Lebesgue decomposition with respect to `ν` and a measurable set `A` with `μ A ≤ 1`, if the
  measurable subsets of `A` of `ν`-measure at most `θ` have `μ`-measure at most `η`, then `μ` has a
  density with respect to `ν` that is at most `θ⁻¹` on a measurable subset `D` of `A` with
  `μ (A \ D) ≤ η`.
* `MeasureTheory.Measure.rnDeriv_add_right_of_mutuallySingular_left`: for `μ ≪ ν` and `μ ⟂ₘ ν'`,
  `μ.rnDeriv (ν + ν')` is `μ`-a.e. equal to `μ.rnDeriv ν`.
* `MeasureTheory.Measure.exists_withDensity_eq_and_withDensity_one_sub_eq`: the two terms of a
  σ-finite sum `μ + ν` have densities `h` and `1 - h` with respect to it.
* `MeasureTheory.Measure.rnDeriv_le_rnDeriv_of_le`: the density with respect to `ξ` is monotone
  in the measure, below a finite measure.
* `MeasureTheory.Measure.rnDeriv_smul_add_smul`: the density of a mixture `a • μ + b • ν` of
  finite measures, with finite weights, is the mixture of the densities.
* `MeasureTheory.Measure.rnDeriv_smul_add_smul_self`: the density of a mixture `a • ν + b • μ` of
  finite measures with respect to its component `ν` is `a + b * μ.rnDeriv ν`.
* `MeasureTheory.Measure.lintegral_rpow_rnDeriv_withDensity`: for an almost everywhere finite
  density `f` and `a < 1`, `∫⁻ (dμ/dν) ^ a dν = ∫⁻ f ^ (1 - a) dμ` with `ν = μ.withDensity f`,
  the affinity of order `a` between `μ` and a measure with a density with respect to it.
* `MeasureTheory.Measure.lintegral_rpow_rnDeriv_symm`: for `a ∈ (0, 1)`,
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
-/

public section

open scoped ENNReal NNReal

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

/-- For a measure `ξ` dominating `ν`, the Radon–Nikodym derivative of `μ` with respect to `ν` is
`ν`-almost everywhere the ratio of the Radon–Nikodym derivatives of `μ` and `ν` with respect to
`ξ`. Unlike `MeasureTheory.Measure.rnDeriv_eq_div`, `μ` need not be absolutely continuous with
respect to `ξ`. -/
theorem rnDeriv_eq_div' [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] (hν : ν ≪ ξ) :
    μ.rnDeriv ν =ᵐ[ν] fun x ↦ μ.rnDeriv ξ x / ν.rnDeriv ξ x := by
  filter_upwards [rnDeriv_mul_rnDeriv' (μ := μ) hν, rnDeriv_pos hν,
    hν.ae_le (ν.rnDeriv_lt_top ξ)] with x hx hpos htop
  rw [← hx, Pi.mul_apply, ENNReal.mul_div_cancel_right hpos.ne' htop.ne]

/-- For a measure `ξ` dominating `ν` and a function `f` that is `ξ`-almost everywhere at least the
density of `ν` with respect to `ξ`, the density of `μ` with respect to `ξ` divided by `f` is
`ν`-almost everywhere at most the Radon–Nikodym derivative of `μ` with respect to `ν`. -/
theorem rnDeriv_div_ae_le_rnDeriv [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ξ] (hν : ν ≪ ξ)
    {f : α → ℝ≥0∞} (hf : ν.rnDeriv ξ ≤ᵐ[ξ] f) :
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

/-- A measure below `ν.withDensity f` has a Radon–Nikodym derivative with respect to `ν` that is
`ν`-almost everywhere at most `f`. Mathlib's `MeasureTheory.Measure.rnDeriv_le_one_of_le` is the
case `f = 1`. -/
theorem rnDeriv_le_of_le_withDensity [SigmaFinite ν] {f : α → ℝ≥0∞} (h : μ ≤ ν.withDensity f) :
    μ.rnDeriv ν ≤ᵐ[ν] f :=
  ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s hs _ ↦
    (setLIntegral_rnDeriv_le s).trans ((h s).trans_eq (withDensity_apply _ hs))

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

/-- The density with respect to `ξ` is monotone in the measure: a measure below a finite
measure `ν` has, `ξ`-almost everywhere, a density below that of `ν`. -/
theorem rnDeriv_le_rnDeriv_of_le [SigmaFinite ξ] [IsFiniteMeasure ν] (h : μ ≤ ν) :
    μ.rnDeriv ξ ≤ᵐ[ξ] ν.rnDeriv ξ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν h
  have : IsFiniteMeasure (ν - μ) := isFiniteMeasure_of_le ν sub_le
  filter_upwards [rnDeriv_add (ν - μ) μ ξ] with x hx
  rw [sub_add_cancel_of_le h] at hx
  rw [hx, Pi.add_apply]
  exact le_add_self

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
