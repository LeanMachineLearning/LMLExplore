/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension

/-!
# The mass and the integrals of finite measures

The total mass `MeasureTheory.FiniteMeasure.mass` is the real measure of the whole space. It is
additive and commutes with scalar multiplication. For the topology of weak convergence, the integral
of a continuous function with values in `ℝ≥0∞` and a finite upper bound is a continuous function of
the finite measure, and so is the mass of a clopen set. The mass of an open set is a lower
semicontinuous function of the finite measure on a space with Mathlib's property
`HasOuterApproxClosed`, for instance a pseudo-metrizable space: the indicator of a closed set is the
limit of a sequence of bounded continuous functions that are above it. The integral of a function
that is continuous and bounded on a closed set `s` of a normal space is continuous on the set of the
finite measures carried by `s`, although the function need not be continuous outside of `s`. On a
compact pseudo-metrizable space, the finite Borel measures inject continuously into `ℕ → ℝ≥0`, so
that their compact sets are metrizable.

## Main statements

* `MeasureTheory.FiniteMeasure.measureReal_univ_eq_mass`: the real measure of the whole space is
  the mass.
* `MeasureTheory.FiniteMeasure.mass_add`: the mass of a sum is the sum of the masses.
* `MeasureTheory.FiniteMeasure.mass_smul`: the mass of `c • μ` is `c • μ.mass`.
* `MeasureTheory.FiniteMeasure.continuous_lintegral_of_le`: for a continuous `f : Ω → ℝ≥0∞` with a
  finite upper bound, `μ ↦ ∫⁻ x, f x ∂μ` is continuous.
* `MeasureTheory.FiniteMeasure.continuous_measure_of_isClopen`: the mass of a clopen set is
  continuous in the finite measure.
* `MeasureTheory.FiniteMeasure.lowerSemicontinuous_apply_of_isOpen`: the mass of an open set is
  lower semicontinuous in the finite measure, on a space with the property `HasOuterApproxClosed`.
* `MeasureTheory.FiniteMeasure.continuousOn_integral_of_continuousOn`: for `f` continuous and
  bounded on a closed set `s`, `μ ↦ ∫ x, f x ∂μ` is continuous on the set of the finite measures
  carried by `s`.
* `MeasureTheory.FiniteMeasure.exists_continuous_injective_nat_nnreal`: on a compact
  pseudo-metrizable space with its Borel σ-algebra, there is a continuous injective map from the
  finite measures to `ℕ → ℝ≥0`.

## Implementation notes

`continuousOn_integral_of_continuousOn` generalizes the step of
`EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research` that the mean of a law on `[0, 1]` is continuous in the law, with
the Tietze extension theorem instead of the projection onto `[0, 1]`.

`exists_continuous_injective_nat_nnreal` integrates against a dense sequence of the separable space
of the bounded continuous functions with values in `ℝ≥0`; a finite measure is determined by these
integrals, which are Lipschitz in the function.
-/

public section

open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

-- `high`: the simp lemma `measureReal_eq_coe_coeFn` would otherwise rewrite the left-hand side.
/-- The real measure of the whole space under a finite measure is its mass. -/
@[simp high]
theorem measureReal_univ_eq_mass (μ : FiniteMeasure Ω) :
    (μ : Measure Ω).real Set.univ = μ.mass := by
  rw [measureReal_eq_coe_coeFn, mass]

/-- The mass of a sum of finite measures is the sum of their masses. -/
@[simp]
theorem mass_add (μ ν : FiniteMeasure Ω) : (μ + ν).mass = μ.mass + ν.mass := by
  rw [← ENNReal.coe_inj]
  push_cast
  simp only [ennreal_mass, toMeasure_add, add_apply]

/-- The mass of a scalar multiple of a finite measure. -/
@[simp]
theorem mass_smul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0]
    [IsScalarTower R ℝ≥0 ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) (μ : FiniteMeasure Ω) :
    (c • μ).mass = c • μ.mass := by
  rw [← ENNReal.coe_inj, ENNReal.coe_smul, ennreal_mass, ennreal_mass, toMeasure_smul,
    smul_apply]

/-- **Continuity of integrals on the finite measures carried by a closed set.** Let `f` be a real
function that is continuous and bounded on a closed set `s` of a normal space. For the topology of
weak convergence, `μ ↦ ∫ x, f x ∂μ` is continuous on the set of the finite measures carried by
`s`. -/
theorem continuousOn_integral_of_continuousOn [TopologicalSpace Ω] [NormalSpace Ω]
    [OpensMeasurableSpace Ω] {s : Set Ω} (hs : IsClosed s) {f : Ω → ℝ} (hf : ContinuousOn f s)
    (hfs : Bornology.IsBounded (f '' s)) :
    ContinuousOn (fun μ : FiniteMeasure Ω ↦ ∫ x, f x ∂(μ : Measure Ω))
      {μ | ∀ᵐ x ∂(μ : Measure Ω), x ∈ s} := by
  -- extend the restriction of `f` to `s` to a bounded continuous function `g`
  obtain ⟨C, hC⟩ := hfs.exists_norm_le
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.ofNormedAddCommGroup (s.domRestrict f) hf.domRestrict C
      fun x ↦ hC _ (Set.mem_image_of_mem f x.property)) hs
  refine (continuous_integral g).continuousOn.congr
    fun μ hμ ↦ integral_congr_ae ?_
  filter_upwards [hμ] with x hx
  simpa using (DFunLike.congr_fun hg ⟨x, hx⟩).symm

/-- **Continuity of the integral of a bounded continuous function with values in `ℝ≥0∞`.** For a
continuous `f : Ω → ℝ≥0∞` with values at most a finite `C`, the map `μ ↦ ∫⁻ x, f x ∂μ` is continuous
on the finite measures, for the topology of weak convergence. -/
theorem continuous_lintegral_of_le [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {f : Ω → ℝ≥0∞}
    (hf : Continuous f) {C : ℝ≥0∞} (hC : C ≠ ∞) (hfC : ∀ x, f x ≤ C) :
    Continuous fun μ : FiniteMeasure Ω ↦ ∫⁻ x, f x ∂(μ : Measure Ω) := by
  have hft (x : Ω) : f x ≠ ∞ := ne_top_of_le_ne_top hC (hfC x)
  let g : Ω →ᵇ ℝ≥0 := .mkOfBound
    ⟨fun x ↦ (f x).toNNReal, ENNReal.continuousOn_toNNReal.comp_continuous hf hft⟩ C.toNNReal
    fun x y ↦ by
      have h (z : Ω) : (f z).toNNReal ≤ C.toNNReal := ENNReal.toNNReal_mono hC (hfC z)
      exact abs_sub_le_of_nonneg_of_le NNReal.zero_le_coe (h x) NNReal.zero_le_coe (h y)
  have hg (x : Ω) : (g x : ℝ≥0∞) = f x := ENNReal.coe_toNNReal (hft x)
  simpa only [hg] using continuous_lintegral_boundedContinuousFunction g

/-- The mass of a clopen set is a continuous function of the finite measure, for the topology of
weak convergence. -/
theorem continuous_measure_of_isClopen [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {E : Set Ω}
    (hE : IsClopen E) : Continuous fun μ : FiniteMeasure Ω ↦ (μ : Measure Ω) E := by
  simpa only [lintegral_indicator_one hE.isOpen.measurableSet] using
    continuous_lintegral_of_le (f := E.indicator 1)
      (continuous_one.indicator (by simp [hE.frontier_eq])) ENNReal.one_ne_top
      fun x ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x

/-- The mass of an open set is a lower semicontinuous function of the finite measure, for the
topology of weak convergence, on a space with the property `HasOuterApproxClosed`, for instance a
pseudo-metrizable space. For probability measures, this is Tau Ceti's
`ProbabilityMeasure.lowerSemicontinuous_apply_of_isOpen`. -/
theorem lowerSemicontinuous_apply_of_isOpen [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {G : Set Ω} (hG : IsOpen G) :
    LowerSemicontinuous fun μ : FiniteMeasure Ω ↦ (μ : Measure Ω) G := by
  -- the mass of `G` is the supremum of the differences of the total mass and of the integrals of
  -- continuous functions that approximate the indicator of `Gᶜ` from above
  have hF := hG.isClosed_compl
  have hsup (μ : FiniteMeasure Ω) : (μ : Measure Ω) G =
      ⨆ n, ((μ : Measure Ω) Set.univ - ∫⁻ x, hF.apprSeq n x ∂(μ : Measure Ω)) := by
    have hμG : (μ : Measure Ω) G = (μ : Measure Ω) Set.univ - (μ : Measure Ω) Gᶜ := by
      rw [← measure_compl hF.measurableSet (measure_ne_top _ _), compl_compl]
    rw [hμG]
    refine le_antisymm (le_of_tendsto' (ENNReal.Tendsto.sub tendsto_const_nhds
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _) (.inl (measure_ne_top _ _)))
      (le_iSup fun n ↦ (μ : Measure Ω) Set.univ - ∫⁻ x, hF.apprSeq n x ∂(μ : Measure Ω)))
      (iSup_le fun n ↦ ?_)
    exact tsub_le_tsub_left (HasOuterApproxClosed.measure_le_lintegral hF _ n) _
  simp_rw [hsup]
  refine lowerSemicontinuous_iSup fun n ↦ Continuous.lowerSemicontinuous ?_
  exact continuous_iff_continuousAt.2 fun μ ↦ ENNReal.Tendsto.sub
    ((continuous_measure_of_isClopen isClopen_univ).tendsto μ)
    ((continuous_lintegral_boundedContinuousFunction _).tendsto μ) (.inl (measure_ne_top _ _))

/-- On a compact pseudo-metrizable space with its Borel σ-algebra, there is a continuous injective
map from the finite measures, with the topology of weak convergence, to `ℕ → ℝ≥0`. In particular,
compact sets of finite measures are metrizable. -/
theorem exists_continuous_injective_nat_nnreal [TopologicalSpace Ω] [CompactSpace Ω]
    [TopologicalSpace.PseudoMetrizableSpace Ω] [BorelSpace Ω] :
    ∃ Φ : FiniteMeasure Ω → ℕ → ℝ≥0, Continuous Φ ∧ Function.Injective Φ := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Ω
  -- the bounded continuous functions are separable, as the continuous functions are
  have e := ContinuousMap.isometryEquivBoundedOfCompact Ω ℝ≥0
  have : TopologicalSpace.SeparableSpace (Ω →ᵇ ℝ≥0) :=
    e.surjective.denseRange.separableSpace e.continuous
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Ω →ᵇ ℝ≥0)
  refine ⟨fun μ n ↦ μ.testAgainstNN (u n),
    continuous_pi fun n ↦ continuous_testAgainstNN_eval (u n), fun μ ν h ↦ ?_⟩
  -- the integrals against `μ` and `ν` are continuous in the function and agree on `u`
  exact injective_toWeakDualBCNN <| DFunLike.coe_injective <|
    hu.equalizer μ.toWeakDualBCNN.continuous ν.toWeakDualBCNN.continuous h

end MeasureTheory.FiniteMeasure
