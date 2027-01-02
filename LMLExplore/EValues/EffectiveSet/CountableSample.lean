/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import Mathlib.MeasureTheory.Measure.GiryMonad
import LMLExplore.EValues.EffectiveSet.Compact
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The effective null of a sample on a countable alphabet

Let `𝓧` be a countable space with measurable singletons and `S₁` a nonempty null of measures of
mass at most one on `𝓧`. The pointwise closure of `S₁` (`ProbabilityTheory.pointwiseClosure`) is
the set of the pointwise limits of the masses of the points of members of `S₁`. For every `n`, the
effective null of the `n`-sample null `sampleNull S₁ n` is the set of the measures `μ` on
`Fin n → 𝓧` below a mixture of products of members of the pointwise closure: for some probability
measure `π` on the measures of `𝓧` carried by the pointwise closure,
`μ A ≤ ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂π` for every measurable `A`
[DS26, Theorem 4.14]. The direction from mixtures to the effective null holds without
nonemptiness, for a mixing measure of mass at most one.

* **Mixtures are in the effective null.** The products of a member `R` of the pointwise closure
  are in the effective null, by Fatou's lemma: the mass `R s` of a set is at most the limit
  inferior of the masses of `s` under a sequence of members, and this passes to the products
  (`ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_measure_le_liminf`). A measure below a
  mixture of them integrates an e-variable to at most the mixture of the integrals, written as sums
  over the points.
* **The effective null is made of mixtures.** The closure of the masses of the points of the
  members of `S₁` is a compact space, and it parametrizes the measures of the pointwise closure. The
  masses of the points of their products are bounded continuous functions on it, so that the masses
  of the points of a member of the effective null are below those of a mixture of the products
  (`ProbabilityTheory.exists_forall_measure_le_lintegral_of_mem_effectiveSet_range`).

## Main statements

* `ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure`: the products of a
  member of the pointwise closure are in the effective null of the sample null.
* `ProbabilityTheory.effectiveSet_sampleNull_pointwiseClosure`: a null and its pointwise closure
  have sample nulls with the same effective null, hence with the same e-variables.
* `ProbabilityTheory.mem_effectiveSet_sampleNull_of_le_lintegral_pi`: a measure below a mixture of
  products of members of the pointwise closure, over a measure of mass at most one, is in the
  effective null of the sample null.
* `ProbabilityTheory.mem_effectiveSet_sampleNull_iff_exists_le_lintegral_pi`: **the effective null
  of a sample on a countable alphabet** [DS26, Theorem 4.14].

## Implementation notes

The mixing measures of the proof are probability measures on the closure of the masses of the points
of the members of `S₁`, a closed set of functions `𝓧 → ℝ≥0∞`, and are carried to the measures of
`𝓧` at the end by the measurable map `z ↦ Measure.count.withDensity z`. The first statement, for
every `n`, gives `ProbabilityTheory.pointwiseClosure_subset_iidSaturation` in
`LMLExplore.EValues.BipolarRate.Saturation`. The statements are adapted from
`EValuesResearch/Results/Saturation.lean` and `EValuesResearch/Results/SaturationAux.lean` (commit
`83205cb`) in the paper project `RemyDegenne/evalues_research`, with members of mass at most one
instead of probability measures; the proof of the second direction is replaced by the compactness
argument of `LMLExplore.EValues.EffectiveSet.Compact`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} [Countable 𝓧] [MeasurableSingletonClass 𝓧]
  {S₁ : Set (Measure 𝓧)} {R : Measure 𝓧} {n : ℕ}

/-! ### Mixtures of products of members of the pointwise closure -/

/-- **The products of the pointwise closure are in the effective null** [DS26, proof of Theorem
4.14]. On a countable space with measurable singletons, for a null `S₁` of measures of mass at most
one and a member `R` of the pointwise closure of `S₁`, the `n`-fold product of `R` is in the
effective null of the `n`-sample null, for every `n`. -/
theorem pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hR : R ∈ pointwiseClosure S₁) :
    (Measure.pi fun _ : Fin n ↦ R) ∈ effectiveSet (sampleNull S₁ n) := by
  have : IsFiniteMeasure R := isFiniteMeasure_of_mem_pointwiseClosure hS₁ ENNReal.one_ne_top hR
  obtain ⟨P, hPS, hPR⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  refine pi_mem_effectiveSet_sampleNull_of_measure_le_liminf (fun P hP ↦ ?_) (.of_forall hPS)
    (fun s _ ↦ measure_le_liminf_of_tendsto_measure_singleton hPR s) n
  have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  infer_instance

/-- On a countable space with measurable singletons, for a null `S₁` of measures of mass at most
one, the `n`-sample nulls of `S₁` and of its pointwise closure have the same effective null, for
every `n`. -/
theorem effectiveSet_sampleNull_pointwiseClosure (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (n : ℕ) :
    effectiveSet (sampleNull (pointwiseClosure S₁) n) = effectiveSet (sampleNull S₁ n) := by
  refine effectiveSet_eq_of_subset_of_subset_effectiveSet
    (sampleNull_mono subset_pointwiseClosure n) fun _ hP ↦ ?_
  obtain ⟨R, hR, rfl⟩ := mem_sampleNull.1 hP
  exact pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure hS₁ hR

/-- **Mixtures of products of the pointwise closure are in the effective null**, one direction of
[DS26, Theorem 4.14]. On a countable space with measurable singletons, let `S₁` be a null
of measures of mass at most one and `π` a measure of mass at most one on the measures of `𝓧`,
carried by the pointwise closure of `S₁`. A measure `μ` on `Fin n → 𝓧` with
`μ A ≤ ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂π` for every measurable `A` is in the effective
null of the `n`-sample null. -/
theorem mem_effectiveSet_sampleNull_of_le_lintegral_pi (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    {π : Measure (Measure 𝓧)} (hπ : π univ ≤ 1) (hπS₁ : ∀ᵐ R ∂π, R ∈ pointwiseClosure S₁)
    {μ : Measure (Fin n → 𝓧)}
    (hμ : ∀ A, MeasurableSet A → μ A ≤ ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂π) :
    μ ∈ effectiveSet (sampleNull S₁ n) := by
  have hfin : ∀ᵐ R ∂π, IsFiniteMeasure R := hπS₁.mono fun R hR ↦
    isFiniteMeasure_of_mem_pointwiseClosure hS₁ ENNReal.one_ne_top hR
  refine mem_effectiveSet_iff.2 fun X hX ↦ ?_
  calc ∫⁻ x, X x ∂μ = ∑' y, X y * μ {y} := lintegral_countable' _
    _ ≤ ∑' y, X y * ∫⁻ R, ∏ i, R {y i} ∂π := by
      refine tsum_le_tsum fun y ↦ ?_
      gcongr
      refine (hμ {y} (measurableSet_singleton y)).trans_eq (lintegral_congr_ae ?_)
      filter_upwards [hfin] with R hR using Measure.pi_singleton _ y
    _ = ∫⁻ R, ∫⁻ x, X x ∂(Measure.pi fun _ : Fin n ↦ R) ∂π :=
      Measure.tsum_mul_lintegral_prod_eq hfin X
    _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono_ae (hπS₁.mono fun R hR ↦ mem_effectiveSet_iff.1
      (pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure hS₁ hR) X hX)
    _ ≤ 1 := by simpa using hπ

/-! ### The effective null is made of mixtures -/

/-- **The effective null of a sample on a countable alphabet** [DS26, Theorem 4.14]. On a
countable space with measurable singletons, let `S₁` be a nonempty null of measures of mass at
most one. For every `n`, a measure `μ` on `Fin n → 𝓧` is in the effective null of the `n`-sample
null exactly when, for some probability measure `π` on the measures of `𝓧` carried by the
pointwise closure of `S₁`, `μ A ≤ ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂π` for every measurable
`A`. -/
theorem mem_effectiveSet_sampleNull_iff_exists_le_lintegral_pi (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hne : S₁.Nonempty) {μ : Measure (Fin n → 𝓧)} :
    μ ∈ effectiveSet (sampleNull S₁ n) ↔ ∃ π : Measure (Measure 𝓧), IsProbabilityMeasure π ∧
      (∀ᵐ R ∂π, R ∈ pointwiseClosure S₁) ∧
      ∀ A, MeasurableSet A → μ A ≤ ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂π := by
  refine ⟨fun hμ ↦ ?_, fun ⟨π, hπ, hπS₁, hle⟩ ↦
    mem_effectiveSet_sampleNull_of_le_lintegral_pi hS₁ prob_le_one hπS₁ hle⟩
  -- the closure `Z` of the masses of the points of the members is compact, and `Φ z` is the measure
  -- with masses `z`, a member of the pointwise closure
  set Z : Set (𝓧 → ℝ≥0∞) := closure ((fun P x ↦ P {x}) '' S₁)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have : Nonempty Z := (hne.image _).closure.to_subtype
  set Φ : Z → Measure 𝓧 := fun z ↦ Measure.count.withDensity (z : 𝓧 → ℝ≥0∞)
  have hΦ : Measurable Φ := (measurable_withDensity (μ := Measure.count)
    (f := fun (z : 𝓧 → ℝ≥0∞) x ↦ z x)
    (measurable_from_prod_countable_left fun x ↦ measurable_pi_apply x)).comp
      measurable_subtypeVal
  have hΦx (z : Z) (x : 𝓧) : Φ z {x} = (z : 𝓧 → ℝ≥0∞) x := by
    simp only [Φ, count_withDensity, Measure.sum_smul_dirac_singleton]
  have hΦS₁ (z : Z) : Φ z ∈ pointwiseClosure S₁ := by
    simpa only [mem_pointwiseClosure_iff, hΦx] using z.property
  have hΦ1 (z : Z) : Φ z univ ≤ 1 := measure_univ_le_of_mem_pointwiseClosure hS₁ (hΦS₁ z)
  have hΦfin (z : Z) : IsFiniteMeasure (Φ z) := ⟨(hΦ1 z).trans_lt ENNReal.one_lt_top⟩
  -- the `n`-sample null is made of products of the `Φ z`, whose masses of points are continuous in
  -- `z`: the masses of the points of `μ` are below those of a mixture of them
  have hsub : sampleNull S₁ n ⊆ range fun z ↦ Measure.pi fun _ : Fin n ↦ Φ z := by
    intro ν hν
    obtain ⟨P, hP, rfl⟩ := mem_sampleNull.1 hν
    refine ⟨⟨fun x ↦ P {x}, subset_closure (mem_image_of_mem _ hP)⟩, ?_⟩
    simp only [Φ, count_withDensity, Measure.sum_smul_dirac]
  have hcont (y : Fin n → 𝓧) : Continuous fun z ↦ (Measure.pi fun _ : Fin n ↦ Φ z) {y} := by
    refine continuous_iff_continuousAt.2 fun z ↦ Measure.tendsto_pi_singleton y fun i ↦ ?_
    simp only [hΦx]
    exact ((continuous_apply (y i)).comp continuous_subtypeVal).tendsto z
  obtain ⟨ρ, hρμ⟩ := exists_forall_measure_le_lintegral_of_mem_effectiveSet_range
    ENNReal.one_ne_top (fun z ↦ by simpa [Measure.pi_univ] using pow_le_one₀ zero_le (hΦ1 z))
    measurableSet_singleton hcont (effectiveSet_mono hsub hμ)
  -- carry the mixing measure to the measures of `𝓧`
  have hπS₁ : ∀ᵐ R ∂(ρ : Measure Z).map Φ, R ∈ pointwiseClosure S₁ :=
    (ae_map_iff hΦ.aemeasurable measurableSet_pointwiseClosure).2 (ae_of_all _ hΦS₁)
  have hfin : ∀ᵐ R ∂(ρ : Measure Z).map Φ, IsFiniteMeasure R := hπS₁.mono fun R hR ↦
    isFiniteMeasure_of_mem_pointwiseClosure hS₁ ENNReal.one_ne_top hR
  refine ⟨(ρ : Measure Z).map Φ, inferInstance, hπS₁, fun A hA ↦ ?_⟩
  calc μ A = ∑' y, A.indicator 1 y * μ {y} := by
        rw [← lintegral_indicator_one hA, lintegral_countable']
    _ ≤ ∑' y, A.indicator 1 y * ∫⁻ R, ∏ i, R {y i} ∂(ρ : Measure Z).map Φ := by
        refine tsum_le_tsum fun y ↦ ?_
        gcongr
        refine (hρμ y).trans_eq ?_
        rw [lintegral_map (Measure.measurable_prod_measure_singleton y) hΦ]
        simp only [Measure.pi_singleton]
    _ = ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂(ρ : Measure Z).map Φ := by
        rw [Measure.tsum_mul_lintegral_prod_eq hfin]
        simp only [lintegral_indicator_one hA]

end ProbabilityTheory
