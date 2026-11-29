/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import Mathlib.MeasureTheory.Measure.GiryMonad
import LMLExplore.EValues.EffectiveSet.Dominated
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The effective null of a sample on a countable alphabet

Let `𝓧` be a countable space with measurable singletons and `S₁` a null of measures of mass at
most one on `𝓧`. The pointwise closure of `S₁` (`ProbabilityTheory.pointwiseClosure`) is the set
of the pointwise limits of the masses of the points of members of `S₁`. For every `n`, the
effective null of the `n`-sample null `sampleNull S₁ n` is the set of the measures `μ` on
`Fin n → 𝓧` below a mixture of products of members of the pointwise closure: for some probability
measure `π` on the measures of `𝓧` carried by the pointwise closure,
`μ A ≤ ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂π` for every measurable `A`
[EVR26, Note 43, Theorem 2].

* **Mixtures are in the effective null.** The products of a member `R` of the pointwise closure
  are in the effective null, by Fatou's lemma for sums: the masses of the points of the products
  of members tend to those of the products of `R`. A measure below a mixture of them integrates an
  e-variable to at most the mixture of the integrals, written as sums over the points.
* **The effective null is made of mixtures.** With the counting measure as reference, the masses
  of the points of a member of the effective null lie in the closed solid convex hull of the masses
  of the points of the members of the `n`-sample null
  (`ProbabilityTheory.withDensity_mem_effectiveSet_iff`). The masses below a mixture of products
  form a convex, solid and closed set of functions that contains them, so they contain that hull.
  The set is closed since the mixing measures can be read on the closure of the masses of the
  points of the members, a compact metrizable space: a subsequence of the mixing measures
  converges weakly (Mathlib's Prokhorov theorem on a compact space), and the masses of the points
  of the products are bounded continuous functions of the masses.

## Main statements

* `ProbabilityTheory.pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure`: the products of a
  member of the pointwise closure are in the effective null of the sample null.
* `ProbabilityTheory.mem_effectiveSet_sampleNull_of_le_lintegral_pi`: a measure below a mixture of
  products of members of the pointwise closure, over a measure of mass at most one, is in the
  effective null of the sample null.
* `ProbabilityTheory.mem_effectiveSet_sampleNull_iff_exists_le_lintegral_pi`: **the effective null
  of a sample on a countable alphabet** [EVR26, Note 43, Theorem 2].

## Implementation notes

The mixing measures of the proof of closedness are probability measures on the closure of the
masses of the points of the members of `S₁`, a closed set of functions `𝓧 → ℝ≥0∞`, and are carried
to the measures of `𝓧` at the end by the measurable map `z ↦ Measure.count.withDensity z`. The
first statement is the argument of the proof of
`ProbabilityTheory.pointwiseClosure_subset_iidSaturation` in
`LMLExplore.EValues.BipolarRate.Saturation`, stated for every `n`. The statements and proofs are
adapted from `EValuesResearch/Results/Saturation.lean` and
`EValuesResearch/Results/SaturationAux.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore, with the mixing measures of
the proof of closedness on the closure of the masses instead of on the measures, and with members
of mass at most one instead of probability measures.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*,
  Theorem 2.
-/

public section

open MeasureTheory Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} [Countable 𝓧] [MeasurableSingletonClass 𝓧]
  {S₁ : Set (Measure 𝓧)} {R : Measure 𝓧} {n : ℕ}

/-! ### Mixtures of products of members of the pointwise closure -/

/-- **The products of the pointwise closure are in the effective null** [EVR26, Note 43, proof of
Theorem 2]. On a countable space with measurable singletons, for a null `S₁` of measures of mass
at most one and a member `R` of the pointwise closure of `S₁`, the `n`-fold product of `R` is in
the effective null of the `n`-sample null, for every `n`. -/
theorem pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hR : R ∈ pointwiseClosure S₁) :
    (Measure.pi fun _ : Fin n ↦ R) ∈ effectiveSet (sampleNull S₁ n) := by
  have : IsFiniteMeasure R := isFiniteMeasure_of_mem_pointwiseClosure hS₁ ENNReal.one_ne_top hR
  obtain ⟨P, hPS, hPR⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  have hP (k : ℕ) : IsFiniteMeasure (P k) := ⟨(hS₁ _ (hPS k)).trans_lt ENNReal.one_lt_top⟩
  refine mem_effectiveSet_iff.2 fun X hX ↦ ?_
  -- the masses of the points of the products converge
  have hpt (x : Fin n → 𝓧) : Tendsto (fun k ↦ (Measure.pi fun _ : Fin n ↦ P k) {x}) atTop
      (𝓝 ((Measure.pi fun _ : Fin n ↦ R) {x})) := by
    simp_rw [Measure.pi_singleton]
    exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun i _ ↦ hPR (x i))
      fun i _ ↦ measure_ne_top R _
  refine (lintegral_le_liminf_of_tendsto_measure_singleton hpt X).trans ?_
  exact liminf_le_of_frequently_le' (.of_forall fun k ↦
    hX.lintegral_le_one (pi_mem_sampleNull (hPS k)))

omit [Countable 𝓧] in
/-- The mass `∏ i, R {y i}` of the point `y` under the `n`-fold product of `R`, as a measurable
function of the measure `R`. -/
private lemma measurable_prod_measure_singleton (y : Fin n → 𝓧) :
    Measurable fun R : Measure 𝓧 ↦ ∏ i, R {y i} :=
  Finset.measurable_prod _ fun _ _ ↦ Measure.measurable_coe (measurableSet_singleton _)

/-- Against a mixture over `π` of products of finite measures, the integral of `f` is the sum over
the points `y` of `f y` times the mixture of the masses of `y`. -/
private lemma tsum_mul_lintegral_prod_eq {π : Measure (Measure 𝓧)}
    (hπ : ∀ᵐ R ∂π, IsFiniteMeasure R) (f : (Fin n → 𝓧) → ℝ≥0∞) :
    ∑' y, f y * ∫⁻ R, ∏ i, R {y i} ∂π =
      ∫⁻ R, ∫⁻ x, f x ∂(Measure.pi fun _ : Fin n ↦ R) ∂π := by
  simp_rw [← lintegral_const_mul _ (measurable_prod_measure_singleton _)]
  rw [← lintegral_tsum fun y ↦ ((measurable_prod_measure_singleton y).const_mul _).aemeasurable]
  refine lintegral_congr_ae (hπ.mono fun R hR ↦ ?_)
  simp_rw [lintegral_countable', Measure.pi_singleton]

/-- **Mixtures of products of the pointwise closure are in the effective null**, one direction of
[EVR26, Note 43, Theorem 2]. On a countable space with measurable singletons, let `S₁` be a null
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
    _ = ∫⁻ R, ∫⁻ x, X x ∂(Measure.pi fun _ : Fin n ↦ R) ∂π := tsum_mul_lintegral_prod_eq hfin X
    _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono_ae (hπS₁.mono fun R hR ↦ mem_effectiveSet_iff.1
      (pi_mem_effectiveSet_sampleNull_of_mem_pointwiseClosure hS₁ hR) X hX)
    _ ≤ 1 := by simpa using hπ

/-! ### The effective null is made of mixtures -/

/-- The masses of the points of `n` observations below a mixture of products, with mixing
measures on the closure of the masses of the points of the members of `S₁`: the functions `f`
with `f y ≤ ∫⁻ z, ∏ i, z (y i) ∂ρ` for every `y`, for some probability measure `ρ` on that
closure. -/
private def productMixtures (S₁ : Set (Measure 𝓧)) (n : ℕ) : Set ((Fin n → 𝓧) → ℝ≥0∞) :=
  {f | ∃ ρ : Measure (closure ((fun P x ↦ P {x}) '' S₁)), IsProbabilityMeasure ρ ∧
    ∀ y, f y ≤ ∫⁻ z, ∏ i, (z : 𝓧 → ℝ≥0∞) (y i) ∂ρ}

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- The masses of the points of the products of the members of `S₁` are mixtures of products. -/
private lemma image_sampleNull_subset_productMixtures (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) :
    (fun ν y ↦ ν {y}) '' sampleNull S₁ n ⊆ productMixtures S₁ n := by
  rintro _ ⟨ν, hν, rfl⟩
  obtain ⟨P, hP, rfl⟩ := mem_sampleNull.1 hν
  have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  refine ⟨Measure.dirac ⟨fun x ↦ P {x}, subset_closure (mem_image_of_mem _ hP)⟩, inferInstance,
    fun y ↦ ?_⟩
  rw [lintegral_dirac' _ (Finset.measurable_prod _ fun i _ ↦
    (measurable_pi_apply (y i)).comp measurable_subtypeVal)]
  exact (Measure.pi_singleton _ y).le

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- The mixtures of products form a convex set: the mixing measures mix. -/
private lemma convex_productMixtures : Convex ℝ≥0∞ (productMixtures S₁ n) := by
  rintro f ⟨ρ₁, h₁, hf⟩ g ⟨ρ₂, h₂, hg⟩ a b - - hab
  refine ⟨a • ρ₁ + b • ρ₂, ⟨by simp [hab]⟩, fun y ↦ ?_⟩
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  gcongr
  exacts [hf y, hg y]

omit [Countable 𝓧] [MeasurableSingletonClass 𝓧] in
/-- The mixtures of products form a solid set for the counting measure. -/
private lemma isAESolid_productMixtures : IsAESolid Measure.count (productMixtures S₁ n) := by
  rw [isAESolid_iff]
  rintro f g ⟨ρ, hρ, hf⟩ - hgf
  exact ⟨ρ, hρ, fun y ↦ (Measure.ae_count_iff.1 hgf y).trans (hf y)⟩

/-- Along a subsequence, any sequence of probability measures `ρ k` on a closed set `Z` of
functions bounded by one converges, in the sense that the mixtures `∫⁻ z, ∏ i, z (y i) ∂ρ k` of
the masses of every point `y` of `n` observations converge to those of a probability measure on
`Z`. -/
private lemma exists_tendsto_lintegral_prod_apply {Z : Set (𝓧 → ℝ≥0∞)} (hZ : IsClosed Z)
    (hZ1 : ∀ z ∈ Z, ∀ x, z x ≤ 1) (ρ : ℕ → Measure Z) (hρ : ∀ k, IsProbabilityMeasure (ρ k)) :
    ∃ (ρl : Measure Z) (φ : ℕ → ℕ), IsProbabilityMeasure ρl ∧ StrictMono φ ∧
      ∀ y : Fin n → 𝓧, Tendsto (fun j ↦ ∫⁻ z, ∏ i, (z : 𝓧 → ℝ≥0∞) (y i) ∂ρ (φ j)) atTop
        (𝓝 (∫⁻ z, ∏ i, (z : 𝓧 → ℝ≥0∞) (y i) ∂ρl)) := by
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  let ρ' : ℕ → ProbabilityMeasure Z := fun k ↦ ⟨ρ k, hρ k⟩
  obtain ⟨ρl, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq ρ'
  refine ⟨ρl, φ, inferInstance, hφ, fun y ↦ ?_⟩
  -- the mass of the point `y`, as a bounded continuous function on `Z`
  have hfin (z : Z) (i : Fin n) : (z : 𝓧 → ℝ≥0∞) (y i) ≠ ∞ :=
    ((hZ1 z z.property _).trans_lt ENNReal.one_lt_top).ne
  let F : Z →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun z ↦ ∏ i, ((z : 𝓧 → ℝ≥0∞) (y i)).toNNReal, continuous_finsetProd _ fun i _ ↦
      ENNReal.continuousOn_toNNReal.comp_continuous
        ((continuous_apply (y i)).comp continuous_subtypeVal) fun z ↦ hfin z i⟩
  have hF (z : Z) : ((F z : ℝ≥0) : ℝ≥0∞) = ∏ i, (z : 𝓧 → ℝ≥0∞) (y i) := by
    simp [F, ENNReal.coe_toNNReal (hfin z _)]
  have h := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim F
  simp only [hF] at h
  -- the measure underlying the probability measure `(ρ' ∘ φ) j` is `ρ (φ j)`
  exact h

omit [MeasurableSingletonClass 𝓧] in
/-- The mixtures of products form a closed set for the counting measure, for a null of measures of
mass at most one. -/
private lemma isAESeqClosed_productMixtures (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) :
    IsAESeqClosed Measure.count (productMixtures S₁ n) := by
  -- the masses in the closure are at most one
  have hZ1 : ∀ z ∈ closure ((fun P x ↦ P {x}) '' S₁), ∀ x, z x ≤ 1 := by
    intro z hz x
    have h : closure ((fun P x ↦ P {x}) '' S₁) ⊆ {z | z x ≤ 1} := by
      refine closure_minimal ?_ (isClosed_le (continuous_apply x) continuous_const)
      rintro _ ⟨P, hP, rfl⟩
      rw [mem_ofPred_eq]
      exact (measure_mono (subset_univ _)).trans (hS₁ P hP)
    simpa only [mem_ofPred_eq] using h hz
  rw [isAESeqClosed_iff]
  intro f g hf _ _ hfg
  choose ρ hρ hfρ using hf
  obtain ⟨ρl, φ, hρl, hφ, hlim⟩ := exists_tendsto_lintegral_prod_apply isClosed_closure hZ1 ρ hρ
  exact ⟨ρl, hρl, fun y ↦ le_of_tendsto_of_tendsto'
    ((Measure.ae_count_iff.1 hfg y).comp hφ.tendsto_atTop) (hlim y) fun j ↦ hfρ (φ j) y⟩

/-- **The effective null of a sample on a countable alphabet** [EVR26, Note 43, Theorem 2]. On a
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
  -- Step 1: with the counting measure as reference, the masses of the points of `μ` are in the
  -- closed solid convex hull of those of the members of the `n`-sample null
  have hD : (fun p ↦ Measure.count.withDensity p) '' ((fun ν y ↦ ν {y}) '' sampleNull S₁ n) =
      sampleNull S₁ n := by
    simp only [image_image, count_withDensity, Measure.sum_smul_dirac, image_id']
  have hμfin (y : Fin n → 𝓧) : μ {y} ≠ ∞ := by
    refine ((measure_mono (subset_univ _)).trans ?_).trans_lt ENNReal.one_lt_top |>.ne
    simpa using mem_effectiveSet_iff.1 hμ 1
      (isEVar_one (measure_univ_le_one_of_mem_sampleNull hS₁ n))
  have hq : (fun y ↦ μ {y}) ∈
      closedSolidConvexHull Measure.count ((fun ν y ↦ ν {y}) '' sampleNull S₁ n) := by
    obtain ⟨P, hP⟩ := hne
    refine (withDensity_mem_effectiveSet_iff (μ := Measure.count)
      ⟨_, mem_image_of_mem _ (pi_mem_sampleNull (n := n) hP)⟩
      (fun p _ ↦ measurable_of_countable p) (measurable_of_countable _)
      (ae_of_all _ hμfin)).1 ?_
    rwa [hD, count_withDensity, Measure.sum_smul_dirac]
  -- Step 2: the hull is made of mixtures of products, with mixing measures on the closure of the
  -- masses of the points of the members
  obtain ⟨ρ, hρ, hρμ⟩ := closedSolidConvexHull_subset (image_sampleNull_subset_productMixtures hS₁)
    convex_productMixtures isAESolid_productMixtures (isAESeqClosed_productMixtures hS₁) hq
  -- Step 3: carry the mixing measure to the measures with these masses
  set Φ : closure ((fun P x ↦ P {x}) '' S₁) → Measure 𝓧 :=
    fun z ↦ Measure.count.withDensity (z : 𝓧 → ℝ≥0∞)
  have hΦ : Measurable Φ := (measurable_withDensity (μ := Measure.count)
    (f := fun (z : 𝓧 → ℝ≥0∞) x ↦ z x)
    (measurable_from_prod_countable_left fun x ↦ measurable_pi_apply x)).comp
      measurable_subtypeVal
  have hΦx (z : closure ((fun P x ↦ P {x}) '' S₁)) (x : 𝓧) : Φ z {x} = (z : 𝓧 → ℝ≥0∞) x := by
    simp only [Φ, count_withDensity, Measure.sum_smul_dirac_singleton]
  have hπS₁ : ∀ᵐ R ∂ρ.map Φ, R ∈ pointwiseClosure S₁ := by
    refine (ae_map_iff hΦ.aemeasurable measurableSet_pointwiseClosure).2
      (ae_of_all _ fun z ↦ mem_pointwiseClosure_iff.2 ?_)
    simpa only [hΦx] using z.property
  have hfin : ∀ᵐ R ∂ρ.map Φ, IsFiniteMeasure R := hπS₁.mono fun R hR ↦
    isFiniteMeasure_of_mem_pointwiseClosure hS₁ ENNReal.one_ne_top hR
  refine ⟨ρ.map Φ, inferInstance, hπS₁, fun A hA ↦ ?_⟩
  calc μ A = ∑' y, A.indicator 1 y * μ {y} := by
        rw [← lintegral_indicator_one hA, lintegral_countable']
    _ ≤ ∑' y, A.indicator 1 y * ∫⁻ R, ∏ i, R {y i} ∂ρ.map Φ := by
        refine tsum_le_tsum fun y ↦ ?_
        gcongr
        refine (hρμ y).trans_eq ?_
        rw [lintegral_map (measurable_prod_measure_singleton y) hΦ]
        simp only [hΦx]
    _ = ∫⁻ R, (Measure.pi fun _ : Fin n ↦ R) A ∂ρ.map Φ := by
        rw [tsum_mul_lintegral_prod_eq hfin]
        simp only [lintegral_indicator_one hA]

end ProbabilityTheory
