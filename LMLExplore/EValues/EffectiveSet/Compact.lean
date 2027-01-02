/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.MeasureTheory.Measure.Setwise.Compact
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Compact
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.Analysis.Convex.ENNReal
import LMLExplore.EValues.EffectiveSet.ConvexHull
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import LMLExplore.MeasureTheory.Measure.HasOuterApproxClosed
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Basic
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.MeasureTheory.Measure.TotalVariation.Pi
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Probability.Kernel.ProductMixture
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The effective null of a compact null

The members of the effective null `effectiveSet S` of a null `S` include the measures setwise below
a mixture of members of `S`, or below a limit of such mixtures. This file shows that there are no
others when the mixtures form a compact set for a topology in which enough integrals are upper
semicontinuous.

All the cases follow from one compactness argument
(`ProbabilityTheory.exists_forall_lintegral_le_of_mem_effectiveSet`). Let `μ` be in the effective
null of a nonempty null of bounded masses, let `φ i` be measurable functions with values in
`[0, 1]`, and let a compact set `K` parametrize upper bounds `I i t`, upper semicontinuous in `t`,
such that every member `P` of the convex hull of `S` has a `t` in `K` with `∫⁻ φ i ∂P ≤ I i t` for
every `i`. Then `μ` has one too. Indeed, for finitely many functions, `μ` is below a member of the
convex hull up to an arbitrarily small error
(`ProbabilityTheory.exists_mem_convexHull_forall_lintegral_le_add_of_mem_effectiveSet`), and
compactness gives one `t` for all the functions and without error. It remains to choose the
functions so that the bounds give `μ ≤ P` for the measure `P` of parameter `t`.

* **Convex nulls.** If `S` is convex, take `K = S`. The indicators of the measurable sets give the
  convex nulls that are setwise compact, on any measurable space. The bounded continuous functions
  give the convex nulls that are weakly compact, on a space in which the indicators of the closed
  sets are limits of bounded continuous functions (Mathlib's `HasOuterApproxClosed`, true in every
  pseudo-metrizable space).
* **Compact spaces of parameters.** If `S` is the range of a map `κ` on a compact Hausdorff space
  `K` for which the masses `κ k s` are continuous in `k`, the probability measures on `K` form a
  compact space, on which the masses of the mixtures are continuous. A finite null is the case of a
  finite discrete space, and a null compact in total variation, with the laws of its samples, is the
  case of the null itself.
* **Countable alphabets.** On a countable space with measurable singletons, the indicators of the
  points are enough, and the limits of the masses of the points of the members of the convex hull
  form a compact set. No compactness is asked of the null.

## Main statements

* `ProbabilityTheory.exists_forall_lintegral_le_of_mem_effectiveSet`,
  `ProbabilityTheory.exists_forall_measure_le_of_mem_effectiveSet`: the compactness argument, for
  functions and for sets.
* `ProbabilityTheory.mem_effectiveSet_iff_exists_le_of_isSetwiseCompact`,
  `ProbabilityTheory.mem_effectiveSet_iff_exists_le_of_isCompact_finiteMeasure`,
  `ProbabilityTheory.mem_effectiveSet_iff_exists_le_of_isCompact_probabilityMeasure`: the effective
  null of a nonempty convex null of finite measures that is setwise compact, or weakly compact, is
  the set of the measures below a member.
* `ProbabilityTheory.mem_effectiveSet_range_iff_exists_le_bind`: **the effective null of a compact
  null**, the measures below a mixture `(π : Measure K).bind κ`.
* `ProbabilityTheory.mem_effectiveSet_range_iff`: the effective null of finitely many finite
  measures `P i` consists of the measures setwise below some convex combination `∑ i, w i • P i`
  [LRR25, Corollary 4.6].
* `ProbabilityTheory.effectiveSet_range_inter_eq_convexHull`: for finitely many probability
  measures, the probability measures of the effective null are the convex hull of the null
  [LRR25, Corollary 4.6].
* `MeasureTheory.IsTVCompact.mem_effectiveSet_iff_exists_le_bind`,
  `MeasureTheory.IsTVCompact.mem_effectiveSet_sampleNull_iff_exists_le_bind`: for a nonempty null
  that is compact in total variation, the effective null, and that of the `n`-sample null when the
  members are probability measures, are the measures below a mixture.
* `MeasureTheory.IsTVCompact.exists_restrict_support_eq_of_pi_mem_effectiveSet`: for a null of
  probability measures that is compact in total variation, if the law of two independent
  observations of law `m` is in the effective null of the two-sample null and an e-variable `N` has
  mean `1` under `m`, then `m` agrees with a member of the null where `N` does not vanish.
* `ProbabilityTheory.effectiveSet_pointwiseClosure`: on a countable space with measurable
  singletons, a null and its pointwise closure have the same effective null.
* `ProbabilityTheory.mem_effectiveSet_iff_exists_mem_pointwiseClosure_convexHull`,
  `ProbabilityTheory.mem_effectiveSet_iff_mem_pointwiseClosure_convexHull`: on a countable space
  with measurable singletons, the effective null of a nonempty null of bounded masses is the set of
  the measures below a member of the pointwise closure of the convex hull, and when the members have
  mass at most one its probability measures are those of that closure.

## Implementation notes

The mixing measures of a null compact in total variation are probability measures on the null as a
subtype of the measures, since the null need not be a measurable set of measures.

The statements on convex nulls and on countable alphabets, stated there for weakly compact nulls and
for finite alphabets, are adapted from
`EValuesResearch/ForLMLExplore/EValues/EffectiveSet/WeakCompact.lean` and
`EValuesResearch/ForLMLExplore/EValues/KLInf/ConvexHull.lean`, and those on nulls compact in total
variation from `EValuesResearch/ForLMLExplore/EValues/EffectiveSet/Compact.lean` and
`EValuesResearch/Results/Atlas/CompactNull.lean`, in `RemyDegenne/evalues_research` at commit
`6db2ef6`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, Corollary 4.6.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026.
-/

public section

open MeasureTheory Set Filter
open Function (support)
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {μ : Measure Ω} {C : ℝ≥0∞}

/-! ### The compactness argument -/

/-- **The compactness argument for the effective null.** Let `S` be a nonempty null of measures of
mass at most a finite `C`, let `φ i` be measurable functions with values in `[0, 1]`, for `i` in any
index type, and let `I i` be upper semicontinuous functions on a topological space, with a compact
set `K`. If for every member `P` of the convex hull of `S` some `t` in `K` has `∫⁻ φ i ∂P ≤ I i t`
for every `i`, then for every member `μ` of the effective null of `S` some `t` in `K` has
`∫⁻ φ i ∂μ ≤ I i t` for every `i`. -/
theorem exists_forall_lintegral_le_of_mem_effectiveSet {T ι : Type*} [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) (hC : C ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ C) (hS_ne : S.Nonempty)
    (hμ : μ ∈ effectiveSet S) {φ : ι → Ω → ℝ≥0∞} (hφ : ∀ i, Measurable (φ i))
    (hφ1 : ∀ i, φ i ≤ 1) {I : ι → T → ℝ≥0∞} (hI : ∀ i, UpperSemicontinuous (I i))
    (h : ∀ P ∈ convexHull ℝ≥0∞ S, ∃ t ∈ K, ∀ i, ∫⁻ ω, φ i ω ∂P ≤ I i t) :
    ∃ t ∈ K, ∀ i, ∫⁻ ω, φ i ω ∂μ ≤ I i t := by
  -- the sets of the `t` with `c ≤ I i t`, for `c < ∫⁻ φ i ∂μ`, are closed: they have a common point
  -- in `K` as soon as any finitely many of them do
  obtain ⟨t, htK, ht⟩ : (K ∩ ⋂ p : {p : ι × ℝ≥0∞ // p.2 < ∫⁻ ω, φ p.1 ω ∂μ},
      I p.val.1 ⁻¹' Ici p.val.2).Nonempty := by
    refine hK.inter_iInter_nonempty _ (fun p ↦ (hI _).isClosed_preimage _) fun u ↦ ?_
    -- finitely many of the inequalities `c < ∫⁻ φ i ∂μ` have a common slack `ε`
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0∞), ∀ p ∈ u, p.val.2 + ε < ∫⁻ ω, φ p.val.1 ω ∂μ := by
      refine (eventually_all_finset u).2 fun p _ ↦ ?_
      have hlim : Tendsto (fun ε ↦ p.val.2 + ε) (𝓝 0) (𝓝 p.val.2) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ≥0∞))).const_add p.val.2
      exact (hlim.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds p.property)
    obtain ⟨ε, hεu, hε0, hε1⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    -- a member of the convex hull satisfies these inequalities up to `ε`
    obtain ⟨P, hP, hPφ⟩ := exists_mem_convexHull_forall_lintegral_le_add_of_mem_effectiveSet
      (ι := u) hC hS hS_ne hμ (fun p ↦ hφ p.val.val.1) (fun p ↦ hφ1 p.val.val.1) hε0.ne'
    obtain ⟨t, htK, ht⟩ := h P hP
    refine ⟨t, htK, mem_iInter₂.2 fun p hp ↦ ?_⟩
    refine (ENNReal.add_le_add_iff_right hε1.ne_top).1 ((hεu p hp).le.trans ?_)
    exact (hPφ ⟨p, hp⟩).trans (by gcongr; exact ht p.val.1)
  exact ⟨t, htK, fun i ↦ le_of_forall_lt_imp_le_of_dense fun c hc ↦
    mem_iInter.1 ht ⟨(i, c), hc⟩⟩

/-- The compactness argument `ProbabilityTheory.exists_forall_lintegral_le_of_mem_effectiveSet` for
the masses of measurable sets `A i`: if every member `P` of the convex hull of `S` has a `t` in the
compact set `K` with `P (A i) ≤ I i t` for every `i`, then so does every member of the effective
null of `S`. -/
theorem exists_forall_measure_le_of_mem_effectiveSet {T ι : Type*} [TopologicalSpace T]
    {K : Set T} (hK : IsCompact K) (hC : C ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ C) (hS_ne : S.Nonempty)
    (hμ : μ ∈ effectiveSet S) {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    {I : ι → T → ℝ≥0∞} (hI : ∀ i, UpperSemicontinuous (I i))
    (h : ∀ P ∈ convexHull ℝ≥0∞ S, ∃ t ∈ K, ∀ i, P (A i) ≤ I i t) :
    ∃ t ∈ K, ∀ i, μ (A i) ≤ I i t := by
  simpa only [lintegral_indicator_one (hA _)] using
    exists_forall_lintegral_le_of_mem_effectiveSet hK hC hS hS_ne hμ
      (φ := fun i ↦ (A i).indicator 1) (fun i ↦ measurable_one.indicator (hA i))
      (fun i ↦ indicator_le_self' fun _ _ ↦ zero_le) hI
      (by simpa only [lintegral_indicator_one (hA _)] using h)

/-! ### Convex nulls -/

/-- **The effective null of a setwise compact convex null.** On any measurable space, let `S` be a
nonempty convex set of finite measures that is setwise compact, that is, compact for the coarsest
topology for which the masses of the measurable sets are continuous. A measure is in the effective
null of `S` exactly when it is setwise below a member of `S`. -/
theorem mem_effectiveSet_iff_exists_le_of_isSetwiseCompact (hS : ∀ P ∈ S, IsFiniteMeasure P)
    (hS_conv : Convex ℝ≥0∞ S) (hS_compact : IsSetwiseCompact S) (hS_ne : S.Nonempty) :
    μ ∈ effectiveSet S ↔ ∃ P ∈ S, μ ≤ P := by
  refine ⟨fun hμ ↦ ?_, fun ⟨P, hP, hμP⟩ ↦ mem_effectiveSet_of_le (subset_effectiveSet hP) hμP⟩
  rw [isSetwiseCompact_iff] at hS_compact
  -- the masses are bounded by that of a member
  obtain ⟨_, ⟨R, hR, rfl⟩, hmax⟩ := hS_compact.exists_isMaxOn (hS_ne.image _)
    (continuous_apply (⟨univ, .univ⟩ : {s : Set Ω // MeasurableSet s})).continuousOn
  have := hS R hR
  obtain ⟨_, ⟨P, hP, rfl⟩, h⟩ := exists_forall_measure_le_of_mem_effectiveSet hS_compact
    (measure_ne_top R univ) (fun P hP ↦ hmax (mem_image_of_mem _ hP)) hS_ne hμ
    Subtype.property (I := fun s t ↦ t s) (fun s ↦ (continuous_apply s).upperSemicontinuous)
    (by rw [hS_conv.convexHull_eq]; exact fun P hP ↦ ⟨_, mem_image_of_mem _ hP, fun _ ↦ le_rfl⟩)
  exact ⟨P, hP, Measure.le_iff.2 fun s hs ↦ h ⟨s, hs⟩⟩

/-- **The effective null of a weakly compact convex null of finite measures.** On a topological
space with its Borel σ-algebra, in which the indicators of the closed sets are limits of bounded
continuous functions (`HasOuterApproxClosed`), let `S` be a nonempty convex set of finite measures
that is compact for the topology of weak convergence. A measure is in the effective null of `S`
exactly when it is setwise below a member of `S`. -/
theorem mem_effectiveSet_iff_exists_le_of_isCompact_finiteMeasure [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω] (hS : ∀ P ∈ S, IsFiniteMeasure P)
    (hS_conv : Convex ℝ≥0∞ S)
    (hS_compact : IsCompact {P : FiniteMeasure Ω | (P : Measure Ω) ∈ S}) (hS_ne : S.Nonempty) :
    μ ∈ effectiveSet S ↔ ∃ P ∈ S, μ ≤ P := by
  refine ⟨fun hμ ↦ ?_, fun ⟨P, hP, hμP⟩ ↦ mem_effectiveSet_of_le (subset_effectiveSet hP) hμP⟩
  -- the masses are bounded by that of a member
  obtain ⟨R, -, hmax⟩ := hS_compact.exists_isMaxOn
    (hS_ne.elim fun P hP ↦ ⟨⟨P, hS P hP⟩, hP⟩) FiniteMeasure.continuous_mass.continuousOn
  have hSR (P : Measure Ω) (hP : P ∈ S) : P univ ≤ R.mass := by
    let P' : FiniteMeasure Ω := ⟨P, hS P hP⟩
    calc P univ = P'.mass := (FiniteMeasure.ennreal_mass (μ := P')).symm
    _ ≤ R.mass := ENNReal.coe_le_coe.2 (hmax (a := P') hP)
  -- the test functions are the bounded continuous functions with values in `[0, 1]`
  obtain ⟨P, hP, h⟩ := exists_forall_lintegral_le_of_mem_effectiveSet hS_compact
    ENNReal.coe_ne_top hSR hS_ne hμ (φ := fun (f : {f : Ω →ᵇ ℝ≥0 // ∀ x, f x ≤ 1}) x ↦ f.val x)
    (fun f ↦ f.val.continuous.measurable.coe_nnreal_ennreal)
    (fun f x ↦ ENNReal.coe_le_one_iff.2 (f.property x))
    (fun f ↦ (FiniteMeasure.continuous_lintegral_boundedContinuousFunction
      f.val).upperSemicontinuous)
    (by rw [hS_conv.convexHull_eq]; exact fun P hP ↦ ⟨⟨P, hS P hP⟩, hP, fun _ ↦ le_rfl⟩)
  exact ⟨P, hP, Measure.le_of_forall_lintegral_le fun f hf ↦ h ⟨f, hf⟩⟩

/-- **The effective null of a weakly compact convex null.** On a topological space with its Borel
σ-algebra, in which the indicators of the closed sets are limits of bounded continuous functions
(`HasOuterApproxClosed`), let `S` be a nonempty convex set of probability measures that is compact
for the topology of weak convergence. A measure is in the effective null of `S` exactly when it is
setwise below a member of `S`. -/
theorem mem_effectiveSet_iff_exists_le_of_isCompact_probabilityMeasure [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hS_conv : Convex ℝ≥0∞ S)
    (hS_compact : IsCompact {P : ProbabilityMeasure Ω | (P : Measure Ω) ∈ S})
    (hS_ne : S.Nonempty) :
    μ ∈ effectiveSet S ↔ ∃ P ∈ S, μ ≤ P :=
  mem_effectiveSet_iff_exists_le_of_isCompact_finiteMeasure
    (fun P hP ↦ have := hS P hP; inferInstance) hS_conv
    ((isCompact_setOf_finiteMeasure_iff hS).2 hS_compact) hS_ne

/-! ### Mixtures over a compact space of parameters -/

section Mixture

variable {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {mK : MeasurableSpace K}
  [BorelSpace K] [Nonempty K] {κ : K → Measure Ω}

/-- **Domination by a mixture on a family of sets.** Let `κ k` be measures of mass at most a finite
`C`, for `k` in a nonempty compact Hausdorff space `K` with its Borel σ-algebra, and let `A i` be
measurable sets such that `κ k (A i)` is continuous in `k` for every `i`. For every member `μ` of
the effective null of `{κ k | k ∈ K}`, there is a probability measure `π` on `K` with
`μ (A i) ≤ ∫⁻ k, κ k (A i) ∂π` for every `i`. -/
theorem exists_forall_measure_le_lintegral_of_mem_effectiveSet_range (hC : C ≠ ∞)
    (hκC : ∀ k, κ k univ ≤ C) {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hκ : ∀ i, Continuous fun k ↦ κ k (A i)) (hμ : μ ∈ effectiveSet (range κ)) :
    ∃ π : ProbabilityMeasure K, ∀ i, μ (A i) ≤ ∫⁻ k, κ k (A i) ∂(π : Measure K) := by
  -- the measures below a mixture on the sets `A i` form a convex set that contains the null
  have hhull : convexHull ℝ≥0∞ (range κ) ⊆ {P | ∃ π ∈ (univ : Set (ProbabilityMeasure K)),
      ∀ i, P (A i) ≤ ∫⁻ k, κ k (A i) ∂(π : Measure K)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨⟨.dirac k, inferInstance⟩, mem_univ _,
        fun i ↦ (lintegral_dirac' k (hκ i).measurable).ge⟩
    · rintro P₁ ⟨π₁, -, h₁⟩ P₂ ⟨π₂, -, h₂⟩ a b - - hab
      refine ⟨⟨a • (π₁ : Measure K) + b • (π₂ : Measure K), ⟨by simp [hab]⟩⟩, mem_univ _,
        fun i ↦ ?_⟩
      simp only [ProbabilityMeasure.coe_mk, lintegral_add_measure, lintegral_smul_measure,
        add_apply, smul_apply]
      gcongr
      exacts [h₁ i, h₂ i]
  -- the integrals of the bounded continuous functions `k ↦ κ k (A i)` are continuous on the
  -- compact space of the probability measures on `K`
  obtain ⟨π, -, hπ⟩ := exists_forall_measure_le_of_mem_effectiveSet isCompact_univ hC
    (forall_mem_range.2 hκC) (range_nonempty κ) hμ hA
    (fun i ↦ ((FiniteMeasure.continuous_lintegral_of_le (hκ i) hC fun k ↦
      (measure_mono (subset_univ _)).trans (hκC k)).comp
        ProbabilityMeasure.toFiniteMeasure_continuous).upperSemicontinuous) hhull
  exact ⟨π, hπ⟩

/-- **The effective null of a compact null.** Let `κ k` be finite measures, for `k` in a nonempty
compact Hausdorff space `K` with its Borel σ-algebra, such that `κ k s` is continuous in `k` for
every measurable set `s`. A measure is in the effective null of `{κ k | k ∈ K}` exactly when it is
setwise below a mixture `(π : Measure K).bind κ` for a probability measure `π` on `K`. -/
theorem mem_effectiveSet_range_iff_exists_le_bind [∀ k, IsFiniteMeasure (κ k)]
    (hκ : ∀ s, MeasurableSet s → Continuous fun k ↦ κ k s) :
    μ ∈ effectiveSet (range κ) ↔ ∃ π : ProbabilityMeasure K, μ ≤ (π : Measure K).bind κ := by
  have hκm : Measurable κ := Measure.measurable_of_measurable_coe _ fun s hs ↦ (hκ s hs).measurable
  refine ⟨fun hμ ↦ ?_, fun ⟨π, hπ⟩ ↦ mem_effectiveSet_of_le ?_ hπ⟩
  · -- the masses are bounded by that of a member
    obtain ⟨k₀, -, hk₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hκ univ .univ).continuousOn
    obtain ⟨π, hπ⟩ := exists_forall_measure_le_lintegral_of_mem_effectiveSet_range
      (measure_ne_top (κ k₀) univ) (fun k ↦ hk₀ (mem_univ k))
      (A := fun s : {s : Set Ω // MeasurableSet s} ↦ s) Subtype.property
      (fun s ↦ hκ s s.property) hμ
    refine ⟨π, Measure.le_iff.2 fun s hs ↦ ?_⟩
    rw [Measure.bind_apply hs hκm.aemeasurable]
    exact hπ ⟨s, hs⟩
  · exact comp_mem_effectiveSet (κ := ⟨κ, hκm⟩) prob_le_one
      (ae_of_all _ fun k ↦ subset_effectiveSet (mem_range_self k))

end Mixture

/-! ### Finite nulls -/

/-- **The effective null of a finite null** [LRR25, Corollary 4.6]. For finitely many finite
measures `P i`, a measure is in the effective null of `{P i}` exactly when it is setwise below a
convex combination `∑ i, w i • P i` of them. -/
theorem mem_effectiveSet_range_iff {ι : Type*} [Fintype ι] [Nonempty ι] {P : ι → Measure Ω}
    [∀ i, IsFiniteMeasure (P i)] :
    μ ∈ effectiveSet (range P) ↔ ∃ w : ι → ℝ≥0∞, ∑ i, w i = 1 ∧ μ ≤ ∑ i, w i • P i := by
  refine ⟨fun hμ ↦ ?_, fun ⟨w, hw, hμ⟩ ↦ mem_effectiveSet_of_le
    (Convex.sum_ennreal_smul_mem convex_effectiveSet hw fun i _ ↦ subset_effectiveSet ⟨i, rfl⟩) hμ⟩
  -- the mixtures over the finite discrete space `ι` are the convex combinations
  let : TopologicalSpace ι := ⊥
  let : MeasurableSpace ι := ⊤
  have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨π, hπ⟩ := (mem_effectiveSet_range_iff_exists_le_bind
    fun s _ ↦ continuous_of_discreteTopology).1 hμ
  refine ⟨fun i ↦ (π : Measure ι) {i}, by simp, hπ.trans_eq (Measure.ext fun s hs ↦ ?_)⟩
  rw [Measure.bind_apply hs (measurable_of_countable P).aemeasurable, lintegral_fintype]
  simp [mul_comm]

/-- **The probability measures of the effective null of a finite null** [LRR25, Corollary 4.6]. For
finitely many probability measures `P i`, the probability measures of the effective null of `{P i}`
are the convex hull of `{P i}`. -/
theorem effectiveSet_range_inter_eq_convexHull {ι : Type*} [Finite ι] {P : ι → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)] :
    effectiveSet (range P) ∩ {μ | IsProbabilityMeasure μ} = convexHull ℝ≥0∞ (range P) := by
  have := Fintype.ofFinite ι
  refine subset_antisymm ?_ (convexHull_min (fun _ ⟨i, hi⟩ ↦ hi ▸
    ⟨subset_effectiveSet ⟨i, rfl⟩, inferInstanceAs (IsProbabilityMeasure (P i))⟩)
    (convex_effectiveSet.inter convex_setOfPred_isProbabilityMeasure))
  rintro μ ⟨hμ, hμ_prob⟩
  have : IsProbabilityMeasure μ := hμ_prob
  -- the null is not empty, since the empty null has no probability measure in its effective null
  have : Nonempty ι := by
    by_contra h
    have h_le := lintegral_le_of_mem_effectiveSet hμ measurable_const (φ := fun _ ↦ 1) (c := 0)
      (by simp [not_nonempty_iff.1 h])
    simp at h_le
  obtain ⟨w, hw, hμw⟩ := mem_effectiveSet_range_iff.1 hμ
  have h_eq : μ = ∑ i, w i • P i := Measure.eq_of_le_of_measure_univ_eq hμw (by simp [hw])
  rw [h_eq]
  exact Convex.sum_ennreal_smul_mem (convex_convexHull ℝ≥0∞ (range P)) hw fun i _ ↦
    subset_convexHull ℝ≥0∞ _ ⟨i, rfl⟩

/-! ### Nulls on a countable alphabet -/

section Countable

variable [Countable Ω] [MeasurableSingletonClass Ω]

/-- On a countable space with measurable singletons, the pointwise closure of a null is contained in
its effective null. -/
theorem pointwiseClosure_subset_effectiveSet : pointwiseClosure S ⊆ effectiveSet S := by
  intro R hR
  obtain ⟨P, hPS, hPR⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  exact mem_effectiveSet_of_measure_le_liminf (.of_forall fun k ↦ subset_effectiveSet (hPS k))
    fun s _ ↦ measure_le_liminf_of_tendsto_measure_singleton hPR s

/-- On a countable space with measurable singletons, a null and its pointwise closure have the same
effective null. -/
@[simp]
theorem effectiveSet_pointwiseClosure : effectiveSet (pointwiseClosure S) = effectiveSet S :=
  effectiveSet_eq_of_subset_of_subset_effectiveSet subset_pointwiseClosure
    pointwiseClosure_subset_effectiveSet

/-- On a countable space with measurable singletons, the pointwise closure of the convex hull of a
null is contained in the effective null. -/
theorem pointwiseClosure_convexHull_subset_effectiveSet :
    pointwiseClosure (convexHull ℝ≥0∞ S) ⊆ effectiveSet S :=
  pointwiseClosure_subset_effectiveSet.trans effectiveSet_convexHull.subset

/-- **The effective null on a countable alphabet.** On a countable space with measurable singletons,
let `S` be a nonempty null of measures of mass at most a finite `C`. A measure is in the effective
null of `S` exactly when it is setwise below a member of the pointwise closure of the convex hull of
`S`. -/
theorem mem_effectiveSet_iff_exists_mem_pointwiseClosure_convexHull (hC : C ≠ ∞)
    (hS : ∀ P ∈ S, P univ ≤ C) (hS_ne : S.Nonempty) :
    μ ∈ effectiveSet S ↔ ∃ P ∈ pointwiseClosure (convexHull ℝ≥0∞ S), μ ≤ P := by
  refine ⟨fun hμ ↦ ?_, fun ⟨P, hP, hμP⟩ ↦
    mem_effectiveSet_of_le (pointwiseClosure_convexHull_subset_effectiveSet hP) hμP⟩
  obtain ⟨_, ⟨P, hP, rfl⟩, h⟩ := exists_forall_measure_le_of_mem_effectiveSet
    isCompact_image_pointwiseClosure hC hS hS_ne hμ (A := fun x ↦ {x}) measurableSet_singleton
    (I := fun x t ↦ t x) (fun x ↦ (continuous_apply x).upperSemicontinuous)
    fun P hP ↦ ⟨_, mem_image_of_mem _ (subset_pointwiseClosure hP), fun _ ↦ le_rfl⟩
  exact ⟨P, hP, Measure.le_iff_singleton.2 h⟩

/-- **The probability measures of the effective null on a countable alphabet.** On a countable space
with measurable singletons, let `S` be a null of measures of mass at most one. A probability measure
is in the effective null of `S` exactly when it is in the pointwise closure of the convex hull of
`S`. -/
theorem mem_effectiveSet_iff_mem_pointwiseClosure_convexHull [IsProbabilityMeasure μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) :
    μ ∈ effectiveSet S ↔ μ ∈ pointwiseClosure (convexHull ℝ≥0∞ S) := by
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ pointwiseClosure_convexHull_subset_effectiveSet hμ⟩
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact absurd (by simpa using hμ) (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨P, hP, hμP⟩ :=
    (mem_effectiveSet_iff_exists_mem_pointwiseClosure_convexHull ENNReal.one_ne_top hS hS_ne).1 hμ
  have hP' : P ∈ effectiveSet S := pointwiseClosure_convexHull_subset_effectiveSet hP
  have := isFiniteMeasure_of_mem_effectiveSet hS hP'
  rwa [Measure.eq_of_le_of_measure_univ_eq hμP
    (le_antisymm (hμP univ)
      ((measure_univ_le_one_of_mem_effectiveSet hS hP').trans_eq measure_univ.symm))]

end Countable

end ProbabilityTheory

/-! ### Nulls compact in total variation -/

namespace MeasureTheory.IsTVCompact

open ProbabilityTheory

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {S : Set (Measure 𝓧)}
  {μ : Measure Ω} {C : ℝ≥0∞}

/-- **The effective null of the image of a null compact in total variation.** Let `S` be a nonempty
set of measures that is compact in total variation, and `G` a map from the measures of `𝓧` to those
of `Ω` that is Lipschitz on `S` for the total variation distances, with a finite constant `C`, and
measurable on `S`. A measure is in the effective null of `{G P | P ∈ S}` exactly when it is setwise
below a mixture of the measures `G P` over a probability measure on `S`. -/
theorem mem_effectiveSet_image_iff_exists_le_bind (hS : IsTVCompact S) (hS_ne : S.Nonempty)
    {G : Measure 𝓧 → Measure Ω} (hC : C ≠ ∞)
    (hG : ∀ P ∈ S, ∀ P' ∈ S, etvDist (G P) (G P') ≤ C * etvDist P P')
    (hGm : Measurable fun P : S ↦ G P) :
    μ ∈ effectiveSet (G '' S) ↔
      ∃ π : ProbabilityMeasure S, μ ≤ (π : Measure S).bind fun P ↦ G P := by
  refine ⟨fun hμ ↦ ?_, fun ⟨π, hπ⟩ ↦ mem_effectiveSet_of_le (comp_mem_effectiveSet
    (κ := ⟨fun P : S ↦ G P, hGm⟩) prob_le_one (ae_of_all _ fun P ↦
      subset_effectiveSet (mem_image_of_mem G P.property))) hπ⟩
  -- the null is the range of a map on a compact extended metric space that preserves the distances
  obtain ⟨K, _, _, κ, rfl, hκ⟩ := hS.exists_compactSpace
  let mK : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  have : Nonempty K := range_nonempty_iff_nonempty.1 hS_ne
  have hGκ (k k' : K) : etvDist (G (κ k)) (G (κ k')) ≤ C * edist k k' := by
    rw [hκ]
    exact hG _ (mem_range_self k) _ (mem_range_self k')
  have (k : K) : IsFiniteMeasure (G (κ k)) :=
    (etvDist_lt_top_iff.1 ((hGκ k k).trans_lt (by simp))).1
  rw [← range_comp] at hμ
  obtain ⟨π, hπ⟩ := (mem_effectiveSet_range_iff_exists_le_bind
    fun s hs ↦ continuous_measure_of_etvDist_le_mul_edist hC hGκ hs).1 hμ
  -- carry the mixing measure to the null
  have hκm : Measurable κ := Measure.measurable_of_measurable_coe _ fun s hs ↦
    (continuous_measure_of_etvDist_le_mul_edist ENNReal.one_ne_top
      (fun k k' ↦ by rw [one_mul, hκ]) hs).measurable
  have hj : Measurable (rangeFactorization κ) := hκm.subtype_mk
  refine ⟨π.map (rangeFactorization κ), hπ.trans_eq ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, Measure.bind_map hj.aemeasurable hGm.aemeasurable]
  simp only [subtypeVal_rangeFactorization]

/-- **The effective null of a null compact in total variation.** For a nonempty set `S` of measures
that is compact in total variation, a measure is in the effective null of `S` exactly when it is
setwise below a mixture of the members of `S` over a probability measure on `S`. -/
theorem mem_effectiveSet_iff_exists_le_bind (hS : IsTVCompact S)
    (hS_ne : S.Nonempty) {μ : Measure 𝓧} :
    μ ∈ effectiveSet S ↔ ∃ π : ProbabilityMeasure S, μ ≤ (π : Measure S).bind (↑) := by
  simpa using hS.mem_effectiveSet_image_iff_exists_le_bind hS_ne (G := id) ENNReal.one_ne_top
    (by simp) measurable_subtypeVal

/-- **The effective null of a sample for a null compact in total variation** [EVR26]. For a nonempty
set `S` of probability measures that is compact in total variation and every `n`, a measure on
`Fin n → 𝓧` is in the effective null of the `n`-sample null exactly when it is setwise below a
mixture `∫ P^{⊗n} dπ(P)` of the laws of `n` observations over a probability measure `π` on `S`. -/
theorem mem_effectiveSet_sampleNull_iff_exists_le_bind (hS : IsTVCompact S)
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) (hS_ne : S.Nonempty) {n : ℕ}
    {μ : Measure (Fin n → 𝓧)} :
    μ ∈ effectiveSet (sampleNull S n) ↔ ∃ π : ProbabilityMeasure S,
      μ ≤ (π : Measure S).bind fun P ↦ Measure.pi fun _ : Fin n ↦ (P : Measure 𝓧) := by
  have (P : S) : IsProbabilityMeasure (P : Measure 𝓧) := hprob P P.property
  rw [sampleNull_def]
  refine hS.mem_effectiveSet_image_iff_exists_le_bind hS_ne (C := n) (by simp)
    (fun P hP P' hP' ↦ ?_)
    (Measure.measurable_pi fun _ ↦ measurable_subtypeVal)
  have := hprob P hP
  have := hprob P' hP'
  simpa using etvDist_pi_const_le_card_mul (ι := Fin n) P P'

/-- **A law whose square is in the effective null of two observations agrees with a null law.** Let
`S` be a null of probability measures that is compact in total variation and `m` a σ-finite measure
such that the law `m ⊗ m` of two observations is in the effective null of `sampleNull S 2`. If an
e-variable `N` for `S` has mean `1` under `m`, then some `P ∈ S` and `m` have the same restriction
to the set where `N` does not vanish. -/
theorem exists_restrict_support_eq_of_pi_mem_effectiveSet (hS : IsTVCompact S)
    (hprob : ∀ P ∈ S, IsProbabilityMeasure P) {m : Measure 𝓧} [SigmaFinite m] {N : 𝓧 → ℝ≥0∞}
    (hN : IsEVar N S) (hmN : ∫⁻ x, N x ∂m = 1)
    (hm : (Measure.pi fun _ : Fin 2 ↦ m) ∈ effectiveSet (sampleNull S 2)) :
    ∃ P ∈ S, P.restrict (support N) = m.restrict (support N) := by
  have hm1 : (Measure.pi fun _ : Fin 2 ↦ m) univ ≤ 1 := measure_univ_le_one_of_mem_effectiveSet
    (measure_univ_le_one_of_mem_sampleNull (fun P hP ↦ (hprob P hP).measure_univ.le) 2) hm
  have : IsFiniteMeasure m := by
    refine ⟨lt_top_iff_ne_top.2 fun h ↦ ?_⟩
    simp [Measure.pi_univ, h] at hm1
  have hS_ne : S.Nonempty := by
    by_contra! rfl
    have h0 : (Measure.pi fun _ : Fin 2 ↦ m) univ = 0 := by simpa using hm
    rw [Measure.pi_univ] at h0
    have hm0 : m = 0 := by simpa using h0
    simp [hm0] at hmN
  -- `m ⊗ m` is below a mixture of the laws `P ⊗ P`
  obtain ⟨π, hπ⟩ := (hS.mem_effectiveSet_sampleNull_iff_exists_le_bind hprob hS_ne).1 hm
  let κ : Kernel S 𝓧 := ⟨Subtype.val, measurable_subtypeVal⟩
  have : IsMarkovKernel κ := ⟨fun P ↦ hprob P P.property⟩
  have hprod : m.prod m ≤ (κ ×ₖ κ) ∘ₘ (π : Measure S) := by
    have (P : S) : IsProbabilityMeasure (P : Measure 𝓧) := hprob P P.property
    rw [← (measurePreserving_finTwoArrow m).map_eq]
    refine (Measure.map_mono hπ (MeasurableEquiv.measurable _)).trans_eq ?_
    rw [Measure.map_bind (Measure.measurable_pi fun _ ↦ measurable_subtypeVal).aemeasurable
      (MeasurableEquiv.measurable _).aemeasurable]
    refine Measure.bind_congr_right (ae_of_all _ fun P ↦ ?_)
    rw [Kernel.prod_apply]
    exact (measurePreserving_finTwoArrow (P : Measure 𝓧)).map_eq
  -- the null is a compact space for a topology that makes the masses continuous
  obtain ⟨_, hK, hmass⟩ := hS.isSetwiseCompact.exists_topologicalSpace
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨P, hP⟩ := Kernel.exists_restrict_support_eq_of_prod_le_comp_prod (κ := κ)
    (fun s hs ↦ (hmass s hs).comp continuous_subtypeVal) hN.measurable
    (ae_of_all _ fun P ↦ hN.lintegral_le_one P.property) hmN hprod
  exact ⟨P, P.property, hP⟩

end MeasureTheory.IsTVCompact
