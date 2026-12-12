/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.PartitionDivergence
import LMLExplore.MeasureTheory.Measure.TotalVariation.Minimax

/-!
# The effective null as a closed convex hull among finitely additive measures

Let `S` be a null hypothesis on a measurable space `Ω`, a set of measures, with no dominating
measure. Its closed convex hull is the closure of the convex hull of its members among the set
functions `Set Ω → ℝ≥0∞`, for the convergence on every set. Its members are additive on the
measurable sets: they are finitely additive measures, in general not countably additive.

* A measure that is below a member of the closed convex hull of `S` on the measurable sets is in
  the effective null `effectiveSet S`. For a nonempty `S` of measures of mass at most one, the
  converse holds: the effective null is the set of the measures below a member of the closed
  convex hull of `S` on the measurable sets.
* For a probability measure `Q` and a null of measures of mass at most one, the smallest relative
  entropy `klInf Q (effectiveSet S)` from `Q` to the effective null is the infimum of the
  divergences `H(Q | ν)` (`ProbabilityTheory.partitionDivergence`) from `Q` to the members `ν` of
  the closed convex hull of `S`. For a nonempty `S`, this infimum is attained at a member `ν` whose
  countably additive part (`MeasureTheory.countablyAdditivePart`) is at least the reverse
  information projection `ripr Q S`.

## Main statements

* `ProbabilityTheory.mem_effectiveSet_of_le_of_mem_closure_convexHull`: a measure below a member of
  the closed convex hull of `S` on the measurable sets is in the effective null.
* `ProbabilityTheory.countablyAdditivePart_mem_effectiveSet_of_mem_closure_convexHull`: the
  countably additive part of a member of the closed convex hull of `S` is in the effective null.
* `ProbabilityTheory.mem_effectiveSet_iff_exists_mem_closure_convexHull`: for a nonempty null of
  measures of mass at most one, a measure is in the effective null exactly when it is below a
  member of the closed convex hull on the measurable sets (the general form of [EVR26, Note 40,
  Theorem 3 (2)]).
* `ProbabilityTheory.klInf_effectiveSet_le_partitionDivergence`: for a finite measure `Q`, the
  smallest relative entropy from `Q` to the effective null is at most the divergence from `Q` to a
  member of finite mass of the closed convex hull.
* `exists_partitionDivergence_eq_klInf_effectiveSet_and_ripr_le_countablyAdditivePart` (in
  `ProbabilityTheory`): for a probability measure `Q` and a nonempty null of measures of mass at
  most one, some member of the closed convex hull has a divergence from `Q` equal to the smallest
  relative entropy from `Q` to the effective null and a countably additive part at least the
  reverse information projection (the general form of [EVR26, Note 40, Theorem 3 (3)]).
* `ProbabilityTheory.klInf_effectiveSet_eq_iInf_partitionDivergence`: for a probability measure
  `Q` and a null of measures of mass at most one, the smallest relative entropy from `Q` to the
  effective null is the infimum of the divergences from `Q` to the members of the closed convex
  hull (the general form of the identity of [RLRR26, Corollary 3.6]).

## Implementation notes

[EVR26, Note 40, Theorem 3] states these results for the null of the stopped laws of a null of
probability measures, on the space of stopped paths, and [RLRR26, Corollary 3.6] states the
identity of the smallest divergences for a nonempty null of probability measures. The proofs hold
for any null of measures of mass at most one, and the results are stated here in that generality.

A measure `μ` below a member `ν` of the closed convex hull is below the limits of the members of
the convex hull of `S` along the neighbourhoods of `ν`, and these are in the effective null, which
is closed under such limits (`ProbabilityTheory.mem_effectiveSet_of_measure_le_liminf`).
Conversely, where [EVR26, Note 40] separates a measure from the closed convex hull by the
Hahn–Banach theorem, the proof here uses the minimax identity for tests between `S` and `{μ}`
(`MeasureTheory.iSup_testGap_eq_tvDistSets_closure_convexHull`): for `μ` in the effective null,
the integral of every test under `μ` is at most the supremum of its integrals under the members of
`S`, so that the best uniform gap is zero, and a member of the closed convex hull of `S` attains
the distance zero to `μ`.

For the smallest divergences, the divergence to a member `ν` of the closed convex hull is the
divergence to its countably additive part
(`ProbabilityTheory.partitionDivergence_eq_klIntegral_countablyAdditivePart`), which is in the
effective null. The minimum over the effective null is attained at the reverse information
projection (Statlib's `ripr_mem_effectiveSet` and `maxUtility_eq_klIntegral_ripr`), which is below
some `ν` of the closed convex hull, hence below its countably additive part, the largest measure
below `ν`, and data processing bounds the divergence to `ν` by the divergence to the projection.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 40, *Optimal e-processes without a dominating measure*.
* [RLRR26] A. Ram, M. Larsson, J. Ruf and A. Ramdas, *Strong duality for the GROW criterion*,
  arXiv:2606.24768v2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {μ : Measure Ω}
  {ν : Set Ω → ℝ≥0∞}

/-! ### The effective null as a closed convex hull -/

/-- **A measure below a member of the closed convex hull of the null is in the effective null**:
if `μ s ≤ ν s` for every measurable `s`, for a member `ν` of the closure of the convex hull of `S`
among the set functions, then `μ` is in the effective null of `S`. This is one direction of
[EVR26, Note 40, Theorem 3 (2)], for any null. -/
theorem mem_effectiveSet_of_le_of_mem_closure_convexHull
    (hν : ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S))) (hμν : ∀ s, MeasurableSet s → μ s ≤ ν s) :
    μ ∈ effectiveSet S := by
  -- the convex hull of the set functions of `S` is the set of the set functions of the convex hull
  -- of `S`, since the coercion of measures to set functions is `ℝ≥0∞`-linear
  have hlin : IsLinearMap ℝ≥0∞ fun P : Measure Ω ↦ (P : Set Ω → ℝ≥0∞) :=
    ⟨FunLike.coe_add, FunLike.coe_smul⟩
  rw [← hlin.image_convexHull] at hν
  -- `μ` is below the limits of the members of the convex hull of `S`, along the filter of the
  -- neighbourhoods of `ν` restricted to them
  let c : Measure Ω → Set Ω → ℝ≥0∞ := fun P ↦ P
  set l := comap c (𝓝[c '' convexHull ℝ≥0∞ S] ν) ⊓ 𝓟 (convexHull ℝ≥0∞ S)
  have : l.NeBot := comap_inf_principal_neBot_of_image_mem
    (mem_closure_iff_nhdsWithin_neBot.1 hν) self_mem_nhdsWithin
  refine mem_effectiveSet_of_measure_le_liminf (l := l) (μs := fun P ↦ P)
    (mem_inf_of_right (mem_principal.2 convexHull_subset_effectiveSet)) fun s hs ↦ ?_
  have htend : Tendsto (fun P : Measure Ω ↦ P s) l (𝓝 (ν s)) :=
    ((continuous_apply s).tendsto ν).comp
      ((tendsto_comap.mono_left inf_le_left).mono_right nhdsWithin_le_nhds)
  exact (hμν s hs).trans_eq htend.liminf_eq.symm

/-- **The countably additive part of a member of the closed convex hull of the null is in the
effective null**: for a member `ν` of the closure of the convex hull of `S` among the set functions,
`countablyAdditivePart ν` is in the effective null of `S`. -/
theorem countablyAdditivePart_mem_effectiveSet_of_mem_closure_convexHull
    (hν : ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S))) :
    countablyAdditivePart ν ∈ effectiveSet S := by
  obtain ⟨m, rfl⟩ := exists_addContent_coe_eq_of_mem_closure_convexHull hν
  exact mem_effectiveSet_of_le_of_mem_closure_convexHull hν
    fun _ hs ↦ countablyAdditivePart_apply_le m hs

/-- **The effective null as a closed convex hull**: for a nonempty null `S` of measures of mass at
most one, a measure `μ` is in the effective null of `S` exactly when `μ s ≤ ν s` for every
measurable `s`, for some member `ν` of the closure of the convex hull of `S` among the set
functions. This is the general form of [EVR26, Note 40, Theorem 3 (2)], stated there for the null
of the stopped laws. -/
theorem mem_effectiveSet_iff_exists_mem_closure_convexHull (hS : ∀ P ∈ S, P univ ≤ 1)
    (hS_ne : S.Nonempty) :
    μ ∈ effectiveSet S ↔
      ∃ ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S)), ∀ s, MeasurableSet s → μ s ≤ ν s := by
  refine ⟨fun hμ ↦ ?_, fun ⟨ν, hν, hμν⟩ ↦ mem_effectiveSet_of_le_of_mem_closure_convexHull hν hμν⟩
  -- Step 1: the minimax identity for tests between `S` and `{μ}`, with the attainment
  obtain ⟨hgap, ν, hν, μ', hμ', hdist⟩ := iSup_testGap_eq_tvDistSets_closure_convexHull hS
    (T := {μ}) (by simpa using measure_univ_le_one_of_mem_effectiveSet hS hμ) hS_ne
    (singleton_nonempty μ)
  -- Step 2: the closed convex hull of `{μ}` is `{μ}`
  rw [image_singleton, convexHull_singleton, closure_singleton, mem_singleton_iff] at hμ'
  subst hμ'
  -- Step 3: the distance from `ν` to `μ` is the best uniform gap, which is zero since `μ` is in
  -- the effective null
  refine ⟨ν, hν, fun s hs ↦ tsub_nonpos.1
    ((le_iSup₂ (f := fun s (_ : MeasurableSet s) ↦ μ s - ν s) s hs).trans ?_)⟩
  rw [← tvDistSets_singleton_singleton, hdist, ← hgap]
  refine iSup₂_le fun φ hφ ↦ iSup_le fun _ ↦ ?_
  rw [iInf_singleton]
  exact tsub_nonpos.2 (lintegral_le_of_mem_effectiveSet hμ hφ
    fun P hP ↦ le_iSup₂ (f := fun P _ ↦ ∫⁻ x, φ x ∂P) P hP)

/-! ### The smallest divergences to the effective null and to the closed convex hull -/

/-- The smallest relative entropy from a finite measure `Q` to the effective null of `S` is at most
the divergence `H(Q | ν)` (`ProbabilityTheory.partitionDivergence`) to a member `ν` of finite mass
of the closure of the convex hull of `S` among the set functions. -/
theorem klInf_effectiveSet_le_partitionDivergence (Q : Measure Ω) [IsFiniteMeasure Q]
    (hν : ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S))) (hν_univ : ν univ ≠ ∞) :
    klInf Q (effectiveSet S) ≤ partitionDivergence Q ν := by
  -- `ν` is an additive content on the measurable sets
  obtain ⟨m, rfl⟩ := exists_addContent_coe_eq_of_mem_closure_convexHull hν
  -- the divergence to `ν` is the divergence to its countably additive part, which is in the
  -- effective null
  rw [partitionDivergence_eq_klIntegral_countablyAdditivePart Q hν_univ]
  exact klInf_le_klIntegral (countablyAdditivePart_mem_effectiveSet_of_mem_closure_convexHull hν)

/-- **The smallest divergence to the closed convex hull is attained**: for a probability measure
`Q` and a nonempty null `S` of measures of mass at most one, some member `ν` of the closure of the
convex hull of `S` among the set functions has a divergence `H(Q | ν)`
(`ProbabilityTheory.partitionDivergence`) equal to the smallest relative entropy from `Q` to the
effective null of `S`, and a countably additive part at least the reverse information projection
`ripr Q S`. This is the general form of [EVR26, Note 40, Theorem 3 (3)], stated there for the null
of the stopped laws. -/
theorem exists_partitionDivergence_eq_klInf_effectiveSet_and_ripr_le_countablyAdditivePart
    (Q : Measure Ω) [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) (hS_ne : S.Nonempty) :
    ∃ ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S)),
      partitionDivergence Q ν = klInf Q (effectiveSet S) ∧ ripr Q S ≤ countablyAdditivePart ν := by
  -- the reverse information projection is below a member `ν` of the closed convex hull
  obtain ⟨ν, hν, hle⟩ :=
    (mem_effectiveSet_iff_exists_mem_closure_convexHull hS hS_ne).1 (ripr_mem_effectiveSet Q hS)
  have hν_ne_top (s : Set Ω) : ν s ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (apply_le_of_mem_closure_convexHull s
      (forall_mem_image.2 fun P hP ↦ (measure_mono (subset_univ s)).trans (hS P hP)) hν)
  refine ⟨ν, hν, le_antisymm ?_ (klInf_effectiveSet_le_partitionDivergence Q hν (hν_ne_top univ)),
    le_countablyAdditivePart hle⟩
  -- data processing, and the attainment of the smallest relative entropy at the projection
  calc partitionDivergence Q ν ≤ klIntegral Q (ripr Q S) :=
        partitionDivergence_le_klIntegral Q hle fun s _ ↦ hν_ne_top s
    _ = klInf Q (effectiveSet S) := by
        rw [← maxUtility_eq_klIntegral_ripr hS, ← maxEPower_def,
          maxEPower_eq_klInf_effectiveSet hS]

/-- **The smallest divergences to the effective null and to the closed convex hull agree**: for a
probability measure `Q` and a null `S` of measures of mass at most one, the smallest relative
entropy from `Q` to the effective null of `S` is the infimum of the divergences `H(Q | ν)`
(`ProbabilityTheory.partitionDivergence`) from `Q` to the members `ν` of the closure of the convex
hull of `S` among the set functions. This is the general form of the identity of [RLRR26,
Corollary 3.6], stated there for a nonempty null of probability measures. -/
theorem klInf_effectiveSet_eq_iInf_partitionDivergence (Q : Measure Ω) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) :
    klInf Q (effectiveSet S) =
      ⨅ ν ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S)), partitionDivergence Q ν := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · -- for the empty null, both sides are `⊤`
    rw [← maxEPower_eq_klInf_effectiveSet hS, maxEPower_empty]
    simp
  obtain ⟨ν, hν, hνeq, -⟩ :=
    exists_partitionDivergence_eq_klInf_effectiveSet_and_ripr_le_countablyAdditivePart Q hS hS_ne
  refine le_antisymm (le_iInf₂ fun ν' hν' ↦ klInf_effectiveSet_le_partitionDivergence Q hν'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (apply_le_of_mem_closure_convexHull univ
      (forall_mem_image.2 hS) hν'))) ?_
  exact (iInf₂_le ν hν).trans_eq hνeq

end ProbabilityTheory
