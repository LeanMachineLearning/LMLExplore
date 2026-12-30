/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.MeasureTheory.Measure.LinearSpan
public import LMLExplore.MeasureTheory.Measure.Setwise.Compact
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.Analysis.Convex.ENNReal
import LMLExplore.EValues.BipolarRate.Convex
import LMLExplore.EValues.BipolarRate.Finite
import LMLExplore.EValues.EffectiveSet.Compact
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Basic
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The largest e-power as a relative entropy to the convex hull

For a null `S` of measures of mass at most one and a probability measure `Q`, the largest e-power
`maxEPower Q S` is the smallest relative entropy from `Q` to the effective null of `S`
(`ProbabilityTheory.maxEPower_eq_klInf_effectiveSet`). The relative entropy from `Q` decreases when
the second measure increases, so that any set `T` between `S` and the effective null can replace the
latter when every member of the effective null is setwise below a member of `T`. The descriptions of
the effective null in `LMLExplore.EValues.EffectiveSet.Compact` give such a set `T`: the null itself
when it is convex and compact, its convex hull when it is finite, and the pointwise closure of its
convex hull on a countable alphabet.

The relative entropy to the convex hull of a set of probability measures is at least the one to its
signed hull, the probability measures of its linear span.

## Main statements

* `ProbabilityTheory.maxEPower_eq_klInf_of_forall_exists_le`: `maxEPower Q S = klInf Q T` for every
  `T` in the effective null of `S` such that every member of the effective null is below a member of
  `T`.
* `ProbabilityTheory.maxEPower_convexHull`: a null and its convex hull have the same largest
  e-power.
* `ProbabilityTheory.maxEPower_eq_klInf_of_isSetwiseCompact`,
  `ProbabilityTheory.maxEPower_eq_klInf_of_isCompact_finiteMeasure`,
  `ProbabilityTheory.maxEPower_eq_klInf_of_isCompact`: `maxEPower Q S = klInf Q S` for a convex null
  `S` that is setwise compact, or weakly compact as a set of finite measures or of probability
  measures.
* `ProbabilityTheory.maxEPower_eq_klInf_convexHull_of_finite`: for a finite null,
  `maxEPower Q S = klInf Q (convexHull ℝ≥0∞ S)`.
* `ProbabilityTheory.maxEPower_eq_klInf_convexHull_of_finite_measurableSet`: the same formula for
  every null of probability measures on a space with finitely many measurable sets.
* `ProbabilityTheory.maxEPower_eq_klInf_pointwiseClosure_convexHull`: on a countable space with
  measurable singletons, `maxEPower Q S = klInf Q (pointwiseClosure (convexHull ℝ≥0∞ S))`.
* `ProbabilityTheory.klInf_signedHull_le_klInf_convexHull`: for a set `T` of probability measures,
  `klInf Q (signedHull T) ≤ klInf Q (convexHull ℝ≥0∞ T)`.

## Implementation notes

`ProbabilityTheory.maxEPower_convexHull` and the formulas for a finite null and for a finite
alphabet are adapted from `EValuesResearch/ForLMLExplore/EValues/KLInf/ConvexHull.lean`, and the
formula for a weakly compact convex null from
`EValuesResearch/ForLMLExplore/EValues/EffectiveSet/WeakCompact.lean`, in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [RR26] A. Ram and A. Ramdas, *The optimal betting wealth growth rate*, arXiv:2604.25280v1,
  Proposition 4.5.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} {S T : Set (Measure Ω)}

/-- **The largest e-power as a relative entropy to a set that dominates the effective null.** Let
`S` be a null of measures of mass at most one, `Q` a probability measure, and `T` a subset of the
effective null of `S` such that every member of the effective null is setwise below a member of `T`.
The largest e-power of `S` under `Q` is the smallest relative entropy from `Q` to `T`. -/
theorem maxEPower_eq_klInf_of_forall_exists_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hT : T ⊆ effectiveSet S)
    (h : ∀ R ∈ effectiveSet S, ∃ P ∈ T, R ≤ P) :
    maxEPower Q S = klInf Q T := by
  rw [maxEPower_eq_klInf_effectiveSet hS]
  refine (klInf_anti hT).antisymm (le_klInf_iff.2 fun R hR ↦ ?_)
  obtain ⟨P, hP, hRP⟩ := h R hR
  have : IsFiniteMeasure P :=
    isFiniteMeasure_of_mem_effectiveSet hS (hT hP)
  exact (klInf_le_klIntegral hP).trans (klIntegral_anti_right hRP)

/-- A null and its convex hull have the same largest e-power, under every measure. -/
@[simp]
theorem maxEPower_convexHull (Q : Measure Ω) (S : Set (Measure Ω)) :
    maxEPower Q (convexHull ℝ≥0∞ S) = maxEPower Q S := by
  rw [← maxEPower_effectiveSet, effectiveSet_convexHull, maxEPower_effectiveSet]

/-! ### Compact convex nulls -/

/-- **The largest e-power of a setwise compact convex null.** On any measurable space, for a convex
set `S` of measures of mass at most one that is setwise compact, the largest e-power of `S` under a
probability measure `Q` is the smallest relative entropy from `Q` to `S`. -/
theorem maxEPower_eq_klInf_of_isSetwiseCompact [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hS_conv : Convex ℝ≥0∞ S) (hS_compact : IsSetwiseCompact S) :
    maxEPower Q S = klInf Q S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [maxEPower_empty, klInf_empty]
  exact maxEPower_eq_klInf_of_forall_exists_le hS subset_effectiveSet fun R ↦
    (mem_effectiveSet_iff_exists_le_of_isSetwiseCompact
      (fun P hP ↦ ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩) hS_conv hS_compact hS_ne).1

/-- **The largest e-power of a weakly compact convex null of measures of mass at most one.** On a
topological space with its Borel σ-algebra, in which the indicators of the closed sets are limits
of bounded continuous functions (`HasOuterApproxClosed`), let `S` be a convex set of measures of
mass at most one that is compact for the topology of weak convergence. The largest e-power of `S`
under a probability measure `Q` is the smallest relative entropy from `Q` to `S`. -/
theorem maxEPower_eq_klInf_of_isCompact_finiteMeasure [TopologicalSpace Ω]
    [HasOuterApproxClosed Ω] [BorelSpace Ω] [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hS_conv : Convex ℝ≥0∞ S)
    (hS_compact : IsCompact {P : FiniteMeasure Ω | (P : Measure Ω) ∈ S}) :
    maxEPower Q S = klInf Q S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [maxEPower_empty, klInf_empty]
  exact maxEPower_eq_klInf_of_forall_exists_le hS subset_effectiveSet fun R ↦
    (mem_effectiveSet_iff_exists_le_of_isCompact_finiteMeasure
      (fun P hP ↦ ⟨(hS P hP).trans_lt ENNReal.one_lt_top⟩) hS_conv hS_compact hS_ne).1

/-- **The largest e-power of a weakly compact convex null**, stated in [RR26, Proposition 4.5] for a
metric space. On a topological space with its Borel σ-algebra, in which the indicators of the closed
sets are limits of bounded continuous functions (`HasOuterApproxClosed`), let `S` be a convex set of
probability measures that is compact for the topology of weak convergence. The largest e-power of
`S` under a probability measure `Q` is the smallest relative entropy from `Q` to `S`. -/
theorem maxEPower_eq_klInf_of_isCompact [TopologicalSpace Ω] [HasOuterApproxClosed Ω]
    [BorelSpace Ω] [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hS_conv : Convex ℝ≥0∞ S)
    (hS_compact : IsCompact {P : ProbabilityMeasure Ω | (P : Measure Ω) ∈ S}) :
    maxEPower Q S = klInf Q S :=
  maxEPower_eq_klInf_of_isCompact_finiteMeasure (fun P hP ↦ (hS P hP).measure_univ.le) hS_conv
    ((isCompact_setOf_finiteMeasure_iff hS).2 hS_compact)

/-! ### Finite nulls and finite or countable alphabets -/

/-- **The largest e-power of a finite null.** For finitely many measures of mass at most one, the
largest e-power under a probability measure `Q` is the smallest relative entropy from `Q` to their
convex hull. -/
theorem maxEPower_eq_klInf_convexHull_of_finite [IsProbabilityMeasure Q] (hS_fin : S.Finite)
    (hS : ∀ P ∈ S, P univ ≤ 1) :
    maxEPower Q S = klInf Q (convexHull ℝ≥0∞ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [maxEPower_empty, convexHull_empty, klInf_empty]
  refine maxEPower_eq_klInf_of_forall_exists_le hS convexHull_subset_effectiveSet fun R hR ↦ ?_
  have := hS_fin.fintype
  have := hS_ne.to_subtype
  have (P : S) : IsFiniteMeasure (P : Measure Ω) :=
    ⟨(hS P P.property).trans_lt ENNReal.one_lt_top⟩
  rw [← Subtype.range_coe (s := S)] at hR
  obtain ⟨w, hw, hRw⟩ := mem_effectiveSet_range_iff.1 hR
  exact ⟨_, Convex.sum_ennreal_smul_mem (convex_convexHull ℝ≥0∞ S) hw fun P _ ↦
    subset_convexHull ℝ≥0∞ S P.property, hRw⟩

/-- **The largest e-power on a finite alphabet.** On a space with finitely many measurable sets, the
largest e-power of a set `S` of probability measures under a probability measure `Q` is the smallest
relative entropy from `Q` to the convex hull of `S`. -/
theorem maxEPower_eq_klInf_convexHull_of_finite_measurableSet [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hΩ : {s : Set Ω | MeasurableSet s}.Finite) :
    maxEPower Q S = klInf Q (convexHull ℝ≥0∞ S) := by
  have hS' : ∀ P ∈ convexHull ℝ≥0∞ S, IsProbabilityMeasure P :=
    fun _ ↦ isProbabilityMeasure_of_mem_convexHull hS
  rw [← bipolarRate_eq_klInf_of_finite_measurableSet Q _ hS' hΩ, bipolarRate_eq_maxEPower_of_convex
    Q (fun P hP ↦ (hS' P hP).measure_univ.le) (convex_convexHull _ _), maxEPower_convexHull]

/-- **The largest e-power on a countable alphabet.** On a countable space with measurable
singletons, for a null `S` of measures of mass at most one, the largest e-power of `S` under a
probability measure `Q` is the smallest relative entropy from `Q` to the pointwise closure of the
convex hull of `S`. -/
theorem maxEPower_eq_klInf_pointwiseClosure_convexHull [Countable Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) :
    maxEPower Q S = klInf Q (pointwiseClosure (convexHull ℝ≥0∞ S)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [maxEPower_empty, convexHull_empty, pointwiseClosure_empty, klInf_empty]
  exact maxEPower_eq_klInf_of_forall_exists_le hS pointwiseClosure_convexHull_subset_effectiveSet
    fun R ↦ (mem_effectiveSet_iff_exists_mem_pointwiseClosure_convexHull
      ENNReal.one_ne_top hS hS_ne).1

/-- The smallest relative entropy from `Q` to the signed hull of a set of probability measures is at
most the one to its convex hull. -/
lemma klInf_signedHull_le_klInf_convexHull (hT : ∀ P ∈ T, IsProbabilityMeasure P) :
    klInf Q (signedHull T) ≤ klInf Q (convexHull ℝ≥0∞ T) :=
  klInf_anti (convexHull_subset_signedHull hT)

end ProbabilityTheory
