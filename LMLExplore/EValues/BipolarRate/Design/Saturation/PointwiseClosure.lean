/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.EValues.BipolarRate.Design.Saturation.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
import LMLExplore.EValues.BipolarRate.Design.Saturation.Attainment
import LMLExplore.EValues.BipolarRate.Design.Saturation.Bound
import LMLExplore.EValues.EffectiveSet.Compact
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.Singletons

/-!
# The growth of the designs is attained in the pointwise closure, on a countable alphabet

Finitely many sources `a : α` produce observations in a countable space with measurable singletons,
`μ` is an instance of probability measures and `Λ` a set of such instances. The pointwise closure
`Λ^v` of `Λ` (`ProbabilityTheory.instancePointwiseClosure`) is the set of the instances whose masses
of points are limits of those of members of `Λ`. It is contained in the design saturation of `Λ`, so
the growth `designGrowth μ Λ x` of the designs proportional to `x` is at most
`∑ a, x a * klIntegral (μ a) (ν a)` for every `ν ∈ Λ^v`, and some member of `Λ^v` attains it.

The design saturation also contains geometric mixtures of members of `Λ`, which can be below no
member of `Λ^v`, but the smallest value of this sum is the same over the two sets.

## Main statements

* `ProbabilityTheory.designLaw_mem_pointwiseClosure`: the table of a design under a member of `Λ^v`
  is in the pointwise closure of the tables under the members of `Λ`.
* `ProbabilityTheory.instancePointwiseClosure_subset_designSaturation`: the pointwise closure of a
  set of instances of measures of mass at most one is contained in its design saturation.
* `ProbabilityTheory.exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth`: for a
  nonempty set of instances, the growth of the designs is attained in the pointwise closure.

## Implementation notes

The attainment comes from a family `S` such that the laws of all the tables under `S` are below the
limits of their laws under the members of `Λ`, along one ultrafilter
(`ProbabilityTheory.exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le`). The limits of the
masses of points along that ultrafilter are those of a member `ν` of `Λ^v`, and `S a ≤ ν a`.

The proof that the tables under the members of `Λ^v` are in the pointwise closure of the tables is
adapted from `EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [Fintype α] {m𝓧 : MeasurableSpace 𝓧} [Countable 𝓧]
  {Λ : Set (α → Measure 𝓧)} {ν : α → Measure 𝓧}

/-- On a countable space, the table of a design under a member of the pointwise closure of `Λ`, an
instance of finite measures, is in the pointwise closure of the tables under the members of `Λ`,
instances of σ-finite measures. -/
theorem designLaw_mem_pointwiseClosure [∀ a, IsFiniteMeasure (ν a)]
    (hΛ : ∀ ν' ∈ Λ, ∀ a, SigmaFinite (ν' a)) (hν : ν ∈ instancePointwiseClosure Λ)
    (r : α → ℕ) : designLaw ν r ∈ pointwiseClosure ((fun ν' ↦ designLaw ν' r) '' Λ) := by
  obtain ⟨ν', hν', hlim⟩ := mem_instancePointwiseClosure_iff_exists_seq.1 hν
  have (k : ℕ) (a : α) : SigmaFinite (ν' k a) := hΛ _ (hν' k) a
  refine mem_pointwiseClosure_iff_exists_seq.2
    ⟨fun k ↦ designLaw (ν' k) r, fun k ↦ ⟨ν' k, hν' k, rfl⟩, fun y ↦ ?_⟩
  simp_rw [designLaw_def]
  exact Measure.tendsto_pi_singleton y fun p ↦ hlim p.1 (y p)

variable [MeasurableSingletonClass 𝓧]

/-- **The pointwise closure is contained in the design saturation.** On a countable space with
measurable singletons, for a set `Λ` of instances of measures of mass at most one, every member of
the pointwise closure of `Λ` is in the design saturation of `Λ`. -/
theorem instancePointwiseClosure_subset_designSaturation (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1) :
    instancePointwiseClosure Λ ⊆ designSaturation Λ := by
  intro ν hν
  have (a : α) : IsFiniteMeasure (ν a) := isFiniteMeasure_of_mem_instancePointwiseClosure
    (fun ν' hν' ↦ hΛ ν' hν' a) ENNReal.one_ne_top hν
  have hΛσ : ∀ ν' ∈ Λ, ∀ a, SigmaFinite (ν' a) := fun ν' hν' a ↦
    have : IsFiniteMeasure (ν' a) := ⟨(hΛ ν' hν' a).trans_lt ENNReal.one_lt_top⟩
    inferInstance
  exact mem_designSaturation_iff.2 ⟨this, fun n _ ↦
    pointwiseClosure_subset_effectiveSet (designLaw_mem_pointwiseClosure hΛσ hν n)⟩

/-- **The growth of the designs is attained in the pointwise closure, on a countable alphabet**
[DS26, Proposition 6.14]. On a countable space with measurable singletons, for an instance `μ` of
probability measures and a nonempty set `Λ` of instances of probability measures, some member `ν` of
the pointwise closure of `Λ` has `∑ a, x a * klIntegral (μ a) (ν a) = designGrowth μ Λ x`, with
`0 * ⊤ = 0`. The measures `ν a` have mass at most one, and can have mass less than one. -/
theorem exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (hne : Λ.Nonempty) (x : α → ℝ≥0) :
    ∃ ν ∈ instancePointwiseClosure Λ,
      ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (ν a) = designGrowth μ Λ x := by
  have hΛ1 : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1 := fun ν hν a ↦ (hΛ ν hν a).measure_univ.le
  have hle {ν : α → Measure 𝓧} (hν : ν ∈ instancePointwiseClosure Λ) :=
    designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation μ hΛ1 hne
      (instancePointwiseClosure_subset_designSaturation hΛ1 hν) x
  by_cases hx : designGrowth μ Λ x = ⊤
  · obtain ⟨ν, hν⟩ := hne
    have hν' := subset_instancePointwiseClosure hν
    exact ⟨ν, hν', le_antisymm (le_top.trans_eq hx.symm) (hle hν')⟩
  obtain ⟨𝓥, S, h𝓥, -, hSn, hS⟩ :=
    exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le μ hΛ hx
  -- the limits of the masses of points along the ultrafilter are those of a member `ν` of `Λ^v`
  obtain ⟨ν, hν, hνm⟩ := exists_mem_instancePointwiseClosure_eq_of_tendsto (l := 𝓥)
    (ν' := fun ν ↦ ν) (Filter.eventually_mem_set.2 h𝓥)
    fun a x ↦ tendsto_ultrafilterContent 𝓥 (fun ν ↦ ν a) {x}
  have hSν (a : α) : S a ≤ ν a := Measure.le_iff_singleton.2 fun x ↦ by
    rw [hνm a x]
    exact le_ultrafilterContent_of_designLaw_le hSn a (measurableSet_singleton x)
  have (a : α) : IsFiniteMeasure (ν a) := isFiniteMeasure_of_mem_instancePointwiseClosure
    (fun ν' hν' ↦ hΛ1 ν' hν' a) ENNReal.one_ne_top hν
  exact ⟨ν, hν, le_antisymm ((Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
    (klIntegral_anti_right (hSν a)) (by positivity)).trans hS) (hle hν)⟩

end ProbabilityTheory
