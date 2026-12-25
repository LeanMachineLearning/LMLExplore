/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.EValues.BipolarRate.AlmostSure
import LMLExplore.EValues.BipolarRate.AttainsRate

/-!
# The bipolar rate against a union of two nulls, and against a finite null

The bipolar rate of a probability measure `Q` against the union of two nulls of probability
measures is the smaller of its two rates. Against each null, some e-process attains the rate of `Q`
almost surely. The minimum of the two e-processes is made of e-variables for the union, and no such
sequence grows faster than the rate against the union.

So the bipolar rate against a finite set of probability measures is the smallest relative entropy to
its members, with no hypothesis on the space or on `Q`. The rate against an infinite null can be
smaller than the infimum of the relative entropies, and then smaller than the infimum of the rates
against its finite subsets.

## Main statements

* `ProbabilityTheory.bipolarRate_union`: the rate against `S ∪ T` is the minimum of the rates
  against `S` and `T`, for nulls of probability measures.
* `ProbabilityTheory.bipolarRate_eq_klInf_of_setFinite`: the rate against a finite set of
  probability measures is the smallest relative entropy.

## Implementation notes

This file is adapted from `EValuesResearch/ForLMLExplore/EValues/BipolarRate/Union.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *E-values research*, notes of the repository `RemyDegenne/evalues_research`, 2026.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- **The bipolar rate against a union of two nulls** of probability measures is the smaller of the
two rates [EVR26, Note 60]. -/
theorem bipolarRate_union (Q : Measure 𝓧) [IsProbabilityMeasure Q] {S T : Set (Measure 𝓧)}
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hT : ∀ P ∈ T, IsProbabilityMeasure P) :
    bipolarRate Q (S ∪ T) = min (bipolarRate Q S) (bipolarRate Q T) := by
  refine le_antisymm (le_min (bipolarRate_anti Set.subset_union_left)
    (bipolarRate_anti Set.subset_union_right)) ?_
  obtain ⟨E, hE, hEQ⟩ := exists_isEProcess_attainsBipolarRate_of_countable hS
    (Set.countable_singleton Q)
  obtain ⟨F, hF, hFQ⟩ := exists_isEProcess_attainsBipolarRate_of_countable hT
    (Set.countable_singleton Q)
  have hmin (n : ℕ) : IsEVar (fun ω ↦ min (E n ω) (F n ω)) (iidNull (S ∪ T)) := by
    refine ⟨(hE.isEVar n).measurable.min (hF.isEVar n).measurable,
      forall_mem_iidNull.2 fun P hP ↦ ?_⟩
    rcases hP with hP | hP
    · exact (lintegral_mono fun ω ↦ min_le_left _ _).trans
        ((hE.isEVar n).lintegral_le_one (infinitePi_mem_iidNull hP))
    · exact (lintegral_mono fun ω ↦ min_le_right _ _).trans
        ((hF.isEVar n).lintegral_le_one (infinitePi_mem_iidNull hP))
  have h := ae_limsup_log_div_le_bipolarRate_of_adapted Q (S₁ := S ∪ T)
    (fun P hP ↦ hP.elim (hS P) (hT P))
    (fun n ↦ (hE.adapted n).min (hF.adapted n)) hmin
  obtain ⟨ω, h1, h2, h3⟩ := (h.and ((hEQ.ae_tendsto Q rfl).and (hFQ.ae_tendsto Q rfl))).exists
  refine le_of_eq_of_le (Tendsto.limsup_eq ((h2.min h3).congr fun n ↦ ?_)).symm h1
  have hmono : Monotone fun x : ℝ≥0∞ ↦ ENNReal.log x / (n : EReal) := fun x y hxy ↦
    EReal.div_le_div_right_of_nonneg (by positivity) (ENNReal.log_le_log hxy)
  exact (hmono.map_min).symm

/-- **The bipolar rate against a finite null** of probability measures is the smallest relative
entropy to its members. -/
theorem bipolarRate_eq_klInf_of_setFinite {S₁ : Set (Measure 𝓧)} (hfin : S₁.Finite)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    bipolarRate Q S₁ = klInf Q S₁ := by
  induction S₁, hfin using Set.Finite.induction_on with
  | empty => rw [bipolarRate_empty, klInf_empty]
  | @insert P S _ _ ih =>
    have hP : IsProbabilityMeasure P := hS₁ P (Set.mem_insert _ _)
    have hS : ∀ P ∈ S, IsProbabilityMeasure P := fun P h ↦ hS₁ P (Set.mem_insert_of_mem _ h)
    have hP' : ∀ P' ∈ ({P} : Set (Measure 𝓧)), IsProbabilityMeasure P' := by
      rintro _ rfl
      exact hP
    rw [Set.insert_eq, bipolarRate_union Q hP' hS, ih hS, bipolarRate_singleton, klInf_union,
      klInf_singleton, klIntegral_eq_klDiv (by simp)]

end ProbabilityTheory
