/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Basic
public import LMLExplore.EValues.KLInf.Basic
public import LMLExplore.EValues.Null.Polar
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.EValues.ConstraintNull.Polar
import LMLExplore.EValues.EffectiveSet.AnalyticNull
import LMLExplore.EValues.EffectiveSet.SmoothedNull
import LMLExplore.EValues.KLInf.Convex
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.StandardBorel

/-!
# The dual formula for countably many constraints

Let `Φ` be a countable set of measurable constraints on a standard Borel space. Their null
`constraintNull Φ` is the set of the probability measures under which every `f ∈ Φ` is integrable
with a nonpositive mean. For every probability measure `Q`, the largest e-power
`maxEPower Q (constraintNull Φ)` is the smallest relative entropy from `Q` to the countable mixtures
of the members of the null. These mixtures satisfy the constraints when the means of the negative
part of each constraint are bounded over the null, for instance when each constraint is bounded
below. In that case, and whenever `klInf Q (constraintNull Φ)` is finite, the largest e-power is
`klInf Q (constraintNull Φ)`. There is no hypothesis of domination, of compactness or of constraint
qualification.

The null is convex (`ProbabilityTheory.convex_constraintNull`), so that its largest e-power is also
its bipolar rate, by `ProbabilityTheory.bipolarRate_eq_maxEPower_of_convex`.

## Main statements

* `ProbabilityTheory.maxEPower_constraintNull_eq_klInf_sigmaConvexHull`: the largest e-power, for
  every probability measure `Q`, as the smallest relative entropy to the countable mixtures.
* `ProbabilityTheory.klInf_constraintNull_eq_maxEPower_of_countable_of_klInf_ne_top`: the dual
  formula when the smallest relative entropy is finite.
* `ProbabilityTheory.klInf_constraintNull_eq_maxEPower_of_countable_of_lintegral_neg_le`,
  `ProbabilityTheory.klInf_constraintNull_eq_maxEPower_of_countable_of_bddBelow`: the dual formula
  for every probability measure `Q`, for constraints whose negative parts have means bounded over
  the null, and for constraints bounded below.
* `ProbabilityTheory.klInf_polarNull_inter_eq_maxEPower_of_countable`: the dual formula for every
  probability measure `Q`, for the null of the probability measures under which countably many
  measurable bets, with values in `[0, ∞]`, have means at most one.

## Implementation notes

For finitely many constraints, `LMLExplore.EValues.ConstraintNull.KLInf` proves the dual formula on
every measurable space, for a `Q` that integrates the positive parts of the logarithms of the
constraints. For infinitely many constraints, the hypotheses are needed:

* without "countable", and without "standard Borel", the formula fails for bounded constraints
  (`ProbabilityTheory.exists_constraintNull_maxEPower_eq_and_klInf_eq`,
  `ProbabilityTheory.exists_countable_constraintNull_maxEPower_eq_and_klInf_eq`);
* when the smallest relative entropy is infinite, the largest e-power can be finite
  (`ProbabilityTheory.maxEPower_constraintNull_range_compensatedConstraint`,
  `ProbabilityTheory.klInf_constraintNull_range_compensatedConstraint_eq_top`).

The mixing laws given by `LMLExplore.EValues.EffectiveSet.AnalyticNull` for the smoothed null have
bounded means of the negative parts of the constraints, so that the mixtures are in the null.

The code is adapted from `EValuesResearch/Results/InfiniteConstraints/Countable.lean` in
`RemyDegenne/evalues_research` at commit `5f516c4`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 72, *The dual formula for KL_inf with infinitely many constraints*.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] {Φ : Set (𝓧 → ℝ)}

/-- **The largest e-power for countably many constraints** [EVR26, Note 72, Theorem 4 (i)]. On a
standard Borel space, for a countable set `Φ` of measurable constraints and a probability measure
`Q`, the largest e-power of the null under `Q` is the smallest relative entropy from `Q` to the
countable mixtures of the members of the null. -/
theorem maxEPower_constraintNull_eq_klInf_sigmaConvexHull (hΦ : Φ.Countable)
    (hΦm : ∀ f ∈ Φ, Measurable f) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    maxEPower Q (constraintNull Φ) = klInf Q (sigmaConvexHull (constraintNull Φ)) := by
  have := hΦ.to_subtype
  let κ : Kernel (ProbabilityMeasure 𝓧) 𝓧 := ⟨fun P ↦ (P : Measure 𝓧), measurable_subtypeVal⟩
  have : IsMarkovKernel κ := ⟨fun P ↦ P.prop⟩
  set N : Set (ProbabilityMeasure 𝓧) := {P | (P : Measure 𝓧) ∈ constraintNull Φ}
  have hNm : MeasurableSet N := measurable_subtypeVal (measurableSet_constraintNull hΦ hΦm)
  have hκN : κ '' N = constraintNull Φ := by
    ext P
    refine ⟨?_, fun hP ↦ ⟨⟨P, isProbabilityMeasure_of_mem_constraintNull hP⟩, hP, rfl⟩⟩
    rintro ⟨P, hP, rfl⟩
    exact hP
  refine maxEPower_eq_klInf_sigmaConvexHull_of_frequently_le (fun P hP ↦ ?_) subset_effectiveSet
    (Eventually.frequently ?_)
  · exact (isProbabilityMeasure_of_mem_constraintNull hP).measure_univ.le
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  -- the almost optimal priors under which the means of the negative parts are bounded
  have h := iInf_klIntegral_smul_comp_add_smul_le Q (κ := κ) hNm ht.1.ne' ht.2
    (v := fun (f : Φ) P ↦ ∫⁻ x, ENNReal.ofReal (-(f : 𝓧 → ℝ) x) ∂(P : Measure 𝓧))
    (fun f ↦ (Measure.measurable_lintegral (hΦm f f.property).neg.ennreal_ofReal).comp
      measurable_subtypeVal)
    (fun f P hP ↦ (integrable_of_mem_constraintNull hP f.property).neg.lintegral_lt_top.ne)
  rw [hκN] at h
  refine le_trans (le_iInf₂ fun W ⟨hW, hWN, hWv⟩ ↦ iInf₂_le (κ ∘ₘ W) ?_) h
  refine bind_mem_constraintNull_of_lintegral_ne_top κ.aemeasurable hΦm (fun f hf ↦ ?_)
    (measure_eq_zero_iff_ae_notMem.1 hWN |>.mono fun P hP ↦ not_not.1 hP)
  obtain ⟨C, hC⟩ := hWv ⟨f, hf⟩
  exact ne_top_of_le_ne_top (by simp) (lintegral_mono_ae hC)

/-- **The dual formula for countably many constraints** [EVR26, Note 72, Theorem 4 (ii)]. On a
standard Borel space, let `Φ` be a countable set of measurable constraints and `Q` a probability
measure. If the smallest relative entropy from `Q` to the null is finite, it is the largest e-power
of the null under `Q`. -/
theorem klInf_constraintNull_eq_maxEPower_of_countable_of_klInf_ne_top (hΦ : Φ.Countable)
    (hΦm : ∀ f ∈ Φ, Measurable f) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hQ : klInf Q (constraintNull Φ) ≠ ⊤) :
    klInf Q (constraintNull Φ) = maxEPower Q (constraintNull Φ) := by
  rw [maxEPower_constraintNull_eq_klInf_sigmaConvexHull hΦ hΦm,
    klInf_sigmaConvexHull (fun P hP ↦ ?_) (convex_constraintNull Φ) hQ]
  exact (isProbabilityMeasure_of_mem_constraintNull hP).measure_univ.le

/-- **The dual formula for countably many constraints, for every alternative** [EVR26, Note 72,
Theorem 4 (iii)]. On a standard Borel space, let `Φ` be a countable set of measurable constraints.
If the means of the negative part of each constraint are bounded over the null, then for every
probability measure `Q` the smallest relative entropy from `Q` to the null is the largest e-power of
the null under `Q`, whether the value is finite or not. -/
theorem klInf_constraintNull_eq_maxEPower_of_countable_of_lintegral_neg_le (hΦ : Φ.Countable)
    (hΦm : ∀ f ∈ Φ, Measurable f)
    (hneg : ∀ f ∈ Φ, ∃ B : ℝ≥0, ∀ P ∈ constraintNull Φ, ∫⁻ x, ENNReal.ofReal (-f x) ∂P ≤ B)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    klInf Q (constraintNull Φ) = maxEPower Q (constraintNull Φ) := by
  rw [maxEPower_constraintNull_eq_klInf_sigmaConvexHull hΦ hΦm,
    (isSigmaConvex_constraintNull hneg).sigmaConvexHull_eq]

/-- **The dual formula for countably many constraints that are bounded below** [EVR26, Note 72,
Theorem 4 (iii)]. On a standard Borel space, let `Φ` be a countable set of measurable constraints,
each bounded below. For every probability measure `Q`, the smallest relative entropy from `Q` to the
null is the largest e-power of the null under `Q`, whether the value is finite or not. -/
theorem klInf_constraintNull_eq_maxEPower_of_countable_of_bddBelow (hΦ : Φ.Countable)
    (hΦm : ∀ f ∈ Φ, Measurable f) (hΦb : ∀ f ∈ Φ, BddBelow (range f)) (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] : klInf Q (constraintNull Φ) = maxEPower Q (constraintNull Φ) :=
  klInf_constraintNull_eq_maxEPower_of_countable_of_lintegral_neg_le hΦ hΦm
    (fun f hf ↦ exists_lintegral_ofReal_neg_le_of_bddBelow (hΦb f hf)) Q

/-- **The dual formula for a null presented by countably many bets** [EVR26, Note 72, Theorem 4
(iii)]. On a standard Borel space, let `𝓔` be a countable set of measurable functions with values in
`[0, ∞]`, and consider the null of the probability measures under which every member of `𝓔` has a
mean at most one. For every probability measure `Q`, the smallest relative entropy from `Q` to this
null is its largest e-power under `Q`, whether the value is finite or not. -/
theorem klInf_polarNull_inter_eq_maxEPower_of_countable {𝓔 : Set (𝓧 → ℝ≥0∞)} (h𝓔 : 𝓔.Countable)
    (h𝓔m : ∀ Y ∈ 𝓔, Measurable Y) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    klInf Q (polarNull 𝓔 ∩ {μ | IsProbabilityMeasure μ}) =
      maxEPower Q (polarNull 𝓔 ∩ {μ | IsProbabilityMeasure μ}) := by
  -- the bets, cut above at the integers, present the same null
  set 𝓔₀ : Set (𝓧 → ℝ≥0∞) := image2 (fun Y (n : ℕ) x ↦ min (Y x) n) 𝓔 univ with h𝓔₀
  have hm : ∀ Y ∈ 𝓔₀, Measurable Y :=
    forall_mem_image2.2 fun Y hY n _ ↦ (h𝓔m Y hY).min measurable_const
  have hfin : ∀ Y ∈ 𝓔₀, ∀ x, Y x ≠ ∞ := forall_mem_image2.2 fun Y _ n _ x ↦
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  have hpolar : polarNull 𝓔 = polarNull 𝓔₀ := by
    ext μ
    simp only [mem_polarNull_iff, h𝓔₀, forall_mem_image2, mem_univ, true_implies]
    refine forall₂_congr fun Y _ ↦ ?_
    rw [lintegral_eq_iSup_lintegral_min_natCast, iSup_le_iff]
  rw [hpolar, ← constraintNull_image_toReal_sub_one hm hfin]
  refine klInf_constraintNull_eq_maxEPower_of_countable_of_bddBelow
    ((h𝓔.image2 countable_univ _).image _) ?_ ?_ Q
  · exact forall_mem_image.2 fun Y hY ↦ (hm Y hY).ennreal_toReal.sub_const 1
  · exact forall_mem_image.2 fun Y _ ↦ ⟨-1, forall_mem_range.2 fun x ↦ by simp⟩

end ProbabilityTheory
