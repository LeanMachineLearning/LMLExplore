/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Mixtures of a weakly continuous family of probability measures

Let `p : Y → ProbabilityMeasure X` be a family of laws that is continuous for the topology of weak
convergence. Its mixture `∫ p y ∂π(y)`, that is, `π.bind p`, is a weakly continuous function of the
mixing law `π`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.mixture p hp π`: the mixture of the laws `p y` with the mixing
  law `π`, as a probability measure, for a continuous family `p`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.continuous_mixture`: it is a continuous function of `π`.
* `MeasureTheory.ProbabilityMeasure.isClosed_setOf_measure_compl_eq_zero`: the probability measures
  carried by a closed set form a closed set.

## Implementation notes

The code is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/ProbabilityMeasure/Mixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y] {p : Y → ProbabilityMeasure X}

/-- The probability measures carried by a closed set form a closed set for the topology of weak
convergence. -/
theorem isClosed_setOf_measure_compl_eq_zero [HasOuterApproxClosed Y] {F : Set Y}
    (hF : IsClosed F) : IsClosed {π : ProbabilityMeasure Y | (π : Measure Y) Fᶜ = 0} := by
  -- by the portmanteau theorem, `π ↦ π F` is upper semicontinuous
  have h : UpperSemicontinuous fun π : ProbabilityMeasure Y ↦ (π : Measure Y) F :=
    upperSemicontinuous_iff_limsup_le.2 fun π ↦
      limsup_measure_closed_le_of_tendsto (tendsto_id (x := 𝓝 π)) hF
  simpa [prob_compl_eq_zero_iff hF.measurableSet, Set.preimage, Set.mem_Ici, one_le_prob_iff]
    using h.isClosed_preimage 1

variable [HasOuterApproxClosed X] [BorelSpace X]

/-- A weakly continuous family of probability measures is measurable, as a function with values
measures. -/
theorem _root_.Continuous.measurable_probabilityMeasure_toMeasure (hp : Continuous p) :
    Measurable fun y ↦ (p y : Measure X) :=
  measurable_subtypeVal.comp hp.measurable_probabilityMeasure

/-- The mixture `∫ p y ∂π(y)` of a weakly continuous family `p` of probability measures, with the
mixing law `π`. -/
noncomputable def mixture (p : Y → ProbabilityMeasure X) (hp : Continuous p)
    (π : ProbabilityMeasure Y) : ProbabilityMeasure X :=
  ⟨(π : Measure Y).bind fun y ↦ (p y : Measure X),
    isProbabilityMeasure_bind hp.measurable_probabilityMeasure_toMeasure.aemeasurable
      (ae_of_all _ fun _ ↦ inferInstance)⟩

/-- The mixture, as a measure. -/
@[simp]
lemma toMeasure_mixture (hp : Continuous p) (π : ProbabilityMeasure Y) :
    (mixture p hp π : Measure X) = (π : Measure Y).bind fun y ↦ (p y : Measure X) := (rfl)

/-- **The mixture of a weakly continuous family of probability measures is a weakly continuous
function of the mixing law.** -/
theorem continuous_mixture (hp : Continuous p) : Continuous (mixture p hp) := by
  refine continuous_iff_forall_continuous_lintegral.2 fun f ↦ ?_
  -- the integrals against the `p y` are a bounded continuous function of `y`
  have hg : Continuous fun y ↦ (p y).toFiniteMeasure.testAgainstNN f :=
    (continuous_testAgainstNN_eval f).comp hp
  have hcoe (y : Y) : (((p y).toFiniteMeasure.testAgainstNN f : ℝ≥0) : ℝ≥0∞) =
      ∫⁻ x, f x ∂(p y : Measure X) := by
    rw [FiniteMeasure.testAgainstNN_coe_eq]
    rfl
  have hle (y : Y) : (p y).toFiniteMeasure.testAgainstNN f ≤ nndist f 0 := by
    rw [← ENNReal.coe_le_coe, hcoe]
    refine (lintegral_mono (g := fun _ ↦ (nndist f 0 : ℝ≥0∞)) fun x ↦ ?_).trans (by simp)
    exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f x)
  let g : Y →ᵇ ℝ≥0 := .mkOfBound ⟨_, hg⟩ (nndist f 0) fun y z ↦ by
    have h1 : ((p y).toFiniteMeasure.testAgainstNN f : ℝ) ≤ nndist f 0 := hle y
    have h2 : ((p z).toFiniteMeasure.testAgainstNN f : ℝ) ≤ nndist f 0 := hle z
    rw [ContinuousMap.coe_mk, NNReal.dist_eq, abs_le]
    constructor <;> linarith [((p y).toFiniteMeasure.testAgainstNN f).coe_nonneg,
      ((p z).toFiniteMeasure.testAgainstNN f).coe_nonneg]
  have h (π : ProbabilityMeasure Y) :
      ∫⁻ x, f x ∂(mixture p hp π : Measure X) = ∫⁻ y, g y ∂(π : Measure Y) := by
    rw [toMeasure_mixture,
      Measure.lintegral_bind hp.measurable_probabilityMeasure_toMeasure.aemeasurable (by fun_prop)]
    exact lintegral_congr fun y ↦ (hcoe y).symm
  simp_rw [h]
  exact continuous_lintegral_boundedContinuousFunction g

end MeasureTheory.ProbabilityMeasure
