/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import LMLExplore.MeasureTheory.Measure.FiniteMeasure

/-!
# Mixtures of a family of probability measures

Let `p : Y → ProbabilityMeasure X` be a measurable family of laws. Its mixture `∫ p y ∂π(y)`, that
is, `π.bind p`, is a probability measure. It is `p y` for the mixing law `δ_y`, and it commutes with
convex combinations, of families and of mixing laws. If the family is continuous for the topology of
weak convergence, the mixture is a weakly continuous function of the mixing law `π`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.mixture p hp π`: the mixture of the laws `p y` with the mixing
  law `π`, as a probability measure, for a measurable family `p`.

## Main statements

* `MeasureTheory.ProbabilityMeasure.lintegral_mixture`: the integral of a measurable function
  against the mixture is the integral over `π` of its integrals against the `p y`.
* `MeasureTheory.ProbabilityMeasure.mixture_convexComb`: the mixture of the convex combinations of
  two families is the convex combination of their mixtures.
* `MeasureTheory.ProbabilityMeasure.mixture_convexComb_right`: the mixture with a convex combination
  of two mixing laws is the convex combination of the two mixtures.
* `MeasureTheory.ProbabilityMeasure.continuous_mixture`: for a weakly continuous family, the mixture
  is a continuous function of `π`.

## Implementation notes

The code is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/ProbabilityMeasure/Mixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {p q : Y → ProbabilityMeasure X}

/-- The mixture `∫ p y ∂π(y)` of a measurable family `p` of probability measures, with the mixing
law `π`. -/
noncomputable def mixture (p : Y → ProbabilityMeasure X)
    (hp : Measurable fun y ↦ (p y : Measure X)) (π : ProbabilityMeasure Y) : ProbabilityMeasure X :=
  ⟨(π : Measure Y).bind fun y ↦ (p y : Measure X),
    isProbabilityMeasure_bind hp.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)⟩

/-- The mixture, as a measure. -/
@[simp]
lemma toMeasure_mixture (hp : Measurable fun y ↦ (p y : Measure X)) (π : ProbabilityMeasure Y) :
    (mixture p hp π : Measure X) = (π : Measure Y).bind fun y ↦ (p y : Measure X) := (rfl)

/-- The integral of a measurable function against the mixture of the `p y` is the integral over the
mixing law of its integrals against the `p y`. -/
lemma lintegral_mixture (hp : Measurable fun y ↦ (p y : Measure X)) (π : ProbabilityMeasure Y)
    {f : X → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂(mixture p hp π : Measure X) =
      ∫⁻ y, ∫⁻ x, f x ∂(p y : Measure X) ∂(π : Measure Y) := by
  rw [toMeasure_mixture, Measure.lintegral_bind hp.aemeasurable hf.aemeasurable]

/-- The mixture with a Dirac mass at `y` as the mixing law is `p y`. -/
@[simp]
lemma mixture_diracProba (hp : Measurable fun y ↦ (p y : Measure X)) (y : Y) :
    mixture p hp (diracProba y) = p y :=
  toMeasure_injective <| by rw [toMeasure_mixture, diracProba, coe_mk, Measure.dirac_bind hp]

/-- The mixture of a constant family is its value. -/
@[simp]
lemma mixture_const (P : ProbabilityMeasure X) (π : ProbabilityMeasure Y) :
    mixture (fun _ ↦ P) measurable_const π = P := toMeasure_injective <| by simp

/-- The mixture of the convex combinations of two families is the convex combination of their
mixtures. -/
lemma mixture_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) (hp : Measurable fun y ↦ (p y : Measure X))
    (hq : Measurable fun y ↦ (q y : Measure X))
    (h : Measurable fun y ↦ (convexComb hab (p y) (q y) : Measure X)) (π : ProbabilityMeasure Y) :
    mixture (fun y ↦ convexComb hab (p y) (q y)) h π =
      convexComb hab (mixture p hp π) (mixture q hq π) := by
  refine toMeasure_injective (Measure.ext_of_lintegral _ fun f hf ↦ ?_)
  have hpm := (Measure.measurable_lintegral hf).comp hp
  have hqm := (Measure.measurable_lintegral hf).comp hq
  simp only [Function.comp_def] at hpm hqm
  simp only [lintegral_mixture _ _ hf, toMeasure_convexComb, lintegral_add_measure,
    lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_add_left (hpm.const_mul a), lintegral_const_mul a hpm, lintegral_const_mul b hqm]

/-- The mixture with a convex combination of two mixing laws is the convex combination of the two
mixtures. -/
lemma mixture_convexComb_right {a b : ℝ≥0∞} (hab : a + b = 1)
    (hp : Measurable fun y ↦ (p y : Measure X)) (π₁ π₂ : ProbabilityMeasure Y) :
    mixture p hp (convexComb hab π₁ π₂) =
      convexComb hab (mixture p hp π₁) (mixture p hp π₂) := by
  refine toMeasure_injective (Measure.ext_of_lintegral _ fun f hf ↦ ?_)
  simp only [lintegral_mixture _ _ hf, toMeasure_convexComb, lintegral_add_measure,
    lintegral_smul_measure]

/-- **The mixture of a weakly continuous family of probability measures is a weakly continuous
function of the mixing law.** -/
theorem continuous_mixture [TopologicalSpace X] [HasOuterApproxClosed X] [BorelSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y] (hp : Continuous p) :
    Continuous (mixture p hp.measurable_probabilityMeasure_toMeasure) := by
  refine continuous_iff_forall_continuous_lintegral.2 fun f ↦ ?_
  have hle (y : Y) : ∫⁻ x, f x ∂(p y : Measure X) ≤ nndist f 0 := by
    refine (lintegral_mono (g := fun _ ↦ (nndist f 0 : ℝ≥0∞)) fun x ↦ ?_).trans (by simp)
    exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f x)
  simp_rw [lintegral_mixture _ _ (f := fun x ↦ (f x : ℝ≥0∞)) (by fun_prop)]
  simpa only [Function.comp_def, toMeasure_comp_toFiniteMeasure_eq_toMeasure] using
    (FiniteMeasure.continuous_lintegral_of_le (continuous_iff_forall_continuous_lintegral.1 hp f)
      ENNReal.coe_ne_top hle).comp toFiniteMeasure_continuous

end MeasureTheory.ProbabilityMeasure
