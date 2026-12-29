/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.ConditionalLaws
public import LMLExplore.Probability.Process.EmpiricalCDF
import LMLExplore.Probability.Martingale.Hoeffding
import TauCeti.Probability.Distributions.Dirac

/-!
# Deviations of the empirical distribution function under arbitrary dependence

Let `X` be a sequence of real observations adapted to a filtration `ℱ`, with conditional laws `G`
(`ProbabilityTheory.HasCondLaws`). At a point `v`, the empirical distribution function of the first
`t` observations is compared to the average of the conditional distribution functions
`averageCDF (G · ω) t v = t⁻¹ ∑ s < t, P (X s ≤ v | ℱ s)`. The indicators of the events `X s ≤ v`
minus their conditional probabilities are bounded martingale differences, so the Azuma–Hoeffding
inequality applies to the difference between the two functions, without any assumption on the
dependence between the observations.

## Main statements

* `ProbabilityTheory.HasCondLaws.measureReal_le_abs_averageCDF_sub_empiricalCDF_le`: the
  Azuma–Hoeffding bound `2 exp (- 2 t w²)` for the deviation at one time and one point.

## Implementation notes

The statement is adapted from
`EValuesResearch/Results/DistributionBands/FinitelyManyPoints.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 66.
-/

public section

open MeasureTheory Set Real

namespace ProbabilityTheory

/-- **The Azuma–Hoeffding inequality for the empirical distribution function**, a step of the proof
of [EVR26, Note 66, Proposition 5 (i)]: for an adapted sequence with conditional laws `G` and
`w ≥ 0`, the probability that the distance at `v` between the empirical distribution function of the
first `t` observations and the average of the conditional ones is at least `w` is at most
`2 exp (- 2 t w²)`. -/
lemma HasCondLaws.measureReal_le_abs_averageCDF_sub_empiricalCDF_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {G : ℕ → Ω → Measure ℝ} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} (h : HasCondLaws X G ℱ P) (t : ℕ) (v : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | w ≤ |averageCDF (G · ω) t v - empiricalCDF (X · ω) t v|} ≤
      2 * exp (-2 * t * w ^ 2) := by
  have := h.isProbabilityMeasure
  rcases eq_or_ne t 0 with rfl | ht
  · exact measureReal_le_one.trans (by simp)
  have ht0 : (0 : ℝ) < t := by positivity
  -- the indicator of `X s ≤ v`, as a distribution function
  have hdirac (s : ℕ) : (fun ω ↦ cdf (Measure.dirac (X s ω)) v) =
      (X s ⁻¹' Iic v).indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    by_cases hω : X s ω ≤ v <;> simp [hω]
  have h1 := LMLExplore.measureReal_le_abs_sum_sub_le_of_condExp_ae_eq (μ := P) (ℱ := ℱ)
    (X := fun s ω ↦ cdf (Measure.dirac (X s ω)) v) (M := fun s ω ↦ cdf (G s ω) v)
    (a := fun _ ↦ 0) (b := fun _ ↦ 1)
    (fun s ↦ hdirac s ▸ measurable_const.indicator (h.measurable s measurableSet_Iic)) t
    (fun s _ ↦ .of_forall fun ω ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
    (fun s _ ↦ ?_) (mul_nonneg ht0.le hw)
  · convert h1 using 3
    · ext ω
      rw [Finset.sum_sub_distrib, ← mul_averageCDF, ← mul_averageCDF, ← empiricalCDF_def]
      rw [← mul_sub, abs_mul, abs_of_pos ht0, mul_le_mul_iff_right₀ ht0]
    · simp
      field_simp
  · rw [hdirac s]
    filter_upwards [h.condExp_preimage_ae_eq_measureReal s measurableSet_Iic,
      h.ae_isProbabilityMeasure s] with ω hω hω'
    rw [hω, cdf_eq_real]

end ProbabilityTheory
