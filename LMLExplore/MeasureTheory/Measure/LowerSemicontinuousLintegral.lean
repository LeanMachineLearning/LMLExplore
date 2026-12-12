/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Semicontinuous integrands bounded on one side

On a pseudometric space whose open sets are measurable, Tau Ceti's
`TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure` shows that `μ ↦ ∫⁻ x, f x ∂μ` is lower
semicontinuous on the probability measures, for the topology of convergence in distribution, when
`f : Ω → ℝ≥0∞` is lower semicontinuous. This file derives the two consequences for integrands
bounded on one side: the integral of a bounded upper semicontinuous integrand is upper
semicontinuous in the measure, and the probability measures under which a lower semicontinuous
real function bounded below is integrable, with integral at most `a`, form a closed set.

## Main statements

* `MeasureTheory.ProbabilityMeasure.upperSemicontinuous_lintegral`: for a bounded upper
  semicontinuous `f : Ω → ℝ≥0∞`, the map `μ ↦ ∫⁻ x, f x ∂μ` is upper semicontinuous.
* `MeasureTheory.ProbabilityMeasure.isClosed_setOfPred_integrable_integral_le`: for a lower
  semicontinuous `g : Ω → ℝ` bounded below, the probability measures that integrate `g` with
  `∫ x, g x ∂μ ≤ a` form a closed set.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

variable {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- The integral of a bounded upper semicontinuous `f : Ω → ℝ≥0∞` is upper semicontinuous in the
probability measure, for the topology of convergence in distribution. -/
theorem upperSemicontinuous_lintegral {f : Ω → ℝ≥0∞} (hf : UpperSemicontinuous f) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfC : ∀ x, f x ≤ C) :
    UpperSemicontinuous fun μ : ProbabilityMeasure Ω ↦ ∫⁻ x, f x ∂(μ : Measure Ω) := by
  have hanti : Antitone fun a : ℝ≥0∞ ↦ C - a := fun _ _ h ↦ tsub_le_tsub_left h C
  -- `C - f` is lower semicontinuous, and its integral is `C - ∫⁻ f`
  have hg : LowerSemicontinuous fun x ↦ C - f x :=
    (ENNReal.continuous_sub_left hC).comp_upperSemicontinuous_antitone hf hanti
  have heq : (fun μ : ProbabilityMeasure Ω ↦ ∫⁻ x, f x ∂(μ : Measure Ω)) =
      fun μ : ProbabilityMeasure Ω ↦ C - ∫⁻ x, C - f x ∂(μ : Measure Ω) := by
    funext μ
    have hle : ∫⁻ x, f x ∂(μ : Measure Ω) ≤ C :=
      (lintegral_mono hfC).trans (by simp)
    rw [lintegral_sub hf.measurable (ne_top_of_le_ne_top hC hle) (ae_of_all _ hfC),
      lintegral_const, measure_univ, mul_one, ENNReal.sub_sub_cancel hC hle]
  rw [heq]
  exact (ENNReal.continuous_sub_left hC).comp_lowerSemicontinuous_antitone
    (TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hg) hanti

/-- For a lower semicontinuous `g : Ω → ℝ` bounded below, the probability measures under which
`g` is integrable with `∫ x, g x ∂μ ≤ a` form a closed set, for the topology of convergence in
distribution. -/
theorem isClosed_setOfPred_integrable_integral_le {g : Ω → ℝ} (hg : LowerSemicontinuous g)
    (hgb : BddBelow (range g)) (a : ℝ) :
    IsClosed {μ : ProbabilityMeasure Ω |
      Integrable g (μ : Measure Ω) ∧ ∫ x, g x ∂(μ : Measure Ω) ≤ a} := by
  obtain ⟨c₀, hc₀⟩ := hgb
  -- shift `g` by a constant `c` that makes it and `a + c` nonnegative
  set c := |a| + |c₀|
  have hgc (x : Ω) : 0 ≤ g x + c := by
    linarith [hc₀ (mem_range_self x), neg_abs_le c₀, abs_nonneg a]
  have hac : 0 ≤ a + c := by linarith [neg_abs_le a, abs_nonneg c₀]
  have heq : {μ : ProbabilityMeasure Ω |
      Integrable g (μ : Measure Ω) ∧ ∫ x, g x ∂(μ : Measure Ω) ≤ a} =
      {μ : ProbabilityMeasure Ω |
        ∫⁻ x, ENNReal.ofReal (g x + c) ∂(μ : Measure Ω) ≤ ENNReal.ofReal (a + c)} := by
    ext μ
    simp only [mem_ofPred_eq]
    have hm : AEStronglyMeasurable (fun x ↦ g x + c) (μ : Measure Ω) :=
      (hg.measurable.add_const c).aestronglyMeasurable
    constructor
    · rintro ⟨hi, hle⟩
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_add_const_iff.2 hi) (ae_of_all _ hgc),
        integral_add hi (integrable_const c)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    · intro hle
      have hi : Integrable (fun x ↦ g x + c) (μ : Measure Ω) :=
        ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hgc)).2
          (hle.trans_lt ENNReal.ofReal_lt_top)⟩
      have hgi : Integrable g (μ : Measure Ω) := integrable_add_const_iff.1 hi
      refine ⟨hgi, ?_⟩
      have h1 := integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hgc) hm
      rw [integral_add hgi (integrable_const c)] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      linarith [ENNReal.toReal_le_of_le_ofReal hac hle]
  rw [heq]
  exact TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure
    (ENNReal.continuous_ofReal.comp_lowerSemicontinuous (hg.add lowerSemicontinuous_const)
      ENNReal.ofReal_mono) _

end MeasureTheory.ProbabilityMeasure
