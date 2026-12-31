/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Clipping from below a function with a `p`-integrable positive part

A complement to `TauCeti.MeasureTheory.Function.LpSeminorm.Clipping`, the module of Tau Ceti which
proves that clipping a function in `ℒᵖ` to a symmetric interval preserves membership in `ℒᵖ`.

## Main statements

* `MeasureTheory.memLp_max_const_of_lintegral_ofReal_rpow_ne_top`: under a finite measure, if the
  positive part of a real function `f` has a finite moment of order `p`, then `max f c` is in `ℒᵖ`
  for every constant `c`.

## Implementation notes

The statement is adapted from the case `p = 2` in the lemma `exists_truncation` of
`EValuesResearch/ForLMLExplore/Probability/Independence/RandomWalkSupremum.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- Under a finite measure, if the positive part of an almost everywhere measurable real function
`f` has a finite moment of order `p`, then the clipped function `max f c` is in `ℒᵖ`, for every
constant `c`. The negative part of `f` need not be integrable. -/
theorem memLp_max_const_of_lintegral_ofReal_rpow_ne_top [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hfp : ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ ≠ ∞) (c : ℝ) :
    MemLp (fun x ↦ max (f x) c) (ENNReal.ofReal p) μ := by
  have hm (c : ℝ) : AEStronglyMeasurable (fun x ↦ max (f x) c) μ :=
    (hf.max aemeasurable_const).aestronglyMeasurable
  rcases le_or_gt p 0 with hp | hp
  · rw [ENNReal.ofReal_of_nonpos hp, memLp_zero_iff]
    exact ⟨hm c, measure_lt_top _ _⟩
  have h0 : MemLp (fun x ↦ max (f x) 0) (ENNReal.ofReal p) μ := by
    have hp' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
    rw [memLp_iff_eLpNorm_of_ne_zero hp', eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp'
      ENNReal.ofReal_ne_top (hm 0)]
    simpa [Real.eNorm_of_nonneg, ENNReal.toReal_ofReal hp.le] using hfp.lt_top
  refine (h0.add (memLp_const |c|)).mono' (hm c) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
  -- `-f⁺ - |c| ≤ c ≤ max f c ≤ f⁺ + |c|`
  exact ⟨by linarith [le_max_right (f x) c, neg_abs_le c, le_max_right (f x) 0],
    max_le (by linarith [le_max_left (f x) 0, abs_nonneg c])
      (by linarith [le_abs_self c, le_max_right (f x) 0])⟩

end MeasureTheory
