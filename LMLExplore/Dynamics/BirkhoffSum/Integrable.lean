/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Birkhoff sums of functions in `ℒᵖ`, and the integral of a Birkhoff sum

Complement to Mathlib's `Mathlib.Dynamics.BirkhoffSum.Integrable`, which proves that the Birkhoff
sums of an integrable function along a measure-preserving map are integrable.

## Main statements

* `MeasureTheory.MeasurePreserving.memLp_birkhoffSum`: the Birkhoff sums of a function in `ℒᵖ` are
  in `ℒᵖ`.
* `MeasureTheory.MeasurePreserving.integral_birkhoffSum`: the integral of the Birkhoff sum of
  length `n` of an integrable function is `n` times the integral of the function.
* `MeasureTheory.MeasurePreserving.integral_birkhoffSum_indicator_one`: the mean number of the first
  `n` points of an orbit that are in a set `s` of finite measure is `n` times the measure of `s`.

## Implementation notes

The integral of a Birkhoff sum is adapted from
`EValuesResearch/ForLMLExplore/Dynamics/BirkhoffSum/Pointwise.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the function is real.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {T : α → α} [NormedAddCommGroup E]
  {f : α → E}

/-- If `T` preserves the measure `μ`, the Birkhoff sums of a function in `ℒᵖ` are in `ℒᵖ`. -/
theorem memLp_birkhoffSum {p : ℝ≥0∞} (hT : MeasurePreserving T μ μ) (hf : MemLp f p μ) (n : ℕ) :
    MemLp (birkhoffSum T f n) p μ :=
  memLp_finsetSum _ fun i _ ↦ hf.comp_measurePreserving (hT.iterate i)

variable [NormedSpace ℝ E]

/-- If `T` preserves the measure `μ`, the integral of the Birkhoff sum of length `n` of an
integrable function `f` is `n` times the integral of `f`. -/
theorem integral_birkhoffSum (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    ∫ x, birkhoffSum T f n x ∂μ = n • ∫ x, f x ∂μ := by
  have h (i : ℕ) : ∫ x, f (T^[i] x) ∂μ = ∫ x, f x ∂μ := by
    have hi := hT.iterate i
    have hfi : AEStronglyMeasurable f (μ.map T^[i]) := by
      rw [hi.map_eq]
      exact hf.aestronglyMeasurable
    rw [← integral_map hi.aemeasurable hfi, hi.map_eq]
  have hi (i : ℕ) : Integrable (fun x ↦ f (T^[i] x)) μ :=
    (hT.iterate i).integrable_comp_of_integrable hf
  simp only [birkhoffSum]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  simp [h]

/-- If `T` preserves the measure `μ`, the integral of the number of visits of the first `n` points
of an orbit to a measurable set `s` of finite measure is `n` times the measure of `s`. -/
theorem integral_birkhoffSum_indicator_one (hT : MeasurePreserving T μ μ) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (n : ℕ) :
    ∫ x, birkhoffSum T (s.indicator (1 : α → ℝ)) n x ∂μ = n * μ.real s := by
  have h : Integrable (s.indicator (1 : α → ℝ)) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const hμs)
  rw [hT.integral_birkhoffSum h, integral_indicator_one hs, nsmul_eq_mul]

end MeasureTheory.MeasurePreserving
