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

/-!
# Birkhoff sums of functions in `ℒᵖ`, and the integral of a Birkhoff sum

Complement to Mathlib's `Mathlib.Dynamics.BirkhoffSum.Integrable`, which proves that the Birkhoff
sums of an integrable function along a measure-preserving map are integrable.

## Main statements

* `MeasureTheory.MeasurePreserving.memLp_birkhoffSum`: the Birkhoff sums of a function in `ℒᵖ` are
  in `ℒᵖ`.
* `MeasureTheory.MeasurePreserving.integral_birkhoffSum`: the integral of the Birkhoff sum of
  length `n` of an integrable function is `n` times the integral of the function.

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

end MeasureTheory.MeasurePreserving
