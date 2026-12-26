/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
import LMLExplore.Dynamics.BirkhoffSum.Integrable
import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Largest Birkhoff sums of functions in `ℒᵖ`

Complement to Mathlib's `Mathlib.Dynamics.BirkhoffSum.Maximal`, which proves that the largest
Birkhoff sum `birkhoffMax f g n` of an integrable real function `g` over at most `n` steps of a
measure-preserving map `f` is integrable.

## Main statements

* `MeasureTheory.MeasurePreserving.memLp_birkhoffMax`: the largest Birkhoff sum over at most `n`
  steps of a function in `ℒᵖ` is in `ℒᵖ`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} {T : α → α} [NormedAddCommGroup E]
  [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E] {f : α → E}

/-- If `T` preserves the measure `μ`, the largest Birkhoff sum over at most `n` steps of a function
in `ℒᵖ`, with values in a normed lattice, is in `ℒᵖ`. -/
theorem memLp_birkhoffMax {p : ℝ≥0∞} (hT : MeasurePreserving T μ μ) (hf : MemLp f p μ) (n : ℕ) :
    MemLp (birkhoffMax T f n) p μ := by
  rw [birkhoffMax]
  exact MemLp.partialSups fun j _ ↦ hT.memLp_birkhoffSum hf j

end MeasureTheory.MeasurePreserving
