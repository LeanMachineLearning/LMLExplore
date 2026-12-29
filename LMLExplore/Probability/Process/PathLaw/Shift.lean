/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Process.PathLaw.Basic

/-!
# The first terms of a stationary law of sequences

Under a measure on the sequences that is stationary, that is, preserved by the shift, the terms at
the times `1, …, n + 1` have the same joint law as the terms at the times `0, …, n`.

## Main statements

* `MeasureTheory.MeasurePreserving.identDistrib_initSeg_succ_prodMk`: the first `n + 1` terms
  without the first one, together with the term `n + 1`, have the same law as the first `n` terms
  together with the term `n`. This compares a term and its past with the next term and its past
  without the oldest term.
-/

public section

open ProbabilityTheory TauCeti.Probability

namespace MeasureTheory

variable {A : Type*} [MeasurableSpace A] {Q : Measure (ℕ → A)}

/-- **Dropping the oldest term of the past of a stationary law**: if `Q` is preserved by the shift,
the terms `1, …, n` and the term `n + 1` have the same joint law under `Q` as the first `n` terms
and the term `n`. The terms `1, …, n` are written as the first `n + 1` terms without the first
one. -/
lemma MeasurePreserving.identDistrib_initSeg_succ_prodMk (hQ : MeasurePreserving (shift A) Q Q)
    (n : ℕ) :
    IdentDistrib (fun ω : ℕ → A ↦ ((fun i : Fin n ↦ initSeg (n + 1) ω i.succ), ω (n + 1)))
      (fun ω ↦ (initSeg n ω, ω n)) Q Q := by
  have h_meas : Measurable fun ω : ℕ → A ↦ (initSeg n ω, ω n) := by fun_prop
  refine ⟨by fun_prop, h_meas.aemeasurable, ?_⟩
  conv_rhs => rw [← hQ.map_eq, Measure.map_map h_meas hQ.measurable]
  congr 1 with ω : 1
  ext i <;> simp

end MeasureTheory
