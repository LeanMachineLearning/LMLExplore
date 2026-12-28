/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measures with an integrable exponential

A measure on `(a, ∞)` with a finite Laplace transform at one real number `c`, of any sign, has a
finite mass on every interval `(a, s]`.

## Main statements

* `MeasureTheory.measure_Ioc_ne_top_of_integrableOn_exp_neg_mul`: if `y ↦ exp (-(c * y))` is
  `μ`-integrable on `(a, ∞)`, then `μ (a, s] ≠ ∞` for every `s`.

## Implementation notes

The proof is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- If `y ↦ exp (-(c * y))` is `μ`-integrable on `(a, ∞)` for one real number `c`, then
`μ (a, s] ≠ ∞` for every `s`. -/
theorem measure_Ioc_ne_top_of_integrableOn_exp_neg_mul {μ : Measure ℝ} {a c : ℝ}
    (hμ : IntegrableOn (fun y ↦ Real.exp (-(c * y))) (Ioi a) μ) (s : ℝ) : μ (Ioc a s) ≠ ∞ := by
  have h := (hμ.mono_set (Ioc_subset_Ioi_self : Ioc a s ⊆ Ioi a)).measure_ge_lt_top
    (Real.exp_pos (-max (c * a) (c * s)))
  rw [Measure.restrict_apply' measurableSet_Ioc, inter_eq_right.2] at h
  · exact h.ne
  · intro y hy
    rw [mem_ofPred_eq]
    gcongr
    rcases le_total 0 c with hc | hc
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hy.2 hc)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left hy.1.le hc)

end MeasureTheory
