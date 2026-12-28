/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Analysis.Convex.LogConcave

/-!
# Operations on log-concave functions

Tau Ceti's `TauCeti.LogConcave f` is the log-concavity of a function `f : E → ℝ≥0∞` on a real vector
space. It is stable under the minimum of two functions and under finite products, and the sections
of a log-concave function on a product space are log-concave.

## Main statements

* `TauCeti.LogConcave.min`: the minimum of two log-concave functions is log-concave.
* `TauCeti.LogConcave.finsetProd`: a finite product of log-concave functions is log-concave.
* `TauCeti.LogConcave.comp_prodMk_left`, `TauCeti.LogConcave.comp_prodMk_right`: for a log-concave
  function `f` on `E × F`, the functions `y ↦ f (x, y)` and `x ↦ f (x, y)` are log-concave.

## Implementation notes

`TauCeti.LogConcave.min` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/LogConcave.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open scoped ENNReal

namespace TauCeti.LogConcave

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The minimum of two log-concave functions is log-concave. -/
protected theorem min {f g : E → ℝ≥0∞} (hf : LogConcave f) (hg : LogConcave g) :
    LogConcave fun x ↦ min (f x) (g x) := by
  refine logConcave_def.2 fun x y a b ha hb hab ↦ le_min ?_ ?_
  · refine le_trans ?_ (hf.rpow_mul_rpow_le ha hb hab)
    gcongr <;> exact min_le_left _ _
  · refine le_trans ?_ (hg.rpow_mul_rpow_le ha hb hab)
    gcongr <;> exact min_le_right _ _

/-- A finite product of log-concave functions is log-concave. -/
protected theorem finsetProd {ι : Type*} {s : Finset ι} {f : ι → E → ℝ≥0∞}
    (hf : ∀ i ∈ s, LogConcave (f i)) : LogConcave fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using logConcave_const 1
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For a log-concave function `f` on a product space and a point `x`, the section `y ↦ f (x, y)` is
log-concave. -/
theorem comp_prodMk_left {f : E × F → ℝ≥0∞} (hf : LogConcave f) (x : E) :
    LogConcave fun y ↦ f (x, y) := by
  refine logConcave_def.2 fun y z a b ha hb hab ↦ ?_
  simpa [← add_smul, hab] using hf.rpow_mul_rpow_le (x := (x, y)) (y := (x, z)) ha hb hab

/-- For a log-concave function `f` on a product space and a point `y`, the section `x ↦ f (x, y)` is
log-concave. -/
theorem comp_prodMk_right {f : E × F → ℝ≥0∞} (hf : LogConcave f) (y : F) :
    LogConcave fun x ↦ f (x, y) := by
  refine logConcave_def.2 fun x z a b ha hb hab ↦ ?_
  simpa [← add_smul, hab] using hf.rpow_mul_rpow_le (x := (x, y)) (y := (z, y)) ha hb hab

end TauCeti.LogConcave
