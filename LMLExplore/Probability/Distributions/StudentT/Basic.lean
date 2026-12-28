/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.Distributions.StudentT.Basic

/-!
# The density of Student's laws

## Main statements

* `ProbabilityTheory.antitoneOn_studentTPDFReal`: the density of Student's law with `ν > 0` degrees
  of freedom is nonincreasing on `[0, ∞)`.

## Implementation notes

`ProbabilityTheory.antitoneOn_studentTPDFReal` is adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/StudentT/Tail.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set TauCeti.Probability

namespace ProbabilityTheory

variable {ν : ℝ}

/-- The Student density with `ν > 0` degrees of freedom is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_studentTPDFReal (hν : 0 < ν) : AntitoneOn (studentTPDFReal ν) (Ici 0) := by
  intro x hx y _ hxy
  rw [mem_Ici] at hx
  rw [studentTPDFReal_of_pos hν, studentTPDFReal_of_pos hν]
  refine mul_le_mul_of_nonneg_left ?_ (studentT_const_pos hν).le
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  gcongr

end ProbabilityTheory
