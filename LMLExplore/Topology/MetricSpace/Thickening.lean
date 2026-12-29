/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Thickenings of intervals

The points at a distance less than `δ` of a closed interval `[a, b]` of the real line are in the
open interval `(a - δ, b + δ)`.

## Main statements

* `Real.thickening_Icc_subset`: the `δ`-thickening of `[a, b]` is contained in `(a - δ, b + δ)`.
-/

public section

open Metric Set

namespace Real

/-- The `δ`-thickening of a closed interval `[a, b]` is contained in the open interval
`(a - δ, b + δ)`. -/
lemma thickening_Icc_subset (δ a b : ℝ) : thickening δ (Icc a b) ⊆ Ioo (a - δ) (b + δ) := by
  intro x hx
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  rw [dist_eq, abs_lt] at hxz
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

end Real
