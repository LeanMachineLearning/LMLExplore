/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The supremum of Lipschitz functions

A pointwise bounded supremum of real functions that are Lipschitz with the same constant is
Lipschitz with this constant.

## Main statements

* `LipschitzWith.ciSup`: if every `f i` is `K`-Lipschitz and the family is bounded above at every
  point, then `x ↦ ⨆ i, f i x` is `K`-Lipschitz.
-/

public section

open Set
open scoped NNReal

/-- **The supremum of `K`-Lipschitz real functions is `K`-Lipschitz**, for a family of any index
type that is bounded above at every point. -/
theorem LipschitzWith.ciSup {α ι : Type*} [PseudoMetricSpace α] {K : ℝ≥0} {f : ι → α → ℝ}
    (hf : ∀ i, LipschitzWith K (f i)) (hbdd : ∀ x, BddAbove (range fun i ↦ f i x)) :
    LipschitzWith K fun x ↦ ⨆ i, f i x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simpa only [Real.iSup_of_isEmpty] using LipschitzWith.const' (0 : ℝ)
  · refine .of_le_add_mul K fun x y ↦ ciSup_le fun i ↦ ((hf i).le_add_mul x y).trans ?_
    gcongr
    exact le_ciSup (hbdd y) i
