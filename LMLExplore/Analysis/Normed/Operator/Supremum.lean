/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Dual
import LMLExplore.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# The supremum of continuous linear functionals

On a complete seminormed space, for example a Banach space, the supremum of a family of real
continuous linear functionals that is bounded above at every point is a Lipschitz function. This is
the Banach–Steinhaus theorem: a family bounded above at `x` and at `-x` is bounded at `x`, so the
norms of the functionals are bounded.

## Main statements

* `ContinuousLinearMap.exists_lipschitzWith_iSup`: on a complete seminormed space, if
  `i ↦ L i x` is bounded above for every `x`, then `x ↦ ⨆ i, L i x` is `K`-Lipschitz for some `K`.
-/

public section

open Set

namespace ContinuousLinearMap

/-- **The supremum of continuous linear functionals is Lipschitz.** Let `L i` be real continuous
linear functionals on a complete seminormed space, for `i` in any index type, such that `i ↦ L i x`
is bounded above for every `x`. Then `x ↦ ⨆ i, L i x` is `K`-Lipschitz for some `K`. -/
theorem exists_lipschitzWith_iSup {E ι : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : ι → StrongDual ℝ E} (hL : ∀ x, BddAbove (range fun i ↦ L i x)) :
    ∃ K, LipschitzWith K fun x ↦ ⨆ i, L i x := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := L) fun x ↦ by
    obtain ⟨a, ha⟩ := hL x
    obtain ⟨b, hb⟩ := hL (-x)
    refine ⟨max a b, fun i ↦ abs_le'.2 ⟨(ha ⟨i, rfl⟩).trans (le_max_left _ _), ?_⟩⟩
    rw [← map_neg]
    exact (hb ⟨i, rfl⟩).trans (le_max_right _ _)
  exact ⟨C.toNNReal, .ciSup
    (fun i ↦ (L i).lipschitzWith.weaken (NNReal.le_toNNReal_of_coe_le (hC i))) hL⟩

end ContinuousLinearMap
