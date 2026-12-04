/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Infinite products of real numbers in `[0, 1]`

## Main statements

* `Real.multipliable_of_nonneg_of_le_one`: a family of real numbers in `[0, 1]` is multipliable.
-/

public section

open Finset Filter

namespace Real

/-- A family of real numbers in `[0, 1]` is multipliable. -/
theorem multipliable_of_nonneg_of_le_one {ι : Type*} {u : ι → ℝ} (h0 : ∀ i, 0 ≤ u i)
    (h1 : ∀ i, u i ≤ 1) : Multipliable u :=
  -- the finite products decrease and are nonnegative, so they converge to their infimum
  ⟨_, tendsto_atTop_ciInf (prod_anti_set_of_le_one₀ h0 h1)
    ⟨0, by
      rintro _ ⟨s, rfl⟩
      exact prod_nonneg fun i _ ↦ h0 i⟩⟩

end Real
