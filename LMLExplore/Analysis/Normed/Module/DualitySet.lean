/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Normed.Module.DualitySet
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
import LMLExplore.Analysis.Normed.Operator.Basic

/-!
# The duality set and half the squared norm

Tau Ceti's `TauCeti.dualitySet ℝ x` is the set of the continuous linear forms `f` on a real normed
space with `f x = ‖x‖ ^ 2` and `‖f‖ = ‖x‖`. Its elements are subgradients of `y ↦ ‖y‖ ^ 2 / 2` at
`x`. Hence, where this function is differentiable, its derivative is the only element of the
duality set: it satisfies `f x = ‖x‖ ^ 2` and `‖f‖ = ‖x‖`, and any linear form with these two
properties is the derivative.

## Main statements

* `LMLExplore.hasSubgradientWithinAt_norm_sq_div_two_of_mem_dualitySet`: the elements of the
  duality set of `x` are subgradients of `‖·‖ ^ 2 / 2` at `x`, within every set.
* `HasFDerivAt.dualitySet_eq_singleton`: if `‖·‖ ^ 2 / 2` has derivative `f` at `x`, then the
  duality set of `x` is `{f}`.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f : E →L[ℝ] ℝ}

/-- A continuous linear form `f` with `f x = ‖x‖ ^ 2` and `‖f‖ = ‖x‖` is a subgradient of
`y ↦ ‖y‖ ^ 2 / 2` at `x`, within every set. -/
theorem LMLExplore.hasSubgradientWithinAt_norm_sq_div_two_of_mem_dualitySet
    (hf : f ∈ TauCeti.dualitySet ℝ x) (s : Set E) :
    HasSubgradientWithinAt (fun y ↦ ‖y‖ ^ 2 / 2) f s x := by
  obtain ⟨hfx, hf_norm⟩ := TauCeti.mem_dualitySet_iff.1 hf
  refine hasSubgradientWithinAt_iff_le.2 fun y _ ↦ ?_
  have h := f.apply_le_opNorm_mul_norm y
  rw [hf_norm] at h
  rw [map_sub, hfx, RCLike.ofReal_real_eq_id, id]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Where `y ↦ ‖y‖ ^ 2 / 2` is differentiable, the duality set is the singleton of its
derivative. -/
theorem HasFDerivAt.dualitySet_eq_singleton (hf : HasFDerivAt (fun y ↦ ‖y‖ ^ 2 / 2) f x) :
    TauCeti.dualitySet ℝ x = {f} :=
  Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨TauCeti.dualitySet_nonempty ℝ x, fun _ hg ↦
    hf.eq_of_hasSubgradientWithinAt Filter.univ_mem
      (LMLExplore.hasSubgradientWithinAt_norm_sq_div_two_of_mem_dualitySet hg _)⟩
