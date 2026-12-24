/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Lipschitz bounds and first-order expansions on a compact set

A function of class `C¹` at every point of a compact set `K` of a normed space is Lipschitz on `K`.
If it is of class `C²` at every point of `K`, it is also equal on `K` to its first-order expansion
up to a quadratic error, with a constant that does not depend on the points:
`‖f y - f x - f' x (y - x)‖ ≤ C * ‖y - x‖ ^ 2` for all `x, y ∈ K`.

The set `K` is not assumed convex, and the segment from `x` to `y` can leave the domain where `f` is
regular. In particular, the two bounds hold with the same constant on every subset of `K`.

## Main statements

* `IsCompact.exists_lipschitzOnWith_of_contDiffAt`: a function of class `C¹` at every point of a
  compact set is Lipschitz on this set.
* `IsCompact.exists_lipschitzOnWith_and_forall_norm_sub_sub_fderiv_le`: a function of class `C²` at
  every point of a compact set is, with one constant, Lipschitz on this set and equal on it to its
  first-order expansion up to a quadratic error.

## Implementation notes

Near the diagonal of `K × K`, the first-order expansion is Tau Ceti's uniform estimate
`IsCompact.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul`. If `‖y - x‖ ≥ δ`, the error is at most
a multiple of `‖y - x‖`, hence of `‖y - x‖ ^ 2 / δ`.

Adapted from `EValuesResearch/ForLMLExplore/Analysis/Calculus/TaylorCompact.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the bounds are on the convex subsets of
the compact set.
-/

public section

open scoped NNReal

namespace IsCompact

/-- A function of class `C¹` at every point of a compact set `K` is Lipschitz on `K`. The set `K` is
not assumed convex. -/
theorem exists_lipschitzOnWith_of_contDiffAt {𝕂 E F : Type*} [RCLike 𝕂] [NormedAddCommGroup E]
    [NormedSpace 𝕂 E] [NormedAddCommGroup F] [NormedSpace 𝕂 F] {K : Set E} {f : E → F}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt 𝕂 1 f x) : ∃ C, LipschitzOnWith C f K := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx ↦ ?_
  obtain ⟨C, t, ht, hC⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩

/-- **Uniform first-order expansion on a compact set.** Let `f` be of class `C²` at every point of a
compact set `K` of a real normed space. There is a constant `C` such that `f` is `C`-Lipschitz on
`K` and `‖f y - f x - f' x (y - x)‖ ≤ C * ‖y - x‖ ^ 2` for all `x, y ∈ K`. The set `K` is not
assumed convex. -/
theorem exists_lipschitzOnWith_and_forall_norm_sub_sub_fderiv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}
    {f : E → F} (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ C : ℝ≥0, LipschitzOnWith C f K ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨A, hA⟩ := hK.exists_lipschitzOnWith_of_contDiffAt fun x hx ↦
    (hf x hx).of_le one_le_two
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ f) fun x hx ↦
    ((hf x hx).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  -- the expansion with a quadratic error holds uniformly near the diagonal
  obtain ⟨δ, hδ, D, hD⟩ := hK.exists_pos_forall_norm_sub_sub_fderiv_sub_le_mul
    (F := fun _ : E ↦ f) (x := id) (fun x hx ↦ (hf x hx).comp (x, x) contDiffAt_snd)
    continuousOn_id
  set C := max A (max D ((A + B) / δ)).toNNReal
  have hC : max D ((A + B) / δ) ≤ C :=
    (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 (le_max_right _ _))
  refine ⟨C, hA.weaken (le_max_left _ _), fun x hx y hy ↦ ?_⟩
  rcases le_or_gt ‖y - x‖ δ with h | h
  · have h1 := hD x hx (y - x) 0 h (by simpa using hδ.le)
    simp only [id, add_sub_cancel, add_zero, sub_zero, norm_zero, norm_nonneg,
      sup_of_le_left] at h1
    calc ‖f y - f x - fderiv ℝ f x (y - x)‖
    _ ≤ D * ‖y - x‖ ^ 2 := by rwa [pow_two, ← mul_assoc]
    _ ≤ C * ‖y - x‖ ^ 2 := by
      gcongr
      exact (le_max_left _ _).trans hC
  · have hAB : 0 ≤ A + B := add_nonneg A.coe_nonneg ((norm_nonneg _).trans (hB x hx))
    calc ‖f y - f x - fderiv ℝ f x (y - x)‖
    _ ≤ A * ‖y - x‖ + B * ‖y - x‖ := norm_sub_le_of_le (hA.norm_sub_le hy hx)
      ((fderiv ℝ f x).le_of_opNorm_le (hB x hx) _)
    _ = (A + B) / δ * (δ * ‖y - x‖) := by field
    _ ≤ (A + B) / δ * ‖y - x‖ ^ 2 := by
      rw [pow_two]
      gcongr
    _ ≤ C * ‖y - x‖ ^ 2 := by
      gcongr
      exact (le_max_right _ _).trans hC

end IsCompact
