/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Statlib.ForMathlib.EReal

/-!
# Concavity along the coercion `ℝ≥0∞ → EReal`

Utilities of e-values are concave functions `ℝ≥0∞ → EReal` over the scalars `ℝ≥0`, which act on
`EReal` through Statlib's `SMul ℝ≥0 EReal`. The coercion `ℝ≥0∞ → EReal` is monotone, additive
and commutes with this action, so it preserves concavity.

## Main statements

* `ConcaveOn.coe_ereal_ennreal`: if `f : E → ℝ≥0∞` is concave on `s` over `ℝ≥0`, then so is
  `fun x ↦ (f x : EReal)`.
-/

public section

open scoped ENNReal NNReal

/-- If `f : E → ℝ≥0∞` is concave on `s` over `ℝ≥0`, then so is its coercion to `EReal`. -/
theorem ConcaveOn.coe_ereal_ennreal {E : Type*} [AddCommMonoid E] [SMul ℝ≥0 E] {s : Set E}
    {f : E → ℝ≥0∞} (hf : ConcaveOn ℝ≥0 s f) : ConcaveOn ℝ≥0 s fun x ↦ (f x : EReal) := by
  -- `a : ℝ≥0` acts on `EReal` by multiplication by `a`, which is also the coercion of `a : ℝ≥0∞`.
  have hsmul (a : ℝ≥0) (z : ℝ≥0∞) : a • (z : EReal) = ((a • z : ℝ≥0∞) : EReal) := by
    rw [EReal.smul_nnreal_eq_mul, ← EReal.coe_nnreal_eq_coe_real, ← EReal.coe_ennreal_mul,
      ENNReal.smul_def, smul_eq_mul]
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [hsmul, hsmul, ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact hf.2 hx hy ha hb hab
