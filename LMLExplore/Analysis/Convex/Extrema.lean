/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-order optimality for convex functions

A function `f` convex on a convex set `s`, with derivative `f'` within `s` at `x ∈ s`, attains its
minimum over `s` at `x` if and only if `f' (y - x) ≥ 0` for every `y ∈ s` [LS, (26.2)]: the
derivative is a subgradient by convexity, and it is nonnegative along the directions of the
segments `[x, y] ⊆ s` at a minimum. This is how minimizers over a constraint set are recognized in
the analysis of Legendre functions, of Bregman projections and of follow the regularized leader.
At an interior point `x` of `s`, the condition is `f' = 0`.

## Main statements

* `ConvexOn.isMinOn_iff_forall_apply_sub_nonneg`: for `f` convex on `s` with derivative `f'`
  within `s` at `x ∈ s`, `x` minimizes `f` over `s` iff `0 ≤ f' (y - x)` for all `y ∈ s`.
* `ConvexOn.isMinOn_iff_eq_zero`: for `f` convex on a neighbourhood `s` of `x` with derivative `f'`
  at `x`, `x` minimizes `f` over `s` iff `f' = 0`.
* `ConvexOn.isMinOn_clm_add_iff_eq_neg`: for the same `f` and a continuous linear form `ℓ`, `x`
  minimizes `ℓ + f` over `s` iff `f' = -ℓ`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Section 26.5.
-/

public section

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f : E → ℝ}
  {f' : E →L[ℝ] ℝ} {x : E}

/-- **First-order optimality for convex functions** [LS, (26.2)]. If `f` is convex on `s` and has
derivative `f'` within `s` at `x ∈ s`, then `x` minimizes `f` over `s` if and only if
`0 ≤ f' (y - x)` for every `y ∈ s`. -/
theorem ConvexOn.isMinOn_iff_forall_apply_sub_nonneg (hf : ConvexOn ℝ s f) (hx : x ∈ s)
    (hf' : HasFDerivWithinAt f f' s x) :
    IsMinOn f s x ↔ ∀ y ∈ s, 0 ≤ f' (y - x) := by
  refine ⟨fun h y hy ↦ h.isLocalMinOn.hasFDerivWithinAt_nonneg hf'
    (sub_mem_posTangentConeAt_of_segment_subset (hf.1.segment_subset hx hy)),
    fun h ↦ isMinOn_iff.2 fun y hy ↦ ?_⟩
  have := (hasSubgradientWithinAt_iff_le.1 (hf'.hasSubgradientWithinAt hf hx)) y hy
  linarith [h y hy]

/-- **First-order optimality for convex functions at an interior point.** If `f` is convex on a
neighbourhood `s` of `x` and has derivative `f'` at `x`, then `x` minimizes `f` over `s` if and only
if `f' = 0`. -/
theorem ConvexOn.isMinOn_iff_eq_zero (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x)
    (hf' : HasFDerivAt f f' x) : IsMinOn f s x ↔ f' = 0 := by
  refine ⟨fun h ↦ (h.isLocalMin hs).hasFDerivAt_eq_zero hf', ?_⟩
  rintro rfl
  exact hasSubgradientWithinAt_zero_iff_isMinOn.1
    (hf'.hasSubgradientWithinAt hf (mem_of_mem_nhds hs))

/-- **First-order optimality at an interior point for a linear perturbation of a convex function.**
If `f` is convex on a neighbourhood `s` of `x` and has derivative `f'` at `x`, and `ℓ` is a
continuous linear form, then `x` minimizes `ℓ + f` over `s` if and only if `f' = -ℓ`. -/
theorem ConvexOn.isMinOn_clm_add_iff_eq_neg (hf : ConvexOn ℝ s f) (hs : s ∈ 𝓝 x)
    (hf' : HasFDerivAt f f' x) (ℓ : E →L[ℝ] ℝ) :
    IsMinOn (fun y ↦ ℓ y + f y) s x ↔ f' = -ℓ := by
  have h_conv : ConvexOn ℝ s fun y ↦ ℓ y + f y := (ℓ.toLinearMap.convexOn hf.1).add hf
  rw [h_conv.isMinOn_iff_eq_zero hs (ℓ.hasFDerivAt.add hf'), add_comm, add_eq_zero_iff_eq_neg]
