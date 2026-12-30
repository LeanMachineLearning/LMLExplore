/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.Regret
public import LMLExplore.OnlineLearning.SubgradientDescent
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Deterministic non-convex cycle reduction

This file formalizes the deterministic cycle inequality used in OnlineLearning 16.3,
[Ora, Theorem 16.17]. The comparator theorem assumes a regret bound only against
comparators `u` in the radius-`D` ball, `‖u‖ ≤ D`; it imposes no separate radius
assumption on the iterates or their increments. The bound is obtained by comparing
with the negative normalized sum of the feedback vectors, treating a zero sum
separately, and bounds `D` times the norm of the feedback sum by the cycle regret
plus the negative cumulative linearized change. The objective version uses forward
increments `x (t + 1) - x t` throughout and restates the bound as `B` plus the
decrease `f (x 0) - f (x n)` of an arbitrary real objective `f` over the cycle plus
the explicit residual between objective increments and their linearizations. The
stochastic gradient argument, stationarity measure, and optimized rate are separate.

-/

public section

namespace LMLExplore.OnlineLearning.Reduction.Nonconvex

open Finset
open scoped InnerProductSpace
open LMLExplore.OnlineLearning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



/-- Cycle comparator inequality for linear feedback losses.

If the regret of the linear losses `t ↦ ⟪y t, ·⟫_ℝ` against every comparator `u` with
`‖u‖ ≤ D` is at most `B`, then `D` times the norm of the feedback sum is at most `B`
minus the cumulative linearized change `∑ t, ⟪y t, x t⟫_ℝ`. The zero feedback sum is
treated separately. -/
theorem norm_sum_mul_le_of_regret_le {D B : ℝ} {n : ℕ} {x y : ℕ → E} (hD : 0 ≤ D)
    (hreg : ∀ u : E, ‖u‖ ≤ D →
      regret (fun t z => ⟪y t, z⟫_ℝ) x u n ≤ B) :
    D * ‖∑ t ∈ range n, y t‖ ≤ B - ∑ t ∈ range n, ⟪y t, x t⟫_ℝ := by
  by_cases hS : ∑ t ∈ range n, y t = 0
  · have h0 := hreg 0 (by simp [hD])
    rw [regret_def] at h0
    simp only [inner_zero_right, sub_zero] at h0
    simp [hS, h0]
  · -- Step 1: choose the negative normalized feedback sum as comparator.
    set S : E := ∑ t ∈ range n, y t with hSdef
    set u : E := -(D / ‖S‖) • S with hudef
    have hnormS : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr hS
    have hu : ‖u‖ ≤ D := by
      have hnormu : ‖u‖ = D := by
        rw [hudef, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (div_nonneg hD (norm_nonneg S)),
          div_mul_cancel₀ _ hnormS]
      rw [hnormu]
    have hregu := hreg u hu
    -- Step 2: expand the regret at this comparator.
    have hexpand : regret (fun t z => ⟪y t, z⟫_ℝ) x u n
        = ∑ t ∈ range n, ⟪y t, x t⟫_ℝ - ⟪S, u⟫_ℝ := by
      have hsum : ∑ t ∈ range n, ⟪y t, u⟫_ℝ = ⟪S, u⟫_ℝ := by
        rw [hSdef, ← sum_inner]
      rw [regret_def, Finset.sum_sub_distrib, hsum]
    have hinner : ⟪S, u⟫_ℝ = -D * ‖S‖ := by
      have h1 : ⟪S, -(D / ‖S‖) • S⟫_ℝ = -(D / ‖S‖) * ‖S‖ ^ 2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hudef, h1]
      field_simp
    rw [hexpand, hinner] at hregu
    linarith

/-- Objective version of the cycle comparator inequality.

Let `z t = x (t + 1) - x t` be the forward cycle increments. If the regret of the
linear feedback losses against every comparator in the radius-`D` ball is at most
`B`, then `D` times the norm of the feedback sum is at most `B` plus the decrease
`f (x 0) - f (x n)` of the objective `f` over the cycle, plus the explicit residual
`∑ t, ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ)` between objective
increments and their linearizations. -/
theorem norm_sum_mul_le_of_regret_le_objective {D B : ℝ} {n : ℕ} {x y : ℕ → E}
    {f : E → ℝ} (hD : 0 ≤ D)
    (hreg : ∀ u : E, ‖u‖ ≤ D →
      regret (fun t z => ⟪y t, z⟫_ℝ) (fun t => x (t + 1) - x t) u n ≤ B) :
    D * ‖∑ t ∈ range n, y t‖ ≤ B + (f (x 0) - f (x n))
      + ∑ t ∈ range n,
          ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ) := by
  have h := norm_sum_mul_le_of_regret_le hD hreg
  -- Step 1: rewrite the linearized sum as the objective change minus the residual.
  have hlin : ∑ t ∈ range n, ⟪y t, x (t + 1) - x t⟫_ℝ
      = (f (x n) - f (x 0))
        - ∑ t ∈ range n,
            ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ) := by
    have hres : ∑ t ∈ range n,
            ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ)
        = ∑ t ∈ range n, (f (x (t + 1)) - f (x t))
          - ∑ t ∈ range n, ⟪y t, x (t + 1) - x t⟫_ℝ := by
      exact Finset.sum_sub_distrib _ _
    rw [hres, Finset.sum_range_sub (fun t => f (x t)) n]
    ring
  linarith

/-- Cycle specialization bounding the norm of the average feedback.

If the cycle guarantee bounds the regret of the linear feedback losses by `B`
whenever the forward increments `x (t + 1) - x t` lie in the radius-`D` ball,
and every increment with `t < n` does so, then the norm of the average feedback
`(1 / n) • ∑ t ∈ range n, y t` is at most `(B + (f (x 0) - f (x n)) + residual) / (D * n)`,
where the residual is the explicit forward linearization residual from
`norm_sum_mul_le_of_regret_le_objective`. -/
theorem norm_average_sum_le_of_cycle_guarantee {D B : ℝ} {n : ℕ} {x y : ℕ → E}
    {f : E → ℝ} (hD : 0 < D) (hn : 0 < n)
    (hguarantee : (∀ t, t < n → ‖x (t + 1) - x t‖ ≤ D) →
      ∀ u : E, ‖u‖ ≤ D →
        regret (fun t z => ⟪y t, z⟫_ℝ) (fun t => x (t + 1) - x t) u n ≤ B)
    (hincrement : ∀ t, t < n → ‖x (t + 1) - x t‖ ≤ D) :
    ‖(1 / n : ℝ) • ∑ t ∈ range n, y t‖ ≤
      (B + (f (x 0) - f (x n))
        + ∑ t ∈ range n,
            ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ)) / (D * n) := by
  have hbound := norm_sum_mul_le_of_regret_le_objective (f := f) hD.le (hguarantee hincrement)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / n)]
  have hDn : (0:ℝ) < D * n := by positivity
  rw [le_div_iff₀ hDn]
  have hcast : ((n : ℝ)) ≠ 0 := by positivity
  field_simp
  linarith

end LMLExplore.OnlineLearning.Reduction.Nonconvex
