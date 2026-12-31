/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.Regret
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Deterministic non-convex cycle reduction

This file formalizes an online-to-non-convex conversion. The forward
increments `x (t + 1) - x t` are interpreted as the plays of an online
learner, and the vectors `y t` are arbitrary feedback vectors. A regret
bound against comparators `u` in the radius-`D` ball, `‖u‖ ≤ D`, bounds
the size of the average feedback up to the decrease of the objective
and the linearization error. The deterministic step is from
[Ora, Theorem 16.17] and [CMO23].

## Main statements

- `mul_norm_sum_le_of_regret_le`: Assume `0 ≤ D` and, for every
  comparator `u` with `‖u‖ ≤ D`, regret for the linear losses
  against `u` is at most `B`. For arbitrary plays, `D` times the
  norm of the feedback sum is at most `B` minus the cumulative
  linearized loss.

- `mul_norm_sum_le_add_sub_add_sum_of_regret_le`: Assume `0 ≤ D` and regret at most `B` for the
  forward increments against all comparators of norm at most `D`. Then `D` times the norm of
  the feedback sum is at most `B` plus the objective decrease plus the summed linearization
  residual.
- `norm_average_le_div_of_regret_le`: Assume `0 < D` and the same regret bound. The norm of
  the average feedback is at most that objective bound divided by `D * n`, including the
  empty cycle.

## References

- [Ora] F. Orabona, *Online learning: a modern introduction using convex
  optimization*, arXiv:1912.13213v10.
- [CMO23] A. Cutkosky, H. Mehta and F. Orabona, *Optimal stochastic
  non-smooth non-convex optimization through online-to-non-convex
  conversion*, ICML 2023.
-/

public section

namespace LMLExplore.OnlineLearning

open Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cycle comparator inequality for linear feedback losses.

Assumptions: `0 ≤ D`, and for every comparator `u` with `‖u‖ ≤ D`, the
regret of the linear losses `t ↦ ⟪y t, ·⟫_ℝ` against `u` over `n` rounds
is at most `B`. Conclusion: `D * ‖∑ t ∈ range n, y t‖` is at most `B`
minus the cumulative linearized change `∑ t, ⟪y t, x t⟫_ℝ`. -/
theorem mul_norm_sum_le_of_regret_le {D B : ℝ} {n : ℕ} {x y : ℕ → E}
    (hD : 0 ≤ D)
    (hreg : ∀ u : E, ‖u‖ ≤ D →
      regret (fun t z => ⟪y t, z⟫_ℝ) x u n ≤ B) :
    D * ‖∑ t ∈ range n, y t‖ ≤ B - ∑ t ∈ range n, ⟪y t, x t⟫_ℝ := by
  by_cases hS : ∑ t ∈ range n, y t = 0
  · have h0 := hreg 0 (by simp [hD])
    rw [regret_eq_sum_sub_sum] at h0
    simp only [inner_zero_right, Finset.sum_const_zero, sub_zero] at h0
    simp only [hS, norm_zero, mul_zero]
    linarith
  · set S : E := ∑ t ∈ range n, y t with hSdef
    set u : E := -(D / ‖S‖) • S with hudef
    have hnormS : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr hS
    have hu : ‖u‖ ≤ D := by
      have hnormu : ‖u‖ = D := by
        rw [hudef, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (div_nonneg hD (norm_nonneg S)),
          div_mul_cancel₀ _ hnormS]
      rw [hnormu]
    have hregu := hreg u hu
    have hexpand : regret (fun t z => ⟪y t, z⟫_ℝ) x u n
        = ∑ t ∈ range n, ⟪y t, x t⟫_ℝ - ⟪S, u⟫_ℝ := by
      rw [regret_eq_sum_sub_sum, ← sum_inner]
    have hinner : ⟪S, u⟫_ℝ = -D * ‖S‖ := by
      have h1 : ⟪S, -(D / ‖S‖) • S⟫_ℝ = -(D / ‖S‖) * ‖S‖ ^ 2 := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hudef, h1]
      field_simp
    rw [hexpand, hinner] at hregu
    linarith

/-- Objective version of the cycle comparator inequality.

Assumptions: `0 ≤ D`, and for every comparator `u` with `‖u‖ ≤ D`, the
regret of the linear feedback losses against `u` over the forward
increments `x (t + 1) - x t` is at most `B`. Conclusion: `D` times the
norm of the feedback sum is at most `B` plus the decrease
`f (x 0) - f (x n)` of the objective `f` over the cycle, plus the explicit
residual `∑ t, ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ)`
between objective increments and their linearizations. -/
theorem mul_norm_sum_le_add_sub_add_sum_of_regret_le {D B : ℝ} {n : ℕ}
    {x y : ℕ → E} {f : E → ℝ} (hD : 0 ≤ D)
    (hreg : ∀ u : E, ‖u‖ ≤ D →
      regret (fun t z => ⟪y t, z⟫_ℝ) (fun t => x (t + 1) - x t) u n ≤ B) :
    D * ‖∑ t ∈ range n, y t‖ ≤ B + (f (x 0) - f (x n))
      + ∑ t ∈ range n,
          ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ) := by
  have h := mul_norm_sum_le_of_regret_le hD hreg
  have hlin : ∑ t ∈ range n, ⟪y t, x (t + 1) - x t⟫_ℝ
      = (f (x n) - f (x 0))
        - ∑ t ∈ range n,
            ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun t => f (x t)) n]
    ring
  linarith

/-- Cycle specialization bounding the norm of the average feedback.

Assumptions: `0 < D`, and for every comparator `u` with `‖u‖ ≤ D`, the
regret of the linear feedback losses against `u` over the forward
increments `x (t + 1) - x t` is at most `B`. Conclusion: the norm of the
average feedback `(1 / n) • ∑ t ∈ range n, y t` is at most
`(B + (f (x 0) - f (x n)) + residual) / (D * n)`, where the residual is
the explicit forward linearization residual from
`mul_norm_sum_le_add_sub_add_sum_of_regret_le`. -/
theorem norm_average_le_div_of_regret_le {D B : ℝ} {n : ℕ} {x y : ℕ → E}
    {f : E → ℝ} (hD : 0 < D)
    (hreg : ∀ u : E, ‖u‖ ≤ D →
      regret (fun t z => ⟪y t, z⟫_ℝ) (fun t => x (t + 1) - x t) u n ≤ B) :
    ‖(1 / n : ℝ) • ∑ t ∈ range n, y t‖ ≤
      (B + (f (x 0) - f (x n))
        + ∑ t ∈ range n,
            ((f (x (t + 1)) - f (x t)) - ⟪y t, x (t + 1) - x t⟫_ℝ)) / (D * n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hbound := mul_norm_sum_le_add_sub_add_sum_of_regret_le
      (f := f) hD.le hreg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / n)]
    have hDn : (0:ℝ) < D * n := by positivity
    rw [le_div_iff₀ hDn]
    have hcast : ((n : ℝ)) ≠ 0 := by positivity
    field_simp
    linarith

end LMLExplore.OnlineLearning
