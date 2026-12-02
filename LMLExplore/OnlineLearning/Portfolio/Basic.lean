/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Simplex
public import LMLExplore.OnlineLearning.Regret
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Topology.Algebra.Monoid

/-!
# Portfolio selection

In the game of portfolio selection [Ora, Section 10.1] with finitely many stocks `α`, the market
reveals at each round `t` a market vector `w t : α → ℝ` with nonnegative coordinates, the ratios of
the closing and opening prices of the stocks. A portfolio `x t ∈ simplex α`, chosen before `w t` is
revealed, splits the current wealth among the stocks, so the wealth is multiplied by
`w t ⬝ᵥ x t` in round `t`. From an initial wealth `1`, the wealth after `n` rounds is
`portfolioWealth w x n = ∏ t < n, w t ⬝ᵥ x t`. A constantly rebalanced portfolio `u ∈ simplex α`
plays `u` at every round, and its wealth is `portfolioWealth w (fun _ ↦ u) n`.

The regret against `u` is the logarithm `log (W(u) / W)` of the ratio of the wealth `W(u)` of `u` to
the wealth `W` of the portfolios. While both wealths are positive, it is the regret of the plays for
the losses `y ↦ -log (w t ⬝ᵥ y)` (`regret_neg_log_dotProduct`). The losses of [Ora] are `+∞` where
`w t ⬝ᵥ y = 0`, which a real-valued logarithm cannot express, so the bounds on the regret are
stated through the wealths: a bound `W(u) ≤ C * W` is the bound `log C` on the regret, and it keeps
its meaning when a wealth vanishes.

The wealth of a constantly rebalanced portfolio expands into a sum over the sequences
`j : Fin n → α` of stocks: the term of `j` is the product of the gains `w t (j t)` times
`∏ t, u (j t)`, which is the wealth of `u` on the Kelly market vectors that reward only the stock
`j t` at round `t` (`portfolioWealth_const_eq_sum`).

## Main definitions

* `LMLExplore.OnlineLearning.portfolioWealth w x n`: the wealth after `n` rounds of the portfolios
  `x` on the market vectors `w`.

## Main statements

* `dotProduct_pos_of_mem_simplex`: the gain of a portfolio on a market vector with positive
  coordinates is positive.
* `portfolioWealth_nonneg`, `portfolioWealth_le_prod_sum`: the wealth of portfolios in the simplex
  lies between `0` and `∏ t < n, ∑ a, w t a`.
* `log_portfolioWealth`, `regret_neg_log_dotProduct`: the logarithm of a positive wealth and the
  regret against a constantly rebalanced portfolio.
* `portfolioWealth_const_eq_sum`: the wealth of a constantly rebalanced portfolio as a sum over the
  sequences of stocks.
* `continuous_portfolioWealth_const`: the wealth of a constantly rebalanced portfolio is continuous
  in the portfolio.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset Real

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α] {w x : ℕ → α → ℝ} {n : ℕ}

/-- The **wealth of a sequence of portfolios** [Ora, Section 10.1]: from an initial wealth `1`, the
wealth after `n` rounds of the portfolios `x t` on the market vectors `w t` is
`∏ t < n, w t ⬝ᵥ x t`. The wealth of a constantly rebalanced portfolio `u` is
`portfolioWealth w (fun _ ↦ u) n`. -/
noncomputable def portfolioWealth (w x : ℕ → α → ℝ) (n : ℕ) : ℝ :=
  ∏ t ∈ range n, w t ⬝ᵥ x t

lemma portfolioWealth_def (w x : ℕ → α → ℝ) (n : ℕ) :
    portfolioWealth w x n = ∏ t ∈ range n, w t ⬝ᵥ x t := (rfl)

@[simp]
lemma portfolioWealth_zero (w x : ℕ → α → ℝ) : portfolioWealth w x 0 = 1 := by
  simp [portfolioWealth_def]

@[simp]
lemma portfolioWealth_succ (w x : ℕ → α → ℝ) (n : ℕ) :
    portfolioWealth w x (n + 1) = portfolioWealth w x n * (w n ⬝ᵥ x n) := by
  simp [portfolioWealth_def, prod_range_succ]

/-- The wealth after `n` rounds depends only on the market vectors and the portfolios of the rounds
`t < n`. -/
lemma portfolioWealth_congr {w' x' : ℕ → α → ℝ} (hw : ∀ t < n, w t = w' t)
    (hx : ∀ t < n, x t = x' t) : portfolioWealth w x n = portfolioWealth w' x' n := by
  simp_rw [portfolioWealth_def]
  exact prod_congr rfl fun t ht ↦ by rw [hw t (mem_range.1 ht), hx t (mem_range.1 ht)]

/-- The wealth of portfolios with nonnegative coordinates on market vectors with nonnegative
coordinates is nonnegative. -/
lemma portfolioWealth_nonneg (hw : ∀ t < n, 0 ≤ w t) (hx : ∀ t < n, 0 ≤ x t) :
    0 ≤ portfolioWealth w x n :=
  prod_nonneg fun t ht ↦ dotProduct_nonneg_of_nonneg (hw t (mem_range.1 ht)) (hx t (mem_range.1 ht))

/-- The gain `v ⬝ᵥ y` of a portfolio `y` in the simplex on a market vector `v` with positive
coordinates is positive. -/
lemma dotProduct_pos_of_mem_simplex {v y : α → ℝ} (hv : ∀ a, 0 < v a) (hy : y ∈ simplex α) :
    0 < v ⬝ᵥ y := by
  rw [dotProduct_comm, dotProduct]
  exact sum_mul_pos_of_mem_simplex hy hv

/-- The wealth of portfolios in the simplex on market vectors with nonnegative coordinates is at
most `∏ t < n, ∑ a, w t a`, the wealth of the investor who would put everything on the best stock
of each round. -/
lemma portfolioWealth_le_prod_sum (hw : ∀ t < n, 0 ≤ w t) (hx : ∀ t < n, x t ∈ simplex α) :
    portfolioWealth w x n ≤ ∏ t ∈ range n, ∑ a, w t a := by
  refine prod_le_prod₀ (fun t ht ↦ dotProduct_nonneg_of_nonneg (hw t (mem_range.1 ht))
    (simplex_subset_nonneg (hx t (mem_range.1 ht)))) fun t ht ↦ ?_
  have hxt := hx t (mem_range.1 ht)
  calc w t ⬝ᵥ x t ≤ w t ⬝ᵥ 1 := dotProduct_le_dotProduct_of_nonneg_left
          (fun a ↦ (simplex_subset_Icc hxt).2 a) (hw t (mem_range.1 ht))
    _ = ∑ a, w t a := by simp [dotProduct_one]

/-- The logarithm of a nonzero wealth is the sum of the logarithms of the gains of the rounds. -/
lemma log_portfolioWealth (h : portfolioWealth w x n ≠ 0) :
    log (portfolioWealth w x n) = ∑ t ∈ range n, log (w t ⬝ᵥ x t) := by
  rw [portfolioWealth_def] at h ⊢
  exact log_prod fun t ht ↦ prod_ne_zero_iff.1 h t ht

/-- **The regret of portfolio selection** [Ora, (10.1)]: while the wealths of the portfolios `x` and
of the constantly rebalanced portfolio `u` are nonzero, the regret of `x` against `u` for the losses
`y ↦ -log (w t ⬝ᵥ y)` is the logarithm of the ratio of the two wealths. -/
lemma regret_neg_log_dotProduct {u : α → ℝ} (hu : portfolioWealth w (fun _ ↦ u) n ≠ 0)
    (hx : portfolioWealth w x n ≠ 0) :
    regret (fun t y ↦ -log (w t ⬝ᵥ y)) x u n =
      log (portfolioWealth w (fun _ ↦ u) n) - log (portfolioWealth w x n) := by
  rw [regret_eq_sum_sub_sum, log_portfolioWealth hu, log_portfolioWealth hx, sum_neg_distrib,
    sum_neg_distrib]
  ring

/-- **The wealth of a constantly rebalanced portfolio as a sum over the sequences of stocks**
[Ora, proof of Lemma 10.6]: the wealth of `u` after `n` rounds is the sum over the sequences
`j : Fin n → α` of the product of the gains `w t (j t)` times `∏ t, u (j t)`. -/
lemma portfolioWealth_const_eq_sum (w : ℕ → α → ℝ) (u : α → ℝ) (n : ℕ) :
    portfolioWealth w (fun _ ↦ u) n =
      ∑ j : Fin n → α, (∏ t : Fin n, w t (j t)) * ∏ t, u (j t) := by
  rw [portfolioWealth_def, ← Fin.prod_univ_eq_prod_range (fun t ↦ w t ⬝ᵥ u)]
  simp_rw [dotProduct, Fintype.prod_sum, ← prod_mul_distrib]

/-- The wealth of a constantly rebalanced portfolio is continuous in the portfolio. -/
lemma continuous_portfolioWealth_const (w : ℕ → α → ℝ) (n : ℕ) :
    Continuous fun u : α → ℝ ↦ portfolioWealth w (fun _ ↦ u) n := by
  simp_rw [portfolioWealth_def, dotProduct]
  fun_prop

end LMLExplore.OnlineLearning
