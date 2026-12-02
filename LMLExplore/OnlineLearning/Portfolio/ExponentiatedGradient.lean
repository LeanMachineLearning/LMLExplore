/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.ExponentialWeights
public import LMLExplore.OnlineLearning.Portfolio.Basic

/-!
# Exponentiated gradient for portfolio selection

Portfolio selection is online convex optimization on the simplex with the losses
`y ↦ -log (w t ⬝ᵥ y)`, whose gradient at the play `x t` is the vector
`g t = fun a ↦ -(w t a / (w t ⬝ᵥ x t))` [Ora, Section 10.2]. Exponentiated gradient plays the
exponential weights `x t = softmax (-(η t • ∑ s < t, g s))` of these gradients; with a constant
learning rate this is the trajectory of mirror descent with the negative entropy from the uniform
portfolio (`LMLExplore.OnlineLearning.eq_softmax_of_isMirrorDescentStep_negEntropy`).

The gradients are unbounded in general. If the market vectors have positive coordinates whose
ratios are at most `r`, that is `w t a ≤ r * w t b` for all stocks `a` and `b`, then every
coordinate of `g t` lies in `[-r, 0]`. The concavity of the logarithm bounds the regret of round
`t` by the linear regret `⟨x t - u, g t⟩`, and the regret bound of exponential weights with local
norms gives, for nonincreasing learning rates,
`log W(u) - log W ≤ log k / η (n - 1) + ∑ t < n, η t * r ^ 2 / 2`
against every constantly rebalanced portfolio `u`, with `k` the number of stocks
(`log_portfolioWealth_sub_log_portfolioWealth_le_of_antitone`). With the constant learning rate
`√(2 log k / n) / r`, the regret is at most `r √(2 n log k)` [Ora, (10.2)], where [Ora] takes
market vectors with coordinates in `[c, C]`, so with ratios at most `r = C / c`. The bound is
sublinear in `n` only under the bound on the ratios, so it does not show that exponentiated
gradient is universal.

## Main statements

* `log_portfolioWealth_sub_log_portfolioWealth_le_of_antitone`: the regret of exponentiated
  gradient with nonincreasing learning rates.
* `log_portfolioWealth_sub_log_portfolioWealth_le_sqrt`: [Ora, (10.2)] the regret with the tuned
  constant learning rate.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset Real

namespace LMLExplore.OnlineLearning

variable {α : Type*} [Fintype α] {w x : ℕ → α → ℝ} {n : ℕ} {η : ℕ → ℝ} {r : ℝ}

/-- **The regret of a round of portfolio selection is at most the linear regret** of the gradient
of the loss: for a market vector `v` with positive coordinates and portfolios `x` and `u` in the
simplex, `log (v ⬝ᵥ u) - log (v ⬝ᵥ x)` is at most `⟨x - u, g⟩` for the gradient
`g = fun a ↦ -(v a / (v ⬝ᵥ x))` of `y ↦ -log (v ⬝ᵥ y)` at `x`, shifted by any constant `c`. -/
lemma log_dotProduct_sub_log_dotProduct_le {v x u : α → ℝ} (hv : ∀ a, 0 < v a)
    (hx : x ∈ simplex α) (hu : u ∈ simplex α) (c : ℝ) :
    log (v ⬝ᵥ u) - log (v ⬝ᵥ x) ≤
      ∑ a, x a * (-(v a / (v ⬝ᵥ x)) + c) - ∑ a, u a * (-(v a / (v ⬝ᵥ x)) + c) := by
  have hpos {y : α → ℝ} (hy : y ∈ simplex α) : 0 < v ⬝ᵥ y := dotProduct_pos_of_mem_simplex hv hy
  -- the right side is `v ⬝ᵥ u / v ⬝ᵥ x - 1`
  have hsum {y : α → ℝ} (hy : y ∈ simplex α) :
      ∑ a, y a * (-(v a / (v ⬝ᵥ x)) + c) = -(v ⬝ᵥ y / v ⬝ᵥ x) + c := by
    calc ∑ a, y a * (-(v a / (v ⬝ᵥ x)) + c) = -((∑ a, v a * y a) / v ⬝ᵥ x) + c * ∑ a, y a := by
          rw [sum_div, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun a _ ↦ by ring
      _ = -(v ⬝ᵥ y / v ⬝ᵥ x) + c := by
          rw [(mem_simplex_iff.1 hy).2, mul_one]
          simp only [dotProduct]
  rw [hsum hx, hsum hu, div_self (hpos hx).ne', ← log_div (hpos hu).ne' (hpos hx).ne']
  linarith [log_le_sub_one_of_pos (div_pos (hpos hu) (hpos hx))]

/-- **The regret of exponentiated gradient for portfolio selection** [Ora, Section 10.2]: for market
vectors with positive coordinates whose ratios are at most `r` in the rounds `t < n`, and
nonincreasing learning rates `η t > 0`, the portfolios `x t = softmax (-(η t • ∑ s < t, g s))`,
with the gradients `g s = fun a ↦ -(w s a / (w s ⬝ᵥ x s))` of the losses `y ↦ -log (w s ⬝ᵥ y)` at
the plays, satisfy against every constantly rebalanced portfolio `u`
`log W(u) - log W ≤ log k / η (n - 1) + ∑ t < n, η t * r ^ 2 / 2`, where `W(u)` and `W` are the
wealths of `u` and of the plays after `n` rounds and `k` is the number of stocks. -/
theorem log_portfolioWealth_sub_log_portfolioWealth_le_of_antitone (hη : ∀ t, 0 < η t)
    (hη_anti : Antitone η) (hw : ∀ t < n, ∀ a, 0 < w t a) (hr : ∀ t < n, ∀ a b, w t a ≤ r * w t b)
    (hx : ∀ t < n, x t = softmax (-(η t • ∑ s ∈ range t, fun a ↦ -(w s a / (w s ⬝ᵥ x s)))))
    {u : α → ℝ} (hu : u ∈ simplex α) :
    log (portfolioWealth w (fun _ ↦ u) n) - log (portfolioWealth w x n) ≤
      log (Fintype.card α) / η (n - 1) + ∑ t ∈ range n, η t * r ^ 2 / 2 := by
  have := nonempty_of_mem_simplex hu
  -- the gradients `g`, shifted by `r` into `[0, r]`
  set g : ℕ → α → ℝ := fun s a ↦ -(w s a / (w s ⬝ᵥ x s)) + r
  have hxs (t : ℕ) (ht : t < n) : x t = softmax (-(η t • ∑ s ∈ range t, g s)) := by
    rw [hx t ht, ← softmax_add_const _ (-(η t * (t * r)))]
    congr 1
    funext a
    simp only [g, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  have hxS (t : ℕ) (ht : t < n) : x t ∈ simplex α := by
    rw [hxs t ht]
    exact softmax_mem_simplex _
  have hpos (t : ℕ) (ht : t < n) {y : α → ℝ} (hy : y ∈ simplex α) : 0 < w t ⬝ᵥ y :=
    dotProduct_pos_of_mem_simplex (hw t ht) hy
  have hg (t : ℕ) (ht : t < n) (a : α) : 0 ≤ g t a ∧ g t a ≤ r := by
    have hle : w t a ≤ r * (w t ⬝ᵥ x t) :=
      calc w t a = ∑ b, w t a * x t b := by
            rw [← mul_sum, (mem_simplex_iff.1 (hxS t ht)).2, mul_one]
        _ ≤ ∑ b, r * w t b * x t b := sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_right (hr t ht a b) ((simplex_subset_Icc (hxS t ht)).1 b)
        _ = r * (w t ⬝ᵥ x t) := by simp only [dotProduct, mul_sum, mul_assoc]
    have := div_le_iff₀ (hpos t ht (hxS t ht)) |>.2 hle
    have := div_nonneg (hw t ht a).le (hpos t ht (hxS t ht)).le
    constructor <;> simp only [g] <;> linarith
  -- the regret bound of exponential weights for the shifted gradients
  have h := softmax_regret_le_of_antitone hη hη_anti (fun t ht a ↦ (hg t ht a).1) hu
  have hsm (t : ℕ) (ht : t ∈ range n) : softmax (-(η t • ∑ s ∈ range t, g s)) = x t :=
    (hxs t (mem_range.1 ht)).symm
  have hlin : ∑ t ∈ range n, (∑ b, softmax (-(η t • ∑ s ∈ range t, g s)) b * g t b -
      ∑ b, u b * g t b) = ∑ t ∈ range n, (∑ b, x t b * g t b - ∑ b, u b * g t b) :=
    sum_congr rfl fun t ht ↦ by rw [hsm t ht]
  have hstab : ∑ t ∈ range n, η t / 2 * ∑ b, softmax (-(η t • ∑ s ∈ range t, g s)) b * g t b ^ 2 =
      ∑ t ∈ range n, η t / 2 * ∑ b, x t b * g t b ^ 2 :=
    sum_congr rfl fun t ht ↦ by rw [hsm t ht]
  rw [hlin, hstab] at h
  refine le_trans ?_ (h.trans (add_le_add le_rfl (sum_le_sum fun t ht ↦ ?_)))
  · -- each round of the regret is at most the linear regret
    have hW {y : ℕ → α → ℝ} (hy : ∀ t < n, y t ∈ simplex α) : portfolioWealth w y n ≠ 0 := by
      rw [portfolioWealth_def]
      exact prod_ne_zero_iff.2 fun t ht ↦ (hpos t (mem_range.1 ht) (hy t (mem_range.1 ht))).ne'
    rw [log_portfolioWealth (hW fun _ _ ↦ hu), log_portfolioWealth (hW hxS), ← sum_sub_distrib]
    exact sum_le_sum fun t ht ↦ log_dotProduct_sub_log_dotProduct_le (hw t (mem_range.1 ht))
      (hxS t (mem_range.1 ht)) hu r
  · -- the local norms are at most `r ^ 2`
    have hxt := hxS t (mem_range.1 ht)
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hη t).le zero_le_two)
    calc ∑ b, x t b * g t b ^ 2 ≤ ∑ b, x t b * r ^ 2 := sum_le_sum fun b _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg t (mem_range.1 ht) b).1
            (hg t (mem_range.1 ht) b).2 2) ((simplex_subset_Icc hxt).1 b)
      _ = r ^ 2 := by rw [← sum_mul, (mem_simplex_iff.1 hxt).2, one_mul]

/-- **The regret of exponentiated gradient for portfolio selection with a tuned learning rate**
[Ora, (10.2)]: for at least two stocks, a horizon `n > 0` and market vectors with positive
coordinates whose ratios are at most `r` in the rounds `t < n`, the portfolios
`x t = softmax (-(η • ∑ s < t, g s))` with the gradients `g s = fun a ↦ -(w s a / (w s ⬝ᵥ x s))`
and the learning rate `η = √(2 log k / n) / r` satisfy `log W(u) - log W ≤ r √(2 n log k)` against
every constantly rebalanced portfolio `u`, where `k` is the number of stocks. -/
theorem log_portfolioWealth_sub_log_portfolioWealth_le_sqrt (hk : 1 < Fintype.card α)
    (hn : 0 < n) (hw : ∀ t < n, ∀ a, 0 < w t a)
    (hr : ∀ t < n, ∀ a b, w t a ≤ r * w t b)
    (hx : ∀ t < n, x t = softmax (-((√(2 * log (Fintype.card α) / n) / r) •
      ∑ s ∈ range t, fun a ↦ -(w s a / (w s ⬝ᵥ x s)))))
    {u : α → ℝ} (hu : u ∈ simplex α) :
    log (portfolioWealth w (fun _ ↦ u) n) - log (portfolioWealth w x n) ≤
      r * √(2 * n * log (Fintype.card α)) := by
  have hL : 0 < log (Fintype.card α) := log_pos (by exact_mod_cast hk)
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hr0 : 0 < r := by nlinarith [hr 0 hn a a, hw 0 hn a]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(2 * log (Fintype.card α) / n) := sqrt_pos.2 (by positivity)
  have h := log_portfolioWealth_sub_log_portfolioWealth_le_of_antitone
    (η := fun _ ↦ √(2 * log (Fintype.card α) / n) / r) (fun _ ↦ div_pos hs hr0) antitone_const hw
    hr hx hu
  refine h.trans (le_of_eq ?_)
  -- with `s = √(2 log k / n)`: `n s ^ 2 = 2 log k` and `s √(2 n log k) = 2 log k`
  generalize hsdef : √(2 * log (Fintype.card α) / n) = s at hs h ⊢
  have hsq : n * s ^ 2 = 2 * log (Fintype.card α) := by
    rw [← hsdef, sq_sqrt (by positivity)]
    field_simp
  have hprod : √(2 * n * log (Fintype.card α)) = 2 * log (Fintype.card α) / s := by
    rw [eq_div_iff hs.ne', ← hsdef, ← sqrt_mul (by positivity),
      show 2 * n * log (Fintype.card α) * (2 * log (Fintype.card α) / n) =
        (2 * log (Fintype.card α)) ^ 2 by field_simp, sqrt_sq (by positivity)]
  rw [hprod]
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp
  linear_combination hsq

end LMLExplore.OnlineLearning
