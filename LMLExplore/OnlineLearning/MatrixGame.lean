/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Optimization.MatrixGame
public import LMLExplore.OnlineLearning.NoRegretDynamics
public import LMLExplore.OnlineLearning.Simplex

/-!
# Solving matrix games with exponential weights

In the matrix game of a payoff matrix `A : Matrix α β ℝ` (`LMLExplore.Optimization.MatrixGame`),
let both players run exponential weights against each other: at round `t`, the row player
(minimizing) plays `xs t = softmax (-(ηx t • ∑ s < t, A *ᵥ ys s))`, from its past loss vectors
`A *ᵥ ys s`, and the column player (maximizing) plays `ys t = softmax (ηy t • ∑ s < t, xs s ᵥ* A)`,
from its past payoff vectors `xs s ᵥ* A`. The plays are specified by these equations at the rounds
`t < n`, which determine them by recursion on `t`. For bounded payoffs and positive nonincreasing
rates, the duality gap of the averages of the plays after `n` rounds is bounded in terms of the
rates; for payoffs in `[-1, 1]` and rates of order `1 / √n` tuned to the horizon, it is of order
`1 / √n` [Ora, Section 15.3]. For `n > 0` the averages lie in the simplices, so that by
`LMLExplore.isApproxSaddlePointOn_of_dualityGap_le` they form an `ε`-Nash equilibrium of the game,
for `ε` the bound on the gap.

## Main statements

* `dualityGap_simplex_le_of_regret_le`: for plays in the simplices, the duality gap of the average
  plays is at most the sum of bounds on the regrets of the two players against all mixed
  strategies, divided by `n`. This is the case of matrix games of
  `LMLExplore.OnlineLearning.dualityGap_le_of_regret_le`, with no condition on `n`.
* `dualityGap_simplex_le_of_softmax_of_antitone`: for payoffs in `[m, M]` and positive
  nonincreasing learning rates `ηx` and `ηy`, the duality gap of the average plays of exponential
  weights is at most `(log k_α / ηx (n - 1) + log k_β / ηy (n - 1) + c) / n`, with
  `c = ∑ t < n, (ηx t + ηy t) * (M - m) ^ 2 / 8` and `k_α` and `k_β` the numbers of pure
  strategies. This is an anytime bound: the rates need not
  depend on `n`.
* `dualityGap_simplex_le_of_softmax_sqrt` [Ora, Section 15.3]: for payoffs in `[-1, 1]` and the
  rates `√(2 log k_α / n)` and `√(2 log k_β / n)` tuned to the horizon, the duality gap is at most
  `(√(2 log k_α) + √(2 log k_β)) / √n`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset Matrix Real
open TauCeti (softmax)

namespace LMLExplore.OnlineLearning

variable {α β : Type*} [Fintype α] [Fintype β] {A : Matrix α β ℝ} {xs : ℕ → α → ℝ}
  {ys : ℕ → β → ℝ} {n : ℕ}

/-- **No-regret dynamics in a matrix game** [Ora, Theorem 15.12]. Let the row player play
`xs t ∈ simplex α` and the column player `ys t ∈ simplex β` at the rounds `t < n`. If the regret
`∑ t < n, (xs t ⬝ᵥ A *ᵥ ys t - x ⬝ᵥ A *ᵥ ys t)` of the row player is at most `Rx` against every
`x ∈ simplex α`, and the regret `∑ t < n, (xs t ⬝ᵥ A *ᵥ y - xs t ⬝ᵥ A *ᵥ ys t)` of the column
player is at most `Ry` against every `y ∈ simplex β`, then the average plays have duality gap at
most `(Rx + Ry) / n`. -/
theorem dualityGap_simplex_le_of_regret_le (hxs : ∀ t < n, xs t ∈ simplex α)
    (hys : ∀ t < n, ys t ∈ simplex β) {Rx Ry : ℝ}
    (hRx : ∀ x ∈ simplex α,
      ∑ t ∈ range n, (xs t ⬝ᵥ A *ᵥ ys t - x ⬝ᵥ A *ᵥ ys t) ≤ Rx)
    (hRy : ∀ y ∈ simplex β,
      ∑ t ∈ range n, (xs t ⬝ᵥ A *ᵥ y - xs t ⬝ᵥ A *ᵥ ys t) ≤ Ry) :
    dualityGap (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y)
        ((n : ℝ)⁻¹ • ∑ t ∈ range n, xs t) ((n : ℝ)⁻¹ • ∑ t ∈ range n, ys t) ≤
      ((Rx + Ry) / n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- With no rounds, both averages are `0`, at which the payoff vanishes.
    exact dualityGap_le_coe_iff.2 fun x _ y _ ↦ by simp
  refine dualityGap_le_of_regret_le (f := fun x y ↦ x ⬝ᵥ A *ᵥ y)
    (fun y _ ↦ A.convexOn_dotProduct_mulVec (convex_simplex α) y)
    (fun x _ ↦ A.concaveOn_dotProduct_mulVec (convex_simplex β) x) hxs hys hn (fun x hx ↦ ?_)
    fun y hy ↦ ?_
  · rw [regret_def]
    exact hRx x hx
  · rw [regret_def]
    exact (le_of_eq (sum_congr rfl fun t _ ↦ by ring)).trans (hRy y hy)

/-- The plays of exponential weights for both players of a matrix game: the duality gap of the
average plays is at most `(Rx + Ry) / n` for bounds `Rx` and `Ry` on the regrets of exponential
weights on the loss vectors `A *ᵥ ys t` of the row player and `-(xs t ᵥ* A)` of the column player,
in the form of `LMLExplore.OnlineLearning.softmax_regret_le_of_antitone_of_sub_le`, given that the
plays of the opponent lie in its simplex. -/
private lemma dualityGap_simplex_le_of_softmax (ηx ηy : ℕ → ℝ)
    (hxs : ∀ t < n, xs t = softmax (-(ηx t • ∑ s ∈ range t, A *ᵥ ys s)))
    (hys : ∀ t < n, ys t = softmax (ηy t • ∑ s ∈ range t, xs s ᵥ* A)) {Rx Ry : ℝ}
    (hRx : (∀ t < n, ys t ∈ simplex β) → ∀ x ∈ simplex α, ∑ t ∈ range n,
      (∑ a, softmax (-(ηx t • ∑ s ∈ range t, A *ᵥ ys s)) a * (A *ᵥ ys t) a -
        ∑ a, x a * (A *ᵥ ys t) a) ≤ Rx)
    (hRy : (∀ t < n, xs t ∈ simplex α) → ∀ y ∈ simplex β, ∑ t ∈ range n,
      (∑ b, softmax (-(ηy t • ∑ s ∈ range t, -(xs s ᵥ* A))) b * -(xs t ᵥ* A) b -
        ∑ b, y b * -(xs t ᵥ* A) b) ≤ Ry) :
    dualityGap (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y)
        ((n : ℝ)⁻¹ • ∑ t ∈ range n, xs t) ((n : ℝ)⁻¹ • ∑ t ∈ range n, ys t) ≤
      ((Rx + Ry) / n : ℝ) := by
  -- Without pure strategies for one of the players, the gap is `⊥`.
  rcases isEmpty_or_nonempty α with hα | hα
  · exact (A.dualityGap_simplex_le_coe_iff).2 fun a ↦ isEmptyElim a
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact (A.dualityGap_simplex_le_coe_iff).2 fun _ b ↦ isEmptyElim b
  -- The column player plays exponential weights on the losses `-(xs s ᵥ* A)`.
  have hys_neg (t : ℕ) (ht : t < n) :
      ys t = softmax (-(ηy t • ∑ s ∈ range t, -(xs s ᵥ* A))) := by
    rw [hys t ht, sum_neg_distrib, smul_neg, neg_neg]
  have hxs_mem (t : ℕ) (ht : t < n) : xs t ∈ simplex α := hxs t ht ▸ softmax_mem_simplex _
  have hys_mem (t : ℕ) (ht : t < n) : ys t ∈ simplex β := hys t ht ▸ softmax_mem_simplex _
  refine dualityGap_simplex_le_of_regret_le hxs_mem hys_mem
    (fun x hx ↦ le_of_eq_of_le (sum_congr rfl fun t ht ↦ ?_) (hRx hys_mem x hx))
    fun y hy ↦ le_of_eq_of_le (sum_congr rfl fun t ht ↦ ?_) (hRy hxs_mem y hy)
  · rw [hxs t (mem_range.1 ht), dotProduct, dotProduct]
  · rw [hys_neg t (mem_range.1 ht), dotProduct_mulVec, dotProduct_mulVec, dotProduct_comm _ y,
      dotProduct_comm (xs t ᵥ* A)]
    simp only [dotProduct, mul_neg, sum_neg_distrib]
    ring

/-- **Exponential weights against exponential weights in a matrix game** [Ora, Section 15.3]. Let
the payoffs `A a b` lie in `[m, M]`, and let the row player play exponential weights on its loss
vectors `A *ᵥ ys s` and the column player exponential weights on its payoff vectors `xs s ᵥ* A`,
with positive nonincreasing learning rates `ηx` and `ηy`: at the rounds `t < n`,
`xs t = softmax (-(ηx t • ∑ s < t, A *ᵥ ys s))` and `ys t = softmax (ηy t • ∑ s < t, xs s ᵥ* A)`.
Then the average plays have duality gap at most
`(log k_α / ηx (n - 1) + log k_β / ηy (n - 1) + ∑ t < n, (ηx t + ηy t) * (M - m) ^ 2 / 8) / n`,
with `k_α` and `k_β` the cardinalities of `α` and `β`. -/
theorem dualityGap_simplex_le_of_softmax_of_antitone {m M : ℝ}
    (hA : ∀ a b, A a b ∈ Set.Icc m M) {ηx ηy : ℕ → ℝ} (hηx : ∀ t, 0 < ηx t)
    (hηx_anti : Antitone ηx) (hηy : ∀ t, 0 < ηy t) (hηy_anti : Antitone ηy)
    (hxs : ∀ t < n, xs t = softmax (-(ηx t • ∑ s ∈ range t, A *ᵥ ys s)))
    (hys : ∀ t < n, ys t = softmax (ηy t • ∑ s ∈ range t, xs s ᵥ* A)) :
    dualityGap (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y)
        ((n : ℝ)⁻¹ • ∑ t ∈ range n, xs t) ((n : ℝ)⁻¹ • ∑ t ∈ range n, ys t) ≤
      ((log (Fintype.card α) / ηx (n - 1) + log (Fintype.card β) / ηy (n - 1) +
        ∑ t ∈ range n, (ηx t + ηy t) * (M - m) ^ 2 / 8) / n : ℝ) := by
  -- Both players run exponential weights on losses of range `M - m`.
  refine (dualityGap_simplex_le_of_softmax ηx ηy hxs hys
    (fun hys' x hx ↦ softmax_regret_le_of_antitone_of_sub_le hηx hηx_anti (y := fun t ↦ A *ᵥ ys t)
      (b := fun _ ↦ M - m) (fun t ht a a' ↦ ?_) hx)
    (fun hxs' y hy ↦ softmax_regret_le_of_antitone_of_sub_le hηy hηy_anti
      (y := fun t ↦ -(xs t ᵥ* A)) (b := fun _ ↦ M - m) (fun t ht b b' ↦ ?_) hy)).trans_eq ?_
  · have h := A.mulVec_apply_mem_Icc_of_mem_simplex hA (hys' t ht)
    linarith [(h a).2, (h a').1]
  · have h := A.vecMul_apply_mem_Icc_of_mem_simplex hA (hxs' t ht)
    simp only [Pi.neg_apply]
    linarith [(h b).1, (h b').2]
  · rw [EReal.coe_eq_coe_iff]
    simp only [add_mul, add_div, sum_add_distrib]
    ring

/-- **Exponential weights against exponential weights in a matrix game, tuned to the horizon**
[Ora, Section 15.3]. Let the payoffs satisfy `|A a b| ≤ 1`, and let both players play exponential
weights with the learning rates `√(2 log k_α / n)` and `√(2 log k_β / n)`, with `k_α` and `k_β` the
cardinalities of `α` and `β`: at the rounds `t < n`,
`xs t = softmax (-(√(2 log k_α / n) • ∑ s < t, A *ᵥ ys s))` and
`ys t = softmax (√(2 log k_β / n) • ∑ s < t, xs s ᵥ* A)`. Then the average plays have duality gap
at most `(√(2 log k_α) + √(2 log k_β)) / √n`. -/
theorem dualityGap_simplex_le_of_softmax_sqrt (hA : ∀ a b, |A a b| ≤ 1)
    (hxs : ∀ t < n,
      xs t = softmax (-(√(2 * log (Fintype.card α) / n) • ∑ s ∈ range t, A *ᵥ ys s)))
    (hys : ∀ t < n, ys t = softmax (√(2 * log (Fintype.card β) / n) • ∑ s ∈ range t, xs s ᵥ* A)) :
    dualityGap (simplex α) (simplex β) (fun x y ↦ x ⬝ᵥ A *ᵥ y)
        ((n : ℝ)⁻¹ • ∑ t ∈ range n, xs t) ((n : ℝ)⁻¹ • ∑ t ∈ range n, ys t) ≤
      ((√(2 * log (Fintype.card α)) + √(2 * log (Fintype.card β))) / √n : ℝ) := by
  have hA' (a : α) (b : β) : A a b ∈ Set.Icc (-1) 1 := abs_le.1 (hA a b)
  -- Both players run exponential weights on losses in `[-1, 1]`, with tuned rates.
  refine (dualityGap_simplex_le_of_softmax (fun _ ↦ √(2 * log (Fintype.card α) / n))
    (fun _ ↦ √(2 * log (Fintype.card β) / n)) hxs hys
    (fun hys' x hx ↦ softmax_regret_le_sqrt (ℓ := fun t ↦ A *ᵥ ys t) (fun t ht a ↦ ?_) hx)
    (fun hxs' y hy ↦ softmax_regret_le_sqrt (ℓ := fun t ↦ -(xs t ᵥ* A)) (fun t ht b ↦ ?_)
      hy)).trans_eq ?_
  · rw [abs_le]
    exact A.mulVec_apply_mem_Icc_of_mem_simplex hA' (hys' t ht) a
  · rw [Pi.neg_apply, abs_neg, abs_le]
    exact A.vecMul_apply_mem_Icc_of_mem_simplex hA' (hxs' t ht) b
  · -- `√(2 n L) / n = √(2 L) / √n`.
    rw [EReal.coe_eq_coe_iff]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hn' : (0 : ℝ) < √n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
    have h (L : ℝ) : √(2 * n * L) = √n * √(2 * L) := by
      rw [mul_comm 2, mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
    rw [h, h, div_eq_div_iff (Nat.cast_pos.2 hn).ne' hn'.ne']
    linear_combination (√(2 * log (Fintype.card α)) + √(2 * log (Fintype.card β))) *
      Real.mul_self_sqrt (Nat.cast_nonneg n)

end LMLExplore.OnlineLearning
