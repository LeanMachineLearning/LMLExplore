/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.MarginLoss
public import LMLExplore.OnlineLearning.SubgradientDescent

/-!
# The Gaptron

In online binary classification on a real inner product space `E`, at each round `t` the learner
receives a feature vector `z t : E`, predicts a label in `{-1, 1}`, and then sees the label
`y t ∈ {-1, 1}`. The **Gaptron** [vdH20; Ora, Algorithm 8.3] keeps a linear classifier `x t : E`
and a loss `ℓ m y ≥ 0` of a score `m` and a label `y`. At round `t` it computes the score
`m t = ⟪z t, x t⟫` and the label `y' t` of its sign (either label when `m t = 0`), and predicts with
a randomized label: `y' t` with probability `1 - a t / 2` and `-y' t` with probability `a t / 2`,
where `a t = ℓ (m t) (y' t)` is its *gap map*. That is, with probability `a t` it replaces `y' t` by
a uniformly random label. Its probability of a mistake at round `t`, given the past, is therefore
`a t / 2` if `y' t = y t` and `1 - a t / 2` otherwise, and the sum of these probabilities is its
expected number of mistakes. It then updates its classifier by a step of online subgradient
descent on the surrogate loss `x ↦ ℓ ⟪z t, x⟫ (y t)`: `x (t + 1) = x t - (η * c t) • z t`, where
`c t` is a subgradient of `ℓ · (y t)` at `m t`. The classifier does not depend on the random
predictions, so the bound below, stated for every sequence of features and labels, also holds
against adaptive adversaries.

Let `ℓ · y` be `s`-self-bounded (`LMLExplore.SelfBoundedOn`) and nonnegative for each label, let
`ℓ m 1 + ℓ m (-1) ≥ 2`, let `‖z t‖ ≤ R` and `0 < η` with `2 s R ^ 2 η ≤ 1`. Then the expected number
of mistakes of the Gaptron in the first `n` rounds is at most
`∑ t < n, ℓ ⟪z t, u⟫ (y t) + ‖u - x 0‖ ^ 2 / (2 η)` for every comparator `u : E`
(`gaptron_sum_le_sum_add`) [Ora, Theorem 8.4]. The surrogate losses of the comparator enter with
the factor `1` and no further term: the randomization absorbs the stability term of online
subgradient descent.

The squared hinge loss `(1 - y m)⁺ ^ 2` and the smoothed hinge loss `smoothedHinge (y m)` satisfy
these hypotheses with `s = 2` (`LMLExplore.OnlineLearning.MarginLoss`), so the bound holds for
them with `4 R ^ 2 η ≤ 1` (`gaptron_sum_le_sum_posPart_sq`, `gaptron_sum_le_sum_smoothedHinge`)
[Ora, Example 8.6]; with `η = 1 / (4 R ^ 2)` its last term is `2 R ^ 2 ‖u - x 0‖ ^ 2`.

The learner `OnlineLearner.gaptron x₀ η ℓ'` runs the classifier of the algorithm, for a choice
`ℓ' m y` of subgradients of `ℓ · y` at `m`. Its feedback at round `t` is the labelled example
`(z t, y t)` and its plays are the classifiers `x t`; its runs satisfy the update rule of the
theorems above (`run_gaptron_zero`, `run_gaptron_succ`).

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.gaptron`: the Gaptron learner.

## Main statements

* `gaptron_ite_le_sub_mul_norm_smul_sq`: on one round, the probability of a mistake is at most
  the surrogate loss of the classifier minus the stability term of online subgradient descent.
* `gaptron_sum_le_sum_add`: [Ora, Theorem 8.4] the expected number of mistakes of the Gaptron.
* `gaptron_sum_le_sum_posPart_sq`, `gaptron_sum_le_sum_smoothedHinge`: [Ora, Example 8.6] its
  instances with the squared hinge loss and the smoothed hinge loss.

## Implementation notes

The predicted labels `y' t` are arbitrary labels in `{-1, 1}`: the bound does not use that `y' t`
is the sign of the score, nor that `a t ≤ 1`, which only make the randomized prediction a
distribution that follows the classifier. The proof follows [Ora, proof of Theorem 8.4]: the
regret bound of online subgradient descent with a constant learning rate
(`onlineSubgradientDescent_regret_le_norm_sub_sq_div`) bounds the surrogate losses of the plays,
and on each round the probability of a mistake is at most the surrogate loss of the play minus the
stability term `η / 2 * ‖c t • z t‖ ^ 2` (`gaptron_ite_le_sub_mul_norm_smul_sq`).

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* [vdH20] D. van der Hoeven, *Exploiting the surrogate gap in online multiclass classification*,
  NeurIPS 2020.
-/

public section

open Finset Set ContinuousLinearMap
open scoped RealInnerProductSpace NNReal

namespace LMLExplore.OnlineLearning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ℓ : ℝ → ℝ → ℝ} {s : ℝ≥0}
  {R η : ℝ}

/-- **One round of the Gaptron** [Ora, proof of Theorem 8.4]. Let `y` and `y'` be labels in
`{-1, 1}`, let `ℓ · y` be `s`-self-bounded within `ℝ` and nonnegative, let
`ℓ m 1 + ℓ m (-1) ≥ 2`, and let `c` be a subgradient of `ℓ · y` at `m`. Let `‖z‖ ≤ R`, `0 ≤ η` and
`2 s R ^ 2 η ≤ 1`. Then `p ≤ ℓ m y - η / 2 * ‖c • z‖ ^ 2`, where `p = ℓ m y' / 2` if `y' = y` and
`p = 1 - ℓ m y' / 2` otherwise: the probability of a mistake of the randomized prediction is at
most the surrogate loss minus the stability term of online subgradient descent. -/
theorem gaptron_ite_le_sub_mul_norm_smul_sq {y y' m c : ℝ} {z : E} (hη : 0 ≤ η)
    (hηs : 2 * s * R ^ 2 * η ≤ 1) (hz : ‖z‖ ≤ R) (hy : y = 1 ∨ y = -1)
    (hy' : y' = 1 ∨ y' = -1) (hℓ : SelfBoundedOn univ s (ℓ · y)) (hℓ₀ : ∀ m, 0 ≤ ℓ m y)
    (hℓ₂ : 2 ≤ ℓ m 1 + ℓ m (-1))
    (hc : HasSubgradientWithinAt (ℓ · y) (toSpanSingleton ℝ c) univ m) :
    (if y' = y then ℓ m y' / 2 else 1 - ℓ m y' / 2) ≤ ℓ m y - η / 2 * ‖c • z‖ ^ 2 := by
  -- self-boundedness bounds the stability term by half the surrogate loss
  have h_stab : η / 2 * ‖c • z‖ ^ 2 ≤ ℓ m y / 2 := by
    have hc2 := hℓ.norm_sq_le_of_nonneg (fun m _ ↦ hℓ₀ m) (mem_univ _) hc
    rw [norm_toSpanSingleton, Real.norm_eq_abs, sq_abs] at hc2
    have hz2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h0 := hℓ₀ m
    calc η / 2 * (c ^ 2 * ‖z‖ ^ 2) ≤ η / 2 * (2 * s * ℓ m y * R ^ 2) := by gcongr
      _ = 2 * s * R ^ 2 * η * (ℓ m y / 2) := by ring
      _ ≤ ℓ m y / 2 := mul_le_of_le_one_left (by positivity) hηs
  split_ifs with h
  · rw [h]
    linarith
  · -- a wrong label `y' = -y`: the losses of the two labels sum to at least `2`
    have h2 : 2 ≤ ℓ m y' + ℓ m y := by
      rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl <;> norm_num at h <;> linarith
    linarith

variable {z x : ℕ → E} {y y' c : ℕ → ℝ} {n : ℕ}

/-- **The expected number of mistakes of the Gaptron** [Ora, Theorem 8.4]. Let `y t` and `y' t`
be labels in `{-1, 1}`, let `‖z t‖ ≤ R`, and let `ℓ · (y t)` be `s`-self-bounded within `ℝ` and
nonnegative, for `t < n`. Let `ℓ (m t) 1 + ℓ (m t) (-1) ≥ 2` at the scores `m t = ⟪z t, x t⟫`,
let `c t` be a subgradient of `ℓ · (y t)` at `m t`, and let `x (t + 1) = x t - (η * c t) • z t`,
for `t < n`, with `0 < η` and `2 s R ^ 2 η ≤ 1`. Then for every `u : E`,
`∑ t < n, p t ≤ ∑ t < n, ℓ ⟪z t, u⟫ (y t) + ‖u - x 0‖ ^ 2 / (2 η)`, where
`p t = ℓ (m t) (y' t) / 2` if `y' t = y t` and `p t = 1 - ℓ (m t) (y' t) / 2` otherwise. When
`y' t` is the sign of `m t` and `ℓ (m t) (y' t) ≤ 1`, `p t` is the probability that the Gaptron's
randomized prediction of round `t` is a mistake. -/
theorem gaptron_sum_le_sum_add (hη : 0 < η) (hηs : 2 * s * R ^ 2 * η ≤ 1)
    (hz : ∀ t < n, ‖z t‖ ≤ R) (hy : ∀ t < n, y t = 1 ∨ y t = -1)
    (hy' : ∀ t < n, y' t = 1 ∨ y' t = -1) (hℓ : ∀ t < n, SelfBoundedOn univ s (ℓ · (y t)))
    (hℓ₀ : ∀ t < n, ∀ m, 0 ≤ ℓ m (y t))
    (hℓ₂ : ∀ t < n, 2 ≤ ℓ ⟪z t, x t⟫ 1 + ℓ ⟪z t, x t⟫ (-1))
    (hc : ∀ t < n, HasSubgradientWithinAt (ℓ · (y t)) (toSpanSingleton ℝ (c t)) univ ⟪z t, x t⟫)
    (hx : ∀ t < n, x (t + 1) = x t - (η * c t) • z t) (u : E) :
    ∑ t ∈ range n,
        (if y' t = y t then ℓ ⟪z t, x t⟫ (y' t) / 2 else 1 - ℓ ⟪z t, x t⟫ (y' t) / 2) ≤
      ∑ t ∈ range n, ℓ ⟪z t, u⟫ (y t) + ‖u - x 0‖ ^ 2 / (2 * η) := by
  -- Step 1: `c t • z t` is a subgradient of the surrogate loss `ℓ ⟪z t, ·⟫ (y t)` at `x t`
  have hg (t : ℕ) (ht : t < n) : HasSubgradientWithinAt (fun v ↦ ℓ ⟪z t, v⟫ (y t))
      (innerSL ℝ (c t • z t)) univ (x t) := by
    refine hasSubgradientWithinAt_iff_le.mpr fun v _ ↦ ?_
    have h := hasSubgradientWithinAt_iff_le.mp (hc t ht) ⟪z t, v⟫ (mem_univ _)
    rw [toSpanSingleton_apply, smul_eq_mul] at h
    rw [innerSL_apply_apply, real_inner_smul_left, inner_sub_right]
    linear_combination h
  -- Step 2: the regret bound of online subgradient descent on the surrogate losses
  have hreg := onlineSubgradientDescent_regret_le_norm_sub_sq_div convex_univ hη
    (fun t v ↦ ℓ ⟪z t, v⟫ (y t)) (fun t ↦ c t • z t) x hg (fun t ht ↦ ⟨mem_univ _,
      isMinOn_iff.mpr fun b _ ↦ by
        rw [hx t ht, smul_smul, sub_self, norm_zero]
        exact norm_nonneg _⟩) (mem_univ u)
  rw [regret_def, sum_sub_distrib] at hreg
  -- Step 3: on each round, the probability of a mistake is at most the surrogate loss of the play
  -- minus the stability term
  have hgap (t : ℕ) (ht : t ∈ range n) :=
    have ht := mem_range.mp ht
    gaptron_ite_le_sub_mul_norm_smul_sq hη.le hηs (hz t ht) (hy t ht) (hy' t ht) (hℓ t ht)
      (hℓ₀ t ht) (hℓ₂ t ht) (hc t ht)
  -- Step 4: sum over the rounds
  have h_last : 0 ≤ ‖u - x n‖ ^ 2 / (2 * η) := by positivity
  calc ∑ t ∈ range n,
        (if y' t = y t then ℓ ⟪z t, x t⟫ (y' t) / 2 else 1 - ℓ ⟪z t, x t⟫ (y' t) / 2)
      ≤ ∑ t ∈ range n, (ℓ ⟪z t, x t⟫ (y t) - η / 2 * ‖c t • z t‖ ^ 2) := sum_le_sum hgap
    _ = ∑ t ∈ range n, ℓ ⟪z t, x t⟫ (y t) - η / 2 * ∑ t ∈ range n, ‖c t • z t‖ ^ 2 := by
        rw [sum_sub_distrib, mul_sum]
    _ ≤ ∑ t ∈ range n, ℓ ⟪z t, u⟫ (y t) + ‖u - x 0‖ ^ 2 / (2 * η) := by
        rw [sub_div] at hreg
        linarith

/-- **The Gaptron with the squared hinge loss** [Ora, Example 8.6]. Let `y t` and `y' t` be labels
in `{-1, 1}` and `‖z t‖ ≤ R` for `t < n`, and let `0 < η` with `4 R ^ 2 η ≤ 1`. If
`x (t + 1) = x t + (2 η y t (1 - y t m t)⁺) • z t` for `t < n`, with `m t = ⟪z t, x t⟫`, then for
every `u : E`, `∑ t < n, p t ≤ ∑ t < n, (1 - y t ⟪z t, u⟫)⁺ ^ 2 + ‖u - x 0‖ ^ 2 / (2 η)`, where
`p t = (1 - y' t m t)⁺ ^ 2 / 2` if `y' t = y t` and `p t = 1 - (1 - y' t m t)⁺ ^ 2 / 2`
otherwise. With `η = 1 / (4 R ^ 2)`, the last term is `2 R ^ 2 ‖u - x 0‖ ^ 2`. -/
theorem gaptron_sum_le_sum_posPart_sq (hη : 0 < η) (hηR : 4 * R ^ 2 * η ≤ 1)
    (hz : ∀ t < n, ‖z t‖ ≤ R) (hy : ∀ t < n, y t = 1 ∨ y t = -1)
    (hy' : ∀ t < n, y' t = 1 ∨ y' t = -1)
    (hx : ∀ t < n, x (t + 1) = x t + (2 * η * y t * (1 - y t * ⟪z t, x t⟫)⁺) • z t) (u : E) :
    ∑ t ∈ range n, (if y' t = y t then (1 - y' t * ⟪z t, x t⟫)⁺ ^ 2 / 2
        else 1 - (1 - y' t * ⟪z t, x t⟫)⁺ ^ 2 / 2) ≤
      ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ 2 + ‖u - x 0‖ ^ 2 / (2 * η) :=
  gaptron_sum_le_sum_add (ℓ := fun m y ↦ (1 - y * m)⁺ ^ 2) (s := 2)
    (c := fun t ↦ -2 * y t * (1 - y t * ⟪z t, x t⟫)⁺) hη (by norm_num; linarith) hz hy hy'
    (fun t ht ↦ selfBoundedOn_univ_posPart_one_sub_mul_sq
      (by rcases hy t ht with h | h <;> simp [h]))
    (fun _ _ _ ↦ by positivity)
    (fun t _ ↦ by simpa [sub_eq_add_neg] using two_le_posPart_one_sub_sq_add ⟪z t, x t⟫)
    (fun t _ ↦ hasSubgradientWithinAt_posPart_one_sub_mul_sq (y t) ⟪z t, x t⟫)
    (fun t ht ↦ by rw [hx t ht, sub_eq_add_neg (x t), ← neg_smul]; congr 2; ring) u

/-- **The Gaptron with the smoothed hinge loss** [Ora, Example 8.6]. Let `y t` and `y' t` be
labels in `{-1, 1}` and `‖z t‖ ≤ R` for `t < n`, and let `0 < η` with `4 R ^ 2 η ≤ 1`. If
`x (t + 1) = x t + (2 η y t ((1 - y t m t)⁺ - (-(y t m t))⁺)) • z t` for `t < n`, with
`m t = ⟪z t, x t⟫`, then for every `u : E`,
`∑ t < n, p t ≤ ∑ t < n, smoothedHinge (y t ⟪z t, u⟫) + ‖u - x 0‖ ^ 2 / (2 η)`, where
`p t = smoothedHinge (y' t m t) / 2` if `y' t = y t` and `p t = 1 - smoothedHinge (y' t m t) / 2`
otherwise. With `η = 1 / (4 R ^ 2)`, the last term is `2 R ^ 2 ‖u - x 0‖ ^ 2`. -/
theorem gaptron_sum_le_sum_smoothedHinge (hη : 0 < η) (hηR : 4 * R ^ 2 * η ≤ 1)
    (hz : ∀ t < n, ‖z t‖ ≤ R) (hy : ∀ t < n, y t = 1 ∨ y t = -1)
    (hy' : ∀ t < n, y' t = 1 ∨ y' t = -1)
    (hx : ∀ t < n, x (t + 1) = x t +
      (2 * η * y t * ((1 - y t * ⟪z t, x t⟫)⁺ - (-(y t * ⟪z t, x t⟫))⁺)) • z t) (u : E) :
    ∑ t ∈ range n, (if y' t = y t then smoothedHinge (y' t * ⟪z t, x t⟫) / 2
        else 1 - smoothedHinge (y' t * ⟪z t, x t⟫) / 2) ≤
      ∑ t ∈ range n, smoothedHinge (y t * ⟪z t, u⟫) + ‖u - x 0‖ ^ 2 / (2 * η) :=
  gaptron_sum_le_sum_add (ℓ := fun m y ↦ smoothedHinge (y * m)) (s := 2)
    (c := fun t ↦ 2 * y t * ((-(y t * ⟪z t, x t⟫))⁺ - (1 - y t * ⟪z t, x t⟫)⁺)) hη
    (by norm_num; linarith) hz hy hy'
    (fun t ht ↦ selfBoundedOn_univ_smoothedHinge_mul
      (by rcases hy t ht with h | h <;> simp [h]))
    (fun _ _ _ ↦ smoothedHinge_nonneg _)
    (fun t _ ↦ by simpa using two_le_smoothedHinge_add_smoothedHinge_neg ⟪z t, x t⟫)
    (fun t _ ↦ hasSubgradientWithinAt_smoothedHinge_mul (y t) ⟪z t, x t⟫)
    (fun t ht ↦ by rw [hx t ht, sub_eq_add_neg (x t), ← neg_smul]; congr 2; ring) u

namespace OnlineLearner

variable {C : Type*} {x₀ : E} {ℓ' : ℝ → ℝ → ℝ}

/-- The **Gaptron learner** [vdH20; Ora, Algorithm 8.3], with first play `x₀`, learning rate `η`
and a choice `ℓ' m y` of subgradients of the loss `ℓ · y` at the score `m`. Its feedback at round
`t` is a labelled example `(z t, y t) : E × ℝ` and its play is a linear classifier `x t : E`: it
plays `x 0 = x₀` and `x (t + 1) = x t - (η * ℓ' ⟪z t, x t⟫ (y t)) • z t`, a step of online
subgradient descent on the surrogate loss `ℓ ⟪z t, ·⟫ (y t)`. Its randomized prediction of round
`t` is computed from `x t` and `z t`. It ignores the contexts. -/
noncomputable def gaptron (x₀ : E) (η : ℝ) (ℓ' : ℝ → ℝ → ℝ) : OnlineLearner C (E × ℝ) E :=
  ofUpdate x₀ fun _ w a ↦ a - (η * ℓ' ⟪w.1, a⟫ w.2) • w.1

/-- The first play of the Gaptron learner is `x₀`. -/
@[simp]
lemma run_gaptron_zero (c : ℕ → C) (w : ℕ → E × ℝ) : (gaptron x₀ η ℓ').run c w 0 = x₀ :=
  run_ofUpdate_zero c w

/-- The play of round `t + 1` of the Gaptron learner is its play `x t` of round `t` minus
`(η * ℓ' ⟪z t, x t⟫ (y t)) • z t`, for the example `(z t, y t)` of round `t`. -/
@[simp]
lemma run_gaptron_succ (c : ℕ → C) (w : ℕ → E × ℝ) (t : ℕ) :
    (gaptron x₀ η ℓ').run c w (t + 1) = (gaptron x₀ η ℓ').run c w t -
      (η * ℓ' ⟪(w t).1, (gaptron x₀ η ℓ').run c w t⟫ (w t).2) • (w t).1 :=
  run_ofUpdate_succ c w t

end OnlineLearner

end LMLExplore.OnlineLearning
