/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.SpecificFunctions.Basic
public import LMLExplore.Analysis.Real.Sqrt
public import LMLExplore.OnlineLearning.Learner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The Perceptron

In online linear classification on a real inner product space `E`, at each round `t` the learner
receives a feature vector `z t : E`, predicts with a linear classifier `x t : E`, and then sees the
label `y t`. The **Perceptron** [Ros58; Ora, Algorithm 8.2] starts from `x 0 = 0` and updates its
classifier only on the rounds where the margin `y t * ⟪z t, x t⟫` is not positive:
`x (t + 1) = x t + y t • z t` on those rounds, and `x (t + 1) = x t` on the others. For labels
`y t ∈ {-1, 1}`, these are the rounds where the prediction `sign ⟪z t, x t⟫` is not the label, a
zero prediction counting as a mistake; we call them the mistakes of the Perceptron.

Its classifier after `n` rounds is the sum of the vectors `y t • z t` of its mistakes
(`perceptron_eq_sum_smul`), and each mistake increases its squared norm by at most
`‖y t • z t‖ ^ 2` (`perceptron_norm_sq_le_sum`). For features of norm at most `R` and labels in
`[-1, 1]`, the number `M` of mistakes within the first `n` rounds is therefore controlled by the
hinge losses `(1 - y t * ⟪z t, u⟫)⁺` of every comparator `u : E`: for every real `q ≥ 1`, with
`L = ∑ t < n, (1 - y t * ⟪z t, u⟫)⁺ ^ q`,
`M - L ≤ q R ‖u‖ √M` (`perceptron_card_sub_sum_le_mul_sqrt`), hence
`M - L ≤ (q R ‖u‖) ^ 2 / 2 + q R ‖u‖ √((q R ‖u‖) ^ 2 / 4 + L)`
(`perceptron_card_sub_sum_le`) [Ora, Theorem 8.2]. The bound holds for every comparator `u` and
every `q ≥ 1` at once, and for every sequence of features and labels, so against adaptive
adversaries. When some `u` has margins `y t * ⟪z t, u⟫ ≥ 1` on all the rounds, `L = 0` and
Novikoff's bound `M ≤ R ^ 2 ‖u‖ ^ 2` follows (`perceptron_card_le_of_one_le_mul_inner`)
[Nov62].

The learner `OnlineLearner.perceptron` runs the algorithm. Its feedback at round `t` is the
labelled example `(z t, y t)` and its plays are the classifiers `x t`; its runs satisfy the
hypotheses `x 0 = 0` and the update rule of the theorems above (`run_perceptron_zero`,
`run_perceptron_succ`).

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.perceptron`: the Perceptron learner.

## Main statements

* `perceptron_eq_sum_smul`: the classifier of the Perceptron is the sum of the vectors
  `y t • z t` of its mistakes.
* `perceptron_norm_sq_le_sum`: its squared norm is at most the sum of the `‖y t • z t‖ ^ 2` over
  its mistakes.
* `perceptron_card_sub_sum_le_mul_sqrt`: `M - L ≤ q R ‖u‖ √M`.
* `perceptron_card_sub_sum_le`: [Ora, Theorem 8.2] the mistake bound of the Perceptron.
* `perceptron_card_le_of_one_le_mul_inner`: Novikoff's bound in the separable case.

## Implementation notes

[Ora] derives the mistake bound from the regret bound of online subgradient descent with a
constant learning rate, whose one-step inequality, for the update `x t + y t • z t` of the
Perceptron, is the expansion of `‖x t + y t • z t‖ ^ 2` used here (`perceptron_norm_sq_le_sum`).
The `q`-th powers of the hinge losses enter through Bernoulli's inequality
`1 - q m ≤ (1 - m)⁺ ^ q` (`Real.one_add_mul_self_le_rpow_posPart_one_add`), and the implicit
bound `M - q R ‖u‖ √M ≤ L` is solved by [Ora, Lemma 4.29]
(`Real.le_div_two_add_add_sqrt_of_sub_sqrt_le`).

## References

* [Nov62] A. B. Novikoff, *On convergence proofs on perceptrons*, Proceedings of the Symposium on
  the Mathematical Theory of Automata 12 (1962).
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* [Ros58] F. Rosenblatt, *The perceptron: a probabilistic model for information storage and
  organization in the brain*, Psychological Review 65 (1958).
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace LMLExplore.OnlineLearning

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {z x : ℕ → E} {y : ℕ → ℝ}
  {n : ℕ} {R : ℝ}

/-- **The classifier of the Perceptron.** Let `x 0 = 0` and, for `t < n`,
`x (t + 1) = x t + y t • z t` if `y t * ⟪z t, x t⟫ ≤ 0` and `x (t + 1) = x t` otherwise. Then
`x n` is the sum of the vectors `y t • z t` over the rounds `t < n` with
`y t * ⟪z t, x t⟫ ≤ 0`. -/
theorem perceptron_eq_sum_smul (hx₀ : x 0 = 0)
    (hx : ∀ t < n, x (t + 1) = if y t * ⟪z t, x t⟫ ≤ 0 then x t + y t • z t else x t) :
    x n = ∑ t ∈ range n with y t * ⟪z t, x t⟫ ≤ 0, y t • z t := by
  induction n with
  | zero => simp [hx₀]
  | succ n ih =>
    rw [sum_filter, sum_range_succ, ← sum_filter, ← ih fun t ht ↦ hx t (by omega),
      hx n n.lt_add_one]
    split_ifs <;> simp

/-- **The norm of the classifier of the Perceptron.** Let `x 0 = 0` and, for `t < n`,
`x (t + 1) = x t + y t • z t` if `y t * ⟪z t, x t⟫ ≤ 0` and `x (t + 1) = x t` otherwise. Then
`‖x n‖ ^ 2` is at most the sum of the `‖y t • z t‖ ^ 2` over the rounds `t < n` with
`y t * ⟪z t, x t⟫ ≤ 0`. -/
theorem perceptron_norm_sq_le_sum (hx₀ : x 0 = 0)
    (hx : ∀ t < n, x (t + 1) = if y t * ⟪z t, x t⟫ ≤ 0 then x t + y t • z t else x t) :
    ‖x n‖ ^ 2 ≤ ∑ t ∈ range n with y t * ⟪z t, x t⟫ ≤ 0, ‖y t • z t‖ ^ 2 := by
  induction n with
  | zero => simp [hx₀]
  | succ n ih =>
    have ih' := ih fun t ht ↦ hx t (by omega)
    rw [sum_filter, sum_range_succ, ← sum_filter, hx n n.lt_add_one]
    split_ifs with h
    · -- a mistake adds `2 y ⟪x, z⟫ + ‖y • z‖ ^ 2 ≤ ‖y • z‖ ^ 2` to the squared norm
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm]
      linarith
    · simpa using ih'

/-- **The mistakes of the Perceptron against a comparator** [Ora, proof of Theorem 8.2]. Let
`‖z t‖ ≤ R` and `|y t| ≤ 1` for `t < n`, let `x 0 = 0` and, for `t < n`,
`x (t + 1) = x t + y t • z t` if `y t * ⟪z t, x t⟫ ≤ 0` and `x (t + 1) = x t` otherwise. Let `M`
be the number of rounds `t < n` with `y t * ⟪z t, x t⟫ ≤ 0`. Then for every `u : E` and every real
`q ≥ 1`, `M - ∑ t < n, (1 - y t * ⟪z t, u⟫)⁺ ^ q ≤ q R ‖u‖ √M`. -/
theorem perceptron_card_sub_sum_le_mul_sqrt (hz : ∀ t < n, ‖z t‖ ≤ R)
    (hy : ∀ t < n, |y t| ≤ 1) (hx₀ : x 0 = 0)
    (hx : ∀ t < n, x (t + 1) = if y t * ⟪z t, x t⟫ ≤ 0 then x t + y t • z t else x t) (u : E)
    {q : ℝ} (hq : 1 ≤ q) :
    (#{t ∈ range n | y t * ⟪z t, x t⟫ ≤ 0} : ℝ) -
        ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ q ≤
      q * R * ‖u‖ * √(#{t ∈ range n | y t * ⟪z t, x t⟫ ≤ 0} : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hR : 0 ≤ R := (norm_nonneg _).trans (hz 0 hn)
  set S := {t ∈ range n | y t * ⟪z t, x t⟫ ≤ 0} with hS
  -- Step 1: on each mistake, `1 - (1 - m)⁺ ^ q ≤ q m` for the margin `m` of `u`
  have h_step : (#S : ℝ) - ∑ t ∈ S, (1 - y t * ⟪z t, u⟫)⁺ ^ q ≤
      q * ∑ t ∈ S, y t * ⟪z t, u⟫ := by
    rw [cast_card, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun t _ ↦ ?_
    have h := Real.one_add_mul_self_le_rpow_posPart_one_add (-(y t * ⟪z t, u⟫)) hq
    rw [← sub_eq_add_neg] at h
    linarith
  -- Step 2: the hinge losses of the other rounds are nonnegative
  have h_sub : ∑ t ∈ S, (1 - y t * ⟪z t, u⟫)⁺ ^ q ≤
      ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ q :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦
      Real.rpow_nonneg (posPart_nonneg _) q
  -- Step 3: the margins of `u` on the mistakes sum to `⟪x n, u⟫ ≤ ‖x n‖ ‖u‖`
  have h_inner : ∑ t ∈ S, y t * ⟪z t, u⟫ ≤ ‖x n‖ * ‖u‖ := by
    refine le_of_eq_of_le ?_ (real_inner_le_norm (x n) u)
    rw [perceptron_eq_sum_smul hx₀ hx, sum_inner]
    simp only [hS, real_inner_smul_left]
  -- Step 4: `‖x n‖ ^ 2 ≤ R ^ 2 M`
  have h_norm : ‖x n‖ ≤ R * √(#S : ℝ) := by
    have h := perceptron_norm_sq_le_sum hx₀ hx
    have h_le : ∑ t ∈ S, ‖y t • z t‖ ^ 2 ≤ ∑ t ∈ S, R ^ 2 := by
      refine sum_le_sum fun t ht ↦ ?_
      have ht' := mem_range.mp (mem_filter.mp ht).1
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |y t| * ‖z t‖ ≤ R := by
        nlinarith [abs_nonneg (y t), norm_nonneg (z t), hy t ht', hz t ht']
      exact pow_le_pow_left₀ (by positivity) h1 2
    rw [sum_const, nsmul_eq_mul] at h_le
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
    exact Real.sqrt_le_sqrt (by rw [hS]; linarith)
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  calc (#S : ℝ) - ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ q
      ≤ q * (‖x n‖ * ‖u‖) := by
        have := mul_le_mul_of_nonneg_left h_inner hq0
        linarith
    _ ≤ q * (R * √(#S : ℝ) * ‖u‖) := by gcongr
    _ = q * R * ‖u‖ * √(#S : ℝ) := by ring

/-- **The mistake bound of the Perceptron** [Ora, Theorem 8.2]. Let `‖z t‖ ≤ R` and `|y t| ≤ 1`
for `t < n`, let `x 0 = 0` and, for `t < n`, `x (t + 1) = x t + y t • z t` if
`y t * ⟪z t, x t⟫ ≤ 0` and `x (t + 1) = x t` otherwise. Let `M` be the number of rounds `t < n`
with `y t * ⟪z t, x t⟫ ≤ 0`. Then for every `u : E` and every real `q ≥ 1`, with
`L = ∑ t < n, (1 - y t * ⟪z t, u⟫)⁺ ^ q`,
`M - L ≤ (q R ‖u‖) ^ 2 / 2 + q R ‖u‖ √((q R ‖u‖) ^ 2 / 4 + L)`. -/
theorem perceptron_card_sub_sum_le (hz : ∀ t < n, ‖z t‖ ≤ R) (hy : ∀ t < n, |y t| ≤ 1)
    (hx₀ : x 0 = 0)
    (hx : ∀ t < n, x (t + 1) = if y t * ⟪z t, x t⟫ ≤ 0 then x t + y t • z t else x t) (u : E)
    {q : ℝ} (hq : 1 ≤ q) :
    (#{t ∈ range n | y t * ⟪z t, x t⟫ ≤ 0} : ℝ) -
        ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ q ≤
      (q * R * ‖u‖) ^ 2 / 2 + q * R * ‖u‖ *
        √((q * R * ‖u‖) ^ 2 / 4 + ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- with no rounds, the right side is `A ^ 2 / 2 + A |A| / 2 ≥ 0`
    simp only [range_zero, filter_empty, card_empty, Nat.cast_zero, sum_empty, sub_zero, add_zero]
    set A := q * R * ‖u‖
    rw [show A ^ 2 / 4 = (A / 2) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rcases abs_cases (A / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
  have hA : 0 ≤ q * R * ‖u‖ :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hq) ((norm_nonneg _).trans (hz 0 hn)))
      (norm_nonneg u)
  set A := q * R * ‖u‖
  set L := ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ q
  set M : ℝ := ((#{t ∈ range n | y t * ⟪z t, x t⟫ ≤ 0} : ℕ) : ℝ)
  have h := perceptron_card_sub_sum_le_mul_sqrt hz hy hx₀ hx u hq
  -- solve `M - √(A ^ 2 M) ≤ L` for `M` [Ora, Lemma 4.29]
  have h' : M - √(A ^ 2 * M + 0) ≤ L := by
    rw [add_zero, Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]
    linarith
  have hM := Real.le_div_two_add_add_sqrt_of_sub_sqrt_le (sq_nonneg A) h'
  have h_eq : √((A ^ 2) ^ 2 / 4 + 0 + A ^ 2 * L) = A * √(A ^ 2 / 4 + L) := by
    rw [show (A ^ 2) ^ 2 / 4 + 0 + A ^ 2 * L = A ^ 2 * (A ^ 2 / 4 + L) by ring,
      Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]
  rw [h_eq] at hM
  linarith

/-- **Novikoff's bound** [Nov62], a consequence of [Ora, Theorem 8.2]. Let `‖z t‖ ≤ R` and
`|y t| ≤ 1` for `t < n`, let `x 0 = 0` and, for `t < n`, `x (t + 1) = x t + y t • z t` if
`y t * ⟪z t, x t⟫ ≤ 0` and `x (t + 1) = x t` otherwise. If `u : E` has margins
`1 ≤ y t * ⟪z t, u⟫` for `t < n`, then the number of rounds `t < n` with
`y t * ⟪z t, x t⟫ ≤ 0` is at most `R ^ 2 ‖u‖ ^ 2`. -/
theorem perceptron_card_le_of_one_le_mul_inner (hz : ∀ t < n, ‖z t‖ ≤ R)
    (hy : ∀ t < n, |y t| ≤ 1) (hx₀ : x 0 = 0)
    (hx : ∀ t < n, x (t + 1) = if y t * ⟪z t, x t⟫ ≤ 0 then x t + y t • z t else x t) {u : E}
    (hu : ∀ t < n, 1 ≤ y t * ⟪z t, u⟫) :
    (#{t ∈ range n | y t * ⟪z t, x t⟫ ≤ 0} : ℝ) ≤ R ^ 2 * ‖u‖ ^ 2 := by
  have h := perceptron_card_sub_sum_le hz hy hx₀ hx u le_rfl
  -- the hinge losses of `u` vanish
  have hL : ∑ t ∈ range n, (1 - y t * ⟪z t, u⟫)⁺ ^ (1 : ℝ) = 0 :=
    sum_eq_zero fun t ht ↦ by
      rw [Real.rpow_one, posPart_eq_zero]
      linarith [hu t (mem_range.mp ht)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [range_zero, filter_empty, card_empty, Nat.cast_zero]
    positivity
  have hA : 0 ≤ R * ‖u‖ := mul_nonneg ((norm_nonneg _).trans (hz 0 hn)) (norm_nonneg u)
  rw [hL, add_zero, one_mul, show (R * ‖u‖) ^ 2 / 4 = (R * ‖u‖ / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)] at h
  linarith

namespace OnlineLearner

variable {C : Type*}

/-- The **Perceptron learner** [Ros58; Ora, Algorithm 8.2]. Its feedback at round `t` is a
labelled example `(z t, y t) : E × ℝ` and its play is a linear classifier `x t : E`: it plays
`x 0 = 0`, and `x (t + 1) = x t + y t • z t` if `y t * ⟪z t, x t⟫ ≤ 0`, `x (t + 1) = x t`
otherwise. It ignores the contexts. -/
noncomputable def perceptron : OnlineLearner C (E × ℝ) E :=
  ofUpdate 0 fun _ w a ↦ if w.2 * ⟪w.1, a⟫ ≤ 0 then a + w.2 • w.1 else a

/-- The first play of the Perceptron learner is `0`. -/
@[simp]
lemma run_perceptron_zero (c : ℕ → C) (w : ℕ → E × ℝ) : (perceptron (E := E)).run c w 0 = 0 :=
  run_ofUpdate_zero c w

/-- The play of round `t + 1` of the Perceptron learner is its play `x t` of round `t` plus
`y t • z t` if `y t * ⟪z t, x t⟫ ≤ 0`, and `x t` otherwise, for the example `(z t, y t)` of round
`t`. -/
lemma run_perceptron_succ (c : ℕ → C) (w : ℕ → E × ℝ) (t : ℕ) :
    (perceptron (E := E)).run c w (t + 1) =
      if (w t).2 * ⟪(w t).1, perceptron.run c w t⟫ ≤ 0 then
        perceptron.run c w t + (w t).2 • (w t).1
      else perceptron.run c w t :=
  run_ofUpdate_succ c w t

/-- On a round where its margin is not positive, the Perceptron learner adds `y t • z t` to its
play. -/
@[simp]
lemma run_perceptron_succ_of_nonpos {c : ℕ → C} {w : ℕ → E × ℝ} {t : ℕ}
    (h : (w t).2 * ⟪(w t).1, perceptron.run c w t⟫ ≤ 0) :
    (perceptron (E := E)).run c w (t + 1) = perceptron.run c w t + (w t).2 • (w t).1 := by
  simp only [run_perceptron_succ, h, ↓reduceIte]

/-- On a round where its margin is positive, the Perceptron learner keeps its play. -/
@[simp]
lemma run_perceptron_succ_of_pos {c : ℕ → C} {w : ℕ → E × ℝ} {t : ℕ}
    (h : 0 < (w t).2 * ⟪(w t).1, perceptron.run c w t⟫) :
    (perceptron (E := E)).run c w (t + 1) = perceptron.run c w t := by
  simp only [run_perceptron_succ, h.not_ge, ↓reduceIte]

end OnlineLearner

end LMLExplore.OnlineLearning
