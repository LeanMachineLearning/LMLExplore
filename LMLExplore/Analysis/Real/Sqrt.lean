/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Square roots of quotients, increments of the square root and sums of inverse square roots

## Main statements

* `Real.mul_sqrt_div_eq_sqrt_mul`: `x * √(y / x) = √(y * x)` for `x ≥ 0`. It converts a confidence
  width `√(c / s)` for an empirical mean of `s` samples into the width `√(c s)` for their sum.
* `Real.div_sqrt_add_sqrt_mul_div_two`: `a / η + η b / 2 = √(2 b a)` for `η = √(2 a / b)` and
  `b ≥ 0`. It is the tuning of the learning rate `η` in regret bounds of the form
  `log k / η + η n / 2`, as for exponential weights, Exp3 and Exp4.
* `Real.sqrt_le_mul_of_one_le_sq_mul`: `√x ≤ c x` for `c ≥ 0` and `1 ≤ c² x`. It bounds the
  term `√k` of the exploration threshold `√k - K / 2` of D-tracking, for `K` arms after `k` rounds,
  by a small multiple of `k`.
* `Real.sqrt_mul_sqrt_add_one_le`: `√x √(x + 1) ≤ x + 1 / 2` for `x ≥ 0`, the inequality between
  the geometric and arithmetic means of `x` and `x + 1`.
* `Real.one_div_two_mul_sqrt_add_one_le_sqrt_add_one_sub_sqrt`,
  `Real.sqrt_add_one_sub_sqrt_le_one_div_two_mul_sqrt`: the increments of the square root satisfy
  `1 / (2 √(x + 1)) ≤ √(x + 1) - √x ≤ 1 / (2 √x)`. They compare sums `∑_{s < n} 1 / (2 √s)` with
  `√n`, as for the exploration rates of C-tracking.
* `Real.sqrt_add_one_sub_sqrt_le_one_div_sqrt_add_one`: `√(x + 1) - √x ≤ 1 / √(x + 1)` for
  `x ≥ 0`, an upper bound on the increments that also holds at `x = 0`. It bounds the increments
  `√(t + 2) - √(t + 1)` of the Tsallis-INF learning rates by `1 / √(t + 2)`.
* `Real.hasDerivAt_neg_inv_two_mul_sqrt`: `x ↦ -(2 √x)⁻¹`, the derivative of `x ↦ -√x`, has
  derivative `(4 x √x)⁻¹` at `x > 0`. It gives the second derivative of the ½-Tsallis potential.
* `Real.tendsto_one_add_sqrt_div_atTop`: `(1 + √x) / x → 0` as `x → ∞`, so that a tracking error
  of order `1 + √n` after `n` rounds, as for C-tracking, is `o(n)`.
* `Real.le_add_sqrt_of_sq_le`: the root of a quadratic inequality, `x² ≤ b x + c` with `b, c ≥ 0`
  forces `x ≤ b + √c`. It solves for `√τ` inequalities of the form `τ ≤ b √τ + c`, as in the
  self-bounding inequality `Real.le_of_le_sqrt_mul_add`.
* `Real.le_div_two_add_add_sqrt_of_sub_sqrt_le`, `Real.le_add_add_sqrt_of_sub_sqrt_le`: an
  implicit bound solved [Ora, Lemma 4.29]. For `a ≥ 0`, `x - √(a x + b) ≤ c` forces
  `x ≤ a / 2 + c + √(a² / 4 + b + a c) ≤ a + c + √(b + a c)`. It turns regret bounds in which the
  losses of the algorithm appear on both sides, as the `L⋆` bounds, into explicit ones.
* `Real.sqrt_two_mul_sub_one_le`: `√(2 A) - 1 ≤ √(2 A - 1) (1 - 1 / (2 A))` for `A ≥ 1`, the last
  step of the lower bound of unconstrained online linear optimization [Ora, Theorem 5.8].
* `Real.sum_sqrt_le_sqrt_card_mul_sum`: `∑_{i ∈ s} √(g i) ≤ √(#s ∑_{i ∈ s} g i)` for `g ≥ 0` on
  `s`, by the Cauchy–Schwarz inequality. It bounds the sum over the arms of the square roots of
  their counts, or of their cumulated proportions, by `√(K n)`.
* `Real.sum_abs_le_sqrt_card_mul_sqrt_sum_sum_sq`:
  `∑_{i ∈ s} |g i (σ i)| ≤ √#s √(∑_{i ∈ s} ∑_k g i k ²)` for `g : ι → κ → ℝ`, `σ : ι → κ` and a
  finite type `κ`. It bounds the sum over the states of the partial derivatives at the actions of
  a deterministic policy by the Euclidean norm of the gradient.
* `Real.antitone_div_mul_sqrt_add_one`: `t ↦ r / (L √(t + 1))` is nonincreasing on `ℕ`, for `r ≥ 0`
  and `L > 0`. It is the shape of the learning rates that do not depend on the horizon.
* `Real.sum_range_inv_sqrt_add_one_le`: `∑_{j < n} 1 / √(j + 1) ≤ 2 √n`.
* `Real.sum_range_inv_sqrt_max_one_le`: `∑_{j < n} 1 / √(max 1 j) ≤ 2 √n + 1`, the same sum with
  the index clipped at `1`.
* `Real.sum_div_sqrt_max_one_le`: the doubling bound of Jaksch, Ortner and Auer
  [JOA10, Lemma 19]. If `0 ≤ z k ≤ max 1 (Z k)` for every `k < n`, where `Z k = ∑_{i < k} z i`,
  then `∑_{k < n} z k / √(max 1 (Z k)) ≤ (√2 + 1) √(Z n)`. It sums confidence widths over the
  epochs of algorithms that restart an epoch when some count doubles, as UCRL2.
* `Real.le_mul_sqrt_of_le_sqrt_mul_max`: the square-root recursion [LCCWC24, Appendix B.4]. If
  `0 ≤ r ≤ 1`, `c ≥ 1`, `u (k + 1) ≤ √(r max 1 (u k))` for `k < K` and `u 0 ≤ c ^ 2 ^ K`, then
  `u K ≤ c √r`. It bounds the errors of synchronous TD learning on dyadic windows of iterations.
* `Real.windowBound`: the extremal sequence `u 0 = B`, `u (j + 1) = √(r max 1 (u j))` of this
  recursion, and `Real.windowBound_le_mul_sqrt`: `windowBound B r K ≤ c √r` under the same
  conditions.

## References

* [Ora] F. Orabona, *A Modern Introduction to Online Learning*, arXiv:1912.13213v10.
* [JOA10] T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement
  learning*, Journal of Machine Learning Research 11 (2010).
* [LCCWC24] G. Li, C. Cai, Y. Chen, Y. Wei and Y. Chi, *Is Q-learning minimax optimal? A tight
  sample complexity analysis*, Operations Research (2024), arXiv:2102.06548.
-/

public section

open Filter Topology

namespace Real

/-- For `x ≥ 0`, `x * √(y / x) = √(y * x)`. -/
theorem mul_sqrt_div_eq_sqrt_mul (y : ℝ) {x : ℝ} (hx : 0 ≤ x) : x * √(y / x) = √(y * x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  calc x * √(y / x)
  _ = √(x ^ 2) * √(y / x) := by rw [sqrt_sq hx.le]
  _ = √(y * x) := by
    rw [← sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp

/-- For `b ≥ 0` and `η = √(2 a / b)`, `a / η + η b / 2 = √(2 b a)`: this learning rate balances the
two terms of a regret bound `a / η + η b / 2`. -/
theorem div_sqrt_add_sqrt_mul_div_two (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    a / √(2 * a / b) + √(2 * a / b) * b / 2 = √(2 * b * a) := by
  -- for `a ≤ 0`, both sides vanish
  rcases le_or_gt a 0 with ha | ha
  · have h2a : 2 * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos zero_le_two ha
    rw [sqrt_eq_zero'.2 (div_nonpos_of_nonpos_of_nonneg h2a hb),
      sqrt_eq_zero'.2 (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two hb) ha)]
    simp
  rcases hb.eq_or_lt with rfl | hb
  · simp
  have hη : 0 < √(2 * a / b) := sqrt_pos.2 (by positivity)
  have hsq : √(2 * a / b) ^ 2 = 2 * a / b := sq_sqrt (by positivity)
  -- `a / η = η b / 2` and `√(2 b a) = b η`
  have h : a / √(2 * a / b) = √(2 * a / b) * b / 2 := by
    rw [div_eq_iff hη.ne', show √(2 * a / b) * b / 2 * √(2 * a / b) =
      √(2 * a / b) ^ 2 * b / 2 by ring, hsq]
    field_simp
  rw [h, mul_right_comm 2 b a, ← mul_sqrt_div_eq_sqrt_mul _ hb.le]
  ring

/-- The square root is at most linear with slope `c ≥ 0` from `1 / c ^ 2` on: if `1 ≤ c ^ 2 * x`,
then `√x ≤ c * x`. -/
theorem sqrt_le_mul_of_one_le_sq_mul {c x : ℝ} (hc : 0 ≤ c) (h : 1 ≤ c ^ 2 * x) : √x ≤ c * x := by
  have hx : 0 ≤ x := (pos_of_mul_pos_right (one_pos.trans_le h) (sq_nonneg c)).le
  rw [sqrt_le_left (by positivity)]
  nlinarith

/-- The inequality between the geometric and arithmetic means of `x` and `x + 1`:
`√x √(x + 1) ≤ x + 1 / 2` for `x ≥ 0`. -/
theorem sqrt_mul_sqrt_add_one_le {x : ℝ} (hx : 0 ≤ x) : √x * √(x + 1) ≤ x + 1 / 2 := by
  rw [← sqrt_mul hx]
  linarith [sqrt_mul_le_half_add hx (by linarith : 0 ≤ x + 1)]

/-- A lower bound on the increments of the square root: `1 / (2 √(x + 1)) ≤ √(x + 1) - √x` for
`x ≥ 0`. -/
theorem one_div_two_mul_sqrt_add_one_le_sqrt_add_one_sub_sqrt {x : ℝ} (hx : 0 ≤ x) :
    1 / (2 * √(x + 1)) ≤ √(x + 1) - √x := by
  have ha := sq_sqrt (show 0 ≤ x + 1 by linarith)
  have ha0 : 0 < √(x + 1) := sqrt_pos.2 (by linarith)
  have hab := sqrt_mul_sqrt_add_one_le hx
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- An upper bound on the increments of the square root: `√(x + 1) - √x ≤ 1 / (2 √x)` for
`x > 0`. -/
theorem sqrt_add_one_sub_sqrt_le_one_div_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    √(x + 1) - √x ≤ 1 / (2 * √x) := by
  have hb := sq_sqrt hx.le
  have hb0 : 0 < √x := sqrt_pos.2 hx
  have hab := sqrt_mul_sqrt_add_one_le hx.le
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- An upper bound on the increments of the square root that also holds at `0`:
`√(x + 1) - √x ≤ 1 / √(x + 1)` for `x ≥ 0`. -/
theorem sqrt_add_one_sub_sqrt_le_one_div_sqrt_add_one {x : ℝ} (hx : 0 ≤ x) :
    √(x + 1) - √x ≤ 1 / √(x + 1) := by
  have ha := sq_sqrt (show 0 ≤ x + 1 by linarith)
  have hb := sq_sqrt hx
  have ha0 : 0 < √(x + 1) := sqrt_pos.2 (by linarith)
  have hab : √x ≤ √(x + 1) := sqrt_le_sqrt (by linarith)
  rw [le_div_iff₀ ha0]
  nlinarith [mul_le_mul_of_nonneg_left hab (sqrt_nonneg x)]

/-- `x ↦ -(2 √x)⁻¹` has derivative `(4 x √x)⁻¹` at `x > 0`. -/
theorem hasDerivAt_neg_inv_two_mul_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y ↦ -(2 * √y)⁻¹) (4 * x * √x)⁻¹ x := by
  have hs : 0 < √x := sqrt_pos.2 hx
  have h1 : HasDerivAt (fun y ↦ 2 * √y) (2 * (1 / (2 * √x))) x :=
    HasDerivAt.const_mul 2 (hasDerivAt_sqrt hx.ne')
  have h := HasDerivAt.neg (HasDerivAt.inv h1 (by positivity))
  convert h using 1
  rw [mul_pow, sq_sqrt hx.le]
  field_simp
  ring

/-- `(1 + √x) / x → 0` as `x → ∞`. -/
theorem tendsto_one_add_sqrt_div_atTop : Tendsto (fun x : ℝ ↦ (1 + √x) / x) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.add (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards with x
  rw [add_div, sqrt_div_self', one_div, Function.comp_apply, one_div]

/-- The root of a quadratic inequality: `x² ≤ b x + c` with `b, c ≥ 0` forces `x ≤ b + √c`.

Adapted from the formalization in the paper project RemyDegenne/Essakine2026Tight (same author),
file `ForLMLExplore/Analysis/Real/Sqrt.lean`. -/
theorem le_add_sqrt_of_sq_le {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : x ^ 2 ≤ b * x + c) :
    x ≤ b + √c := by
  by_contra! hlt
  have hs := sq_sqrt hc
  have hs0 := sqrt_nonneg c
  -- `(x - √c) (x - b - √c) > 0` and `√c (2 x - b - 2 √c) ≥ 0` add up to `x² - b x > c`
  nlinarith [mul_pos (show 0 < x - √c by linarith) (show 0 < x - b - √c by linarith),
    mul_nonneg hs0 (show 0 ≤ 2 * x - b - 2 * √c by linarith)]

/-- **An implicit bound solved** [Ora, Lemma 4.29]: for `a ≥ 0`, `x - √(a x + b) ≤ c` forces
`x ≤ a / 2 + c + √(a² / 4 + b + a c)`.

It makes explicit the regret bounds that contain the losses of the algorithm on both sides, as the
`L⋆` bounds for self-bounded losses. Unlike [Ora], it needs no sign condition on `x`, `b` or
`c`. -/
theorem le_div_two_add_add_sqrt_of_sub_sqrt_le {x a b c : ℝ} (ha : 0 ≤ a)
    (h : x - √(a * x + b) ≤ c) : x ≤ a / 2 + c + √(a ^ 2 / 4 + b + a * c) := by
  rcases le_or_gt x c with hxc | hxc
  · linarith [sqrt_nonneg (a ^ 2 / 4 + b + a * c)]
  -- for `x > c`, `(x - c)² ≤ a (x - c) + (a c + b)`, so `x - c` is at most the larger root
  have hsq : (x - c) ^ 2 ≤ a * x + b := (le_sqrt' (by linarith)).1 (by linarith)
  have := le_sqrt_of_sq_le (show (x - c - a / 2) ^ 2 ≤ a ^ 2 / 4 + b + a * c by nlinarith)
  linarith

/-- **An implicit bound solved** [Ora, Lemma 4.29], in its simpler form: for `a ≥ 0`,
`x - √(a x + b) ≤ c` forces `x ≤ a + c + √(b + a c)`. -/
theorem le_add_add_sqrt_of_sub_sqrt_le {x a b c : ℝ} (ha : 0 ≤ a) (h : x - √(a * x + b) ≤ c) :
    x ≤ a + c + √(b + a * c) := by
  have h2 : √(a ^ 2 / 4) = a / 2 := by
    rw [show a ^ 2 / 4 = (a / 2) ^ 2 by ring, sqrt_sq (by positivity)]
  have := sqrt_add_le_add_sqrt (a ^ 2 / 4) (b + a * c)
  rw [← add_assoc] at this
  linarith [le_div_two_add_add_sqrt_of_sub_sqrt_le ha h]

/-- For `A ≥ 1`, `√(2 A) - 1 ≤ √(2 A - 1) * (1 - 1 / (2 A))`. It is the last step of the lower
bound of unconstrained online linear optimization [Ora, Theorem 5.8], where [Ora] uses it without
proof. -/
theorem sqrt_two_mul_sub_one_le {A : ℝ} (hA : 1 ≤ A) :
    √(2 * A) - 1 ≤ √(2 * A - 1) * (1 - 1 / (2 * A)) := by
  set r := √(2 * A - 1)
  have hr : 1 ≤ r := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt (by linarith)
  have hr2 : r ^ 2 = 2 * A - 1 := sq_sqrt (by linarith)
  have h2A : 2 * A = r ^ 2 + 1 := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [h2A, sub_le_iff_le_add, show r * (1 - 1 / (r ^ 2 + 1)) = r ^ 3 / (r ^ 2 + 1) by
    field_simp; ring]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [div_add_one (by positivity), div_pow, le_div_iff₀ (by positivity)]
  have hr1 : 0 ≤ r - 1 := by linarith
  nlinarith [mul_nonneg (mul_nonneg hr0.le hr0.le) (mul_nonneg hr1 (sq_nonneg r))]

open Finset in
/-- By the Cauchy–Schwarz inequality, `∑_{i ∈ s} √(g i) ≤ √(#s ∑_{i ∈ s} g i)` for `g ≥ 0` on
`s`. -/
theorem sum_sqrt_le_sqrt_card_mul_sum {ι : Type*} {s : Finset ι} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, √(g i) ≤ √(#s * ∑ i ∈ s, g i) := by
  have h := sum_mul_le_sqrt_mul_sqrt s (fun _ ↦ (1 : ℝ)) fun i ↦ √(g i)
  rw [sum_congr rfl fun i hi ↦ sq_sqrt (hg i hi)] at h
  simpa [sqrt_mul (Nat.cast_nonneg _)] using h

open Finset in
/-- `∑_{i ∈ s} |g i (σ i)| ≤ √#s √(∑_{i ∈ s} ∑_k g i k ²)` for `g : ι → κ → ℝ`, `σ : ι → κ` and a
finite type `κ`. -/
theorem sum_abs_le_sqrt_card_mul_sqrt_sum_sum_sq {ι κ : Type*} [Fintype κ] (s : Finset ι)
    (g : ι → κ → ℝ) (σ : ι → κ) :
    ∑ i ∈ s, |g i (σ i)| ≤ √(#s : ℝ) * √(∑ i ∈ s, ∑ k, g i k ^ 2) := by
  -- Cauchy–Schwarz over `s`, then each `g i (σ i) ^ 2` is one term of `∑ k, g i k ^ 2`
  simp_rw [← sqrt_sq_eq_abs, ← sqrt_mul (Nat.cast_nonneg _)]
  refine (sum_sqrt_le_sqrt_card_mul_sum fun i _ ↦ sq_nonneg _).trans
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by simp)))
  exact single_le_sum (f := fun k ↦ g i k ^ 2) (fun k _ ↦ sq_nonneg _) (mem_univ (σ i))

/-- The function `t ↦ r / (L √(t + 1))` on `ℕ` is nonincreasing, for `r ≥ 0` and `L > 0`. -/
theorem antitone_div_mul_sqrt_add_one {r L : ℝ} (hr : 0 ≤ r) (hL : 0 < L) :
    Antitone fun t : ℕ ↦ r / (L * √((t : ℝ) + 1)) := fun s t hst ↦ by
  dsimp only
  gcongr

/-- `∑_{j < n} 1 / √(j + 1) ≤ 2 √n`. -/
theorem sum_range_inv_sqrt_add_one_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (√((j : ℝ) + 1))⁻¹ ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := one_div_two_mul_sqrt_add_one_le_sqrt_add_one_sub_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have h2 : (√((n : ℝ) + 1))⁻¹ = 2 * (1 / (2 * √((n : ℝ) + 1))) := by ring
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- `∑_{j < n} 1 / √(max 1 j) ≤ 2 √n + 1`, the sum of inverse square roots with the index clipped
at `1`. -/
theorem sum_range_inv_sqrt_max_one_le (n : ℕ) :
    ∑ j ∈ Finset.range n, (√(max 1 (j : ℝ)))⁻¹ ≤ 2 * √n + 1 := by
  rcases n with _ | n
  · simp
  rw [LMLExplore.sum_range_succ_comp_max_one (fun x : ℝ ↦ (√x)⁻¹), sqrt_one, inv_one]
  have := sum_range_inv_sqrt_add_one_le n
  have : √(n : ℝ) ≤ √((n + 1 : ℕ) : ℝ) := sqrt_le_sqrt (by simp)
  linarith

/-- One step of the doubling bound: for `0 ≤ Z`, `0 ≤ z` and `z ≤ max 1 Z`,
`z / √(max 1 Z) ≤ (√2 + 1) (√(Z + z) - √Z)`. -/
private theorem div_sqrt_max_one_le_mul_sqrt_add_sub_sqrt {Z z : ℝ} (hZ : 0 ≤ Z) (hz : 0 ≤ z)
    (hzZ : z ≤ max 1 Z) : z / √(max 1 Z) ≤ (√2 + 1) * (√(Z + z) - √Z) := by
  have hM : 0 < √(max 1 Z) := sqrt_pos.2 (lt_max_of_lt_left one_pos)
  have hd : 0 ≤ √(Z + z) - √Z := sub_nonneg.2 (sqrt_le_sqrt (by linarith))
  -- `√(Z + z) + √Z ≤ √(2 M) + √M` for `M = max 1 Z`, since `Z ≤ M` and `z ≤ M`
  have h1 : √(Z + z) ≤ √2 * √(max 1 Z) := by
    rw [← sqrt_mul zero_le_two]
    exact sqrt_le_sqrt (by linarith [le_max_right 1 Z])
  have h2 : √Z ≤ √(max 1 Z) := sqrt_le_sqrt (le_max_right _ _)
  have ha := sq_sqrt (show 0 ≤ Z + z by linarith)
  have hb := sq_sqrt hZ
  rw [div_le_iff₀ hM]
  calc z = (√(Z + z) - √Z) * (√(Z + z) + √Z) := by nlinarith
    _ ≤ (√(Z + z) - √Z) * ((√2 + 1) * √(max 1 Z)) := by gcongr; linarith
    _ = (√2 + 1) * (√(Z + z) - √Z) * √(max 1 Z) := by ring

/-- **The doubling bound** [JOA10, Lemma 19]: if `0 ≤ z k ≤ max 1 (Z k)` for every `k < n`, where
`Z k = ∑_{i < k} z i`, then `∑_{k < n} z k / √(max 1 (Z k)) ≤ (√2 + 1) √(Z n)`. -/
theorem sum_div_sqrt_max_one_le {z : ℕ → ℝ} {n : ℕ} (hz : ∀ k < n, 0 ≤ z k)
    (hzZ : ∀ k < n, z k ≤ max 1 (∑ i ∈ Finset.range k, z i)) :
    ∑ k ∈ Finset.range n, z k / √(max 1 (∑ i ∈ Finset.range k, z i)) ≤
      (√2 + 1) * √(∑ k ∈ Finset.range n, z k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hZ : 0 ≤ ∑ i ∈ Finset.range n, z i :=
      Finset.sum_nonneg fun i hi ↦ hz i (by simp at hi; omega)
    have hstep := div_sqrt_max_one_le_mul_sqrt_add_sub_sqrt hZ (hz n n.lt_succ_self)
      (hzZ n n.lt_succ_self)
    have ih' := ih (fun k hk ↦ hz k (by omega)) (fun k hk ↦ hzZ k (by omega))
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

/-- One step of the square-root recursion: if `y ≤ √(r max 1 x)` with `0 ≤ r`, then either
`y ≤ √r`, or `x > 1` and `y ^ 2 ≤ r x`. -/
private lemma le_sqrt_or_sq_le_mul_of_le_sqrt_mul_max {r x y : ℝ} (hr₀ : 0 ≤ r)
    (hy : y ≤ √(r * max 1 x)) : y ≤ √r ∨ (1 < x ∧ √r < y ∧ y ^ 2 ≤ r * x) := by
  rcases le_or_gt y √r with h | h
  · exact .inl h
  rcases le_or_gt x 1 with hx | hx
  · rw [max_eq_left hx, mul_one] at hy
    exact absurd hy (not_le.2 h)
  · rw [max_eq_right hx.le] at hy
    refine .inr ⟨hx, h, ?_⟩
    calc y ^ 2 ≤ √(r * x) ^ 2 := pow_le_pow_left₀ ((sqrt_nonneg _).trans h.le) hy 2
      _ = r * x := sq_sqrt (by positivity)

/-- **The square-root recursion** [LCCWC24, Appendix B.4]. Let `0 ≤ r ≤ 1` and `c ≥ 1`, and let
`u` satisfy `u (k + 1) ≤ √(r max 1 (u k))` for every `k < K`, with `K ≥ 1` and `u 0 ≤ c ^ 2 ^ K`.
Then `u K ≤ c √r`: as long as `u k > 1`, the recursion gives `u (k + 1) ^ 2 ≤ r u k`, so that
`u k ^ 2 ^ k ≤ r ^ (2 ^ k - 1) u 0`, and once `u k ≤ 1`, the next terms are at most `√r`. With
`u` the bounds on the errors on dyadic windows of iterations, it solves the recursion of the
errors of synchronous TD learning. -/
theorem le_mul_sqrt_of_le_sqrt_mul_max {u : ℕ → ℝ} {r c : ℝ} {K : ℕ} (hr₀ : 0 ≤ r) (hr : r ≤ 1)
    (hc : 1 ≤ c) (hK : 1 ≤ K) (hu : ∀ k < K, u (k + 1) ≤ √(r * max 1 (u k)))
    (h0 : u 0 ≤ c ^ 2 ^ K) :
    u K ≤ c * √r := by
  -- either `u k ≤ √r`, or `u k ^ 2 ^ k ≤ r ^ (2 ^ k - 1) c ^ 2 ^ K` with `u k > √r`
  have claim (k : ℕ) (hk : k ≤ K) :
      u k ≤ √r ∨ (√r < u k ∧ u k ^ 2 ^ k ≤ r ^ (2 ^ k - 1) * c ^ 2 ^ K) := by
    induction k with
    | zero =>
      rcases le_or_gt (u 0) √r with h | h
      · exact .inl h
      · exact .inr ⟨h, by simpa using h0⟩
    | succ k ih =>
      rcases le_sqrt_or_sq_le_mul_of_le_sqrt_mul_max hr₀ (hu k (by omega)) with h | ⟨hx, hy, hsq⟩
      · exact .inl h
      refine .inr ⟨hy, ?_⟩
      rcases ih (by omega) with h | ⟨-, h⟩
      · exact absurd (h.trans (sqrt_le_one.2 hr)) (not_le.2 hx)
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc u (k + 1) ^ 2 ^ (k + 1) = (u (k + 1) ^ 2) ^ 2 ^ k := by rw [← pow_mul, pow_succ']
        _ ≤ (r * u k) ^ 2 ^ k := pow_le_pow_left₀ (sq_nonneg _) hsq _
        _ = r ^ 2 ^ k * u k ^ 2 ^ k := mul_pow _ _ _
        _ ≤ r ^ 2 ^ k * (r ^ (2 ^ k - 1) * c ^ 2 ^ K) := by gcongr
        _ = r ^ (2 ^ (k + 1) - 1) * c ^ 2 ^ K := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            rw [pow_succ]
            omega
  rcases claim K le_rfl with h | ⟨h, hK'⟩
  · exact h.trans (le_mul_of_one_le_left (sqrt_nonneg _) hc)
  -- `r ^ (2 ^ K - 1) ≤ r ^ 2 ^ (K - 1) = √r ^ 2 ^ K`, so that `u K ^ 2 ^ K ≤ (c √r) ^ 2 ^ K`
  have hpow : r ^ (2 ^ K - 1) ≤ √r ^ 2 ^ K := by
    obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
    rw [pow_succ', pow_mul, sq_sqrt hr₀]
    exact pow_le_pow_of_le_one hr₀ hr (by have := @Nat.one_le_two_pow j; omega)
  refine (pow_le_pow_iff_left₀ (h.le.trans' (sqrt_nonneg _)) (by positivity)
    (pow_ne_zero K two_ne_zero)).1 ?_
  calc u K ^ 2 ^ K ≤ r ^ (2 ^ K - 1) * c ^ 2 ^ K := hK'
    _ ≤ √r ^ 2 ^ K * c ^ 2 ^ K := by gcongr
    _ = (c * √r) ^ 2 ^ K := by rw [mul_pow, mul_comm]

/-- The extremal sequence of the square-root recursion `Real.le_mul_sqrt_of_le_sqrt_mul_max`:
`windowBound B r 0 = B` and `windowBound B r (j + 1) = √(r max 1 (windowBound B r j))`. It is the
sequence of the bounds on the errors of synchronous Q-learning and TD learning on dyadic windows
of iterations [LCCWC24, Appendix C]. -/
noncomputable def windowBound (B r : ℝ) : ℕ → ℝ
  | 0 => B
  | j + 1 => √(r * max 1 (windowBound B r j))

/-- The first term of `windowBound B r` is the initial bound `B`. -/
@[simp]
theorem windowBound_zero (B r : ℝ) : windowBound B r 0 = B := by
  rw [windowBound]

/-- The term `j + 1` of `windowBound B r` is `√(r max 1 (windowBound B r j))`. -/
@[simp]
theorem windowBound_succ (B r : ℝ) (j : ℕ) :
    windowBound B r (j + 1) = √(r * max 1 (windowBound B r j)) := by
  rw [windowBound]

/-- The terms of `windowBound B r` are nonnegative when the initial bound is. -/
theorem windowBound_nonneg {B : ℝ} (hB : 0 ≤ B) (r : ℝ) (j : ℕ) : 0 ≤ windowBound B r j := by
  cases j with
  | zero => rwa [windowBound_zero]
  | succ j => rw [windowBound_succ]; exact Real.sqrt_nonneg _

/-- If `0 ≤ r ≤ 1`, `c ≥ 1`, `K ≥ 1` and `B ≤ c ^ 2 ^ K`, then `windowBound B r K ≤ c √r`. -/
theorem windowBound_le_mul_sqrt {B r c : ℝ} {K : ℕ} (hr₀ : 0 ≤ r) (hr : r ≤ 1) (hc : 1 ≤ c)
    (hK : 1 ≤ K) (hB : B ≤ c ^ 2 ^ K) : windowBound B r K ≤ c * √r :=
  le_mul_sqrt_of_le_sqrt_mul_max hr₀ hr hc hK (fun k _ ↦ (windowBound_succ B r k).le)
    ((windowBound_zero B r).trans_le hB)

end Real
