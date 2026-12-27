/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DTracking.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import LMLExplore.SequentialLearning.VectorEmpiricalMean

/-!
# The tracking error of D-tracking

At round `k`, the D-tracking rule of Garivier and Kaufmann (2016) follows a target allocation
computed from the data (`Identification/DTracking/Basic.lean`). When the targets converge, the
proportions of pulls converge to the same limit (`Identification/Tracking.lean`). This file bounds
the difference between the number of pulls `N_a(n)` and the current target `n w_a(n)`, for targets
`w(k) = W(x(k))` that are a Lipschitz function `W` of the empirical means `x(k)`, close to the means
`m` from some round `n₀` on. The observations of the arm `a`, or a statistic of them, are vectors of
a normed space `E a`, and the noise `M(n)` has the coordinates `M_a(n) = N_a(n) (x_a(n) - m_a)`.

The bound is a constant plus a multiple of a bound `L` of the *lag* of the noise,
`max_{u < n} (2 Λ / c ‖M(n) - M(u)‖ - c / 2 (n - u))`, in which `Λ` is the Lipschitz constant of `W`
and `c` a positive lower bound of the entries of `W(m)`. The term `- c / 2 (n - u)` is negative and
linear in `n - u`, while the increments of a random walk are of order `√(n - u)`. The threshold of
the forced exploration does not appear in the bound. This is the deterministic part of the analysis
of the second-order term of the expected number of samples of D-tracking
[EVR26, Note 67, Section 5]. The statements are about one sequence of actions, with
`N_a(n) = pullCount A a n ω` and `K = Fintype.card α`, and the last section applies them to the runs
of `dTracking`.

## Main statements

For a sequence of actions that follows the rule with targets `w(k)` and the exploration threshold
`g k` from round `n₀` on, a probability vector `l` with entries at least `c`, targets
`c / (8 K)`-close to `l` and `g k ≤ c / (4 K) k` for `k ≥ n₀`:

* `mul_div_two_le_pullCount`: linear counts, `c n / 2 ≤ N_a(n)` when `4 K (n₀ + 1) ≤ c n`.
* `pullCount_sub_mul_le_one_add`, `abs_pullCount_sub_mul_le_mul_one_add`: if `c > 0`, the targets
  are probability vectors, `16 K (n₀ + 1) ≤ c² n` and `u w_a(u) - n w_a(n) ≤ L` for `n₀ ≤ u < n`,
  then `N_a(n) - n w_a(n) ≤ 1 + L`, and `|N_a(n) - n w_a(n)| ≤ (K - 1) (1 + L)` if this holds for
  every arm.

For targets `W(x(k))`, with `W` a `Λ`-Lipschitz function on the closed ball of center `m` and radius
`ε`, `8 Λ ε ≤ c²`, `W(m)` a probability vector with entries at least `c > 0`, and empirical means
in the ball from round `n₀` on:

* `mul_div_two_le_pullCount_of_lipschitzOnWith`: linear counts.
* `mul_apply_sub_mul_apply_le`: the lag of the targets,
  `u W_a(x(u)) - n W_a(x(n)) ≤ 2 Λ / c ‖M(n) - M(u)‖ - c / 2 (n - u)` for `u ≤ n`, when every arm
  has at least `c n / 2` pulls at time `n`.
* `abs_pullCount_sub_mul_le_of_lipschitzOnWith`: the tracking error,
  `|N_a(n) - n W_a(x(n))| ≤ (K - 1) (1 + L)` when `16 K (n₀ + 1) ≤ c² n` and
  `2 Λ / c ‖M(n) - M(u)‖ - c / 2 (n - u) ≤ L` for `n₀ ≤ u < n`, for `W` with values of sum `1` on
  the ball. This is the deterministic part of [EVR26, Note 67, Proposition 4].
* `mul_add_sum_apply_le`: when every arm has at least `c n / 2` pulls at time `n`, if a function `V`
  is at `x(n)` at least its first-order expansion at `m` with derivative `∑_a W_a(m) G_a`, up to a
  quadratic error, then `n V(m) + ∑_a G_a(M_a(n))` is at most `n V(x(n))` plus a multiple of the
  tracking error and a multiple of `‖M(n)‖² / n`. For `V` the value of a pure exploration game and
  `W` its optimal allocation, this compares `n V(x(n))` with a random walk of drift `V(m)`, as in
  the proof of [EVR26, Note 67, (5.1)].

In the namespace `LMLExplore.Identification.DTracking`, almost surely along every run of
`dTracking w hw`:

* `mul_div_two_le_pullCount`, `abs_pullCount_sub_mul_le`: the linear counts and the tracking error.

## Implementation notes

The linear counts are a consequence of `abs_pullCount_sub_mul_le` of `Identification/Tracking.lean`.
For the tracking error, let `u` be the time of the last pull of an arm `a` before `n`. As the counts
are linear, `u` is large, so that no arm is in deficit at time `u` and the pull is not forced. Hence
`N_a(n) = N_a(u) + 1 ≤ u w_a(u) + 1`. An arm is then ahead of its target by at most `1 + L`, and the
excesses of the arms sum to zero.

The empirical means enter through the equations `N_a(k) (x_a(k) - m_a) = M_a(k)`, as in
`SequentialLearning/VectorEmpiricalMean.lean`, which bounds their change between two times.

The statements are adapted from
`EValuesResearch/Results/SecondOrderIdentification/TrackingError.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, and its Lean development.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Section 3.1.
-/

public section

open Finset Learning MeasureTheory Metric
open scoped NNReal

namespace LMLExplore.Identification

variable {α Ω : Type*} [Fintype α] [DecidableEq α] {A : ℕ → Ω → α} {ω : Ω} {g : ℕ → ℝ} {c L : ℝ}
  {n₀ n : ℕ}

/-! ### Targets close to an allocation with positive entries -/

section Targets

variable {w : ℕ → α → ℝ} {l : α → ℝ}

omit [DecidableEq α] in
/-- A lower bound `c` of the entries of a probability vector satisfies `K c ≤ 1`. -/
private lemma card_mul_le_one (hl : ∀ a, c ≤ l a) (hl1 : ∑ a, l a = 1) :
    Fintype.card α * c ≤ 1 := by
  simpa [hl1] using card_nsmul_le_sum univ l c fun a _ ↦ hl a

omit [DecidableEq α] in
/-- A lower bound `c` of the entries of a probability vector is at most `1`. -/
private lemma le_one_of_forall_le [Nonempty α] (hl : ∀ a, c ≤ l a) (hl1 : ∑ a, l a = 1) :
    c ≤ 1 := by
  have hK : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  nlinarith [card_mul_le_one hl hl1]

omit [DecidableEq α] in
/-- The times `n` with `4 K (n₀ + 1) ≤ c n` are after `n₀`. -/
private lemma le_of_mul_add_one_le [Nonempty α] (hl : ∀ a, c ≤ l a) (hl1 : ∑ a, l a = 1)
    (hn : 4 * Fintype.card α * (n₀ + 1) ≤ c * n) : n₀ ≤ n := by
  have h1 : c * n ≤ n := mul_le_of_le_one_left (Nat.cast_nonneg n) (le_one_of_forall_le hl hl1)
  have h2 : (n₀ : ℝ) + 1 ≤ Fintype.card α * (n₀ + 1) :=
    le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 Fintype.card_pos)
  exact_mod_cast (by linarith : (n₀ : ℝ) ≤ n)

omit [DecidableEq α] in
/-- The times `n` with `16 K (n₀ + 1) ≤ c² n` satisfy `4 K (n₀ + 1) ≤ c n`. -/
private lemma mul_add_one_le_of_le_sq_mul [Nonempty α] (hc : 0 < c) (hl : ∀ a, c ≤ l a)
    (hl1 : ∑ a, l a = 1) (hn : 16 * Fintype.card α * (n₀ + 1) ≤ c ^ 2 * n) :
    4 * Fintype.card α * (n₀ + 1) ≤ c * n := by
  have h1 : c * (c * n) ≤ c * n := mul_le_of_le_one_left (by positivity)
    (le_one_of_forall_le hl hl1)
  have h2 : (0 : ℝ) ≤ Fintype.card α * (n₀ + 1) := by positivity
  linarith

/-- **Linear counts under D-tracking** [EVR26, Note 67, proof of Proposition 4]. Let `l` be a
probability vector with entries at least `c` and `n₀` a round from which the targets `w k` are
`c / (8 K)`-close to `l` and the exploration threshold satisfies `g k ≤ c / (4 K) k`. Suppose that
from round `n₀` on, the arm played at round `k` has been pulled at most as often as every arm `a` in
deficit (`N_a(k) < g k`), and, if no arm is in deficit, maximizes `k w k a - N_a(k)`. Then
`c n / 2 ≤ N_a(n)` for every arm `a` and every `n` with `4 K (n₀ + 1) ≤ c n`. -/
theorem mul_div_two_le_pullCount (hl : ∀ a, c ≤ l a) (hl1 : ∑ a, l a = 1)
    (hforced : ∀ k ≥ n₀, ∀ a, (pullCount A a k ω : ℝ) < g k →
      pullCount A (A k ω) k ω ≤ pullCount A a k ω)
    (htrack : ∀ k ≥ n₀, (∀ a, g k ≤ pullCount A a k ω) → ∀ a,
      k * w k a - pullCount A a k ω ≤ k * w k (A k ω) - pullCount A (A k ω) k ω)
    (hw : ∀ k ≥ n₀, ∀ a, |w k a - l a| ≤ c / (8 * Fintype.card α))
    (hg : ∀ k ≥ n₀, g k ≤ c / (4 * Fintype.card α) * k)
    (hn : 4 * Fintype.card α * (n₀ + 1) ≤ c * n) (a : α) :
    c * n / 2 ≤ pullCount A a n ω := by
  have : Nonempty α := ⟨a⟩
  have hK : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  set K : ℝ := (Fintype.card α : ℝ)
  have hKn₀ : 0 ≤ K * n₀ := by positivity
  have hc : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c * (n : ℝ)) (Nat.cast_nonneg n)
  have h := (abs_le.1 (abs_pullCount_sub_mul_le (fun b ↦ hc.le.trans (hl b)) hl1 hforced htrack hw
    (fun k hk ↦ (hg k hk).trans_eq (by ring)) (le_of_mul_add_one_le hl hl1 hn) a)).1
  have hmax : max (n₀ : ℝ) (2 * (c / (8 * K)) * n + 1) ≤ c * n / (2 * K) := by
    rw [max_le_iff, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    refine ⟨by linarith, ?_⟩
    calc (2 * (c / (8 * K)) * n + 1) * (2 * K) = c * n / 2 + 2 * K := by field_simp; ring
      _ ≤ c * n := by linarith
  have hrest : (K - 1) * max (n₀ : ℝ) (2 * (c / (8 * K)) * n + 1) ≤ c * n / 2 :=
    calc (K - 1) * max (n₀ : ℝ) (2 * (c / (8 * K)) * n + 1) ≤ K * (c * n / (2 * K)) := by
          gcongr
          linarith
      _ = c * n / 2 := by field_simp
  linarith [mul_le_mul_of_nonneg_left (hl a) (Nat.cast_nonneg (α := ℝ) n)]

/-- **The arms ahead of their target under D-tracking** [EVR26, Note 67, proof of Proposition 4].
Let `l` be a probability vector with entries at least `c > 0` and `n₀` a round from which the
targets `w k` are probability vectors `c / (8 K)`-close to `l` and the exploration threshold
satisfies `g k ≤ c / (4 K) k`. Suppose that from round `n₀` on, the arm played at round `k` has been
pulled at most as often as every arm `a` in deficit (`N_a(k) < g k`), and, if no arm is in deficit,
maximizes `k w k a - N_a(k)`. Let `16 K (n₀ + 1) ≤ c² n`. If `u w u a - n w n a ≤ L` for
`n₀ ≤ u < n`, then `N_a(n) - n w n a ≤ 1 + L`. -/
theorem pullCount_sub_mul_le_one_add (hc : 0 < c) (hl : ∀ a, c ≤ l a) (hl1 : ∑ a, l a = 1)
    (hforced : ∀ k ≥ n₀, ∀ a, (pullCount A a k ω : ℝ) < g k →
      pullCount A (A k ω) k ω ≤ pullCount A a k ω)
    (htrack : ∀ k ≥ n₀, (∀ a, g k ≤ pullCount A a k ω) → ∀ a,
      k * w k a - pullCount A a k ω ≤ k * w k (A k ω) - pullCount A (A k ω) k ω)
    (hw1 : ∀ k ≥ n₀, ∑ a, w k a = 1)
    (hw : ∀ k ≥ n₀, ∀ a, |w k a - l a| ≤ c / (8 * Fintype.card α))
    (hg : ∀ k ≥ n₀, g k ≤ c / (4 * Fintype.card α) * k)
    (hn : 16 * Fintype.card α * (n₀ + 1) ≤ c ^ 2 * n) {a : α}
    (hL : ∀ u ≥ n₀, u < n → u * w u a - n * w n a ≤ L) :
    (pullCount A a n ω : ℝ) - n * w n a ≤ 1 + L := by
  have : Nonempty α := ⟨a⟩
  have hK : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have hc1 := le_one_of_forall_le hl hl1
  have hKn₀ : (0 : ℝ) ≤ Fintype.card α * n₀ := by positivity
  have hcount {k : ℕ} (hk : 4 * Fintype.card α * (n₀ + 1) ≤ c * k) (b : α) :
      c * k / 2 ≤ pullCount A b k ω :=
    mul_div_two_le_pullCount hl hl1 hforced htrack hw hg hk b
  -- The arm `a` has at least `8 K (n₀ + 1) / c` pulls, so that its last pull `u` is late.
  have hNa : 8 * Fintype.card α * (n₀ + 1) ≤ c * pullCount A a n ω := by
    nlinarith [hcount (mul_add_one_le_of_le_sq_mul hc hl hl1 hn) a]
  have hpos : 0 < pullCount A a n ω := by
    exact_mod_cast pos_of_mul_pos_right (by linarith : 0 < c * (pullCount A a n ω : ℝ)) hc.le
  obtain ⟨u, hun, hua, hNu⟩ := exists_lt_action_eq_and_pullCount_eq (Nat.sub_one_lt hpos.ne')
  have hNu' : (pullCount A a n ω : ℝ) = pullCount A a u ω + 1 := by
    rw [hNu, Nat.cast_pred hpos, sub_add_cancel]
  have hu : 4 * Fintype.card α * (n₀ + 1) ≤ c * u := by
    have : (pullCount A a u ω : ℝ) ≤ u := Nat.cast_le.2 (pullCount_le a u ω)
    nlinarith
  have hn₀u := le_of_mul_add_one_le hl hl1 hu
  -- No arm is in deficit at time `u`, so that the pull of `a` tracks the target.
  have hfree (b : α) : g u ≤ pullCount A b u ω := by
    refine (hg u hn₀u).trans (le_trans ?_ (hcount hu b))
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  have h := pullCount_action_sub_mul_le_of_forall_le (ε := 0) (hw1 u hn₀u)
    (htrack u hn₀u hfree) (by simp)
  rw [hua] at h
  linarith [hL u hn₀u hun]

/-- **The tracking error of D-tracking, from the lag of the targets**
[EVR26, Note 67, proof of Proposition 4]. Under the assumptions of `pullCount_sub_mul_le_one_add`,
if `u w u a - n w n a ≤ L` for `n₀ ≤ u < n` and for every arm `a`, then
`|N_a(n) - n w n a| ≤ (K - 1) (1 + L)` for every arm `a`. -/
theorem abs_pullCount_sub_mul_le_mul_one_add (hc : 0 < c) (hl : ∀ a, c ≤ l a)
    (hl1 : ∑ a, l a = 1)
    (hforced : ∀ k ≥ n₀, ∀ a, (pullCount A a k ω : ℝ) < g k →
      pullCount A (A k ω) k ω ≤ pullCount A a k ω)
    (htrack : ∀ k ≥ n₀, (∀ a, g k ≤ pullCount A a k ω) → ∀ a,
      k * w k a - pullCount A a k ω ≤ k * w k (A k ω) - pullCount A (A k ω) k ω)
    (hw1 : ∀ k ≥ n₀, ∑ a, w k a = 1)
    (hw : ∀ k ≥ n₀, ∀ a, |w k a - l a| ≤ c / (8 * Fintype.card α))
    (hg : ∀ k ≥ n₀, g k ≤ c / (4 * Fintype.card α) * k)
    (hn : 16 * Fintype.card α * (n₀ + 1) ≤ c ^ 2 * n)
    (hL : ∀ u ≥ n₀, u < n → ∀ a, u * w u a - n * w n a ≤ L) (a : α) :
    |(pullCount A a n ω : ℝ) - n * w n a| ≤ (Fintype.card α - 1) * (1 + L) := by
  have : Nonempty α := ⟨a⟩
  have hn₀n := le_of_mul_add_one_le hl hl1 (mul_add_one_le_of_le_sq_mul hc hl hl1 hn)
  exact abs_pullCount_sub_mul_le_of_forall_le (hw1 n hn₀n) (fun b ↦
    pullCount_sub_mul_le_one_add hc hl hl1 hforced htrack hw1 hw hg hn
      fun u hu hun ↦ hL u hu hun b) a

end Targets

/-! ### Targets that are a Lipschitz function of the empirical means -/

section Means

variable {E : α → Type*} [∀ a, SeminormedAddCommGroup (E a)] {m : (a : α) → E a}
  {W : ((a : α) → E a) → α → ℝ} {ε : ℝ} {Λ : ℝ≥0}

omit [DecidableEq α] in
/-- On the ball, the targets are `c / (8 K)`-close to the target at the center. -/
private lemma abs_apply_sub_apply_le (hW : LipschitzOnWith Λ W (closedBall m ε))
    (hW1 : ∑ a, W m a = 1) (hc : 0 < c) (hWm : ∀ a, c ≤ W m a) (hΛ : 8 * Λ * ε ≤ c ^ 2)
    {y : (a : α) → E a} (hy : y ∈ closedBall m ε) (a : α) :
    |W y a - W m a| ≤ c / (8 * Fintype.card α) := by
  have hK : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  calc |W y a - W m a| ≤ ‖W y - W m‖ := norm_le_pi_norm (W y - W m) a
    _ ≤ Λ * ‖y - m‖ := hW.norm_sub_le hy (mem_closedBall_self (dist_nonneg.trans hy))
    _ ≤ Λ * ε := by
      gcongr
      exact mem_closedBall_iff_norm.1 hy
    _ ≤ c / (8 * Fintype.card α) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [card_mul_le_one hWm hW1]

variable {x M : ℕ → (a : α) → E a}

/-- **Linear counts under D-tracking, for targets that are a function of the empirical means**
[EVR26, Note 67, part of Proposition 4]. Let `W` be `Λ`-Lipschitz on the closed ball of center `m`
and radius `ε` with `8 Λ ε ≤ c²`, let `W m` be a probability vector with entries at least `c > 0`,
and let `n₀` be a round from which the vectors `x k` are in the ball and the exploration threshold
satisfies `g k ≤ c / (4 K) k`. Suppose that from round `n₀` on, the arm played at round `k` has been
pulled at most as often as every arm `a` in deficit (`N_a(k) < g k`), and, if no arm is in deficit,
maximizes `k W (x k) a - N_a(k)`. Then `c n / 2 ≤ N_a(n)` for every arm `a` and every `n` with
`4 K (n₀ + 1) ≤ c n`. -/
theorem mul_div_two_le_pullCount_of_lipschitzOnWith (hW : LipschitzOnWith Λ W (closedBall m ε))
    (hW1 : ∑ a, W m a = 1) (hc : 0 < c) (hWm : ∀ a, c ≤ W m a) (hΛ : 8 * Λ * ε ≤ c ^ 2)
    (hforced : ∀ k ≥ n₀, ∀ a, (pullCount A a k ω : ℝ) < g k →
      pullCount A (A k ω) k ω ≤ pullCount A a k ω)
    (htrack : ∀ k ≥ n₀, (∀ a, g k ≤ pullCount A a k ω) → ∀ a,
      k * W (x k) a - pullCount A a k ω ≤ k * W (x k) (A k ω) - pullCount A (A k ω) k ω)
    (hg : ∀ k ≥ n₀, g k ≤ c / (4 * Fintype.card α) * k) (hx : ∀ k ≥ n₀, x k ∈ closedBall m ε)
    (hn : 4 * Fintype.card α * (n₀ + 1) ≤ c * n) (a : α) :
    c * n / 2 ≤ pullCount A a n ω :=
  mul_div_two_le_pullCount (w := fun k ↦ W (x k)) hWm hW1 hforced htrack
    (fun k hk ↦ abs_apply_sub_apply_le hW hW1 hc hWm hΛ (hx k hk)) hg hn a

variable [∀ a, NormedSpace ℝ (E a)]

/-- **The lag of the targets** [EVR26, Note 67, proof of Proposition 4]. Let `W` be `Λ`-Lipschitz on
the closed ball of center `m` and radius `ε` with `8 Λ ε ≤ c²`, and let `W m` be a probability
vector with entries at least `c > 0`. Let `x u` and `x n` be the empirical means at the times
`u ≤ n`, both in the ball, and `M k a = N_a(k) (x k a - m a)`. If every arm has at least `c n / 2`
pulls at time `n`, then `u W (x u) a - n W (x n) a ≤ 2 Λ / c ‖M n - M u‖ - c / 2 (n - u)` for every
arm `a`. -/
lemma mul_apply_sub_mul_apply_le (hW : LipschitzOnWith Λ W (closedBall m ε))
    (hW1 : ∑ a, W m a = 1) (hc : 0 < c) (hWm : ∀ a, c ≤ W m a) (hΛ : 8 * Λ * ε ≤ c ^ 2) {u : ℕ}
    (hun : u ≤ n) (hxu : x u ∈ closedBall m ε) (hxn : x n ∈ closedBall m ε)
    (hN : ∀ a, c * n / 2 ≤ pullCount A a n ω)
    (hMu : ∀ a, (pullCount A a u ω : ℝ) • (x u a - m a) = M u a)
    (hMn : ∀ a, (pullCount A a n ω : ℝ) • (x n a - m a) = M n a) (a : α) :
    u * W (x u) a - n * W (x n) a ≤ 2 * Λ / c * ‖M n - M u‖ - c / 2 * (n - u) := by
  have hs : (0 : ℝ) ≤ n - u := sub_nonneg.2 (Nat.cast_le.2 hun)
  -- The target at time `n` is at least `3 c / 4`.
  have hWn : 3 / 4 * c ≤ W (x n) a := by
    have h1 := (abs_le.1 (abs_apply_sub_apply_le hW hW1 hc hWm hΛ hxn a)).1
    have h2 : c / (8 * Fintype.card α) ≤ c / 8 := by
      have : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨a⟩)
      gcongr
      linarith
    linarith [hWm a]
  -- The change of the target between the times `u` and `n`.
  have hchange : u * (W (x u) a - W (x n) a) ≤ 2 * Λ / c * ‖M n - M u‖ + c / 4 * (n - u) :=
    calc u * (W (x u) a - W (x n) a) ≤ u * (Λ * ‖x u - x n‖) := by
          gcongr
          exact ((le_abs_self _).trans (norm_le_pi_norm (W (x u) - W (x n)) a)).trans
            (hW.norm_sub_le hxu hxn)
      _ ≤ n * (Λ * ‖x u - x n‖) := by gcongr
      _ = 2 * Λ / c * (c * n / 2 * ‖x u - x n‖) := by field_simp
      _ ≤ 2 * Λ / c * (‖M n - M u‖ + (n - u) * ε) := by
          gcongr
          refine (mul_norm_sub_le_of_le_pullCount hun hN hMu hMn).trans ?_
          gcongr
          exact mem_closedBall_iff_norm.1 hxu
      _ = 2 * Λ / c * ‖M n - M u‖ + 8 * Λ * ε / (4 * c) * (n - u) := by field_simp; ring
      _ ≤ 2 * Λ / c * ‖M n - M u‖ + c ^ 2 / (4 * c) * (n - u) := by gcongr
      _ = 2 * Λ / c * ‖M n - M u‖ + c / 4 * (n - u) := by field_simp
  linarith [mul_le_mul_of_nonneg_right hWn hs]

/-- **The tracking error of D-tracking** [EVR26, Note 67, part of Proposition 4]. Let `W` be
`Λ`-Lipschitz on the closed ball of center `m` and radius `ε` with `8 Λ ε ≤ c²`, with values of sum
`1` on the ball, and let the entries of `W m` be at least `c > 0`. Let `n₀` be a round from which
the empirical means `x k` are in the ball and the exploration threshold satisfies
`g k ≤ c / (4 K) k`, and let `M k a = N_a(k) (x k a - m a)`. Suppose that from round `n₀` on, the
arm played at round `k` has been pulled at most as often as every arm `a` in deficit
(`N_a(k) < g k`), and, if no arm is in deficit, maximizes `k W (x k) a - N_a(k)`. Let
`16 K (n₀ + 1) ≤ c² n`. If `2 Λ / c ‖M n - M u‖ - c / 2 (n - u) ≤ L` for `n₀ ≤ u < n`, then
`|N_a(n) - n W (x n) a| ≤ (K - 1) (1 + L)` for every arm `a`. -/
theorem abs_pullCount_sub_mul_le_of_lipschitzOnWith (hW : LipschitzOnWith Λ W (closedBall m ε))
    (hW1 : ∀ y ∈ closedBall m ε, ∑ a, W y a = 1) (hc : 0 < c) (hWm : ∀ a, c ≤ W m a)
    (hΛ : 8 * Λ * ε ≤ c ^ 2)
    (hforced : ∀ k ≥ n₀, ∀ a, (pullCount A a k ω : ℝ) < g k →
      pullCount A (A k ω) k ω ≤ pullCount A a k ω)
    (htrack : ∀ k ≥ n₀, (∀ a, g k ≤ pullCount A a k ω) → ∀ a,
      k * W (x k) a - pullCount A a k ω ≤ k * W (x k) (A k ω) - pullCount A (A k ω) k ω)
    (hg : ∀ k ≥ n₀, g k ≤ c / (4 * Fintype.card α) * k) (hx : ∀ k ≥ n₀, x k ∈ closedBall m ε)
    (hM : ∀ k ≥ n₀, ∀ a, (pullCount A a k ω : ℝ) • (x k a - m a) = M k a)
    (hn : 16 * Fintype.card α * (n₀ + 1) ≤ c ^ 2 * n)
    (hL : ∀ u ≥ n₀, u < n → 2 * Λ / c * ‖M n - M u‖ - c / 2 * (n - u) ≤ L) (a : α) :
    |(pullCount A a n ω : ℝ) - n * W (x n) a| ≤ (Fintype.card α - 1) * (1 + L) := by
  have : Nonempty α := ⟨a⟩
  have hm1 := hW1 m (mem_closedBall_self (dist_nonneg.trans (hx n₀ le_rfl)))
  have hn' := mul_add_one_le_of_le_sq_mul hc hWm hm1 hn
  have hn₀n := le_of_mul_add_one_le hWm hm1 hn'
  have hcount := mul_div_two_le_pullCount_of_lipschitzOnWith hW hm1 hc hWm hΛ hforced htrack hg hx
    hn'
  exact abs_pullCount_sub_mul_le_mul_one_add (w := fun k ↦ W (x k)) hc hWm hm1 hforced htrack
    (fun k hk ↦ hW1 _ (hx k hk))
    (fun k hk ↦ abs_apply_sub_apply_le hW hm1 hc hWm hΛ (hx k hk)) hg hn
    (fun u hu hun b ↦ (mul_apply_sub_mul_apply_le hW hm1 hc hWm hΛ hun.le (hx u hu) (hx n hn₀n)
      hcount (hM u hu) (hM n hn₀n) b).trans (hL u hu hun)) a

/-! ### The value of a game at the empirical means -/

variable {y z : (a : α) → E a}

/-- **The value of a game at the empirical means** [EVR26, Note 67, proof of Proposition 4]. Let `W`
be `Λ`-Lipschitz on the closed ball of center `m` and radius `ε`, `y` the empirical means at time
`n`, in the ball, and `z a = N_a(n) (y a - m a)`. Suppose that `V y` is at least
`V m + ∑ a, W m a * G a (y a - m a) - B ‖y - m‖²`, for continuous linear forms `G a` and `B ≥ 0`. If
every arm has at least `c n / 2` pulls, for `c > 0`, and the numbers of pulls differ from `n W y a`
by at most `R`, then `n V m + ∑ a, G a (z a)` is at most `n V y` plus
`(∑ a, ‖G a‖) ε R + 4 (B + Λ ∑ a, ‖G a‖) / c² (‖z‖² / n)`. -/
theorem mul_add_sum_apply_le {V : ((a : α) → E a) → ℝ} {G : (a : α) → E a →L[ℝ] ℝ} {B R : ℝ}
    (hW : LipschitzOnWith Λ W (closedBall m ε)) (hc : 0 < c) (hB : 0 ≤ B)
    (hy : y ∈ closedBall m ε) (hz : ∀ a, (pullCount A a n ω : ℝ) • (y a - m a) = z a)
    (hV : V m + ∑ a, W m a * G a (y a - m a) - B * ‖y - m‖ ^ 2 ≤ V y)
    (hN : ∀ a, c * n / 2 ≤ pullCount A a n ω)
    (hR : ∀ a, |(pullCount A a n ω : ℝ) - n * W y a| ≤ R) :
    n * V m + ∑ a, G a (z a) ≤ n * V y + (∑ a, ‖G a‖) * ε * R +
      4 * (B + Λ * ∑ a, ‖G a‖) / c ^ 2 * (‖z‖ ^ 2 / n) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr : ‖y - m‖ ≤ ε := mem_closedBall_iff_norm.1 hy
  -- The linear form of `a` at `z a` is `n W m a G a (y a - m a)` up to the tracking error.
  have hlin (a : α) : G a (z a) - n * (W m a * G a (y a - m a)) ≤
      ‖G a‖ * (ε * R + Λ * (n * ‖y - m‖ ^ 2)) := by
    have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR a)
    have h1 : |(pullCount A a n ω : ℝ) - n * W m a| ≤ R + n * (Λ * ‖y - m‖) := by
      have h2 : |W y a - W m a| ≤ Λ * ‖y - m‖ := (norm_le_pi_norm (W y - W m) a).trans
        (hW.norm_sub_le hy (mem_closedBall_self (dist_nonneg.trans hy)))
      calc |(pullCount A a n ω : ℝ) - n * W m a|
          = |((pullCount A a n ω : ℝ) - n * W y a) + n * (W y a - W m a)| := by ring_nf
        _ ≤ R + n * (Λ * ‖y - m‖) := by
          refine (abs_add_le _ _).trans (add_le_add (hR a) ?_)
          rw [abs_mul, abs_of_nonneg hn0]
          gcongr
    calc G a (z a) - n * (W m a * G a (y a - m a))
        = (pullCount A a n ω - n * W m a) * G a (y a - m a) := by
          rw [← hz, map_smul, smul_eq_mul]
          ring
      _ ≤ (R + n * (Λ * ‖y - m‖)) * (‖G a‖ * ‖y - m‖) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          gcongr
          exact (G a).le_opNorm_of_le (norm_le_pi_norm (y - m) a)
      _ = ‖G a‖ * (‖y - m‖ * R + Λ * (n * ‖y - m‖ ^ 2)) := by ring
      _ ≤ ‖G a‖ * (ε * R + Λ * (n * ‖y - m‖ ^ 2)) := by gcongr
  have hsum := sum_le_sum fun a (_ : a ∈ univ) ↦ hlin a
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul] at hsum
  calc n * V m + ∑ a, G a (z a)
      ≤ n * V y + (∑ a, ‖G a‖) * ε * R + (B + Λ * ∑ a, ‖G a‖) * (n * ‖y - m‖ ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hV hn0]
    _ ≤ n * V y + (∑ a, ‖G a‖) * ε * R +
          (B + Λ * ∑ a, ‖G a‖) * (4 / c ^ 2 * (‖z‖ ^ 2 / n)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (mul_norm_sub_sq_le_of_le_pullCount hc hN hz)
          (by positivity)) _
    _ = _ := by ring

end Means

/-! ### Runs of D-tracking -/

namespace DTracking

omit [DecidableEq α] in
/-- The exploration threshold of D-tracking is at most `c / (4 K) k` from round `16 K² / c²` on. -/
private lemma sqrt_sub_le_mul [Nonempty α] (hc : 0 < c)
    (hn₀ : 16 * (Fintype.card α : ℝ) ^ 2 ≤ c ^ 2 * n₀) {k : ℕ} (hk : n₀ ≤ k) :
    √(k : ℝ) - Fintype.card α / 2 ≤ c / (4 * Fintype.card α) * k := by
  refine (sub_le_self _ (by positivity)).trans
    (Real.sqrt_le_mul_of_one_le_sq_mul (by positivity) ?_)
  have hk' : c ^ 2 * n₀ ≤ c ^ 2 * k := by gcongr
  rw [div_pow, div_mul_eq_mul_div, one_le_div (by positivity)]
  linarith

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
  [Nonempty α] [MeasurableSingletonClass α] {w : (n : ℕ) → Hist Unit α 𝓨 n → α → ℝ}
  {hw : ∀ n, Measurable (w n)} {env : Environment Unit α 𝓨} {P : Measure Ω} [IsFiniteMeasure P]
  {O : ℕ → Ω → Unit} {Y : ℕ → Ω → 𝓨} {E : α → Type*} [∀ a, SeminormedAddCommGroup (E a)]
  {m : (a : α) → E a} {W : ((a : α) → E a) → α → ℝ} {ε : ℝ} {Λ : ℝ≥0}

/-- **Linear counts under D-tracking** [EVR26, Note 67, part of Proposition 4]. Let `W` be
`Λ`-Lipschitz on the closed ball of center `m` and radius `ε` with `8 Λ ε ≤ c²`, and let `W m` be a
probability vector with entries at least `c > 0`. Almost surely along every run of D-tracking, for
every round `n₀ ≥ 16 K² / c²` from which the targets of the histories are `W (x k)` with `x k` in
the ball, `c n / 2 ≤ N_a(n)` for every arm `a` and every `n` with `4 K (n₀ + 1) ≤ c n`. -/
theorem mul_div_two_le_pullCount (h : IsAlgEnvSeq O A Y (dTracking w hw) env P)
    (hW : LipschitzOnWith Λ W (closedBall m ε)) (hW1 : ∑ a, W m a = 1) (hc : 0 < c)
    (hWm : ∀ a, c ≤ W m a) (hΛ : 8 * Λ * ε ≤ c ^ 2) :
    ∀ᵐ ω ∂P, ∀ (x : ℕ → (a : α) → E a) (n₀ : ℕ), 16 * (Fintype.card α : ℝ) ^ 2 ≤ c ^ 2 * n₀ →
      (∀ k ≥ n₀, x k ∈ closedBall m ε) → (∀ k ≥ n₀, w k (history O A Y k ω) = W (x k)) →
      ∀ n : ℕ, 4 * Fintype.card α * (n₀ + 1) ≤ c * n → ∀ a, c * n / 2 ≤ pullCount A a n ω := by
  filter_upwards [pullCount_action_le_of_lt h, mul_sub_pullCount_le_of_forall_le h]
    with ω hforced htrack x n₀ hn₀ hx hwx n hn a
  exact mul_div_two_le_pullCount_of_lipschitzOnWith hW hW1 hc hWm hΛ (fun k _ ↦ hforced k)
    (fun k hk ↦ by simpa only [hwx k hk] using htrack k)
    (fun k hk ↦ sqrt_sub_le_mul hc hn₀ hk) hx hn a

/-- **The tracking error of D-tracking** [EVR26, Note 67, part of Proposition 4]. Let `W` be
`Λ`-Lipschitz on the closed ball of center `m` and radius `ε` with `8 Λ ε ≤ c²`, with values of sum
`1` on the ball, and let the entries of `W m` be at least `c > 0`. Almost surely along every run of
D-tracking, for every round `n₀ ≥ 16 K² / c²` from which the targets of the histories are `W (x k)`
with empirical means `x k` in the ball, and with `M k a = N_a(k) (x k a - m a)`, the following holds
for every `n` with `16 K (n₀ + 1) ≤ c² n`: if `2 Λ / c ‖M n - M u‖ - c / 2 (n - u) ≤ L` for
`n₀ ≤ u < n`, then `|N_a(n) - n W (x n) a| ≤ (K - 1) (1 + L)` for every arm `a`. -/
theorem abs_pullCount_sub_mul_le [∀ a, NormedSpace ℝ (E a)]
    (h : IsAlgEnvSeq O A Y (dTracking w hw) env P) (hW : LipschitzOnWith Λ W (closedBall m ε))
    (hW1 : ∀ y ∈ closedBall m ε, ∑ a, W y a = 1) (hc : 0 < c) (hWm : ∀ a, c ≤ W m a)
    (hΛ : 8 * Λ * ε ≤ c ^ 2) :
    ∀ᵐ ω ∂P, ∀ (x M : ℕ → (a : α) → E a) (n₀ : ℕ), 16 * (Fintype.card α : ℝ) ^ 2 ≤ c ^ 2 * n₀ →
      (∀ k ≥ n₀, x k ∈ closedBall m ε) → (∀ k ≥ n₀, w k (history O A Y k ω) = W (x k)) →
      (∀ k ≥ n₀, ∀ a, (pullCount A a k ω : ℝ) • (x k a - m a) = M k a) →
      ∀ (n : ℕ) (L : ℝ), 16 * Fintype.card α * (n₀ + 1) ≤ c ^ 2 * n →
        (∀ u ≥ n₀, u < n → 2 * Λ / c * ‖M n - M u‖ - c / 2 * (n - u) ≤ L) →
        ∀ a, |(pullCount A a n ω : ℝ) - n * W (x n) a| ≤ (Fintype.card α - 1) * (1 + L) := by
  filter_upwards [pullCount_action_le_of_lt h, mul_sub_pullCount_le_of_forall_le h]
    with ω hforced htrack x M n₀ hn₀ hx hwx hM n L hn hL a
  exact abs_pullCount_sub_mul_le_of_lipschitzOnWith hW hW1 hc hWm hΛ (fun k _ ↦ hforced k)
    (fun k hk ↦ by simpa only [hwx k hk] using htrack k)
    (fun k hk ↦ sqrt_sub_le_mul hc hn₀ hk) hx hM hn hL a

end DTracking

end LMLExplore.Identification
