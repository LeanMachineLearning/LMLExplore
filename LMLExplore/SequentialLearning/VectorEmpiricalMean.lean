/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.FiniteActions
public import Mathlib.Analysis.Normed.Module.Basic
import LMLExplore.Analysis.Normed.Module.Basic

/-!
# Empirical means of vector observations, for finitely many arms

The observations of an arm `a`, or a statistic of them, are vectors of a normed space `E a`. This
file bounds the vector of the empirical means of the arms, in the product of the spaces `E a` with
the maximum norm, by the noise of the observations and the numbers of pulls. The statements hold for
every sequence of actions `A : ℕ → Ω → α`, with `N_a(n) = pullCount A a n ω` the number of pulls of
the arm `a` in the first `n` rounds.

The empirical means `x_a(n)` enter only through the equations `N_a(n) (x_a(n) - m_a) = M_a(n)`, for
a vector `m` and a noise `M(n)`. These equations hold for every sequence of observations if
`M_a(n)` is the sum over the pulls of `a` of the differences between the observation and `m_a`,
whatever the value of `x_a(n)` is before the first pull of `a`.

## Main statements

* `mul_norm_sub_le_of_le_pullCount`: the change of the empirical means between two times `u ≤ n`,
  `b ‖x(u) - x(n)‖ ≤ ‖M(n) - M(u)‖ + (n - u) ‖x(u) - m‖` if every arm has at least `b` pulls at
  time `n`.
* `mul_norm_sub_sq_le_of_le_pullCount`: `n ‖x(n) - m‖² ≤ 4 / c² (‖M(n)‖² / n)` if every arm has
  at least `c n / 2` pulls at time `n`, for `c > 0`.

## Implementation notes

The statements are adapted from
`EValuesResearch/Results/SecondOrderIdentification/TrackingError.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, and its Lean development.
-/

public section

open Learning

namespace LMLExplore

variable {α Ω : Type*} [Fintype α] [DecidableEq α] {A : ℕ → Ω → α} {ω : Ω} {n : ℕ} {E : α → Type*}
  [∀ a, SeminormedAddCommGroup (E a)] [∀ a, NormedSpace ℝ (E a)] {m : (a : α) → E a}

/-- **The change of the empirical means between two times**, from the proof of
[EVR26, Note 67, Proposition 4]. Let `x u` and `x n` be the empirical means at the times `u ≤ n`,
and let `M k a = N_a(k) (x k a - m a)`. If every arm has at least `b` pulls at time `n`, then
`b ‖x u - x n‖ ≤ ‖M n - M u‖ + (n - u) ‖x u - m‖`. -/
lemma mul_norm_sub_le_of_le_pullCount {x M : ℕ → (a : α) → E a} {u : ℕ} (hun : u ≤ n)
    {b : ℝ} (hb : ∀ a, b ≤ pullCount A a n ω)
    (hMu : ∀ a, (pullCount A a u ω : ℝ) • (x u a - m a) = M u a)
    (hMn : ∀ a, (pullCount A a n ω : ℝ) • (x n a - m a) = M n a) :
    b * ‖x u - x n‖ ≤ ‖M n - M u‖ + (n - u) * ‖x u - m‖ := by
  have hs : (0 : ℝ) ≤ n - u := sub_nonneg.2 (Nat.cast_le.2 hun)
  refine (Pi.mul_norm_le_norm_smul (r := fun a ↦ (pullCount A a n ω : ℝ))
    (fun a ↦ by simpa using hb a) _).trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_)
  have h1 : (0 : ℝ) ≤ pullCount A a n ω - pullCount A a u ω :=
    sub_nonneg.2 (Nat.cast_le.2 (pullCount_mono a hun ω))
  have h2 : (pullCount A a n ω : ℝ) - pullCount A a u ω ≤ n - u := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hun
    have : (pullCount A a (u + j) ω : ℝ) ≤ pullCount A a u ω + j := by
      exact_mod_cast pullCount_add_le a u j ω
    push_cast
    linarith
  calc ‖(pullCount A a n ω : ℝ) • (x u - x n) a‖
      = ‖((pullCount A a n ω : ℝ) - pullCount A a u ω) • (x u - m) a - (M n - M u) a‖ := by
        simp only [Pi.sub_apply, ← hMu, ← hMn]
        congr 1
        module
    _ ≤ (pullCount A a n ω - pullCount A a u ω) * ‖(x u - m) a‖ + ‖(M n - M u) a‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg h1]
    _ ≤ (n - u) * ‖x u - m‖ + ‖M n - M u‖ := by
        gcongr <;> exact norm_le_pi_norm _ a
    _ = ‖M n - M u‖ + (n - u) * ‖x u - m‖ := add_comm _ _

/-- **The squared error of the empirical means.** Let `y` be the empirical means at time `n` and
`z a = N_a(n) (y a - m a)`. If every arm has at least `c n / 2` pulls at time `n`, for `c > 0`, then
`n ‖y - m‖² ≤ 4 / c² (‖z‖² / n)`. -/
lemma mul_norm_sub_sq_le_of_le_pullCount {y z : (a : α) → E a} {c : ℝ} (hc : 0 < c)
    (hN : ∀ a, c * n / 2 ≤ pullCount A a n ω)
    (hz : ∀ a, (pullCount A a n ω : ℝ) • (y a - m a) = z a) :
    n * ‖y - m‖ ^ 2 ≤ 4 / c ^ 2 * (‖z‖ ^ 2 / n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h : c * n / 2 * ‖y - m‖ ≤ ‖z‖ := by
    refine (Pi.mul_norm_le_norm_smul (r := fun a ↦ (pullCount A a n ω : ℝ))
      (fun a ↦ by simpa using hN a) _).trans_eq ?_
    simp only [Pi.sub_apply, hz]
  calc n * ‖y - m‖ ^ 2 = 4 / c ^ 2 * ((c * n / 2 * ‖y - m‖) ^ 2 / n) := by field_simp; ring
    _ ≤ 4 / c ^ 2 * (‖z‖ ^ 2 / n) := by gcongr

end LMLExplore
