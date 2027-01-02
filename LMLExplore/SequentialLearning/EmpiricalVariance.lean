/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.SequentialLearning.SumRewards

/-!
# Empirical variances of the arms

The empirical variance of an arm `a` in a history of `n` rounds is
`σ̂²_a = (∑_{t < n, A_t = a} (R_t - μ̂_a)²) / N_a`, the mean of the squared deviations of its
rewards from their empirical mean `μ̂_a` (LML's `empMean'`), with `N_a` its number of pulls. It is
the variance of the empirical law of the rewards of the arm and the maximum likelihood estimator of
the variance of Gaussian arms; the unbiased estimator is `N_a / (N_a - 1)` times larger. The number
of pulls, the sum of the rewards and the sum of their squares determine it
(`LMLExplore.empVar'_eq_sub_sq`).

The primed name follows LML's convention for the statistics of a history (`pullCount'`,
`empMean'`), as opposed to those of a run.

## Main definitions

* `LMLExplore.empVar' n h a`: the empirical variance of the arm `a` in the history `h` of `n`
  rounds.

## Main statements

* `LMLExplore.empVar'_eq_sub_sq`: the empirical variance is the empirical mean of the squared
  rewards minus the square of the empirical mean.
* `LMLExplore.empVar'_history_eq_sub_sq`: the same along a run.
* `LMLExplore.empVar'_history`: along a run, the empirical variance of an arm is that of its
  observations `LMLExplore.armObs`.
-/

public section

open Learning Finset

namespace LMLExplore

variable {α 𝓞 : Type*} [DecidableEq α] {n : ℕ} {h : Hist 𝓞 α ℝ n} {a : α}

/-- The *empirical variance* of the arm `a` in the history `h` of `n` rounds: the mean of the
squared deviations of the rewards of `a` from their empirical mean `empMean' n h a`. It is `0` when
`a` has not been pulled. -/
noncomputable def empVar' (n : ℕ) (h : Hist 𝓞 α ℝ n) (a : α) : ℝ :=
  (∑ s, if (h s).action = a then ((h s).feedback - empMean' n h a) ^ 2 else 0) / pullCount' n h a

/-- The defining formula of `empVar'`. -/
lemma empVar'_def (n : ℕ) (h : Hist 𝓞 α ℝ n) (a : α) :
    empVar' n h a = (∑ s, if (h s).action = a then ((h s).feedback - empMean' n h a) ^ 2 else 0) /
      pullCount' n h a := (rfl)

/-- Empirical variances are nonnegative. -/
lemma empVar'_nonneg : 0 ≤ empVar' n h a := by
  rw [empVar'_def]
  exact div_nonneg (sum_nonneg fun s _ ↦ by split_ifs <;> positivity) (Nat.cast_nonneg _)

/-- The empirical variance of an arm that has not been pulled is `0`. -/
lemma empVar'_of_pullCount'_eq_zero (ha : pullCount' n h a = 0) : empVar' n h a = 0 := by
  rw [empVar'_def, ha, Nat.cast_zero, div_zero]

/-- The empirical variance of an arm is the empirical mean of its squared rewards minus the square
of its empirical mean: it is a function of the number of pulls, of the sum of the rewards and of
the sum of their squares. -/
lemma empVar'_eq_sub_sq (n : ℕ) (h : Hist 𝓞 α ℝ n) (a : α) :
    empVar' n h a = (∑ s, if (h s).action = a then (h s).feedback ^ 2 else 0) / pullCount' n h a -
      empMean' n h a ^ 2 := by
  rcases eq_or_ne (pullCount' n h a) 0 with ha | ha
  · simp [empVar'_of_pullCount'_eq_zero, empMean', ha]
  have hN : (pullCount' n h a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha
  have hm : ∑ s, (if (h s).action = a then (h s).feedback else 0) =
      pullCount' n h a * empMean' n h a := (pullCount'_mul_empMean' n h a).symm
  have hsq (s : Fin n) : (if (h s).action = a then ((h s).feedback - empMean' n h a) ^ 2 else 0) =
      (if (h s).action = a then (h s).feedback ^ 2 else 0) -
        2 * empMean' n h a * (if (h s).action = a then (h s).feedback else 0) +
        empMean' n h a ^ 2 * (if (h s).action = a then 1 else 0) := by
    split_ifs <;> ring
  have hN' : ∑ s, (if (h s).action = a then (1 : ℝ) else 0) = pullCount' n h a := by
    rw [pullCount'_eq_sum]
    push_cast
    rfl
  rw [empVar'_def, sum_congr rfl fun s _ ↦ hsq s, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← mul_sum, hm, hN']
  field_simp
  ring

/-- Along a run, the empirical variance of an arm is the empirical mean of its squared rewards minus
the square of the empirical mean of its rewards. -/
lemma empVar'_history_eq_sub_sq {Ω : Type*} (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → α) (R : ℕ → Ω → ℝ) (a : α)
    (t : ℕ) (ω : Ω) :
    empVar' t (history O A R t ω) a =
      empMean' t (history O A (fun n ω ↦ R n ω ^ 2) t ω) a -
        empMean' t (history O A R t ω) a ^ 2 := by
  -- the sum of the squared rewards in the history is that of the run
  have h_sum : (∑ s, if (history O A R t ω s).action = a then (history O A R t ω s).feedback ^ 2
      else 0) = sumRewards A (fun n ω ↦ R n ω ^ 2) a t ω := by
    rw [sumRewards, ← Fin.sum_univ_eq_sum_range fun s ↦ if A s ω = a then R s ω ^ 2 else 0]
    exact sum_congr rfl fun s _ ↦ if_congr (by rw [history_apply, Round.action_mk])
      (by rw [history_apply, Round.feedback_mk]) rfl
  rw [empVar'_eq_sub_sq, h_sum, ← pullCount_eq_pullCount' (O := O), ← empMean,
    empMean_eq_empMean' (O := O)]

/-- The empirical variance of an arm is a measurable function of the history. -/
@[fun_prop]
lemma measurable_empVar' {mα : MeasurableSpace α} [MeasurableSingletonClass α]
    [MeasurableSpace 𝓞] (n : ℕ) (a : α) : Measurable fun h : Hist 𝓞 α ℝ n ↦ empVar' n h a := by
  simp_rw [empVar'_def]
  refine Measurable.div (Finset.measurable_sum _ fun s _ ↦ Measurable.ite ?_ (by fun_prop)
    measurable_const) (by fun_prop)
  exact (measurableSet_singleton a).preimage (by fun_prop)

/-- **The empirical variance along a run**: the empirical variance of the arm `a` in the history of
a run before round `t` is the mean of the squared deviations of the observations `armObs` of `a`
before round `t` from their mean. -/
lemma empVar'_history {Ω : Type*} (O : ℕ → Ω → 𝓞) (A : ℕ → Ω → α) (R : ℕ → Ω → ℝ) (a : α) (t : ℕ)
    (ω : Ω) :
    empVar' t (history O A R t ω) a =
      (∑ i, (armObs A R a t ω i - (∑ j, armObs A R a t ω j) / pullCount A a t ω) ^ 2) /
        pullCount A a t ω := by
  -- the squared deviations of the observations are the observations of the squared deviations
  have h := sum_armObs (A := A) (fun s ω' ↦ (R s ω' - empMean A R a t ω) ^ 2) a t ω
  rw [sumRewards_eq_sumRewards' (O := O), armObs_def] at h
  rw [sum_armObs, empVar'_def, ← empMean_eq_empMean' (O := O), ← pullCount_eq_pullCount' (O := O),
    ← empMean, armObs_def, h, sumRewards']
  -- the two histories have the same actions, and the feedback of the second one is the squared
  -- deviation of the feedback of the first one, by definition of `history`
  rfl

end LMLExplore
