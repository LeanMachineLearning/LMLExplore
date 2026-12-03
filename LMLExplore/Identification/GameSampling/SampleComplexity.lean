/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.GameSampling.Basic
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import LMLExplore.Data.Nat.Cast.Order.Ring
import LMLExplore.SequentialLearning.Pigeonhole

/-!
# The sample complexity of pure exploration by solving games

This file proves the non-asymptotic sample complexity bound [DKM19, Theorem 2] of the pure
exploration meta-algorithm of Degenne, Koolen and Ménard
(`LMLExplore.Identification.IdentTask.gameExploration`), in terms of the regrets of its learners.

The deterministic analysis of `Identification/OptimisticSaddlePoint.lean` is applied along each
trajectory, after `n` rounds without stopping, on the event that the estimates are concentrated.
After a burn-in of `s₀` rounds:

* the rounds whose candidate is a wrong answer are few [DKM19, Appendix D.5]: their number is at
  most `2 / (c ε)` times `(#ℐ - 1) R + 2 W`, for the regret `R` of the learners and the slack `W` of
  the optimistic gains (`optimismSlack`), which is of order `√(n log n)` for logarithmic exploration
  rates `f`;
* on the rounds whose candidate is the correct answer `i`, the generalized likelihood ratio of `i`
  grows at rate `D(θ, ¬i)`, up to the regret and a slack `gameSlack` of the same order, so that
  their number is at most `1 + (b + R + gameSlack) / D(θ, ¬i)` while the threshold is at most `b`
  [DKM19, Appendix D.6].

Hence `n ≤ s₀ + 1 + (b + R + gameSlack) / D(θ, ¬i) + 2 / (c ε) ((#ℐ - 1) R + 2 W)`, and the expected
stopping time is at most the first `T₀` from which on this inequality fails plus the probabilities
of the deviations of the estimates [DKM19, Lemma 1, Theorem 2].

The assumptions are of two kinds. `IdentTask.IsRegular` is about the model [DKM19, Assumptions 1
and 2]: the divergences are bounded, Lipschitz and convex in the mean on sets `I a`, and are
bounded below by the squared distances to the means, divided by `2 σ²`.
`GameSamplingRule.IsOptimistic` is about the algorithm:
its estimates, confidence intervals, exploration bonuses and candidate answers.

## Main definitions

* `LMLExplore.Identification.IdentTask.IsRegular`: the regularity of the divergences.
* `LMLExplore.Identification.optimismSlack`, `LMLExplore.Identification.gameSlack`: the slacks of
  the optimistic gains and of the generalized likelihood ratio of the correct answer.
* `LMLExplore.Identification.GameSamplingRule.IsOptimistic`: the assumptions on the algorithm.
* `LMLExplore.Identification.GameSamplingRule.HasLearnerRegret`: the regret bounds of the learners
  along a trajectory.

## Main statements

* `LMLExplore.Identification.IdentTask.IsRegular.exists_forall_le_add`: if the divergences vanish
  between the means of an admissible model and this model, then the alternatives to an answer
  whose game has a value at least `v ≥ 0` are separated from the model by `v² / (4 σ² L²)` on the
  set `I a` of some arm `a`.
* `LMLExplore.Identification.isLittleO_optimismSlack`,
  `LMLExplore.Identification.isLittleO_gameSlack`: the slacks are `o(n)` for exploration bonuses
  `F n / N_a` with `F n = o(√n)`.
* `GameSamplingRule.IsOptimistic.optimisticGain_le`: the optimistic gains exceed the expected
  divergences at the estimates by at most the confidence widths [DKM19, Lemma 15].
* `GameSamplingRule.IsOptimistic.mul_card_filter_cand_ne_le`: the number of rounds whose candidate
  is a wrong answer [DKM19, Appendix D.5].
* `GameSamplingRule.IsOptimistic.card_filter_mul_answerValue_le`,
  `GameSamplingRule.IsOptimistic.card_filter_cand_eq_mul_le`: the number of rounds whose candidate
  is the correct answer [DKM19, Appendix D.6].
* `GameSamplingRule.IsOptimistic.natCast_le`: the number of rounds without stopping along a
  trajectory.
* `LMLExplore.Identification.IdentTask.expectedStoppingTime_gameExploration_le`: the bound on the
  expected stopping time, with the probabilities of the deviations of the estimates.

## Implementation notes

[DKM19] samples every arm once before starting the learners. Here the learners play from the first
round on, while cumulative tracking pulls every arm once during the first `K` rounds. An arm that
has not been pulled yet has no confidence width, and `confidenceWidth` gives it the largest possible
one, which costs `K` times that width in `trackingSlack`.

[DKM19] measures the burn-in and the exploration rates with the specific rates `f` and `W` of its
concentration event. Here the exploration rate `f`, the concentration level `x n` at the horizon `n`
and the burn-in `s₀ n` are arbitrary, subject to `x n ≤ f s` and `c f(n) ≤ f(s)` for
`s₀ n ≤ s < n`.

## References

* [DKM19] R. Degenne, W. M. Koolen and P. Ménard, *Non-asymptotic pure exploration by solving
  games*, NeurIPS 2019, Theorem 2 and Appendix D (in the numbering of arXiv:1906.10431).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Convexity Finset

open scoped ENNReal NNReal

namespace LMLExplore.Identification

/-! ### Assumptions -/

/-- A task is *regular* for the divergences `d a y θ` from a mean `y` to the arm `a` of a model `θ`,
on the sets `I a` of means, with parameters `σ2`, `L` and `D` [DKM19, Assumptions 1 and 2], if the
means of its admissible models lie in the sets `I a`, the Kullback–Leibler divergences between the
arms of admissible models are at most the divergences at their means, and for every admissible model
the divergences are on `I a` nonnegative, at most `D`, `L`-Lipschitz and convex in the mean `y`, and
at least `(y - mean θ a)² / (2 σ2)`. -/
structure IdentTask.IsRegular {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α}
    {m𝓨 : MeasurableSpace 𝓨} (task : IdentTask α Θ ℐ 𝓨) (d : α → ℝ → Θ → ℝ) (mean : Θ → α → ℝ)
    (I : α → Set ℝ) (σ2 L : ℝ≥0) (D : ℝ) : Prop where
  /-- The means of the admissible models lie in the sets `I a`. -/
  mean_mem : ∀ θ ∈ task.M, ∀ a, mean θ a ∈ I a
  /-- The divergences bound the Kullback–Leibler divergences between admissible models. -/
  klDiv_le : ∀ θ ∈ task.M, ∀ θ' ∈ task.M, ∀ a,
    klDiv (task.ν θ a) (task.ν θ' a) ≤ ENNReal.ofReal (d a (mean θ a) θ')
  /-- The divergences are nonnegative. -/
  nonneg : ∀ θ ∈ task.M, ∀ a, ∀ y ∈ I a, 0 ≤ d a y θ
  /-- The divergences are at most `D`. -/
  le_bound : ∀ θ ∈ task.M, ∀ a, ∀ y ∈ I a, d a y θ ≤ D
  /-- The divergences are `L`-Lipschitz in the mean. -/
  lipschitzOnWith : ∀ θ ∈ task.M, ∀ a, LipschitzOnWith L (d a · θ) (I a)
  /-- The divergences are convex in the mean. -/
  convexOn : ∀ θ ∈ task.M, ∀ a, ConvexOn ℝ (I a) (d a · θ)
  /-- The divergences are at least those of Gaussian laws of variance `σ2`. -/
  sq_le : ∀ θ ∈ task.M, ∀ a, ∀ y ∈ I a, (y - mean θ a) ^ 2 ≤ 2 * σ2 * d a y θ

/-- The bound `D` on the divergences of a regular task with an admissible model is nonnegative. -/
lemma IdentTask.IsRegular.bound_nonneg {α Θ ℐ 𝓨 : Type*} [Nonempty α] {mα : MeasurableSpace α}
    {m𝓨 : MeasurableSpace 𝓨} {task : IdentTask α Θ ℐ 𝓨} {d : α → ℝ → Θ → ℝ} {mean : Θ → α → ℝ}
    {I : α → Set ℝ} {σ2 L : ℝ≥0} {D : ℝ} {θ : Θ} (hd : task.IsRegular d mean I σ2 L D)
    (hθ : θ ∈ task.M) : 0 ≤ D :=
  have ⟨a⟩ := ‹Nonempty α›
  (hd.nonneg θ hθ a _ (hd.mean_mem θ hθ a)).trans (hd.le_bound θ hθ a _ (hd.mean_mem θ hθ a))

/-- **Concentration of the estimates** [DKM19, Lemma 14]. If the divergence from an estimate `y` of
the mean of an arm pulled `N` times to an admissible model `θ` is at most `x / N`, then `y` is
within the confidence width `√(2 σ² x) / √N` of the mean in `θ`, and within `√(2 σ² D)` if
`N = 0`. -/
lemma IdentTask.IsRegular.abs_sub_mean_le {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α}
    {m𝓨 : MeasurableSpace 𝓨} {task : IdentTask α Θ ℐ 𝓨} {d : α → ℝ → Θ → ℝ} {mean : Θ → α → ℝ}
    {I : α → Set ℝ} {σ2 L : ℝ≥0} {D : ℝ} (hd : task.IsRegular d mean I σ2 L D) {θ : Θ}
    (hθ : θ ∈ task.M) {a : α} {y x : ℝ} (hy : y ∈ I a) {N : ℕ} (hx : N * d a y θ ≤ x) :
    |y - mean θ a| ≤ confidenceWidth 0 √(2 * σ2 * x) √(2 * σ2 * D) N := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [confidenceWidth_zero_right]
    exact Real.abs_le_sqrt ((hd.sq_le θ hθ a y hy).trans
      (mul_le_mul_of_nonneg_left (hd.le_bound θ hθ a y hy) (by positivity)))
  · have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    rw [confidenceWidth_of_ne_zero _ _ _ hN, zero_div, zero_add, ← Real.sqrt_div' _ hN0.le]
    refine Real.abs_le_sqrt ((hd.sq_le θ hθ a y hy).trans ?_)
    rw [le_div_iff₀ hN0]
    nlinarith [mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ 2 * σ2 by positivity)]

/-- If the divergence from an estimate `y` of the mean of an arm pulled `N` times to an admissible
model `θ` is at most `x / N`, then it is at most the confidence width `x / N`, and at most `D` if
`N = 0`. -/
lemma IdentTask.IsRegular.le_confidenceWidth {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α}
    {m𝓨 : MeasurableSpace 𝓨} {task : IdentTask α Θ ℐ 𝓨} {d : α → ℝ → Θ → ℝ} {mean : Θ → α → ℝ}
    {I : α → Set ℝ} {σ2 L : ℝ≥0} {D : ℝ} (hd : task.IsRegular d mean I σ2 L D) {θ : Θ}
    (hθ : θ ∈ task.M) {a : α} {y x : ℝ} (hy : y ∈ I a) {N : ℕ} (hx : N * d a y θ ≤ x) :
    d a y θ ≤ confidenceWidth x 0 D N := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [confidenceWidth_zero_right]
    exact hd.le_bound θ hθ a y hy
  · rw [confidenceWidth_of_ne_zero _ _ _ hN, zero_div, add_zero,
      le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)), mul_comm]
    exact hx

/-- **Separation of the alternatives** [DKM19, Assumption 3]. Let a regular task have divergences
that vanish between the mean of an arm of an admissible model and this model, and let the value
`D(θ, ¬i)` of the game of the answer `i` at the admissible model `θ` be at least `v ≥ 0`. Then every
alternative `θ'` to `i` is separated from `θ` on some arm `a`: for every mean `y ∈ I a`,
`v² / (4 σ² L²) ≤ d a y θ' + d a y θ`. -/
lemma IdentTask.IsRegular.exists_forall_le_add {α Θ ℐ 𝓨 : Type*} [Fintype α] [Nonempty α]
    {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨} {task : IdentTask α Θ ℐ 𝓨}
    {d : α → ℝ → Θ → ℝ} {mean : Θ → α → ℝ} {I : α → Set ℝ} {σ2 L : ℝ≥0} {D : ℝ}
    (hd : task.IsRegular d mean I σ2 L D) (hself : ∀ θ ∈ task.M, ∀ a, d a (mean θ a) θ = 0)
    {θ : Θ} (hθ : θ ∈ task.M) {i : ℐ} {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ENNReal.ofReal v ≤ task.answerValue θ i) {θ' : Θ} (hθ' : θ' ∈ task.alt i) :
    ∃ a, ∀ y ∈ I a, v ^ 2 / (4 * σ2 * L ^ 2) ≤ d a y θ' + d a y θ := by
  have hM := task.alt_subset_M i hθ'
  -- some arm `a` has `v ≤ KL(ν_a(θ), ν_a(θ')) ≤ d a (mean θ a) θ'`
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun a ↦ klDiv (task.ν θ a) (task.ν θ' a))
  have hKL : (⨆ a, klDiv (task.ν θ a) (task.ν θ' a)) ≤ ENNReal.ofReal (d a (mean θ a) θ') := by
    rw [← ha]
    exact hd.klDiv_le θ hθ θ' hM a
  have hva : v ≤ d a (mean θ a) θ' := by
    refine (ENNReal.ofReal_le_ofReal_iff (hd.nonneg θ' hM a _ (hd.mean_mem θ hθ a))).1 ?_
    refine (hv.trans ?_).trans hKL
    rw [task.answerValue_def]
    refine iSup₂_le fun w hw ↦ ?_
    rw [task.altCost_def]
    exact (iInf₂_le θ' hθ').trans (task.cost_le_iSup_klDiv hw θ θ')
  have hvL : v ≤ L * |mean θ a - mean θ' a| := by
    have h := (hd.lipschitzOnWith θ' hM a).le_add_mul (hd.mean_mem θ hθ a) (hd.mean_mem θ' hM a)
    rw [hself θ' hM a, zero_add, Real.dist_eq] at h
    exact hva.trans h
  refine ⟨a, fun y hy ↦ ?_⟩
  have h1 := hd.sq_le θ' hM a y hy
  have h2 := hd.sq_le θ hθ a y hy
  refine div_le_of_le_mul₀ (by positivity)
    (add_nonneg (hd.nonneg θ' hM a y hy) (hd.nonneg θ hθ a y hy)) ?_
  have hv2 : v ^ 2 ≤ L ^ 2 * (mean θ a - mean θ' a) ^ 2 := by
    rw [← sq_abs (mean θ a - mean θ' a), ← mul_pow]
    exact pow_le_pow_left₀ hv0 hvL 2
  have h3 : (mean θ a - mean θ' a) ^ 2 ≤ 4 * σ2 * (d a y θ' + d a y θ) := by
    nlinarith [sq_nonneg (2 * y - mean θ a - mean θ' a)]
  calc v ^ 2 ≤ L ^ 2 * (mean θ a - mean θ' a) ^ 2 := hv2
    _ ≤ L ^ 2 * (4 * σ2 * (d a y θ' + d a y θ)) := by gcongr
    _ = (d a y θ' + d a y θ) * (4 * σ2 * L ^ 2) := by ring

/-- The slack of the optimistic gains after `n` rounds [DKM19, Lemma 16], for `K` arms, exploration
bonuses `F / N_a` and a regular task with parameters `σ2`, `L` and `D`: a bound on the sum over the
rounds of the weights times the confidence widths `F / N_a + L √(2 σ² F) / √(N_a)` of the arms. -/
noncomputable def optimismSlack (K n : ℕ) (σ2 L : ℝ≥0) (D F : ℝ) : ℝ :=
  trackingSlack K n F (L * √(2 * σ2 * F)) D

lemma optimismSlack_def (K n : ℕ) (σ2 L : ℝ≥0) (D F : ℝ) :
    optimismSlack K n σ2 L D F = trackingSlack K n F (L * √(2 * σ2 * F)) D := (rfl)

/-- The slack of the optimistic gains is nonnegative. -/
lemma optimismSlack_nonneg (K n : ℕ) (σ2 L : ℝ≥0) {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) :
    0 ≤ optimismSlack K n σ2 L D F :=
  trackingSlack_nonneg K n hF (by positivity) hD

/-- The slack of the generalized likelihood ratio of the correct answer after `n` rounds (the
quantity `A_t` of [DKM19, Appendix D.6]), for `K` arms, exploration bonuses `F / N_a` and a regular
task with parameters `σ2`, `L` and `D`. -/
noncomputable def gameSlack (K n : ℕ) (σ2 L : ℝ≥0) (D F : ℝ) : ℝ :=
  L * √(2 * σ2 * F) * √(K * n) + (K - 1) * K * D +
    trackingSlack K n 0 (L * √(2 * σ2 * F)) (L * √(2 * σ2 * D)) + optimismSlack K n σ2 L D F

lemma gameSlack_def (K n : ℕ) (σ2 L : ℝ≥0) (D F : ℝ) :
    gameSlack K n σ2 L D F = L * √(2 * σ2 * F) * √(K * n) + (K - 1) * K * D +
      trackingSlack K n 0 (L * √(2 * σ2 * F)) (L * √(2 * σ2 * D)) +
      optimismSlack K n σ2 L D F := (rfl)

/-- The slack of the generalized likelihood ratio of the correct answer is nonnegative. -/
lemma gameSlack_nonneg (K n : ℕ) (σ2 L : ℝ≥0) {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) :
    0 ≤ gameSlack K n σ2 L D F := by
  have hK : (0 : ℝ) ≤ (K - 1) * K := by
    rw [mul_comm]
    exact K.cast_mul_cast_sub_one_nonneg
  have h1 := mul_nonneg hK hD
  have h2 := trackingSlack_nonneg K n le_rfl (v := L * √(2 * σ2 * F)) (z := L * √(2 * σ2 * D))
    (by positivity) (by positivity)
  have h3 := optimismSlack_nonneg K n σ2 L hD hF
  rw [gameSlack_def]
  positivity

section Asymptotics

open Filter Asymptotics

/-- The slack of the optimistic gains is `o(n)` for exploration bonuses `F n / N_a` with
`F n = o(√n)`. -/
theorem isLittleO_optimismSlack (K : ℕ) (σ2 L : ℝ≥0) (D : ℝ) {F : ℕ → ℝ}
    (hF : F =o[atTop] fun n : ℕ ↦ √(n : ℝ)) :
    (fun n ↦ optimismSlack K n σ2 L D (F n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  simpa only [optimismSlack_def] using isLittleO_trackingSlack K hF
    ((Real.isLittleO_sqrt_sqrt_natCast
      ((hF.trans Real.isLittleO_sqrt_natCast_natCast).const_mul_left (2 * σ2))).const_mul_left L) D

/-- The slack of the generalized likelihood ratio of the correct answer is `o(n)` for exploration
bonuses `F n / N_a` with `F n = o(√n)`. -/
theorem isLittleO_gameSlack (K : ℕ) (σ2 L : ℝ≥0) (D : ℝ) {F : ℕ → ℝ}
    (hF : F =o[atTop] fun n : ℕ ↦ √(n : ℝ)) :
    (fun n ↦ gameSlack K n σ2 L D (F n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  have hv := (Real.isLittleO_sqrt_sqrt_natCast
    ((hF.trans Real.isLittleO_sqrt_natCast_natCast).const_mul_left (2 * σ2))).const_mul_left L
  have h1 : (fun n ↦ L * √(2 * σ2 * F n) * √(K * n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
    have hsq : (fun n : ℕ ↦ √(n : ℝ) * (√K * √(n : ℝ))) = fun n : ℕ ↦ √K * (n : ℝ) := by
      ext n
      rw [mul_left_comm, Real.mul_self_sqrt n.cast_nonneg]
    simp_rw [Real.sqrt_mul K.cast_nonneg]
    refine (hv.mul_isBigO (isBigO_refl (fun n : ℕ ↦ √K * √(n : ℝ)) atTop)).trans_isBigO ?_
    rw [hsq]
    exact (isBigO_refl _ _).const_mul_left _
  have h2 : (fun _ : ℕ ↦ ((K : ℝ) - 1) * K * D) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
    (isLittleO_const_id_atTop _).comp_tendsto tendsto_natCast_atTop_atTop
  simpa only [gameSlack_def] using ((h1.add h2).add
    (isLittleO_trackingSlack K (isLittleO_zero _ _) hv _)).add (isLittleO_optimismSlack K σ2 L D hF)

end Asymptotics

namespace GameSamplingRule

variable {α Θ ℐ 𝓨 : Type*} [DecidableEq α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}

/-- The assumptions on the meta-algorithm of the sample complexity bound: the exploration bonus of
an arm is `f n / N_a`; the estimates and the confidence intervals lie in the sets `I a`; the
confidence interval of an arm that has been pulled is within `√(2 σ2 f n) / √(N_a)` of its estimate,
and contains the mean of the arm in every admissible model `θ` with `N_a d_a(x_a, θ) ≤ f n`; if the
confidence region `{θ | ∀ a, N_a d_a(x_a, θ) ≤ f n}` contains an admissible model, the candidate
answer is the only correct answer of such a model; the allocation players play allocations; and the
alternative player of an answer that has alternatives plays distributions on them. -/
structure IsOptimistic [Fintype α] (G : GameSamplingRule α Θ ℐ 𝓨) (task : IdentTask α Θ ℐ 𝓨)
    (mean : Θ → α → ℝ) (I : α → Set ℝ) (σ2 : ℝ≥0) (f : ℕ → ℝ) : Prop where
  /-- The exploration bonus of an arm is `f n / N_a`. -/
  bonus_eq : ∀ n h a, G.bonus n h a = f n / pullCount' n h a
  /-- The estimates lie in the sets `I a`. -/
  est_mem : ∀ n h a, G.est n h a ∈ I a
  /-- The lower ends of the confidence intervals lie in the sets `I a`. -/
  lower_mem : ∀ n h a, G.lower n h a ∈ I a
  /-- The upper ends of the confidence intervals lie in the sets `I a`. -/
  upper_mem : ∀ n h a, G.upper n h a ∈ I a
  /-- The lower end of a confidence interval is close to the estimate. -/
  abs_lower_sub_le : ∀ n h a, pullCount' n h a ≠ 0 →
    |G.lower n h a - G.est n h a| ≤ √(2 * σ2 * f n) / √(pullCount' n h a)
  /-- The upper end of a confidence interval is close to the estimate. -/
  abs_upper_sub_le : ∀ n h a, pullCount' n h a ≠ 0 →
    |G.upper n h a - G.est n h a| ≤ √(2 * σ2 * f n) / √(pullCount' n h a)
  /-- The confidence interval of an arm contains its mean in the models that are close enough to
  the estimate of this arm. -/
  mean_mem_Icc : ∀ n h a, ∀ θ ∈ task.M,
    pullCount' n h a * G.divergence a (G.est n h a) θ ≤ f n →
      mean θ a ∈ Set.Icc (G.lower n h a) (G.upper n h a)
  /-- If some admissible model is in the confidence region, then the candidate answer is the only
  correct answer of such a model. -/
  exists_correct_eq : ∀ n h,
    (∃ θ ∈ task.M, ∀ a, pullCount' n h a * G.divergence a (G.est n h a) θ ≤ f n) →
      ∃ θ ∈ task.M, task.correct θ = {G.cand n h} ∧
        ∀ a, pullCount' n h a * G.divergence a (G.est n h a) θ ≤ f n
  /-- The allocation players play allocations. -/
  alloc_mem_simplex : ∀ j t g c, (G.alloc j).play t g c ∈ simplex α
  /-- The alternative player of an answer that has alternatives plays distributions on them. -/
  alt_support_subset : ∀ j, (task.alt j).Nonempty → ∀ t g c,
    ↑((G.alt j).play t g c).weights.support ⊆ task.alt j

/-- Along a trajectory, after `t` rounds the learners of every answer `j` have *regrets* at most
`Rk` and `Rl`: the run of the allocation player of `j` has regret at most `Rk` against every arm for
the gains `gainSeq` fed to it, and the run of its alternative player has regret at most `Rl` against
every alternative to `j` for the expected losses `lossSeq` fed to it. -/
def HasLearnerRegret [Fintype α] [DecidableEq ℐ] (G : GameSamplingRule α Θ ℐ 𝓨)
    (task : IdentTask α Θ ℐ 𝓨) {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨)
    (ω : Ω) (t : ℕ) (Rk Rl : ℝ) : Prop :=
  ∀ j, (∀ a, OnlineLearning.regret (fun s w ↦ -∑ b, w b * G.gainSeq O A Y ω j s b)
      ((G.alloc j).run (fun _ ↦ ()) (G.gainSeq O A Y ω j)) (Pi.single a 1) t ≤ Rk) ∧
    ∀ θ' ∈ task.alt j, OnlineLearning.regret
      (fun s q ↦ q.weights.sum fun θ' r ↦ r * G.lossSeq O A Y ω j s θ')
      ((G.alt j).run (G.lossSeq O A Y ω j) (G.lossSeq O A Y ω j)) (StdSimplex.single θ') t ≤ Rl

lemma hasLearnerRegret_iff [Fintype α] [DecidableEq ℐ] {G : GameSamplingRule α Θ ℐ 𝓨}
    {task : IdentTask α Θ ℐ 𝓨} {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    {ω : Ω} {t : ℕ} {Rk Rl : ℝ} : G.HasLearnerRegret task O A Y ω t Rk Rl ↔
      ∀ j, (∀ a, OnlineLearning.regret (fun s w ↦ -∑ b, w b * G.gainSeq O A Y ω j s b)
          ((G.alloc j).run (fun _ ↦ ()) (G.gainSeq O A Y ω j)) (Pi.single a 1) t ≤ Rk) ∧
        ∀ θ' ∈ task.alt j, OnlineLearning.regret
          (fun s q ↦ q.weights.sum fun θ' r ↦ r * G.lossSeq O A Y ω j s θ')
          ((G.alt j).run (G.lossSeq O A Y ω j) (G.lossSeq O A Y ω j)) (StdSimplex.single θ') t ≤
            Rl :=
  Iff.rfl

/-- The regret bounds of the learners can be increased. -/
lemma HasLearnerRegret.mono [Fintype α] [DecidableEq ℐ] {G : GameSamplingRule α Θ ℐ 𝓨}
    {task : IdentTask α Θ ℐ 𝓨} {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    {ω : Ω} {t : ℕ} {Rk Rl Rk' Rl' : ℝ} (h : G.HasLearnerRegret task O A Y ω t Rk Rl)
    (hk : Rk ≤ Rk') (hl : Rl ≤ Rl') : G.HasLearnerRegret task O A Y ω t Rk' Rl' :=
  fun j ↦ ⟨fun a ↦ ((h j).1 a).trans hk, fun θ' hθ' ↦ ((h j).2 θ' hθ').trans hl⟩

variable [Fintype α] {G : GameSamplingRule α Θ ℐ 𝓨} {task : IdentTask α Θ ℐ 𝓨}
  {mean : Θ → α → ℝ} {I : α → Set ℝ} {σ2 L : ℝ≥0} {D : ℝ} {f : ℕ → ℝ}

/-! ### Optimism and slack of the gains -/

/-- **The optimism slack** [DKM19, Lemma 15]. On a regular task, for a rule that satisfies
`IsOptimistic` with `0 ≤ f n ≤ F`, the optimistic gain of an arm against a distribution on the
admissible models exceeds its expected divergence at the estimate by at most the confidence width
`F / N_a + L √(2 σ² F) / √(N_a)`, and by at most `D` if the arm has not been pulled. -/
lemma IsOptimistic.optimisticGain_le (hG : G.IsOptimistic task mean I σ2 f)
    (hd : task.IsRegular G.divergence mean I σ2 L D) {n : ℕ} {h : Hist Unit α 𝓨 n}
    {q : StdSimplex ℝ Θ} (hq : ↑q.weights.support ⊆ task.M) {F : ℝ} (hf : 0 ≤ f n) (hF : f n ≤ F)
    (a : α) :
    G.optimisticGain n h q a ≤ (q.weights.sum fun θ r ↦ r * G.divergence a (G.est n h a) θ) +
      confidenceWidth F (L * √(2 * σ2 * F)) D (pullCount' n h a) := by
  have hmem : ∀ y ∈ I a, ∀ θ ∈ q.weights.support, G.divergence a y θ ∈ Set.Icc 0 D :=
    fun y hy θ hθ ↦ ⟨hd.nonneg θ (hq hθ) a y hy, hd.le_bound θ (hq hθ) a y hy⟩
  have hest := StdSimplex.weights_sum_mul_mem_Icc (hmem _ (hG.est_mem n h a))
  have hlo := StdSimplex.weights_sum_mul_mem_Icc (hmem _ (hG.lower_mem n h a))
  have hup := StdSimplex.weights_sum_mul_mem_Icc (hmem _ (hG.upper_mem n h a))
  by_cases hN : pullCount' n h a = 0
  · -- an arm not pulled yet has no bonus, and its divergences are in `[0, D]`
    rw [optimisticGain_def, hG.bonus_eq, hN, confidenceWidth_zero_right, Nat.cast_zero, div_zero]
    exact max_le (by linarith [hest.1, hlo.1, hlo.2])
      (max_le (by linarith [hest.1, hlo.2]) (by linarith [hest.1, hup.2]))
  · -- one end `ξ` of the confidence interval attains the optimistic gain
    obtain ⟨ξ, hξI, hξ, hu⟩ : ∃ ξ ∈ I a, |ξ - G.est n h a| ≤ √(2 * σ2 * f n) / √(pullCount' n h a) ∧
        G.optimisticGain n h q a ≤
          max (G.bonus n h a) (q.weights.sum fun θ r ↦ r * G.divergence a ξ θ) := by
      rcases le_total (q.weights.sum fun θ r ↦ r * G.divergence a (G.lower n h a) θ)
        (q.weights.sum fun θ r ↦ r * G.divergence a (G.upper n h a) θ) with hle | hle
      · exact ⟨_, hG.upper_mem n h a, hG.abs_upper_sub_le n h a hN, by
          rw [optimisticGain_def, max_eq_right hle]⟩
      · exact ⟨_, hG.lower_mem n h a, hG.abs_lower_sub_le n h a hN, by
          rw [optimisticGain_def, max_eq_left hle]⟩
    have key := sub_sum_weights_mul_le_max (ℓ := G.divergence a)
      (fun θ hθ ↦ hd.lipschitzOnWith θ (hq hθ) a) (hG.est_mem n h a) hξI
      (fun θ hθ ↦ (hmem _ (hG.est_mem n h a) θ hθ).1) hu hξ
    have h1 : G.bonus n h a ≤ F / pullCount' n h a := by
      rw [hG.bonus_eq]
      gcongr
    have h2 : (L : ℝ) * (√(2 * σ2 * f n) / √(pullCount' n h a)) ≤
        L * √(2 * σ2 * F) / √(pullCount' n h a) := by
      rw [← mul_div_assoc]
      gcongr
    have h3 : 0 ≤ F / (pullCount' n h a : ℝ) := div_nonneg (hf.trans hF) (Nat.cast_nonneg _)
    have h4 : 0 ≤ L * √(2 * σ2 * F) / √(pullCount' n h a) := by positivity
    rw [confidenceWidth_of_ne_zero _ _ _ hN]
    linarith [key.trans (max_le (h1.trans (le_add_of_nonneg_right h4))
      (h2.trans (le_add_of_nonneg_left h3)))]

/-- **Optimism of the gains** [DKM19, Lemma 12]. On a regular task, for a rule that satisfies
`IsOptimistic`, the optimistic gain of an arm `a` against a distribution on the admissible models is
at least the expected Kullback–Leibler divergence from the arm `a` of the admissible model `θ`, if
`N_a d_a(x_a, θ) ≤ f n`. -/
lemma IsOptimistic.sum_mul_klDiv_le (hG : G.IsOptimistic task mean I σ2 f)
    (hd : task.IsRegular G.divergence mean I σ2 L D) {θ : Θ} (hθ : θ ∈ task.M) {n : ℕ}
    {h : Hist Unit α 𝓨 n} {q : StdSimplex ℝ Θ} (hq : ↑q.weights.support ⊆ task.M) {a : α}
    (ha : pullCount' n h a * G.divergence a (G.est n h a) θ ≤ f n) :
    (q.weights.sum fun θ' r ↦ ENNReal.ofReal r * klDiv (task.ν θ a) (task.ν θ' a)) ≤
      ENNReal.ofReal (G.optimisticGain n h q a) := by
  have hm := hG.mean_mem_Icc n h a θ hθ ha
  have hmI := hd.mean_mem θ hθ a
  calc (q.weights.sum fun θ' r ↦ ENNReal.ofReal r * klDiv (task.ν θ a) (task.ν θ' a))
      ≤ q.weights.sum fun θ' r ↦ ENNReal.ofReal (r * G.divergence a (mean θ a) θ') := by
        refine Finsupp.sum_le_sum fun θ' hθ' ↦ ?_
        rw [ENNReal.ofReal_mul (q.nonneg θ')]
        gcongr
        exact hd.klDiv_le θ hθ θ' (hq hθ') a
    _ = ENNReal.ofReal (q.weights.sum fun θ' r ↦ r * G.divergence a (mean θ a) θ') :=
        (ENNReal.ofReal_sum_of_nonneg fun θ' hθ' ↦
          mul_nonneg (q.nonneg θ') (hd.nonneg θ' (hq hθ') a _ hmI)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal <| G.sum_mul_divergence_le_optimisticGain (fun θ' hθ' ↦
        (hd.convexOn θ' (hq hθ') a).subset
          ((hd.convexOn θ' (hq hθ') a).1.ordConnected.out (hG.lower_mem n h a)
            (hG.upper_mem n h a)) (convex_Icc _ _)) hm

/-- **A wrong candidate has an arm with a large exploration bonus** [DKM19, Lemma 18]. For a rule
that satisfies `IsOptimistic`, let every alternative to `i` be separated from the admissible model
`θ` by `ε` on some arm. If every arm has been pulled, the model `θ` is in the confidence region and
the candidate answer is not `i`, then some arm has an exploration bonus at least `ε / 2`. -/
lemma IsOptimistic.exists_half_le_div (hG : G.IsOptimistic task mean I σ2 f)
    {θ : Θ} (hθ : θ ∈ task.M) {i : ℐ} {ε : ℝ}
    (hsep : ∀ θ' ∈ task.alt i, ∃ a, ∀ y ∈ I a, ε ≤ G.divergence a y θ' + G.divergence a y θ)
    {n : ℕ} {h : Hist Unit α 𝓨 n}
    (hconc : ∀ a, pullCount' n h a * G.divergence a (G.est n h a) θ ≤ f n)
    (hpos : ∀ a, 0 < pullCount' n h a) (hcand : G.cand n h ≠ i) :
    ∃ a, ε / 2 ≤ f n / pullCount' n h a := by
  -- the candidate answer is the correct answer of a model of the confidence region
  obtain ⟨θ', hθ', hcorr, hθ's⟩ := hG.exists_correct_eq n h ⟨θ, hθ, hconc⟩
  have hne : i ∉ task.correct θ' := by simpa [hcorr] using hcand.symm
  obtain ⟨a, ha⟩ := task.exists_le_two_mul_div_of_mem_alt hsep (task.mem_alt_iff.2 ⟨hθ', hne⟩)
    (hG.est_mem n h) (fun a ↦ Nat.cast_pos.2 (hpos a)) hθ's hconc
  exact ⟨a, by linarith⟩

/-! ### The rounds of the answers along a trajectory -/

section Trajectory

variable [DecidableEq ℐ] {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {ω : Ω}
  {θ : Θ} {i : ℐ} {n s₀ : ℕ} {x Rk Rl : ℝ}

/-- The weights of the meta-algorithm are allocations. -/
lemma IsOptimistic.weights_mem_simplex (hG : G.IsOptimistic task mean I σ2 f) (n : ℕ)
    (h : Hist Unit α 𝓨 n) : G.weights n h ∈ simplex α :=
  G.weights_mem_simplex hG.alloc_mem_simplex n h

/-- The weights of the meta-algorithm are nonnegative. -/
lemma IsOptimistic.weights_nonneg (hG : G.IsOptimistic task mean I σ2 f) (n : ℕ)
    (h : Hist Unit α 𝓨 n) (a : α) : 0 ≤ G.weights n h a :=
  (mem_simplex_iff.1 (hG.weights_mem_simplex n h)).1 a

/-- The alternative player of the candidate answer plays a distribution on its alternatives, if it
has any. -/
lemma IsOptimistic.altDist_support_subset (hG : G.IsOptimistic task mean I σ2 f) {n : ℕ}
    {h : Hist Unit α 𝓨 n} (hne : (task.alt (G.cand n h)).Nonempty) :
    ↑(G.altDist n h).weights.support ⊆ task.alt (G.cand n h) := by
  rw [altDist_def]
  exact hG.alt_support_subset _ hne _ _ _

/-- The optimistic gains are nonnegative if the exploration rate is. -/
lemma IsOptimistic.gains_nonneg (hG : G.IsOptimistic task mean I σ2 f) {n : ℕ} (hf : 0 ≤ f n)
    (h : Hist Unit α 𝓨 n) (a : α) : 0 ≤ G.gains n h a := by
  rw [gains_def]
  refine le_trans ?_ (G.bonus_le_optimisticGain n h _ a)
  rw [hG.bonus_eq]
  positivity

/-- **The saddle-point inequality with the confidence widths** [DKM19, Appendix D.2]. On a regular
task, for a rule that satisfies `IsOptimistic` with a nondecreasing exploration rate `f ≥ 0`, let
the learners have regrets `Rk` and `Rl` after `t ≤ n` rounds. Then on the rounds `s < t` whose
candidate answer is `j`, for every alternative `θ'` to `j`, the total gain of every arm is at most
the total loss of `θ'`, plus `Rk + Rl`, plus the sum of the weights times the confidence widths
`confidenceWidth (f n) (L √(2 σ² f n)) D (N_b)` of the arms. -/
lemma IsOptimistic.sum_gains_le (hG : G.IsOptimistic task mean I σ2 f)
    (hd : task.IsRegular G.divergence mean I σ2 L D) (hf0 : ∀ n, 0 ≤ f n) (hf : Monotone f)
    {t : ℕ} (htn : t ≤ n) {j : ℐ} {θ' : Θ} (hθ' : θ' ∈ task.alt j)
    (hR : G.HasLearnerRegret task O A Y ω t Rk Rl) (a : α) :
    ∑ s ∈ range t with G.cand s (history O A Y s ω) = j, G.gains s (history O A Y s ω) a ≤
      ∑ s ∈ range t with G.cand s (history O A Y s ω) = j,
        ∑ b, G.weights s (history O A Y s ω) b *
          G.divergence b (G.est s (history O A Y s ω) b) θ' +
      (Rk + Rl + ∑ s ∈ range t with G.cand s (history O A Y s ω) = j,
        ∑ b, G.weights s (history O A Y s ω) b *
          confidenceWidth (f n) (L * √(2 * σ2 * f n)) D (pullCount A b s ω)) := by
  refine G.sum_gains_le_sum_sum_mul_add_of_regret O A Y ω j
    (fun s _ _ ↦ hG.weights_nonneg _ _) (fun s hs hj b ↦ ?_) (hR j).1
    ((hR j).2 θ' hθ') a
  rw [pullCount_eq_pullCount' (O := O) (R' := Y), gains_def]
  refine hG.optimisticGain_le hd ?_ (hf0 s) (hf (hs.le.trans htn)) b
  subst hj
  exact (hG.altDist_support_subset ⟨θ', hθ'⟩).trans (task.alt_subset_M _)

/-- Along a trajectory, the sum of the confidence widths over the rounds `s < t` that satisfy a
predicate is at most the sum over the rounds `s < n`, for `t ≤ n`. -/
private lemma sum_filter_sum_mul_confidenceWidth_le (hG : G.IsOptimistic task mean I σ2 f)
    (hsum : ∀ u v z : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ z → ∑ s ∈ range n, ∑ a,
      G.weights s (history O A Y s ω) a * confidenceWidth u v z (pullCount A a s ω) ≤
        trackingSlack (Fintype.card α) n u v z)
    {t : ℕ} (ht : t ≤ n) (p : ℕ → Prop) [DecidablePred p] {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : 0 ≤ z) :
    ∑ s ∈ range t with p s, ∑ a,
      G.weights s (history O A Y s ω) a * confidenceWidth u v z (pullCount A a s ω) ≤
        trackingSlack (Fintype.card α) n u v z :=
  (sum_le_sum_of_subset_of_nonneg
    ((filter_subset _ _).trans (range_subset_range.2 ht)) fun _ _ _ ↦ sum_nonneg fun b _ ↦
      mul_nonneg (hG.weights_nonneg _ _ b)
        (confidenceWidth_nonneg hu hv hz _)).trans (hsum u v z hu hv hz)

/-- **The slacks of the rounds of the correct answer** [DKM19, Appendix D.6]: the slack of
`IdentTask.card_mul_answerValue_le_iInf_add` at the round `t ≤ n`, with the confidence widths of the
gains and of the estimates, is at most the regrets of the learners plus `gameSlack`. -/
private lemma slack_le_gameSlack (hG : G.IsOptimistic task mean I σ2 f) (hD : 0 ≤ D)
    (hf0 : 0 ≤ f n)
    (hsum : ∀ u v z : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ z → ∑ s ∈ range n, ∑ a,
      G.weights s (history O A Y s ω) a * confidenceWidth u v z (pullCount A a s ω) ≤
        trackingSlack (Fintype.card α) n u v z) {t : ℕ} (ht : t ≤ n) :
    L * ∑ a, (pullCount A a t ω : ℝ) *
        confidenceWidth 0 √(2 * σ2 * f n) √(2 * σ2 * D) (pullCount A a t ω) +
      (Fintype.card α - 1) * Fintype.card α * D +
      L * ∑ s ∈ range t with G.cand s (history O A Y s ω) = i, ∑ a,
        G.weights s (history O A Y s ω) a *
          confidenceWidth 0 √(2 * σ2 * f n) √(2 * σ2 * D) (pullCount A a s ω) +
      (Rk + Rl + ∑ s ∈ range t with G.cand s (history O A Y s ω) = i, ∑ a,
        G.weights s (history O A Y s ω) a *
          confidenceWidth (f n) (L * √(2 * σ2 * f n)) D (pullCount A a s ω)) ≤
      Rk + Rl + gameSlack (Fintype.card α) n σ2 L D (f n) := by
  have hN : L * ∑ a, (pullCount A a t ω : ℝ) *
      confidenceWidth 0 √(2 * σ2 * f n) √(2 * σ2 * D) (pullCount A a t ω) ≤
      L * √(2 * σ2 * f n) * √(Fintype.card α * n) := by
    simp only [natCast_mul_confidenceWidth_zero_left]
    rw [← mul_sum, ← mul_assoc]
    gcongr
    exact (sum_sqrt_pullCount_le ω t).trans (by gcongr)
  have hr := mul_le_mul_of_nonneg_left (sum_filter_sum_mul_confidenceWidth_le hG hsum ht
    (fun s ↦ G.cand s (history O A Y s ω) = i) le_rfl (Real.sqrt_nonneg (2 * σ2 * f n))
    (Real.sqrt_nonneg (2 * σ2 * D))) L.coe_nonneg
  rw [mul_trackingSlack, mul_zero] at hr
  have hC := sum_filter_sum_mul_confidenceWidth_le hG hsum ht
    (fun s ↦ G.cand s (history O A Y s ω) = i) hf0 (v := L * √(2 * σ2 * f n))
    (by positivity) hD
  rw [gameSlack_def, optimismSlack_def]
  linarith

/-- **The slacks of the wrong answers** [DKM19, Appendix D.5]: at most `#ℐ - 1` answers other than
`i` are the candidates of rounds `s ∈ [s₀, n)`, and the sum over these answers of the regrets
`Rk + Rl` plus the confidence widths of their rounds `s < n` is at most `(#ℐ - 1) (Rk + Rl)` plus
`optimismSlack`. -/
private lemma sum_image_cand_le [Fintype ℐ] (hG : G.IsOptimistic task mean I σ2 f) (hD : 0 ≤ D)
    (hf0 : 0 ≤ f n)
    (hsum : ∀ u v z : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ z → ∑ s ∈ range n, ∑ a,
      G.weights s (history O A Y s ω) a * confidenceWidth u v z (pullCount A a s ω) ≤
        trackingSlack (Fintype.card α) n u v z) (hR0 : 0 ≤ Rk + Rl) :
    ∑ j ∈ {s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i}.image
        (fun s ↦ G.cand s (history O A Y s ω)),
      (Rk + Rl + ∑ s ∈ range n with G.cand s (history O A Y s ω) = j, ∑ b,
        G.weights s (history O A Y s ω) b *
          confidenceWidth (f n) (L * √(2 * σ2 * f n)) D (pullCount A b s ω)) ≤
      (Fintype.card ℐ - 1) * (Rk + Rl) + optimismSlack (Fintype.card α) n σ2 L D (f n) := by
  set T := {s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i}.image
    fun s ↦ G.cand s (history O A Y s ω)
  -- the answer `i` is not in `T`
  have hcard : (#T : ℝ) ≤ Fintype.card ℐ - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast card_lt_univ_of_notMem (x := i) fun h ↦ by
      obtain ⟨s, hs, hsi⟩ := mem_image.1 h
      exact (mem_filter.1 hs).2.2 hsi
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_fiberwise_eq_sum_filter, optimismSlack_def]
  exact add_le_add (mul_le_mul_of_nonneg_right hcard hR0)
    (sum_filter_sum_mul_confidenceWidth_le hG hsum le_rfl _ hf0 (by positivity) hD)

/-! The standing assumptions on the trajectory, for a horizon `n`, a burn-in `s₀` and a
concentration level `x`, are the following. The task is regular, the rule satisfies `IsOptimistic`
with a nondecreasing exploration rate `f ≥ 0`, and the model `θ` is admissible. The concentration
level is at most the exploration rate, `x ≤ f n` and `x ≤ f s` for `s₀ ≤ s < n`, and the estimates
are concentrated: `N_a(s) d_a(x_{s,a}, θ) ≤ x` for every round `s < n` and every arm `a`. The
weights times the confidence widths sum to at most `trackingSlack`
(`CumulativeTracking.sum_sum_mul_confidenceWidth_le`). The learners have regrets `Rk` and `Rl`, with
`0 ≤ Rk + Rl`, after every number `t ≤ n` of rounds. -/

variable (hG : G.IsOptimistic task mean I σ2 f) (hd : task.IsRegular G.divergence mean I σ2 L D)
  (hf0 : ∀ n, 0 ≤ f n) (hf : Monotone f) (hθ : θ ∈ task.M) (hxn : x ≤ f n)
  (hxf : ∀ s < n, s₀ ≤ s → x ≤ f s)
  (hconc : ∀ s < n, ∀ a,
    pullCount A a s ω * G.divergence a (G.est s (history O A Y s ω) a) θ ≤ x)
  (hsum : ∀ u v z : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ z → ∑ s ∈ range n, ∑ a,
    G.weights s (history O A Y s ω) a * confidenceWidth u v z (pullCount A a s ω) ≤
      trackingSlack (Fintype.card α) n u v z)
  (hR0 : 0 ≤ Rk + Rl)
  (hR : ∀ t ≤ n, G.HasLearnerRegret task O A Y ω t Rk Rl)

include hG hd hf0 hf hθ hxn hxf hconc hsum hR0 hR

/-- **The number of rounds of the wrong answers** [DKM19, Appendix D.5]. Under the standing
assumptions on the trajectory, let `i` be the only correct answer of `θ`, let every alternative to
`i` be separated from `θ` by `ε` on some arm, and at the rounds `s₀ ≤ s < n`, let every arm have
been pulled and `c f(n) ≤ f(s)` for `c ≥ 0`. Then `c ε / 2` times the number of rounds
`s ∈ [s₀, n)` whose candidate is not `i` is at most `(#ℐ - 1) (Rk + Rl)` plus twice the slack
`optimismSlack` of the gains. -/
theorem IsOptimistic.mul_card_filter_cand_ne_le [Fintype ℐ] [Nonempty α]
    (hi : task.correct θ = {i}) {c ε : ℝ} (hc : 0 ≤ c)
    (hsep : ∀ θ' ∈ task.alt i, ∃ a, ∀ y ∈ I a, ε ≤ G.divergence a y θ' + G.divergence a y θ)
    (hcf : ∀ s < n, s₀ ≤ s → c * f n ≤ f s)
    (hpos : ∀ s < n, s₀ ≤ s → ∀ a, 0 < pullCount A a s ω) :
    c * (ε / 2) * #{s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i} ≤
      (Fintype.card ℐ - 1) * (Rk + Rl) +
        2 * optimismSlack (Fintype.card α) n σ2 L D (f n) := by
  classical
  have hD : 0 ≤ D := hd.bound_nonneg hθ
  set R' := {s ∈ range n | s₀ ≤ s}
  -- Step 1: at the rounds `s < n`, the divergences at the estimates are at most `f n / N_a`, or `D`
  have he : ∀ s ∈ range n, ∀ b, G.divergence b (G.est s (history O A Y s ω) b) θ ≤
      confidenceWidth (f n) 0 D (pullCount A b s ω) := fun s hs b ↦ by
    have h := (hconc s (mem_range.1 hs) b).trans hxn
    rw [pullCount_eq_pullCount' (O := O) (R' := Y)] at h ⊢
    exact hd.le_confidenceWidth hθ (hG.est_mem _ _ _) h
  -- Step 2: at the rounds `s ∈ [s₀, n)`, the exploration rates are comparable, every arm has been
  -- pulled, and the gains exceed the exploration bonuses `f s / N_a`
  have hcf' : ∀ s ∈ R', ∀ t ∈ R', c * f t ≤ f s := fun s hs t ht ↦ by
    rw [mem_filter, mem_range] at hs ht
    exact (mul_le_mul_of_nonneg_left (hf ht.1.le) hc).trans (hcf s hs.1 hs.2)
  have hpos' : ∀ s ∈ R', ∀ a, (0 : ℝ) < pullCount A a s ω := fun s hs a ↦ by
    rw [mem_filter, mem_range] at hs
    exact Nat.cast_pos.2 (hpos s hs.1 hs.2 a)
  have hbonus : ∀ s ∈ R', ∀ a, f s / pullCount A a s ω ≤ G.gains s (history O A Y s ω) a :=
    fun s _ a ↦ by
      rw [pullCount_eq_pullCount' (O := O) (R' := Y), ← hG.bonus_eq, gains_def]
      exact G.bonus_le_optimisticGain _ _ _ _
  -- Step 3: at these rounds, a wrong candidate has an arm with a bonus at least `ε / 2`
  have hwit : ∀ s ∈ R', G.cand s (history O A Y s ω) ∉ task.correct θ →
      ∃ a, ε / 2 ≤ f s / pullCount A a s ω := fun s hs hcand ↦ by
    rw [mem_filter, mem_range] at hs
    rw [hi, Set.mem_singleton_iff] at hcand
    simp only [pullCount_eq_pullCount' (O := O) (R' := Y)] at hconc hpos ⊢
    exact hG.exists_half_le_div hθ hsep (fun a ↦ (hconc s hs.1 a).trans (hxf s hs.1 hs.2))
      (hpos s hs.1 hs.2) hcand
  -- Step 4: the saddle-point bound on the rounds of the wrong answers, and the slacks of its sums
  have key := task.mul_card_filter_notMem_correct_le hθ (R := range n) (R' := R')
    (filter_subset _ _) (cand := fun s ↦ G.cand s (history O A Y s ω))
    (w := fun s ↦ G.weights s (history O A Y s ω)) (U := fun s ↦ G.gains s (history O A Y s ω))
    (d := G.divergence) (xs := fun s ↦ G.est s (history O A Y s ω))
    (fun j θ' hθ' a ↦ hG.sum_gains_le hd hf0 hf le_rfl hθ' (hR n le_rfl) a)
    (fun s _ ↦ hG.weights_nonneg _ _) he (fun s _ _ ↦ confidenceWidth_nonneg (hf0 n) le_rfl hD _)
    (fun s _ ↦ hG.gains_nonneg (hf0 s) _) hc (fun s _ ↦ hf0 s) hcf' hpos'
    (fun s _ t _ hst a ↦ Nat.cast_le.2 (pullCount_mono a hst ω)) hbonus hwit
  have hset : {s ∈ R' | G.cand s (history O A Y s ω) ∉ task.correct θ} =
      {s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i} := by
    rw [filter_filter, hi]
    simp
  rw [hset] at key
  have hmono := trackingSlack_mono (Fintype.card α) n (le_refl (f n))
    (show (0 : ℝ) ≤ L * √(2 * σ2 * f n) by positivity) (le_refl D)
  rw [← optimismSlack_def] at hmono
  linarith [sum_image_cand_le (L := L) (i := i) (s₀ := s₀) hG hD (hf0 n) hsum hR0,
    sum_filter_sum_mul_confidenceWidth_le hG hsum le_rfl
      (fun s ↦ G.cand s (history O A Y s ω) ∉ task.correct θ) (hf0 n) le_rfl hD]

omit hR0 in
/-- **The rounds of the correct answer** [DKM19, Appendix D.6]. Under the standing assumptions on
the trajectory, let the counts track the weights up to `K - 1`. If the answer `i` has an
alternative, then at every round `t < n`, the number of earlier rounds `s ≥ s₀` with candidate `i`,
times the value `D(θ, ¬i)` of the game, is at most the generalized likelihood ratio of `i` at round
`t` plus the regrets of the learners and `gameSlack`. -/
theorem IsOptimistic.card_filter_mul_answerValue_le [Nonempty α]
    (htrack : ∀ t a, ∑ s ∈ range t, G.weights s (history O A Y s ω) a - (Fintype.card α - 1) ≤
      pullCount A a t ω) (hne : (task.alt i).Nonempty) {t : ℕ} (htn : t < n) :
    (#{s ∈ range t | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i} : ℝ≥0∞) * task.answerValue θ i ≤
      task.glr G.evidence t (history O A Y t ω) i +
        ENNReal.ofReal (Rk + Rl + gameSlack (Fintype.card α) n σ2 L D (f n)) := by
  have hM := task.alt_subset_M i
  have hK : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  -- on the rounds with candidate `i`, the alternative player plays on the alternatives to `i`
  have hq : ∀ s, G.cand s (history O A Y s ω) = i →
      ↑(G.altDist s (history O A Y s ω)).weights.support ⊆ task.alt i := fun s hsi ↦ by
    subst hsi
    exact hG.altDist_support_subset hne
  have hmem : ∀ s ∈ {s ∈ range t | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i},
      s < n ∧ s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i := fun s hs ↦ by
    rw [mem_filter, mem_range] at hs
    exact ⟨hs.1.trans htn, hs.2⟩
  -- the estimates are concentrated around the means of `θ`
  have hest : ∀ s < n, ∀ a, |G.est s (history O A Y s ω) a - mean θ a| ≤
      confidenceWidth 0 √(2 * σ2 * f n) √(2 * σ2 * D) (pullCount A a s ω) := fun s hs a ↦ by
    simp only [pullCount_eq_pullCount' (O := O) (R' := Y)] at hconc ⊢
    exact hd.abs_sub_mean_le hθ (hG.est_mem _ _ _) ((hconc s hs a).trans hxn)
  have key := task.card_mul_answerValue_le_iInf_add (θ := θ) (i := i) (n := t)
    (S := {s ∈ range t | G.cand s (history O A Y s ω) = i}) (filter_subset _ _)
    (S' := {s ∈ range t | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i})
    (monotone_filter_right _ fun _ _ h ↦ h.2) (w := fun s ↦ G.weights s (history O A Y s ω))
    (fun s _ ↦ hG.weights_nonneg _ _) (N := fun a ↦ pullCount A a t ω)
    (fun a ↦ Nat.cast_nonneg _) (κ := Fintype.card α - 1) (sub_nonneg.2 hK) (htrack t)
    (d := G.divergence) (fun θ' hθ' ↦ hd.lipschitzOnWith θ' (hM hθ')) (m := mean θ)
    (x := G.est t (history O A Y t ω)) (xs := fun s ↦ G.est s (history O A Y s ω)) (D := D)
    (fun θ' hθ' a ↦ hd.nonneg θ' (hM hθ') a _ (hd.mean_mem θ hθ a))
    (fun θ' hθ' a ↦ hd.le_bound θ' (hM hθ') a _ (hd.mean_mem θ hθ a)) (hd.mean_mem θ hθ)
    (hG.est_mem t _) (fun s _ ↦ hG.est_mem s _) (hest t htn)
    (fun s hs ↦ hest s ((mem_range.1 (mem_filter.1 hs).1).trans htn))
    (q := fun s ↦ G.altDist s (history O A Y s ω)) (U := fun s ↦ G.gains s (history O A Y s ω))
    (fun s hs ↦ hq s (hmem s hs).2.2) (fun s _ ↦ hG.gains_nonneg (hf0 s) _)
    (fun s hs a ↦ by
      obtain ⟨hsn, hs₀, hsi⟩ := hmem s hs
      simp only [pullCount_eq_pullCount' (O := O) (R' := Y)] at hconc
      rw [gains_def]
      exact hG.sum_mul_klDiv_le hd hθ ((hq s hsi).trans hM)
        ((hconc s hsn a).trans (hxf s hsn hs₀)))
    fun θ' hθ' a ↦ hG.sum_gains_le hd hf0 hf htn.le hθ' (hR t htn.le) a
  refine key.trans (add_le_add (le_of_eq ?_) (ENNReal.ofReal_le_ofReal
    (slack_le_gameSlack hG (hd.bound_nonneg hθ) (hf0 n) hsum htn.le)))
  simp only [task.glr_def, evidence_def, pullCount_eq_pullCount' (O := O) (R' := Y)]

/-- **The number of rounds of the correct answer** [DKM19, Appendix D.6]. Under the standing
assumptions on the trajectory, let the counts track the weights up to `K - 1`, let the value
`D(θ, ¬i)` of the game be at least `v ≥ 0`, and let the generalized likelihood ratio of `i` be at
most `b ≥ 0` at every round `t < n` with candidate `i`. Then the number of rounds `s ∈ [s₀, n)` with
candidate `i`, minus one, times `v`, is at most `b` plus the regrets of the learners and
`gameSlack`. -/
theorem IsOptimistic.card_filter_cand_eq_mul_le [Nonempty α]
    {v b : ℝ} (hv0 : 0 ≤ v) (hv : ENNReal.ofReal v ≤ task.answerValue θ i) (hb0 : 0 ≤ b)
    (htrack : ∀ t a, ∑ s ∈ range t, G.weights s (history O A Y s ω) a - (Fintype.card α - 1) ≤
      pullCount A a t ω)
    (hglr : ∀ t < n, G.cand t (history O A Y t ω) = i →
      task.glr G.evidence t (history O A Y t ω) i ≤ ENNReal.ofReal b) :
    (#{s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i} - 1 : ℝ) * v ≤
      b + (Rk + Rl + gameSlack (Fintype.card α) n σ2 L D (f n)) := by
  have hslack := gameSlack_nonneg (Fintype.card α) n σ2 L (hd.bound_nonneg hθ) (hf0 n)
  rcases {s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i}.eq_empty_or_nonempty
    with he | hne
  · rw [he, card_empty, Nat.cast_zero]
    linarith
  -- the last round `t` of the answer `i`
  set T := {s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i}
  set t := T.max' hne
  obtain ⟨htn, -, hcand⟩ : t < n ∧ s₀ ≤ t ∧ G.cand t (history O A Y t ω) = i := by
    have := T.max'_mem hne
    rwa [mem_filter, mem_range] at this
  have hT : T.erase t ⊆ {s ∈ range t | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i} := fun s hs ↦ by
    obtain ⟨hst, hsT⟩ := mem_erase.1 hs
    exact mem_filter.2 ⟨mem_range.2 (lt_of_le_of_ne (T.le_max' s hsT) hst),
      (mem_filter.1 hsT).2⟩
  have hcard : (#T - 1 : ℝ) ≤ #{s ∈ range t | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i} := by
    rw [← Nat.cast_pred hne.card_pos, ← card_erase_of_mem (T.max'_mem hne)]
    exact_mod_cast card_le_card hT
  refine (mul_le_mul_of_nonneg_right hcard hv0).trans ?_
  -- there is an alternative to `i`, as the GLR statistic of `i` is finite at round `t`
  have halt : (task.alt i).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro h
    have := hglr t htn hcand
    rw [task.glr_eq_top_of_alt_eq_empty h] at this
    exact absurd this (by simp)
  have h := (mul_le_mul_right hv _).trans
    ((hG.card_filter_mul_answerValue_le hd hf0 hf hθ hxn hxf hconc hsum hR htrack halt
      htn).trans (add_le_add_left (hglr t htn hcand) _))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add hb0 (by linarith)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h

omit hxn in
/-- **The number of rounds without stopping** ([DKM19, Appendix D.7], before solving for `n`). Under
the standing assumptions on the trajectory, except that `x ≤ f n` is not assumed, let `i` be the
only correct answer of `θ`, let the value `D(θ, ¬i)` of its game be at least `v > 0`, let
every alternative to `i` be separated from `θ` by `ε > 0` on some arm, let `c f(n) ≤ f(s)` for
`c > 0` and let every arm have been pulled at the rounds `s₀ ≤ s < n`, and let the counts track the
weights up to `K - 1`. If at every round `t < n` the generalized likelihood ratio of the candidate
answer is at most `b ≥ 0`, then
`n ≤ s₀ + 1 + (b + Rk + Rl + gameSlack) / v + 2 / (c ε) ((#ℐ - 1) (Rk + Rl) + 2 optimismSlack)`. -/
theorem IsOptimistic.natCast_le [Fintype ℐ] [Nonempty α] (hi : task.correct θ = {i})
    {c ε v b : ℝ} (hc : 0 < c) (hε : 0 < ε) (hv0 : 0 < v)
    (hv : ENNReal.ofReal v ≤ task.answerValue θ i) (hb0 : 0 ≤ b)
    (hsep : ∀ θ' ∈ task.alt i, ∃ a, ∀ y ∈ I a, ε ≤ G.divergence a y θ' + G.divergence a y θ)
    (hcf : ∀ s < n, s₀ ≤ s → c * f n ≤ f s)
    (hpos : ∀ s < n, s₀ ≤ s → ∀ a, 0 < pullCount A a s ω)
    (htrack : ∀ t a, ∑ s ∈ range t, G.weights s (history O A Y s ω) a - (Fintype.card α - 1) ≤
      pullCount A a t ω)
    (hglr : ∀ t < n, task.glr G.evidence t (history O A Y t ω) (G.cand t (history O A Y t ω)) ≤
      ENNReal.ofReal b) :
    (n : ℝ) ≤ s₀ + 1 + (b + (Rk + Rl + gameSlack (Fintype.card α) n σ2 L D (f n))) / v +
      2 / (c * ε) * ((Fintype.card ℐ - 1) * (Rk + Rl) +
        2 * optimismSlack (Fintype.card α) n σ2 L D (f n)) := by
  have hℐ : (1 : ℝ) ≤ Fintype.card ℐ := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hX : 0 ≤ (Fintype.card ℐ - 1) * (Rk + Rl) +
      2 * optimismSlack (Fintype.card α) n σ2 L D (f n) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hℐ) hR0) (mul_nonneg zero_le_two
      (optimismSlack_nonneg _ _ _ _ (hd.bound_nonneg hθ) (hf0 n)))
  have hslack := gameSlack_nonneg (Fintype.card α) n σ2 L (hd.bound_nonneg hθ) (hf0 n)
  rcases le_or_gt n s₀ with hn | hn
  · have hn' : (n : ℝ) ≤ s₀ := by exact_mod_cast hn
    have h1 := div_nonneg (add_nonneg hb0 (add_nonneg hR0 hslack)) hv0.le
    have h2 := mul_nonneg (div_nonneg zero_le_two (mul_pos hc hε).le) hX
    linarith
  have hxn : x ≤ f n := (hxf s₀ hn le_rfl).trans (hf hn.le)
  have hne := hG.mul_card_filter_cand_ne_le hd hf0 hf hθ hxn hxf hconc hsum hR0 hR hi hc.le hsep
    hcf hpos
  have heq := hG.card_filter_cand_eq_mul_le hd hf0 hf hθ hxn hxf hconc hsum hR0 hR hv0.le hv hb0
    htrack fun t ht hti ↦ by simpa only [hti] using hglr t ht
  set X := (Fintype.card ℐ - 1) * (Rk + Rl) + 2 * optimismSlack (Fintype.card α) n σ2 L D (f n)
  have hcount : n ≤ s₀ + #{s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i} +
      #{s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i} := by
    have hsub : range n ⊆ range s₀ ∪ {s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i} ∪
        {s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i} := fun s hs ↦ by
      simp only [mem_union, mem_filter, hs, true_and, mem_range]
      by_cases hsi : G.cand s (history O A Y s ω) = i <;> simp [hsi, lt_or_ge]
    simpa using (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hcount' : (n : ℝ) ≤ s₀ + #{s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) = i} +
      #{s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i} := by exact_mod_cast hcount
  have h1 := (le_div_iff₀ hv0).2 heq
  have h2 : (#{s ∈ range n | s₀ ≤ s ∧ G.cand s (history O A Y s ω) ≠ i} : ℝ) ≤
      2 / (c * ε) * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

end Trajectory

end GameSamplingRule

namespace IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype ℐ] [DecidableEq ℐ] {mℐ : MeasurableSpace ℐ}
  {m𝓨 : MeasurableSpace 𝓨} {task : IdentTask α Θ ℐ 𝓨} {G : GameSamplingRule α Θ ℐ 𝓨}
  {hw : ∀ n, Measurable (G.weights n)} {β : (n : ℕ) → Hist Unit α 𝓨 n → ℝ≥0∞}
  {hcand : ∀ n, Measurable (G.cand n)}
  {hstop : ∀ n, MeasurableSet {h | β n h < task.glr G.evidence n h (G.cand n h)}}
  {mean : Θ → α → ℝ} {I : α → Set ℝ} {σ2 L : ℝ≥0} {D : ℝ} {f : ℕ → ℝ}
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨} {env : Environment Unit α 𝓨}

/-- **Non-asymptotic sample complexity of the pure exploration meta-algorithm** (the reduction in
the proof of [DKM19, Theorem 2]). Consider a regular task and a rule that satisfies `IsOptimistic`
with a nondecreasing exploration rate `f ≥ 0`, along a run of the sampling rule of the
meta-algorithm in any environment. Let `i` be the only correct answer of the admissible model `θ`,
let the value `D(θ, ¬i)` of its game be at least `v > 0`, and let every alternative to `i` be
separated from `θ` by `ε > 0` on some arm. For every horizon `n`, let the thresholds of the rounds
`t < n` be at most `b n ≥ 0`, let the learners have regrets `Rk n` and `Rl n` up to the round `n`,
with `0 ≤ Rk n + Rl n`, and let the burn-in `s₀ n ≥ K` and the concentration level `x n` be such
that `x n ≤ f s` and `c f(n) ≤ f(s)` at the rounds `s₀ n ≤ s < n`, with `c > 0`. If every `n ≥ T₀`
exceeds `s₀ n + 1 + (b n + Rk n + Rl n + gameSlack) / v +
2 / (c ε) ((#ℐ - 1) (Rk n + Rl n) + 2 optimismSlack)`,
then `𝔼[τ] ≤ T₀ + ∑_{n ≥ T₀} P(∃ s < n, ∃ a, x n < N_a(s) d_a(x_{s,a}, θ))`. -/
theorem expectedStoppingTime_gameExploration_le
    (hseq : IsAlgEnvSeq O A Y (cumulativeTracking G.weights hw) env P)
    (hG : G.IsOptimistic task mean I σ2 f) (hd : task.IsRegular G.divergence mean I σ2 L D)
    (hf0 : ∀ n, 0 ≤ f n) (hf : Monotone f) {θ : Θ} (hθ : θ ∈ task.M) {i : ℐ}
    (hi : task.correct θ = {i}) {ε v : ℝ} (hε : 0 < ε) (hv0 : 0 < v)
    (hv : ENNReal.ofReal v ≤ task.answerValue θ i)
    (hsep : ∀ θ' ∈ task.alt i, ∃ a, ∀ y ∈ I a, ε ≤ G.divergence a y θ' + G.divergence a y θ)
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (hβ : ∀ n, ∀ t < n, ∀ h, β t h ≤ ENNReal.ofReal (b n))
    {Rk Rl : ℕ → ℝ} (hR0 : ∀ n, 0 ≤ Rk n + Rl n)
    (hR : ∀ ω n, ∀ t ≤ n, G.HasLearnerRegret task O A Y ω t (Rk n) (Rl n))
    {c : ℝ} (hc : 0 < c) {x : ℕ → ℝ} {s₀ : ℕ → ℕ}
    (hs₀ : ∀ n, Fintype.card α ≤ s₀ n) (hcf : ∀ n, ∀ s < n, s₀ n ≤ s → c * f n ≤ f s)
    (hxf : ∀ n, ∀ s < n, s₀ n ≤ s → x n ≤ f s) {T₀ : ℕ}
    (hT₀ : ∀ n ≥ T₀, s₀ n + 1 +
      (b n + (Rk n + Rl n + gameSlack (Fintype.card α) n σ2 L D (f n))) / v +
      2 / (c * ε) * ((Fintype.card ℐ - 1) * (Rk n + Rl n) +
        2 * optimismSlack (Fintype.card α) n σ2 L D (f n)) < n) :
    expectedStoppingTime (task.gameExploration G hw β hcand hstop) env ≤
      T₀ + ∑' n, P {ω | ∃ s < n + T₀, ∃ a, x (n + T₀) <
        pullCount A a s ω * G.divergence a (G.est s (history O A Y s ω) a) θ} := by
  have hw1 : ∀ n h, ∑ a, G.weights n h a = 1 := fun n h ↦
    (mem_simplex_iff.1 (hG.weights_mem_simplex n h)).2
  -- the event on which the tracking guarantees hold, and the concentration events
  set E₀ : Set Ω := {ω | (∀ n ≥ Fintype.card α, ∀ a, 0 < pullCount A a n ω) ∧
    (∀ n a, ∑ s ∈ range n, G.weights s (history O A Y s ω) a - (Fintype.card α - 1) ≤
      pullCount A a n ω) ∧
    ∀ (n : ℕ) (u v z : ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ z → ∑ s ∈ range n, ∑ a,
      G.weights s (history O A Y s ω) a * confidenceWidth u v z (pullCount A a s ω) ≤
        trackingSlack (Fintype.card α) n u v z} with hE₀
  have hE₀_ae : ∀ᵐ ω ∂P, ω ∈ E₀ := by
    filter_upwards [CumulativeTracking.pullCount_pos_of_card_le hseq,
      CumulativeTracking.sum_sub_le_pullCount hG.weights_nonneg hw1 hseq,
      CumulativeTracking.sum_sum_mul_confidenceWidth_le hG.weights_nonneg hw1 hseq] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set B : ℕ → Set Ω := fun n ↦ {ω | ∃ s < n, ∃ a, x n <
    pullCount A a s ω * G.divergence a (G.est s (history O A Y s ω) a) θ} with hB
  refine (expectedStoppingTime_le_add_tsum_measure_compl (E := fun n ↦ E₀ ∩ (B n)ᶜ) (T₀ := T₀)
    (by rwa [alg_gameExploration]) fun n hn ω hω ↦ ?_).trans ?_
  · -- if the algorithm had not stopped by the round `n ≥ T₀`, `n` would satisfy the inequality
    obtain ⟨⟨hpos, htrack, hsum⟩, hωB⟩ := hω
    by_contra hstopped
    have hglr : ∀ t < n, task.glr G.evidence t (history O A Y t ω)
        (G.cand t (history O A Y t ω)) ≤ ENNReal.ofReal (b n) := fun t ht ↦ by
      refine le_trans (b := β t (history O A Y t ω)) (not_lt.1 fun hlt ↦ hstopped ?_)
        (hβ n t ht _)
      rw [gameExploration_def]
      exact (task.stoppingTime_glrt_le _ _ _ _ hcand hstop hlt).trans
        (WithTop.coe_le_coe.2 ht.le)
    refine (hT₀ n hn).not_ge (hG.natCast_le hd hf0 hf hθ (hxf n) (fun s hs a ↦ ?_) (hsum n)
      (hR0 n) (hR ω n) hi hc hε hv0 hv (hb0 n) hsep
      (hcf n) (fun s _ hs a ↦ hpos s ((hs₀ n).trans hs) a) htrack hglr)
    by_contra hlt
    exact hωB ⟨s, hs, a, not_le.1 hlt⟩
  · refine add_le_add_right (tsum_le_tsum fun n ↦ measure_mono_ae ?_) _
    filter_upwards [hE₀_ae] with ω hω hωc
    by_contra hωB
    exact hωc ⟨hω, hωB⟩

end IdentTask

end LMLExplore.Identification
