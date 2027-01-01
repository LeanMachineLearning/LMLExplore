/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import LMLExplore.SequentialLearning.FiniteActions
public import LeanMachineLearning.Online.Bandit.Regret
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Bounds on the gaps and the expected regret

Facts about LML's `gap` and `regret` of a bandit `ν : Kernel α ℝ` that hold for any sequence of
actions `A : ℕ → Ω → α`.

The first part gives lower bounds on the gaps, identifies the best arm when a single arm has the
largest mean, computes the gaps of a bandit with one arm and with two arms of different means, and
gives lower bounds on the expected regret in terms of the expected numbers of pulls.

The second part turns gap-dependent regret bounds into gap-free ones. The analysis of an algorithm
for stochastic bandits with finitely many arms typically bounds the expected number of pulls of
each suboptimal arm `a` by `C / Δ_a ^ 2 + B`, where `Δ_a = gap ν a`. The resulting regret bound
`∑ a, (C / Δ_a + B Δ_a)` blows up when some gap is small. This is turned into the gap-free bound
`2 √(C k n) + B ∑ a, Δ_a` at horizon `n`, with `k` the number of arms, by splitting the arms
according to whether their gap is below a threshold `δ`, as in the proof of [LS, Theorem 7.2].

The third part turns asymptotic bounds on the expected numbers of pulls into an asymptotic bound
on the expected regret. Asymptotic bounds are stated in eventual form: `limsup_n u_n / f(n) ≤ C` is
`∀ c > C, ∀ᶠ n in atTop, u_n ≤ c f(n)`. If `limsup_n E[T_a(n)] / f(n) ≤ C_a` for every arm `a` with
positive gap, then `limsup_n E[R_n] / f(n) ≤ ∑_{a : Δ_a > 0} Δ_a C_a`. With `f(n) = log n`, this is
how the asymptotic regret bounds of [LS, Theorems 8.1 and 10.6] follow from the bounds on the
numbers of pulls. Symmetrically, asymptotic lower bounds `liminf_n E[T_a(n)] / f(n) ≥ C_a`, with
constants in `ℝ≥0∞`, give `liminf_n E[R_n] / f(n) ≥ ∑_{a : Δ_a > 0} Δ_a C_a`, as in the Lai–Robbins
lower bound [LS, Theorem 16.2].

The last part shows that the expected regret along a run of an algorithm in an environment is the
expected regret under the law `trajMeasure` of the sequence of rounds, so that statements proved
for `trajMeasure`, such as lower bounds, apply to every run.

## Main statements

* `LMLExplore.Bandits.sub_le_gap`: the gap of an arm is at least its difference of mean with any
  other arm.
* `LMLExplore.Bandits.sub_iSup_le_gap`: if two bandits `ν` and `ν'` agree at an arm `b`, the gap of
  `b` in `ν'` is at least the mean of any arm in `ν'` minus the largest mean of `ν`.
* `LMLExplore.Bandits.bestArm_eq_of_forall_lt`: an arm whose mean is larger than the means of all
  the other arms is the best arm, `LMLExplore.Bandits.gap_eq_sub_of_forall_lt`: the gap of an arm
  `b` is then `μ_a - μ_b`, and `LMLExplore.Bandits.gap_pos_of_forall_lt`: the other arms have
  positive gaps.
* `LMLExplore.Bandits.gap_of_subsingleton`, `LMLExplore.Bandits.regret_of_subsingleton`: in a
  bandit with a single arm, the gap is `0` and every sequence of actions has zero regret.
* `LMLExplore.Bandits.bestArm_eq_of_card_eq_two`, `LMLExplore.Bandits.gap_eq_sub_of_card_eq_two`,
  `LMLExplore.Bandits.filter_gap_pos_eq_singleton_of_card_eq_two`,
  `LMLExplore.Bandits.sum_gap_mul_eq_of_card_eq_two`,
  `LMLExplore.Bandits.sum_gap_eq_of_card_eq_two`: in a bandit with two arms `a` and `b` of means
  `μ_a < μ_b`, the best arm is `b`, the gap of an arm `c` is `μ_b - μ_c`, `a` is the only arm with
  positive gap, a gap-weighted sum `∑ c, Δ_c f(c)` is `Δ_a f(a)`, and the sum of the gaps is
  `μ_b - μ_a`.
* `LMLExplore.Bandits.gap_pos_of_lt_mul_gap_sq`: an arm with `x < y Δ_a²` for some `x ≥ 0` has
  positive gap.
* `LMLExplore.Bandits.mul_sub_integral_pullCount_le_integral_regret`: if every arm other than `a₁`
  has gap at least `Δ`, the expected regret is at least `Δ (n - E[T_{a₁}(n)])`.
* `LMLExplore.Bandits.mul_integral_pullCount_le_integral_regret`: if the arm `a₁` has gap at least
  `Δ`, the expected regret is at least `Δ E[T_{a₁}(n)]`.
* `integral_regret_le_mul_add_div_add_of_forall_integral_pullCount_le`: the bound
  `δ n + k C / δ + B ∑ a, Δ_a` for every threshold `δ > 0`, from bounds on the expected numbers of
  pulls of the arms with gap above `δ` only.
* `integral_regret_le_two_mul_sqrt_add_of_forall_integral_pullCount_le`: the bound
  `2 √(C k n) + B ∑ a, Δ_a`, for the optimal threshold `δ = √(C k / n)`, from bounds on the
  expected numbers of pulls of the arms with `C k < n Δ_a²` only.
* `eventually_sum_mul_le_mul_of_forall_eventually_le_mul`: eventual bounds `u_a(n) ≤ c f(n)` for
  every `c > C_a` give the eventual bound `∑_a Δ_a u_a(n) ≤ c f(n)` for every `c > ∑_a Δ_a C_a`, for
  nonnegative weights `Δ`, any sequences `u_a` and an eventually nonnegative `f`.
* `integral_regret_eventually_le_of_forall_integral_pullCount_eventually_le`: eventual bounds
  `E[T_a(n)] ≤ c f(n)` for every `c > C_a` give the eventual bound `E[R_n] ≤ c f(n)` for every
  `c > ∑_{a : Δ_a > 0} Δ_a C_a`.
* `eventually_mul_le_sum_mul_of_forall_eventually_mul_le`: eventual bounds `c f(n) ≤ u_a(n)` for
  every `c < C_a` give the eventual bound `c f(n) ≤ ∑_a Δ_a u_a(n)` for every
  `c < ∑_{a : Δ_a > 0} Δ_a C_a`, for any nonnegative weights `Δ` and sequences `u_a`.
* `eventually_le_integral_regret_of_forall_eventually_le_integral_pullCount`: eventual bounds
  `c f(n) ≤ E[T_a(n)]` for every `c < C_a` give the eventual bound `c f(n) ≤ E[R_n]` for every
  `c < ∑_{a : Δ_a > 0} Δ_a C_a`.
* `Learning.IsAlgEnvSeq.integral_regret_eq_integral_trajMeasure`: the expected regret along any run
  of an algorithm in an environment is the expected regret under `trajMeasure`.

## References

* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter Learning Bandits

open scoped ENNReal

namespace LMLExplore.Bandits

section LowerBound

variable {α : Type*} [MeasurableSpace α]

/-- The gap of an arm is at least its difference of mean with any other arm. -/
theorem sub_le_gap [Finite α] (ν : Kernel α ℝ) (a j : α) :
    (ν j)[id] - (ν a)[id] ≤ gap ν a := by
  rw [gap]
  exact sub_le_sub_right (le_ciSup (f := fun i ↦ (ν i)[id]) (Set.finite_range _).bddAbove j) _

/-- If two bandits `ν` and `ν'` agree at the arm `b`, the gap of `b` in `ν'` is at least the
difference between the mean of any arm `a` in `ν'` and the largest mean of `ν`. -/
theorem sub_iSup_le_gap [Finite α] {ν ν' : Kernel α ℝ} {b : α} (hb : ν b = ν' b) (a : α) :
    (ν' a)[id] - ⨆ c, (ν c)[id] ≤ gap ν' b := by
  refine (sub_le_sub_left ?_ _).trans (sub_le_gap ν' b a)
  rw [← hb]
  exact le_ciSup (f := fun c ↦ (ν c)[id]) (Set.finite_range _).bddAbove b

/-- If the mean of `a` is larger than the means of all the other arms, every other arm has a
positive gap. -/
theorem gap_pos_of_forall_lt [Finite α] {ν : Kernel α ℝ} {a : α}
    (ha : ∀ b ≠ a, (ν b)[id] < (ν a)[id]) {b : α} (hb : b ≠ a) : 0 < gap ν b :=
  (sub_pos.2 (ha b hb)).trans_le (sub_le_gap ν b a)

/-- An arm whose gap `Δ_a` satisfies `x < y Δ_a²` for some `x ≥ 0` has positive gap. This applies
to the arms with `C k < n Δ_a²` of
`integral_regret_le_two_mul_sqrt_add_of_forall_integral_pullCount_le`. -/
theorem gap_pos_of_lt_mul_gap_sq [Finite α] {ν : Kernel α ℝ} {a : α} {x y : ℝ} (hx : 0 ≤ x)
    (h : x < y * gap ν a ^ 2) : 0 < gap ν a := by
  refine gap_nonneg.lt_of_ne fun h0 ↦ ?_
  rw [← h0, zero_pow two_ne_zero, mul_zero] at h
  linarith

/-- An arm whose mean is larger than the means of all the other arms is the best arm. -/
theorem bestArm_eq_of_forall_lt [Fintype α] [Nonempty α] {ν : Kernel α ℝ} {a : α}
    (ha : ∀ b ≠ a, (ν b)[id] < (ν a)[id]) : bestArm ν = a := by
  by_contra hne
  exact (ha _ hne).not_ge (le_bestArm a)

/-- If the mean of `a` is larger than the means of all the other arms, the gap of every arm `b` is
`μ_a - μ_b`. -/
theorem gap_eq_sub_of_forall_lt [Finite α] {ν : Kernel α ℝ} {a : α}
    (ha : ∀ b ≠ a, (ν b)[id] < (ν a)[id]) (b : α) : gap ν b = (ν a)[id] - (ν b)[id] := by
  have := Fintype.ofFinite α
  have : Nonempty α := ⟨a⟩
  rw [gap_eq_bestArm_sub, bestArm_eq_of_forall_lt ha]

/-- The largest mean of a bandit is the mean of its best arm. -/
theorem iSup_integral_eq_integral_bestArm [Fintype α] [Nonempty α] (ν : Kernel α ℝ) :
    (⨆ b, (ν b)[id]) = (ν (bestArm ν))[id] := by
  rw [← sub_eq_zero, ← gap, gap_bestArm]

section OneArm

variable [Subsingleton α] {ν : Kernel α ℝ}

/-- In a bandit with a single arm, the gap of that arm is `0`. -/
@[simp]
theorem gap_of_subsingleton (a : α) : gap ν a = 0 := by
  have : Unique α := uniqueOfSubsingleton a
  rw [gap, ciSup_unique, Subsingleton.elim a default, sub_self]

/-- **A one-armed bandit has zero regret**: in a bandit with a single arm, the regret of every
sequence of actions is `0` at every horizon. -/
@[simp]
theorem regret_of_subsingleton {Ω : Type*} (A : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    regret ν A n ω = 0 := by
  simp [regret_eq_sum_gap]

end OneArm

section TwoArms

variable [Fintype α] {ν : Kernel α ℝ} {a b : α}

/-- In a bandit with two arms `a` and `b` of means `μ_a < μ_b`, the arm `b` is the best arm. -/
theorem bestArm_eq_of_card_eq_two [Nonempty α] (hα : Fintype.card α = 2)
    (hab : (ν a)[id] < (ν b)[id]) : bestArm ν = b :=
  bestArm_eq_of_forall_lt fun c hc ↦ by
    have hne : a ≠ b := ne_of_apply_ne (fun c ↦ (ν c)[id]) hab.ne
    rwa [(Finite.eq_or_eq_of_card_le_two (by simp [hα]) hne c).resolve_right hc]

/-- In a bandit with two arms `a` and `b` of means `μ_a < μ_b`, the gap of every arm `c` is
`μ_b - μ_c`. -/
theorem gap_eq_sub_of_card_eq_two (hα : Fintype.card α = 2) (hab : (ν a)[id] < (ν b)[id])
    (c : α) : gap ν c = (ν b)[id] - (ν c)[id] := by
  have : Nonempty α := ⟨a⟩
  rw [gap_eq_bestArm_sub, bestArm_eq_of_card_eq_two hα hab]

/-- In a bandit with two arms `a` and `b` of means `μ_a < μ_b`, the arm `a` is the only arm with
positive gap. -/
theorem filter_gap_pos_eq_singleton_of_card_eq_two (hα : Fintype.card α = 2)
    (hab : (ν a)[id] < (ν b)[id]) : univ.filter (fun c ↦ 0 < gap ν c) = {a} := by
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton, gap_eq_sub_of_card_eq_two hα hab,
    sub_pos]
  have hne : a ≠ b := ne_of_apply_ne (fun c ↦ (ν c)[id]) hab.ne
  obtain rfl | rfl := Finite.eq_or_eq_of_card_le_two (by simp [hα]) hne c
  · simpa using hab
  · simp [hne.symm]

/-- In a bandit with two arms `a` and `b` of means `μ_a < μ_b`, a gap-weighted sum
`∑ c, Δ_c f(c)` is `Δ_a f(a)`. -/
theorem sum_gap_mul_eq_of_card_eq_two (hα : Fintype.card α = 2)
    (hab : (ν a)[id] < (ν b)[id]) (f : α → ℝ) : ∑ c, gap ν c * f c = gap ν a * f a := by
  rw [← sum_filter_of_ne fun c _ hc ↦ gap_nonneg.lt_of_ne' (left_ne_zero_of_mul hc),
    filter_gap_pos_eq_singleton_of_card_eq_two hα hab, sum_singleton]

/-- In a bandit with two arms `a` and `b` of means `μ_a < μ_b`, the sum of the gaps is
`μ_b - μ_a`. -/
theorem sum_gap_eq_of_card_eq_two (hα : Fintype.card α = 2)
    (hab : (ν a)[id] < (ν b)[id]) : ∑ c, gap ν c = (ν b)[id] - (ν a)[id] := by
  simpa only [mul_one, gap_eq_sub_of_card_eq_two hα hab a] using
    sum_gap_mul_eq_of_card_eq_two hα hab fun _ ↦ 1

end TwoArms

variable [StandardBorelSpace α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {A : ℕ → Ω → α} {ν : Kernel α ℝ}

/-- If every arm other than `a₁` has gap at least `Δ`, the expected regret is at least
`Δ (n - E[T_{a₁}(n)])`. -/
theorem mul_sub_integral_pullCount_le_integral_regret [Finite α] [DecidableEq α]
    (hA : ∀ t, Measurable (A t)) {a₁ : α} {Δ : ℝ} (hΔ : ∀ a ≠ a₁, Δ ≤ gap ν a) (n : ℕ) :
    Δ * (n - ∫ ω, (pullCount A a₁ n ω : ℝ) ∂P) ≤ ∫ ω, regret ν A n ω ∂P := by
  have := Fintype.ofFinite α
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount hA]
  have hnn (a : α) : 0 ≤ ∫ ω, (pullCount A a n ω : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  calc Δ * (n - ∫ ω, (pullCount A a₁ n ω : ℝ) ∂P)
      = ∑ a ∈ univ.erase a₁, Δ * ∫ ω, (pullCount A a n ω : ℝ) ∂P := by
        rw [← mul_sum, ← sum_integral_pullCount (P := P) hA n, ← add_sum_erase _ _ (mem_univ a₁)]
        ring
    _ ≤ ∑ a ∈ univ.erase a₁, gap ν a * ∫ ω, (pullCount A a n ω : ℝ) ∂P :=
        sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_right (hΔ a (ne_of_mem_erase ha)) (hnn a)
    _ ≤ ∑ a, gap ν a * ∫ ω, (pullCount A a n ω : ℝ) ∂P :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          fun a _ _ ↦ mul_nonneg gap_nonneg (hnn a)

/-- If the arm `a₁` has gap at least `Δ`, the expected regret is at least `Δ E[T_{a₁}(n)]`. -/
theorem mul_integral_pullCount_le_integral_regret [Finite α] [DecidableEq α]
    (hA : ∀ t, Measurable (A t)) {a₁ : α} {Δ : ℝ} (hΔ : Δ ≤ gap ν a₁) (n : ℕ) :
    Δ * ∫ ω, (pullCount A a₁ n ω : ℝ) ∂P ≤ ∫ ω, regret ν A n ω ∂P := by
  have := Fintype.ofFinite α
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount hA]
  have hnn (a : α) : 0 ≤ ∫ ω, (pullCount A a n ω : ℝ) ∂P :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  calc Δ * ∫ ω, (pullCount A a₁ n ω : ℝ) ∂P
      ≤ gap ν a₁ * ∫ ω, (pullCount A a₁ n ω : ℝ) ∂P := mul_le_mul_of_nonneg_right hΔ (hnn a₁)
    _ ≤ ∑ a, gap ν a * ∫ ω, (pullCount A a n ω : ℝ) ∂P :=
        single_le_sum (f := fun a ↦ gap ν a * ∫ ω, (pullCount A a n ω : ℝ) ∂P)
          (fun a _ ↦ mul_nonneg gap_nonneg (hnn a)) (mem_univ a₁)

end LowerBound

section GapFree

variable {α Ω : Type*} [DecidableEq α] [Fintype α] [MeasurableSpace α] [StandardBorelSpace α]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Kernel α ℝ} {A : ℕ → Ω → α} {n : ℕ} {B C : ℝ}

/-- Let `δ > 0`. If every arm `a` with gap `Δ_a > δ` is pulled at most `C / Δ_a ^ 2 + B` times in
expectation during the first `n` rounds, then the expected regret at horizon `n` is at most
`δ n + k C / δ + B ∑ a, Δ_a`, where `k` is the number of arms. The constants `C` and `B` may
depend on `δ`. -/
theorem integral_regret_le_mul_add_div_add_of_forall_integral_pullCount_le
    (hA : ∀ t, Measurable (A t)) (hC : 0 ≤ C) (hB : 0 ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (h_le : ∀ a, δ < gap ν a → P[fun ω ↦ (pullCount A a n ω : ℝ)] ≤ C / gap ν a ^ 2 + B) :
    P[regret ν A n] ≤ δ * n + Fintype.card α * C / δ + B * ∑ a, gap ν a := by
  -- Each arm contributes at most `δ` per pull if its gap is at most `δ`, and at most
  -- `C / Δ_a + B Δ_a ≤ C / δ + B Δ_a` otherwise.
  have h_arm a : gap ν a * P[fun ω ↦ (pullCount A a n ω : ℝ)] ≤
      δ * P[fun ω ↦ (pullCount A a n ω : ℝ)] + C / δ + B * gap ν a := by
    have h_nonneg : 0 ≤ P[fun ω ↦ (pullCount A a n ω : ℝ)] := integral_nonneg fun _ ↦ by simp
    have h_gap : 0 ≤ gap ν a := gap_nonneg
    rcases le_or_gt (gap ν a) δ with h_gap_le | h_lt
    · have : 0 ≤ C / δ + B * gap ν a := by positivity
      nlinarith
    · have h_gap_pos : 0 < gap ν a := hδ.trans h_lt
      calc gap ν a * P[fun ω ↦ (pullCount A a n ω : ℝ)]
      _ ≤ gap ν a * (C / gap ν a ^ 2 + B) := by gcongr; exact h_le a h_lt
      _ = C / gap ν a + B * gap ν a := by field_simp
      _ ≤ C / δ + B * gap ν a := by gcongr
      _ ≤ δ * P[fun ω ↦ (pullCount A a n ω : ℝ)] + C / δ + B * gap ν a := by
        have : 0 ≤ δ * P[fun ω ↦ (pullCount A a n ω : ℝ)] := by positivity
        linarith
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount hA]
  refine (sum_le_sum fun a _ ↦ h_arm a).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, sum_integral_pullCount hA n, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- **Gap-free regret bound** [LS, Theorem 7.2]. If every arm `a` whose gap `Δ_a` satisfies
`C k < n Δ_a²` is pulled at most `C / Δ_a ^ 2 + B` times in expectation during the first `n`
rounds, then the expected regret at horizon `n` is at most `2 √(C k n) + B ∑ a, Δ_a`, where `k` is
the number of arms. The arms with `C k < n Δ_a²` are those with gap above the optimal threshold
`√(C k / n)`; they all have positive gap, by `gap_pos_of_lt_mul_gap_sq`. -/
theorem integral_regret_le_two_mul_sqrt_add_of_forall_integral_pullCount_le
    (hA : ∀ t, Measurable (A t)) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h_le : ∀ a, C * Fintype.card α < n * gap ν a ^ 2 →
      P[fun ω ↦ (pullCount A a n ω : ℝ)] ≤ C / gap ν a ^ 2 + B) :
    P[regret ν A n] ≤ 2 * √(C * Fintype.card α * n) + B * ∑ a, gap ν a := by
  have h_gap_sum : 0 ≤ B * ∑ a, gap ν a := mul_nonneg hB (sum_nonneg fun _ _ ↦ gap_nonneg)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [regret_eq_sum_gap, h_gap_sum]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Every threshold `δ > 0` with `C k ≤ n δ²` can be used.
  have h_bound {δ : ℝ} (hδ : 0 < δ) (hδC : C * Fintype.card α ≤ n * δ ^ 2) :=
    integral_regret_le_mul_add_div_add_of_forall_integral_pullCount_le hA hC hB hδ
      fun a ha ↦ h_le a <| hδC.trans_lt <|
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha hδ.le two_ne_zero) hn'
  rcases (mul_nonneg hC (Nat.cast_nonneg (Fintype.card α))).eq_or_lt' with hCk | hCk
  · -- If `C k = 0`, the bound `δ n + B ∑ a, Δ_a` holds for every `δ > 0`.
    rw [hCk, zero_mul, Real.sqrt_zero, mul_zero, zero_add]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine (h_bound (div_pos hε hn') (by rw [hCk]; positivity)).trans_eq ?_
    rw [mul_comm (Fintype.card α : ℝ), hCk]
    field_simp
    ring
  · -- Otherwise, the threshold `δ = s / n` with `s = √(C k n)` gives `δ n = k C / δ = s`.
    set s := √(C * Fintype.card α * n) with hs_def
    have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hCk hn')
    have hs_sq : s ^ 2 = C * Fintype.card α * n := Real.sq_sqrt (mul_pos hCk hn').le
    have hδC : C * Fintype.card α ≤ n * (s / n) ^ 2 :=
      le_of_eq (by rw [div_pow, hs_sq]; field_simp)
    refine (h_bound (div_pos hs hn') hδC).trans_eq ?_
    field_simp
    linear_combination -hs_sq

end GapFree

section Asymptotic

variable {α Ω : Type*} [DecidableEq α] [Fintype α] [MeasurableSpace α] [StandardBorelSpace α]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Kernel α ℝ} {A : ℕ → Ω → α}

omit [DecidableEq α] [Fintype α] [MeasurableSpace α] [StandardBorelSpace α] in
/-- **Asymptotic upper bound on a weighted sum.** Let `f` be eventually nonnegative and `Δ`
nonnegative on `S`. If for every `a ∈ S` and every `c > C a`, eventually `u a n ≤ c f(n)`, then for
every `c > ∑ a ∈ S, Δ a C a`, eventually `∑ a ∈ S, Δ a u a n ≤ c f(n)`. -/
theorem eventually_sum_mul_le_mul_of_forall_eventually_le_mul {S : Finset α} {Δ : α → ℝ}
    (hΔ : ∀ a ∈ S, 0 ≤ Δ a) {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n) {u : α → ℕ → ℝ} (C : α → ℝ)
    (h_le : ∀ a ∈ S, ∀ c > C a, ∀ᶠ n in atTop, u a n ≤ c * f n) {c : ℝ}
    (hc : ∑ a ∈ S, Δ a * C a < c) : ∀ᶠ n in atTop, ∑ a ∈ S, Δ a * u a n ≤ c * f n := by
  -- every constant gets the slack `δ`, where `(∑ a ∈ S, Δ a) δ ≤ c - ∑ a ∈ S, Δ a C a`
  have hΔ0 : 0 ≤ ∑ a ∈ S, Δ a := sum_nonneg hΔ
  set δ := (c - ∑ a ∈ S, Δ a * C a) / (∑ a ∈ S, Δ a + 1)
  have hδ : 0 < δ := div_pos (sub_pos.2 hc) (by positivity)
  have hδS : (∑ a ∈ S, Δ a + 1) * δ = c - ∑ a ∈ S, Δ a * C a := mul_div_cancel₀ _ (by positivity)
  filter_upwards [(eventually_all_finset S).2 fun a ha ↦ h_le a ha _ (lt_add_of_pos_right (C a) hδ),
    hf] with n hn hfn
  calc ∑ a ∈ S, Δ a * u a n ≤ ∑ a ∈ S, Δ a * ((C a + δ) * f n) :=
        sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hn a ha) (hΔ a ha)
    _ = (∑ a ∈ S, Δ a * C a + (∑ a ∈ S, Δ a) * δ) * f n := by
        simp only [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by ring
    _ ≤ c * f n := by
        gcongr
        linarith

/-- **Asymptotic regret from asymptotic numbers of pulls.** Let `f` be eventually nonnegative. If
for every arm `a` with positive gap and every `c > C_a`, eventually `E[T_a(n)] ≤ c f(n)`, then for
every `c > ∑_{a : Δ_a > 0} Δ_a C_a`, eventually `E[R_n] ≤ c f(n)`: in `limsup` form,
`limsup_n E[T_a(n)] / f(n) ≤ C_a` for each such arm gives
`limsup_n E[R_n] / f(n) ≤ ∑_{a : Δ_a > 0} Δ_a C_a`. -/
theorem integral_regret_eventually_le_of_forall_integral_pullCount_eventually_le
    (hA : ∀ t, Measurable (A t)) {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n) (C : α → ℝ)
    (h_le : ∀ a, 0 < gap ν a → ∀ c > C a,
      ∀ᶠ n in atTop, P[fun ω ↦ (pullCount A a n ω : ℝ)] ≤ c * f n)
    {c : ℝ} (hc : ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a), gap ν a * C a < c) :
    ∀ᶠ n in atTop, P[regret ν A n] ≤ c * f n := by
  filter_upwards [eventually_sum_mul_le_mul_of_forall_eventually_le_mul
    (fun a _ ↦ gap_nonneg (ν := ν)) hf C (fun a ha ↦ h_le a (mem_filter.1 ha).2) hc] with n hn
  rwa [integral_regret_eq_sum_gap_mul_integral_pullCount hA,
    ← sum_filter_of_ne fun a _ ha ↦ gap_nonneg.lt_of_ne' (left_ne_zero_of_mul ha)]

omit [DecidableEq α] [Fintype α] [MeasurableSpace α] [StandardBorelSpace α] in
/-- **Asymptotic lower bound on a weighted sum.** Let `f` be eventually nonnegative, `Δ` and `u` be
nonnegative and `C : α → ℝ≥0∞`. If for every `a ∈ S` with `0 < Δ a` and every real `c` with
`c < C a`, eventually `c f(n) ≤ u a n`, then for every real `c < ∑_{a ∈ S, 0 < Δ a} Δ_a C_a`,
eventually `c f(n) ≤ ∑_{a ∈ S} Δ_a u_a(n)`. -/
theorem eventually_mul_le_sum_mul_of_forall_eventually_mul_le {S : Finset α} {Δ : α → ℝ}
    (hΔ : ∀ a ∈ S, 0 ≤ Δ a) {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n) {u : α → ℕ → ℝ}
    (hu : ∀ a ∈ S, ∀ n, 0 ≤ u a n) (C : α → ℝ≥0∞)
    (h_le : ∀ a ∈ S, 0 < Δ a → ∀ c : ℝ, ENNReal.ofReal c < C a → ∀ᶠ n in atTop, c * f n ≤ u a n)
    {c : ℝ} (hc : ENNReal.ofReal c < ∑ a ∈ S with 0 < Δ a, ENNReal.ofReal (Δ a) * C a) :
    ∀ᶠ n in atTop, c * f n ≤ ∑ a ∈ S, Δ a * u a n := by
  set S' := S.filter (fun a ↦ 0 < Δ a)
  -- The bound for an index of `S'` holds trivially for a nonpositive constant.
  have h_le' : ∀ a ∈ S', ∀ c : ℝ, (c ≤ 0 ∨ ENNReal.ofReal c < C a) →
      ∀ᶠ n in atTop, c * f n ≤ u a n := by
    rintro a ha c (hc | hc)
    · filter_upwards [hf] with n hfn
      exact (mul_nonpos_of_nonpos_of_nonneg hc hfn).trans (hu a (mem_filter.mp ha).1 n)
    · exact h_le a (mem_filter.mp ha).1 (mem_filter.mp ha).2 c hc
  -- It suffices to write `c ≤ ∑_{a ∈ S'} Δ_a c_a` with constants `c_a` to which `h_le'` applies.
  suffices h_split : ∃ c' : α → ℝ, (∀ a ∈ S', c' a ≤ 0 ∨ ENNReal.ofReal (c' a) < C a) ∧
      c ≤ ∑ a ∈ S', Δ a * c' a by
    obtain ⟨c', hc'C, hc'⟩ := h_split
    have h_arms := (eventually_all_finset S').mpr fun a ha ↦ h_le' a ha (c' a) (hc'C a ha)
    filter_upwards [h_arms, hf] with n h_arms hfn
    calc c * f n
    _ ≤ (∑ a ∈ S', Δ a * c' a) * f n := mul_le_mul_of_nonneg_right hc' hfn
    _ = ∑ a ∈ S', Δ a * (c' a * f n) := by simp_rw [sum_mul, mul_assoc]
    _ ≤ ∑ a ∈ S', Δ a * u a n :=
      sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (h_arms a ha) (hΔ a (mem_filter.mp ha).1)
    _ ≤ ∑ a ∈ S, Δ a * u a n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ ↦
        mul_nonneg (hΔ a ha) (hu a ha n)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact ⟨0, fun _ _ ↦ Or.inl le_rfl, by simpa using hc0⟩
  by_cases hC : ∃ a ∈ S', C a = ∞
  · -- An index with an infinite constant carries all of `c`.
    classical
    obtain ⟨a₀, ha₀, hCa₀⟩ := hC
    have hΔa₀ : 0 < Δ a₀ := (mem_filter.mp ha₀).2
    refine ⟨Pi.single a₀ (c / Δ a₀), fun a _ ↦ ?_, ?_⟩
    · rcases eq_or_ne a a₀ with rfl | ha
      · exact Or.inr (by simp [hCa₀])
      · exact Or.inl (by simp [ha])
    · rw [sum_eq_single_of_mem a₀ ha₀ fun b _ hb ↦ by simp [hb], Pi.single_eq_same,
        mul_div_cancel₀ _ hΔa₀.ne']
  · -- Otherwise, every constant is scaled by `c / s < 1`, where `s = ∑_{a ∈ S'} Δ_a C_a`.
    push Not at hC
    set s := ∑ a ∈ S', Δ a * (C a).toReal with hs_def
    have hsum : ∑ a ∈ S', ENNReal.ofReal (Δ a) * C a = ENNReal.ofReal s := by
      rw [hs_def, ENNReal.ofReal_sum_of_nonneg fun a ha ↦
        mul_nonneg (mem_filter.mp ha).2.le ENNReal.toReal_nonneg]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [ENNReal.ofReal_mul (mem_filter.mp ha).2.le, ENNReal.ofReal_toReal (hC a ha)]
    rw [hsum, ENNReal.ofReal_lt_ofReal_iff'] at hc
    refine ⟨fun a ↦ c / s * (C a).toReal, fun a ha ↦ ?_, ?_⟩
    · rcases eq_or_ne (C a) 0 with h0 | h0
      · exact Or.inl (by simp [h0])
      · have hpos := ENNReal.toReal_pos h0 (hC a ha)
        have hcs : c / s < 1 := (div_lt_one hc.2).mpr hc.1
        refine Or.inr ?_
        rw [← ENNReal.ofReal_toReal (hC a ha), ENNReal.ofReal_lt_ofReal_iff hpos]
        nlinarith
    · simp_rw [mul_left_comm _ (c / s), ← mul_sum, ← hs_def, div_mul_cancel₀ _ hc.2.ne', le_rfl]

/-- **Asymptotic lower bound on the regret from the numbers of pulls.** Let `f` be eventually
nonnegative and `C : α → ℝ≥0∞`. If for every arm `a` with positive gap and every real `c` with
`c < C_a`, eventually `c f(n) ≤ E[T_a(n)]`, then for every real `c < ∑_{a : Δ_a > 0} Δ_a C_a`,
eventually `c f(n) ≤ E[R_n]`: in `liminf` form, `liminf_n E[T_a(n)] / f(n) ≥ C_a` for each such
arm gives `liminf_n E[R_n] / f(n) ≥ ∑_{a : Δ_a > 0} Δ_a C_a`. The constants are in `ℝ≥0∞`, which
allows the infinite constants of the Lai–Robbins lower bound [LS, Theorem 16.2]. -/
theorem eventually_le_integral_regret_of_forall_eventually_le_integral_pullCount
    (hA : ∀ t, Measurable (A t)) {f : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 ≤ f n) (C : α → ℝ≥0∞)
    (h_le : ∀ a, 0 < gap ν a → ∀ c : ℝ, ENNReal.ofReal c < C a →
      ∀ᶠ n in atTop, c * f n ≤ P[fun ω ↦ (pullCount A a n ω : ℝ)])
    {c : ℝ} (hc : ENNReal.ofReal c <
      ∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a), ENNReal.ofReal (gap ν a) * C a) :
    ∀ᶠ n in atTop, c * f n ≤ P[regret ν A n] := by
  simp_rw [integral_regret_eq_sum_gap_mul_integral_pullCount hA]
  exact eventually_mul_le_sum_mul_of_forall_eventually_mul_le (fun _ _ ↦ gap_nonneg) hf
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) C (fun a _ ↦ h_le a) hc

end Asymptotic

section Run

variable {α 𝓞 𝓨 Ω : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  [MeasurableSpace 𝓞] [MeasurableSpace 𝓨] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {alg : Algorithm 𝓞 α 𝓨} {env : Environment 𝓞 α 𝓨}
  {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-- The expected regret along a run of an algorithm in an environment depends only on the
algorithm and the environment: it is the expected regret under the law `trajMeasure alg env` of
the sequence of rounds. -/
lemma _root_.Learning.IsAlgEnvSeq.integral_regret_eq_integral_trajMeasure
    (h : IsAlgEnvSeq O A Y alg env P) (ν : Kernel α ℝ) (n : ℕ) :
    P[regret ν A n] = ∫ x, regret ν IT.action n x ∂(trajMeasure alg env) := by
  have hf : Measurable (regret ν (IT.action (𝓞 := 𝓞) (𝓨 := 𝓨)) n) := by
    simp_rw [funext fun x ↦ regret_eq_sum_gap (ν := ν) (A := IT.action) (t := n) (ω := x)]
    exact Finset.measurable_sum _ fun s _ ↦
      (measurable_of_countable (gap ν)).comp (IT.measurable_action s)
  exact h.hasLaw_trajectory.integral_comp hf.aestronglyMeasurable

end Run

end LMLExplore.Bandits
