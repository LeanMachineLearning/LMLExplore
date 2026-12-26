/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LeanMachineLearning.SequentialLearning.SumRewards
public import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
public import LMLExplore.Probability.Process.Stopping
public import LMLExplore.SequentialLearning.Algorithm
public import LMLExplore.SequentialLearning.FiniteActions
import LMLExplore.MeasureTheory.Integral.RandomSum
import LMLExplore.Probability.Process.StoppedValue
import LMLExplore.SequentialLearning.Means
import LMLExplore.SequentialLearning.SumRewards

/-!
# Wald's identities for sequential algorithms

*Wald's identities* express the expectation of a sum over the rounds before a random time `τ`
through the expected numbers of pulls `N_a(τ)` of the actions, where `N_a(τ)` is the number of
rounds before `τ` at which the action `a` was played.

For countably many actions and any measurable random time `τ`, regrouping the rounds by the
action played gives `𝔼[∑_{t < τ} f(A_t)] = ∑ a, 𝔼[N_a(τ)] f(a)` for `f ≥ 0`. For finitely many
actions and `f = 1`, it is Wald's identity for the number of rounds `𝔼[τ] = ∑ a, 𝔼[N_a(τ)]` when
`τ` is almost surely finite. These hold for every sequence of actions; the divergence
decomposition of bandit lower bounds and the sample complexity of identification algorithms are
built on them.

*Wald's identity for one action* is about the feedbacks that a fixed action `a` receives. Let `𝓕`
be a filtration such that it is known at time `t` whether the action of round `t` is `a`, and such
that the conditional law of the feedback `Y_t` given `𝓕 t` is a fixed measure `μ` when it is. For an
almost surely finite stopping time `τ` of `𝓕`, the sum of a function `f` of the feedbacks over the
rounds `t < τ` that play `a` has expectation `𝔼[N_a(τ)] ∫ f dμ`. For `f ≥ 0` there is no assumption
on the means, and for a `μ`-integrable `f` with values in a normed space, `𝔼[N_a(τ)]` has to be
finite, as when `τ` has a finite mean. With `IsAlgEnvSeq.filtrationAction` and
`Learning.IsAlgEnvSeq.hasCondLaw_feedback`, it applies to a run against any environment whose
feedback for the action `a` has a fixed law. A filtration that also contains the seeds of the
algorithm gives the identity in the array model (`LMLExplore.Bandits.ArrayModel.Wald`).

Let now `A`, `Y` be the actions and feedbacks of an algorithm run against any environment `env`,
with feedbacks in a separable Banach space such as `ℝ`. For a random time `τ` of finite expectation
such that the event `{t < τ}` is known when the action of round `t` is chosen (a stopping time of
`IsAlgEnvSeq.filtrationAction`, such as the stopping time of an identification algorithm), and
conditional absolute means of the feedback bounded by a constant, *Wald's identity for the
feedback* states `𝔼[∑_{t < τ} Y_t] = 𝔼[∑_{t < τ} m_t(A_t)]`, where `m_t(a) = env.means O A Y a t`
is the conditional mean of the feedback of round `t` given the history, the observation and the
action `a`.
Against a stationary environment `Environment.bandit ν` with finitely many actions and integrable
real reward distributions `ν a` of means `μ_a`, the sum over the actions of Wald's identities for
one action is *Wald's identity for the rewards* `𝔼[∑_{t < τ} Y_t] = ∑ a, 𝔼[N_a(τ)] μ_a`.

The identity for the feedback rests on conditioning on the information available when the action of
a round is chosen: on an event of `IsAlgEnvSeq.filtrationAction n`, the feedback `Y_n` can be
replaced by its conditional mean `m_n(A_n)` (`Learning.IsAlgEnvSeq.setIntegral_feedback`).

## Main statements

* `LMLExplore.tsum_lintegral_pullCount_mul`: for countably many actions and a measurable random
  time `g`, `∑' a, 𝔼[N_a(g)] f a = 𝔼[∑ s < g, f (A s)]`.
* `LMLExplore.lintegral_sum_add_sum_eq_tsum_pullCount`: the same for two functions and two random
  times, in a single series.
* `LMLExplore.sum_lintegral_pullCount_mul`: the form of the first identity for finitely
  many actions, with a finite sum.
* `LMLExplore.natCast_pullCount_toNat_le`: `N_a(n) ≤ n` for `n : WithTop ℕ`.
* `LMLExplore.lintegral_toENNReal_eq_sum_lintegral_pullCount`: Wald's identity
  `𝔼[τ] = ∑ a, 𝔼[N_a(τ)]` for an almost surely finite measurable random time `τ`.
* `Learning.lintegral_pullCount_toNat_eq_tsum`, `Learning.integral_pullCount_toNat_eq_tsum`:
  `𝔼[N_a(τ)] = ∑ t, P(t < τ, A t = a)` for an almost surely finite random time `τ`, in `ℝ≥0∞`, and
  in `ℝ` when it is finite.
* `Learning.lintegral_sumRewards_comp_eq_mul`: Wald's identity for one action, for `f` with values
  in `ℝ≥0∞`.
* `Learning.integrable_sumRewards_comp`, `Learning.integral_sumRewards_comp_eq_smul`: the
  integrability of the sum and Wald's identity for one action, for an integrable `f` with values in
  a normed space.
* `Learning.IsAlgEnvSeq.integral_sum_feedback_eq_integral_sum_means`: Wald's identity for the
  feedback `𝔼[∑_{t < τ} Y_t] = 𝔼[∑_{t < τ} m_t(A_t)]`, for every environment.
* `Learning.IsAlgEnvSeq.integrable_feedback_bandit`: the rewards are integrable when the
  reward distributions are.
* `Learning.IsAlgEnvSeq.integral_sum_feedback_eq_sum_integral_pullCount_mul`: Wald's identity for
  the rewards `𝔼[∑_{t < τ} Y_t] = ∑ a, 𝔼[N_a(τ)] μ_a` against a stationary environment.

## Implementation notes

Wald's identity for one action is adapted from
`EValuesResearch/ForLMLExplore/Bandits/ArrayModel/Wald.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where it is proved in the array model for real-valued functions and stopping times
of finite mean.

## References

* A. Wald, *On cumulative sums of random variables*, Ann. Math. Statist. 15 (1944).
-/

public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal

namespace LMLExplore

variable {𝓐 Ω : Type*} {m𝓐 : MeasurableSpace 𝓐} {mΩ : MeasurableSpace Ω} [DecidableEq 𝓐]
  {P : Measure Ω} {A : ℕ → Ω → 𝓐}

/-- For a countable action set and a measurable random time `g`, the expected number of rounds
before `g` at which each action is played, weighted by `f`, is the expected sum of `f` over the
actions played before `g`: `∑' a, E[N_a(g)] f a = E[∑ s < g, f (A s)]`. -/
lemma tsum_lintegral_pullCount_mul [Countable 𝓐] [MeasurableSingletonClass 𝓐]
    (hA : ∀ n, Measurable (A n)) {g : Ω → ℕ} (hg : Measurable g) (f : 𝓐 → ℝ≥0∞) :
    ∑' a, (∫⁻ ω, (Learning.pullCount A a (g ω) ω : ℝ≥0∞) ∂P) * f a =
      ∫⁻ ω, ∑ s ∈ range (g ω), f (A s ω) ∂P := by
  have hmeas (a : 𝓐) : Measurable fun ω ↦ (Learning.pullCount A a (g ω) ω : ℝ≥0∞) :=
    (measurable_of_countable _).comp
      (Learning.measurable_uncurry_pullCount_comp hA measurable_const hg)
  calc ∑' a, (∫⁻ ω, (Learning.pullCount A a (g ω) ω : ℝ≥0∞) ∂P) * f a
      = ∫⁻ ω, ∑' a, (Learning.pullCount A a (g ω) ω : ℝ≥0∞) * f a ∂P := by
        rw [lintegral_tsum fun a ↦ ((hmeas a).mul_const _).aemeasurable]
        exact tsum_congr fun a ↦ (lintegral_mul_const _ (hmeas a)).symm
    _ = ∫⁻ ω, ∑ s ∈ range (g ω), f (A s ω) ∂P :=
        lintegral_congr fun ω ↦ tsum_pullCount_mul ω f (g ω)

/-- For a countable action set and measurable random times `g` and `g'`, the expectation of the sum
of `f` over the actions played before `g` plus the sum of `f'` over the actions played before `g'`
is the single series `∑' a, (E[N_a(g)] f a + E[N_a(g')] f' a)`. -/
lemma lintegral_sum_add_sum_eq_tsum_pullCount [Countable 𝓐] [MeasurableSingletonClass 𝓐]
    (hA : ∀ n, Measurable (A n)) {g g' : Ω → ℕ} (hg : Measurable g) (hg' : Measurable g')
    (f f' : 𝓐 → ℝ≥0∞) :
    ∫⁻ ω, (∑ s ∈ range (g ω), f (A s ω) + ∑ s ∈ range (g' ω), f' (A s ω)) ∂P =
      ∑' a, ((∫⁻ ω, (Learning.pullCount A a (g ω) ω : ℝ≥0∞) ∂P) * f a +
        (∫⁻ ω, (Learning.pullCount A a (g' ω) ω : ℝ≥0∞) ∂P) * f' a) := by
  have h_sum : Measurable fun ω ↦ ∑ s ∈ range (g ω), f (A s ω) :=
    measurable_apply_of_countable (u := fun n ω ↦ ∑ s ∈ range n, f (A s ω))
      (fun n ↦ Finset.measurable_fun_sum _ fun s _ ↦ (measurable_of_countable f).comp (hA s)) hg
  rw [lintegral_add_left h_sum, ← tsum_lintegral_pullCount_mul hA hg,
    ← tsum_lintegral_pullCount_mul hA hg', tsum_add]

variable [Fintype 𝓐]

/-- For a finite action set and a measurable random time `g`, the expected number of rounds
before `g` at which each action is played, weighted by `f`, is the expected sum of `f` over the
actions played before `g`: `∑ a, E[N_a(g)] f a = E[∑ s < g, f (A s)]`. -/
lemma sum_lintegral_pullCount_mul [MeasurableSingletonClass 𝓐] (hA : ∀ n, Measurable (A n))
    {g : Ω → ℕ} (hg : Measurable g) (f : 𝓐 → ℝ≥0∞) :
    ∑ a, (∫⁻ ω, (Learning.pullCount A a (g ω) ω : ℝ≥0∞) ∂P) * f a =
      ∫⁻ ω, ∑ s ∈ range (g ω), f (A s ω) ∂P := by
  rw [← tsum_lintegral_pullCount_mul hA hg, tsum_fintype]

omit [Fintype 𝓐] in
/-- The number of pulls of an action before `ENat.toNat n` is at most `n`, for `n : WithTop ℕ`,
such as the value of a random time. -/
lemma natCast_pullCount_toNat_le (a : 𝓐) (n : WithTop ℕ) (ω : Ω) :
    (Learning.pullCount A a (ENat.toNat n) ω : ℝ≥0∞) ≤ ENat.toENNReal n :=
  (ENat.toENNReal_withTop_natCast _).symm.le.trans (ENat.toENNReal_le.2
    ((Nat.cast_le.2 (Learning.pullCount_le a _ ω)).trans (ENat.natCast_toNat_le_self n)))

/-- **Wald's identity for the number of rounds.** For an almost surely finite measurable random
time `τ` and finitely many actions, `E[τ] = ∑ a, E[N_a(τ)]`, where `N_a(τ)` is the number of
rounds before `τ` at which the action `a` is played. -/
lemma lintegral_toENNReal_eq_sum_lintegral_pullCount [MeasurableSingletonClass 𝓐]
    (hA : ∀ n, Measurable (A n)) {τ : Ω → WithTop ℕ} (hτ : Measurable τ)
    (h_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ∂P =
      ∑ a, ∫⁻ ω, (Learning.pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P := by
  have h := sum_lintegral_pullCount_mul (P := P) hA (g := fun ω ↦ ENat.toNat (τ ω))
    ((measurable_of_countable _).comp hτ) fun _ ↦ 1
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul] at h
  rw [h]
  refine lintegral_congr_ae ?_
  filter_upwards [h_fin] with ω hω
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast_of_ne_top hω
  simp [hn]

end LMLExplore

namespace Learning

section OneAction

/-! ### Wald's identity for one action -/

variable {𝓐 𝓨 Ω : Type*} [DecidableEq 𝓐] {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {a : 𝓐} {τ : Ω → WithTop ℕ}

/-- The expected number of pulls of `a` before an a.e.-measurable, almost surely finite random time
`τ` is `∑ t, P(t < τ, A t = a)`, in `ℝ≥0∞`. -/
lemma lintegral_pullCount_toNat_eq_tsum (hA : ∀ t, MeasurableSet (A t ⁻¹' {a}))
    (hτ : AEMeasurable τ P) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) :
    ∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P =
      ∑' t : ℕ, P ({ω | (t : WithTop ℕ) < τ ω} ∩ A t ⁻¹' {a}) := by
  simp_rw [LMLExplore.natCast_pullCount_eq_sum_indicator]
  rw [lintegral_sum_range_toNat_eq_tsum hτ hτ_top fun t ↦
    (measurable_one.indicator (hA t)).aemeasurable]
  exact tsum_congr fun t ↦ by
    rw [lintegral_indicator_one (hA t), Measure.restrict_apply (hA t), Set.inter_comm]

/-- If the expected number of pulls of `a` before an a.e.-measurable, almost surely finite random
time `τ` is finite, it is `∑ t, P(t < τ, A t = a)`, in `ℝ`. -/
lemma integral_pullCount_toNat_eq_tsum (hA : ∀ t, MeasurableSet (A t ⁻¹' {a}))
    (hτ : AEMeasurable τ P) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hτ_int : ∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P ≠ ∞) :
    ∫ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ) ∂P =
      ∑' t : ℕ, P.real ({ω | (t : WithTop ℕ) < τ ω} ∩ A t ⁻¹' {a}) := by
  simp_rw [LMLExplore.natCast_pullCount_eq_sum_indicator]
  rw [integral_sum_range_toNat_eq_tsum hτ hτ_top fun t ↦
    (stronglyMeasurable_one.indicator (hA t)).aestronglyMeasurable]
  · exact tsum_congr fun t ↦ by
      rw [integral_indicator_one (hA t), measureReal_restrict_apply (hA t), Set.inter_comm]
  · rw [lintegral_pullCount_toNat_eq_tsum hA hτ hτ_top] at hτ_int
    refine ne_of_eq_of_ne (tsum_congr fun t ↦ ?_) hτ_int
    simp [eNorm_indicator_eq_indicator_eNorm, hA t, Set.inter_comm]

variable {𝓕 : Filtration ℕ mΩ} {κ : ℕ → Ω → Measure 𝓨} {μ : Measure 𝓨}

omit [DecidableEq 𝓐] in
/-- On the event `{t < τ, A t = a}`, known when the action of round `t` is chosen, the feedback of
round `t` has the law `μ`. -/
private lemma map_restrict_lt_eq_smul (hτ : IsStoppingTime 𝓕 τ)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A t ⁻¹' {a})) (hY : ∀ t, AEMeasurable (Y t) P)
    (hκ : ∀ t, HasCondLaw (Y t) (κ t) (𝓕 t) P) (hμ : ∀ t, ∀ᵐ ω ∂P, A t ω = a → κ t ω = μ)
    (t : ℕ) :
    ((P.restrict {ω | (t : WithTop ℕ) < τ ω}).restrict (A t ⁻¹' {a})).map (Y t) =
      P ({ω | (t : WithTop ℕ) < τ ω} ∩ A t ⁻¹' {a}) • μ := by
  rw [Measure.restrict_restrict (𝓕.le t _ (hA t)), Set.inter_comm]
  exact (hκ t).map_restrict_eq_smul (𝓕.le t) (hY t)
    ((hτ.measurableSet_natCast_lt t).inter (hA t)) ((hμ t).mono fun ω hω hωs ↦ hω hωs.2)

omit [DecidableEq 𝓐] in
/-- A function that is a.e.-strongly measurable for `μ` is so for the law of the feedback of round
`t` on the event `{t < τ, A t = a}`. -/
private lemma aestronglyMeasurable_map_restrict_lt {E : Type*} [TopologicalSpace E] {f : 𝓨 → E}
    (hτ : IsStoppingTime 𝓕 τ) (hA : ∀ t, MeasurableSet[𝓕 t] (A t ⁻¹' {a}))
    (hY : ∀ t, AEMeasurable (Y t) P) (hκ : ∀ t, HasCondLaw (Y t) (κ t) (𝓕 t) P)
    (hμ : ∀ t, ∀ᵐ ω ∂P, A t ω = a → κ t ω = μ) (hf : AEStronglyMeasurable f μ) (t : ℕ) :
    AEStronglyMeasurable f
      (((P.restrict {ω | (t : WithTop ℕ) < τ ω}).restrict (A t ⁻¹' {a})).map (Y t)) := by
  rw [map_restrict_lt_eq_smul hτ hA hY hκ hμ]
  exact hf.smul_measure _

/-- **Wald's identity for one action, in `ℝ≥0∞`.** Let `A` and `Y` be sequences of actions and
of a.e.-measurable feedbacks, and `𝓕` a filtration such that the event `{A t = a}` is known at time
`t`, and such that, given `𝓕 t`, the feedback `Y t` has a conditional law that is almost surely `μ`
on that event. For an almost surely finite stopping time `τ` of `𝓕` and an a.e.-measurable `f ≥ 0`,
the sum of the `f (Y t)` over the rounds `t < τ` that play `a` has expectation `𝔼[N_a(τ)] ∫ f dμ`,
where `N_a(τ)` is the number of these rounds. Both factors may be infinite. -/
theorem lintegral_sumRewards_comp_eq_mul (hτ : IsStoppingTime 𝓕 τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A t ⁻¹' {a})) (hY : ∀ t, AEMeasurable (Y t) P)
    (hκ : ∀ t, HasCondLaw (Y t) (κ t) (𝓕 t) P) (hμ : ∀ t, ∀ᵐ ω ∂P, A t ω = a → κ t ω = μ)
    {f : 𝓨 → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ ω, sumRewards A (fun t ω ↦ f (Y t ω)) a (ENat.toNat (τ ω)) ω ∂P =
      (∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P) * ∫⁻ y, f y ∂μ := by
  have hA' (t : ℕ) : MeasurableSet (A t ⁻¹' {a}) := 𝓕.le t _ (hA t)
  have hY' (t : ℕ) : AEMeasurable (Y t)
      ((P.restrict {ω | (t : WithTop ℕ) < τ ω}).restrict (A t ⁻¹' {a})) := (hY t).restrict.restrict
  have h_map := map_restrict_lt_eq_smul hτ hA hY hκ hμ
  have hf' (t : ℕ) : AEMeasurable f (((P.restrict {ω | (t : WithTop ℕ) < τ ω}).restrict
      (A t ⁻¹' {a})).map (Y t)) := by
    rw [h_map]
    exact hf.smul_measure _
  simp_rw [LMLExplore.sumRewards_eq_sum_indicator]
  rw [lintegral_pullCount_toNat_eq_tsum hA' hτ.measurable'.aemeasurable hτ_top,
    ← ENNReal.tsum_mul_right]
  refine (lintegral_sum_range_toNat_eq_tsum hτ.measurable'.aemeasurable hτ_top fun t ↦
    (aemeasurable_indicator_iff (hA' t)).2 ((hf' t).comp_aemeasurable (hY' t))).trans
    (tsum_congr fun t ↦ ?_)
  rw [lintegral_indicator (hA' t)]
  simp only [Function.comp_apply]
  rw [← lintegral_map' (hf' t) (hY' t), h_map, lintegral_smul_measure, smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] {f : 𝓨 → E}

/-- The terms of the sum of the `f (Y t)` over the rounds `t < τ` that play `a` are a.e.-strongly
measurable, and the series of the integrals of their norms is finite. -/
private lemma aestronglyMeasurable_and_tsum_lintegral_enorm_ne_top (hτ : IsStoppingTime 𝓕 τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hτ_int : ∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P ≠ ∞)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A t ⁻¹' {a})) (hY : ∀ t, AEMeasurable (Y t) P)
    (hκ : ∀ t, HasCondLaw (Y t) (κ t) (𝓕 t) P) (hμ : ∀ t, ∀ᵐ ω ∂P, A t ω = a → κ t ω = μ)
    (hf : Integrable f μ) :
    (∀ t : ℕ, AEStronglyMeasurable ((A t ⁻¹' {a}).indicator fun ω ↦ f (Y t ω))
      (P.restrict {ω | (t : WithTop ℕ) < τ ω})) ∧
    ∑' t : ℕ, ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω},
      ‖(A t ⁻¹' {a}).indicator (fun ω ↦ f (Y t ω)) ω‖ₑ ∂P ≠ ∞ := by
  have hg (t : ℕ) : AEStronglyMeasurable ((A t ⁻¹' {a}).indicator fun ω ↦ f (Y t ω))
      (P.restrict {ω | (t : WithTop ℕ) < τ ω}) :=
    (aestronglyMeasurable_indicator_iff (𝓕.le t _ (hA t))).2
      ((aestronglyMeasurable_map_restrict_lt hτ hA hY hκ hμ hf.aestronglyMeasurable
        t).comp_aemeasurable (hY t).restrict.restrict)
  refine ⟨hg, ?_⟩
  -- the series is the expectation of the sum of the `‖f (Y t)‖`
  rw [← lintegral_sum_range_toNat_eq_tsum hτ.measurable'.aemeasurable hτ_top fun t ↦ (hg t).eNorm]
  simp_rw [eNorm_indicator_eq_indicator_eNorm, ← LMLExplore.sumRewards_eq_sum_indicator]
  rw [lintegral_sumRewards_comp_eq_mul hτ hτ_top hA hY hκ hμ hf.aestronglyMeasurable.eNorm]
  exact ENNReal.mul_ne_top hτ_int hf.2.ne

/-- In the setting of Wald's identity for one action (`lintegral_sumRewards_comp_eq_mul`), let `f`
be a `μ`-integrable function with values in a normed space. If the expected number of pulls of `a`
before the almost surely finite stopping time `τ` is finite, as when `τ` has a finite mean, then
the sum of the `f (Y t)` over the rounds `t < τ` that play `a` is integrable. -/
theorem integrable_sumRewards_comp (hτ : IsStoppingTime 𝓕 τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hτ_int : ∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P ≠ ∞)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A t ⁻¹' {a})) (hY : ∀ t, AEMeasurable (Y t) P)
    (hκ : ∀ t, HasCondLaw (Y t) (κ t) (𝓕 t) P) (hμ : ∀ t, ∀ᵐ ω ∂P, A t ω = a → κ t ω = μ)
    (hf : Integrable f μ) :
    Integrable (fun ω ↦ sumRewards A (fun t ω ↦ f (Y t ω)) a (ENat.toNat (τ ω)) ω) P := by
  obtain ⟨hg, hg'⟩ :=
    aestronglyMeasurable_and_tsum_lintegral_enorm_ne_top hτ hτ_top hτ_int hA hY hκ hμ hf
  simp_rw [LMLExplore.sumRewards_eq_sum_indicator]
  exact integrable_sum_range_toNat hτ.measurable'.aemeasurable hτ_top hg hg'

/-- **Wald's identity for one action.** Let `A` and `Y` be sequences of actions and of
a.e.-measurable feedbacks, and `𝓕` a filtration such that the event `{A t = a}` is known at time
`t`, and such that, given `𝓕 t`, the feedback `Y t` has a conditional law that is almost surely `μ`
on that event. Let `τ` be an almost surely finite stopping time of `𝓕` and `N_a(τ)` the number of
rounds `t < τ` that play `a`, with `𝔼[N_a(τ)] < ∞`, as when `τ` has a finite mean. For a
`μ`-integrable `f` with values in a normed space, the sum of the `f (Y t)` over these rounds has
expectation `𝔼[N_a(τ)] ∫ f dμ`. -/
theorem integral_sumRewards_comp_eq_smul [NormedSpace ℝ E] (hτ : IsStoppingTime 𝓕 τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hτ_int : ∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P ≠ ∞)
    (hA : ∀ t, MeasurableSet[𝓕 t] (A t ⁻¹' {a})) (hY : ∀ t, AEMeasurable (Y t) P)
    (hκ : ∀ t, HasCondLaw (Y t) (κ t) (𝓕 t) P) (hμ : ∀ t, ∀ᵐ ω ∂P, A t ω = a → κ t ω = μ)
    (hf : Integrable f μ) :
    ∫ ω, sumRewards A (fun t ω ↦ f (Y t ω)) a (ENat.toNat (τ ω)) ω ∂P =
      (∫ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ) ∂P) • ∫ y, f y ∂μ := by
  have hA' (t : ℕ) : MeasurableSet (A t ⁻¹' {a}) := 𝓕.le t _ (hA t)
  have hτ' := hτ.measurable'.aemeasurable (μ := P)
  obtain ⟨hg, hg'⟩ :=
    aestronglyMeasurable_and_tsum_lintegral_enorm_ne_top hτ hτ_top hτ_int hA hY hκ hμ hf
  have h_map := map_restrict_lt_eq_smul hτ hA hY hκ hμ
  simp_rw [LMLExplore.sumRewards_eq_sum_indicator]
  rw [integral_sum_range_toNat_eq_tsum hτ' hτ_top hg hg',
    integral_pullCount_toNat_eq_tsum hA' hτ' hτ_top hτ_int, ← Summable.tsum_smul_const]
  · refine tsum_congr fun t ↦ ?_
    rw [integral_indicator (hA' t), ← integral_map (hY t).restrict.restrict
      (aestronglyMeasurable_map_restrict_lt hτ hA hY hκ hμ hf.aestronglyMeasurable t), h_map,
      integral_smul_measure, measureReal_def]
  · rw [lintegral_pullCount_toNat_eq_tsum hA' hτ' hτ_top] at hτ_int
    exact ENNReal.summable_toReal hτ_int

end OneAction

section AnyEnvironment

variable {𝓞 𝓐 𝓨 Ω : Type*} {m𝓞 : MeasurableSpace 𝓞} {m𝓐 : MeasurableSpace 𝓐}
  {m𝓨 : MeasurableSpace 𝓨} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {O : ℕ → Ω → 𝓞} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {alg : Algorithm 𝓞 𝓐 𝓨}
  {env : Environment 𝓞 𝓐 𝓨}

variable [NormedAddCommGroup 𝓨] [NormedSpace ℝ 𝓨]

/-- **Wald's identity for the feedback.** For an algorithm run against any environment, a stopping
time `τ` of `h.filtrationAction` (the event `{t < τ}` is known when the action of round `t` is
chosen) with `𝔼[τ] < ∞`, and conditional absolute means of the feedback bounded by a constant `C`,
the expected sum of the feedbacks before `τ` is the expected sum of their conditional means
`env.means O A Y (A t) t`.

The conditional absolute means are lower Lebesgue integrals `∫⁻ y, ‖y‖ₑ`, which are finite when
bounded by `C`: a bound on Bochner integrals would hold vacuously for non-integrable laws. -/
theorem IsAlgEnvSeq.integral_sum_feedback_eq_integral_sum_means [IsFiniteMeasure P]
    [BorelSpace 𝓨] [SecondCountableTopology 𝓨] [CompleteSpace 𝓨]
    (h : IsAlgEnvSeq O A Y alg env P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ∞)
    {C : ℝ≥0} (hC : ∀ n, ∀ᵐ ω ∂P, ∫⁻ y, ‖y‖ₑ ∂(env.feedbackKernel O A Y n ω (A n ω)) ≤ C) :
    ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), Y t ω ∂P =
      ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), env.means O A Y (A t ω) t ω ∂P := by
  -- `S t = {t < τ}` is known when the action of round `t` is chosen
  set S : ℕ → Set Ω := fun t ↦ {ω | (t : WithTop ℕ) < τ ω}
  have hS_F (t : ℕ) : MeasurableSet[h.filtrationAction t] (S t) := hτ.measurableSet_natCast_lt t
  have hS (t : ℕ) : MeasurableSet (S t) := h.filtrationAction.le t _ (hS_F t)
  have hτ_meas := hτ.measurable'
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    ae_ne_top_of_lintegral_toENNReal_ne_top hτ_meas.aemeasurable hτ_int
  set m : ℕ → Ω → 𝓨 := fun t ω ↦ env.means O A Y (A t ω) t ω
  set c : ℕ → Ω → ℝ≥0∞ := fun t ω ↦ ∫⁻ y, ‖y‖ₑ ∂(env.feedbackKernel O A Y t ω (A t ω))
  have hY_int (t : ℕ) : Integrable (Y t) P := by
    refine h.integrable_feedback (ne_top_of_le_ne_top (b := C * P Set.univ) ?_ ?_)
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · simpa using lintegral_mono_ae (hC t)
  -- the series `∑ t, 1{t < τ} Y_t` and `∑ t, 1{t < τ} m_t` are dominated by the series
  -- `∑ t, 𝔼[1{t < τ} c_t] ≤ C ∑ t, P(t < τ) = C 𝔼[τ]`
  have hB : ∑' t, ∫⁻ ω in S t, c t ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := C * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hτ_int) ?_
    rw [lintegral_toENNReal_eq_tsum_measure_lt hτ_meas.aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun t ↦ ?_
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' (hS t) ((hC t).mono fun ω hω _ ↦ hω)
  have hY_sum : ∑' t, ∫⁻ ω in S t, ‖Y t ω‖ₑ ∂P ≠ ∞ :=
    ne_of_eq_of_ne (tsum_congr fun t ↦ h.setLIntegral_comp_feedback (hS_F t) measurable_eNorm) hB
  have hm_sum : ∑' t, ∫⁻ ω in S t, ‖m t ω‖ₑ ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hB
      (tsum_le_tsum fun t ↦ lintegral_mono fun ω ↦ eNorm_integral_le_lintegral_eNorm _)
  have hm_meas (t : ℕ) : StronglyMeasurable (m t) :=
    (h.stronglyAdapted_means_filtrationAction t).mono (h.filtrationAction.le t)
  rw [integral_sum_range_toNat_eq_tsum hτ_meas.aemeasurable hτ_fin
      (fun t ↦ (h.measurable_feedback t).aestronglyMeasurable) hY_sum,
    integral_sum_range_toNat_eq_tsum hτ_meas.aemeasurable hτ_fin
      (fun t ↦ (hm_meas t).aestronglyMeasurable) hm_sum]
  -- on `{t < τ}`, the feedback `Y t` can be replaced by its conditional mean `m t`
  exact tsum_congr fun t ↦ h.setIntegral_feedback (hY_int t) (hS_F t)

end AnyEnvironment

section Bandit

variable {𝓐 Ω : Type*} {m𝓐 : MeasurableSpace 𝓐} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → ℝ} {alg : Algorithm Unit 𝓐 ℝ}
  {ν : Kernel 𝓐 ℝ} [IsMarkovKernel ν]

/-- Against a stationary environment with finitely many actions, the conditional absolute mean of
each reward is at most the sum over the actions of the absolute means of their reward
distributions. -/
private lemma lintegral_enorm_feedbackKernel_bandit_le [Fintype 𝓐] (t : ℕ) (ω : Ω) :
    ∫⁻ y, ‖y‖ₑ ∂((Environment.bandit ν).feedbackKernel O A Y t ω (A t ω)) ≤
      ∑ a, ∫⁻ y, ‖y‖ₑ ∂(ν a) := by
  simpa [Environment.feedbackKernel, feedback_bandit] using
    single_le_sum (f := fun a ↦ ∫⁻ y, ‖y‖ₑ ∂(ν a)) (fun _ _ ↦ bot_le) (mem_univ (A t ω))

/-- Against a stationary environment with finitely many actions and integrable reward
distributions, the reward of each round is integrable. -/
lemma IsAlgEnvSeq.integrable_feedback_bandit [Finite 𝓐]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) [IsFiniteMeasure P]
    (hν : ∀ a, Integrable id (ν a)) (n : ℕ) :
    Integrable (Y n) P := by
  have := Fintype.ofFinite 𝓐
  refine h.integrable_feedback (ne_top_of_le_ne_top ?_ (lintegral_mono fun ω ↦
    lintegral_enorm_feedbackKernel_bandit_le n ω))
  rw [lintegral_const]
  exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun a _ ↦ (hν a).2.ne) (measure_ne_top _ _)

variable [Fintype 𝓐] [MeasurableSingletonClass 𝓐] [DecidableEq 𝓐] [IsFiniteMeasure P]

/-- **Wald's identity for the rewards.** For an algorithm run against a stationary environment
`ν` with finitely many actions and integrable reward distributions, and a stopping time `τ` of
`h.filtrationAction` (the event `{t < τ}` is known when the action of round `t` is chosen) with
`𝔼[τ] < ∞`, the expected sum of the rewards before `τ` is `∑ a, 𝔼[N_a(τ)] μ_a`, where `N_a(τ)` is
the number of rounds before `τ` at which `a` was played and `μ_a` is the mean of `ν a`. -/
theorem IsAlgEnvSeq.integral_sum_feedback_eq_sum_integral_pullCount_mul
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ∞)
    (hν : ∀ a, Integrable id (ν a)) :
    ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), Y t ω ∂P =
      ∑ a, (∫ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ) ∂P) * ∫ y, y ∂(ν a) := by
  have hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    ae_ne_top_of_lintegral_toENNReal_ne_top hτ.measurable'.aemeasurable hτ_int
  have hN (a : 𝓐) : ∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hτ_int
      (lintegral_mono fun ω ↦ LMLExplore.natCast_pullCount_toNat_le a (τ ω) ω)
  have hA (a : 𝓐) (t : ℕ) : MeasurableSet[h.filtrationAction t] (A t ⁻¹' {a}) :=
    h.adapted_action_filtrationAction t (measurableSet_singleton a)
  have hY (t : ℕ) := (h.measurable_feedback t).aemeasurable (μ := P)
  have hκ (a : 𝓐) (t : ℕ) : ∀ᵐ ω ∂P, A t ω = a →
      (Environment.bandit ν).feedbackKernel O A Y t ω (A t ω) = ν a :=
    ae_of_all _ fun ω hω ↦ by rw [Environment.feedbackKernel_bandit, hω]
  -- the rewards before `τ` are the rewards of each action before `τ`, added over the actions
  simp_rw [← LMLExplore.sum_sumRewards A Y]
  refine (integral_finsetSum _ fun a _ ↦ integrable_sumRewards_comp hτ hτ_top (hN a) (hA a) hY
    h.hasCondLaw_feedback (hκ a) (hν a)).trans (sum_congr rfl fun a _ ↦ ?_)
  exact integral_sumRewards_comp_eq_smul hτ hτ_top (hN a) (hA a) hY h.hasCondLaw_feedback (hκ a)
    (hν a)

end Bandit

end Learning
