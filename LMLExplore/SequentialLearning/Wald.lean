/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
public import LMLExplore.Probability.Process.Stopping
public import LMLExplore.SequentialLearning.Algorithm
public import LMLExplore.SequentialLearning.FiniteActions
public import LMLExplore.Topology.Algebra.InfiniteSum.NatInt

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

Let now `A`, `Y` be the actions and feedbacks of an algorithm run against any environment `env`,
with feedbacks in a separable Banach space such as `ℝ`. For a random time `τ` of finite expectation
such that the event `{t < τ}` is known when the action of round `t` is chosen (a stopping time of
`IsAlgEnvSeq.filtrationAction`, such as the stopping time of an identification algorithm), and
conditional absolute means of the feedback bounded by a constant, *Wald's identity for the
feedback* states `𝔼[∑_{t < τ} Y_t] = 𝔼[∑_{t < τ} m_t(A_t)]`, where `m_t(a) = env.means O A Y a t`
is the conditional mean of the feedback of round `t` given the history, the observation and the
action `a`.
Against a stationary environment `Environment.bandit ν` with finitely many actions and integrable
real reward distributions `ν a` of means `μ_a`, the conditional means are the `μ_a`, and regrouping
the rounds by the action played gives *Wald's identity for the rewards*
`𝔼[∑_{t < τ} Y_t] = ∑ a, 𝔼[N_a(τ)] μ_a`.

The identity rests on conditioning on the information available when the action of a round is
chosen: on an event of `IsAlgEnvSeq.filtrationAction n`, the feedback `Y_n` can be replaced by its
conditional mean `m_n(A_n)` (`Learning.IsAlgEnvSeq.setIntegral_feedback`).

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
* `Learning.IsAlgEnvSeq.integral_sum_feedback_eq_integral_sum_means`: Wald's identity for the
  feedback `𝔼[∑_{t < τ} Y_t] = 𝔼[∑_{t < τ} m_t(A_t)]`, for every environment.
* `Learning.IsAlgEnvSeq.integrable_feedback_bandit`: the rewards are integrable when the
  reward distributions are.
* `Learning.IsAlgEnvSeq.integral_sum_feedback_eq_sum_integral_pullCount_mul`: Wald's identity for
  the rewards `𝔼[∑_{t < τ} Y_t] = ∑ a, 𝔼[N_a(τ)] μ_a` against a stationary environment.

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
  have h_uncurry : Measurable fun p : ℕ × Ω ↦ ∑ s ∈ range p.1, f (A s p.2) :=
    measurable_from_prod_countable_right fun n ↦ by
      dsimp only
      exact Finset.measurable_fun_sum _ fun s _ ↦ (measurable_of_countable f).comp (hA s)
  have h_sum : Measurable fun ω ↦ ∑ s ∈ range (g ω), f (A s ω) :=
    h_uncurry.comp (hg.prodMk measurable_id)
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
  (ENat.toENNReal_coe _).symm.le.trans (ENat.toENNReal_le.2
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
  rw [← ENat.toENNReal_coe, ENat.natCast_toNat hω]

end LMLExplore


namespace Learning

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
  -- `S t = {t < τ}` is known when the action of round `t` is chosen. The comparison is made in
  -- `ℕ∞`, which is by definition `WithTop ℕ`: the tail-sum formula
  -- `lintegral_toENNReal_eq_tsum_measure_lt` and the measurability of `τ` for the discrete
  -- σ-algebra (`IsStoppingTime.measurable_enat`) are stated for `ℕ∞`-valued functions.
  set S : ℕ → Set Ω := fun t ↦ {ω | (t : ℕ∞) < τ ω}
  have hS_F (t : ℕ) : MeasurableSet[h.filtrationAction t] (S t) := hτ.measurableSet_gt t
  have hS (t : ℕ) : MeasurableSet (S t) := h.filtrationAction.le t _ (hS_F t)
  have hτ_meas := hτ.measurable_enat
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
  have hY_sum : ∑' t, ∫⁻ ω, ‖(S t).indicator (Y t) ω‖ₑ ∂P ≠ ∞ := by
    refine ne_of_eq_of_ne (tsum_congr fun t ↦ ?_) hB
    simp_rw [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator (hS t)]
    exact h.setLIntegral_comp_feedback (hS_F t) measurable_eNorm
  have hm_sum : ∑' t, ∫⁻ ω, ‖(S t).indicator (m t) ω‖ₑ ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top hB (tsum_le_tsum fun t ↦ ?_)
    simp_rw [eNorm_indicator_eq_indicator_eNorm, lintegral_indicator (hS t)]
    exact lintegral_mono fun ω ↦ eNorm_integral_le_lintegral_eNorm _
  have hm_meas (t : ℕ) : StronglyMeasurable (m t) :=
    (h.stronglyAdapted_means_filtrationAction t).mono (h.filtrationAction.le t)
  calc ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), Y t ω ∂P
      = ∫ ω, ∑' t, (S t).indicator (Y t) ω ∂P := integral_congr_ae (by
        filter_upwards [hτ_fin] with ω hω using
          (LMLExplore.tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ Y t ω).symm)
    _ = ∑' t, ∫ ω, (S t).indicator (Y t) ω ∂P := integral_tsum (fun t ↦
        ((h.measurable_feedback t).indicator (hS t)).aestronglyMeasurable) hY_sum
    -- on `{t < τ}`, the feedback `Y t` can be replaced by its conditional mean `m t`
    _ = ∑' t, ∫ ω, (S t).indicator (m t) ω ∂P := tsum_congr fun t ↦ by
        rw [integral_indicator (hS t), integral_indicator (hS t),
          h.setIntegral_feedback (hY_int t) (hS_F t)]
    _ = ∫ ω, ∑' t, (S t).indicator (m t) ω ∂P := (integral_tsum (fun t ↦
        ((hm_meas t).indicator (hS t)).aestronglyMeasurable) hm_sum).symm
    _ = ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), m t ω ∂P := integral_congr_ae (by
        filter_upwards [hτ_fin] with ω hω using
          LMLExplore.tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ m t ω)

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
  have hν_top : ∑ a, ∫⁻ y, ‖y‖ₑ ∂(ν a) ≠ ∞ := ENNReal.sum_ne_top.2 fun a _ ↦ (hν a).2.ne
  -- the measurability of `τ` for the discrete σ-algebra of `ℕ∞`, which is `WithTop ℕ`
  have hτ_meas := hτ.measurable_enat
  have hN_int (a : 𝓐) : Integrable (fun ω ↦ (pullCount A a (ENat.toNat (τ ω)) ω : ℝ)) P := by
    refine ⟨(Measurable.of_discrete.comp (measurable_uncurry_pullCount_comp h.measurable_action
      measurable_const (Measurable.of_discrete.comp hτ_meas))).aestronglyMeasurable, ?_⟩
    refine (lintegral_mono fun ω ↦ ?_).trans_lt hτ_int.lt_top
    rw [Real.eNorm_natCast]
    exact LMLExplore.natCast_pullCount_toNat_le a (τ ω) ω
  -- the conditional absolute means are bounded by `∑ a, ∫ |y| dν(a)`
  rw [h.integral_sum_feedback_eq_integral_sum_means hτ hτ_int
    (C := (∑ a, ∫⁻ y, ‖y‖ₑ ∂(ν a)).toNNReal) fun n ↦ ae_of_all _ fun ω ↦ by
      rw [ENNReal.coe_toNNReal hν_top]
      exact lintegral_enorm_feedbackKernel_bandit_le n ω]
  simp_rw [means_bandit, id_eq, ← sum_pullCount_mul (A := A) _ (fun a ↦ ∫ y, y ∂(ν a))]
  rw [integral_finsetSum _ fun a _ ↦ (hN_int a).mul_const _]
  exact sum_congr rfl fun a _ ↦ integral_mul_const _ _

end Bandit

end Learning
