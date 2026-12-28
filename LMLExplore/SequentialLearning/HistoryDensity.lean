/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity
public import LeanMachineLearning.SequentialLearning.StationaryEnv
public import LMLExplore.SequentialLearning.StoppedHistory
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Kernel.Composition.WithDensity
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The likelihood ratio of the history between two stochastic bandits

Run one algorithm against two stochastic bandits `ν` and `ν₀` on the same arms, with `ν a ≪ ν₀ a`
for every arm `a`. The law of the history of the first `n` rounds against `ν` is the law of that
history against `ν₀` with density the likelihood ratio of the observations,
`L_n(h) = ∏_{t < n} (dν(a_t) / dν₀(a_t))(y_t)` for the history `h = (a_t, y_t)_{t < n}`. The
policy of the algorithm, which is common to both runs, does not appear in the density: only the
observations change law.

This is the change of measure on which the high-probability lower bounds of identification rest
[DK19, Proposition 18]: for an event `E` of the history, `P_ν(E) = E_{ν₀}[L_n 𝟙_E]`, so that
`P_ν(E) ≤ e^γ P_{ν₀}(E) + P_ν(L_n > e^γ)`. LML proves the analogous statement for two algorithms
in a common environment (`Learning.IsAlgEnvSeq.hasLaw_history_withDensity`), whose proof this file
follows.

The density is built from the Radon–Nikodym derivatives of the arms, taken finite
(`ENNReal.toNNReal`), so that its logarithm is the sum of the log-likelihood ratios `llr` of the
observations wherever it is positive. The change of measure holds for any densities `g a` of the
arm laws `ν a` with respect to `ν₀ a`, the density of the history being `∏_{t < n} g(a_t, y_t)`;
explicit densities, such as those between two members of an exponential family, avoid the
Radon–Nikodym derivatives. Mixing these densities over a parameter `φ` drawn from a prior `π`,
for families `g φ` of densities of probability measures, gives the likelihood ratios of Bayesian
mixtures, which are e-variables at every stopping time. More generally, for functions `g a ≥ 0` of
mean at most `1` under the arm laws `ν₀ a`, the product `∏_{t < τ} g(a_t, y_t)` along the history
at a stopping time `τ` has expectation at most `1` on the event that `τ` is finite.

The change of measure compares the probabilities of an event under two bandits in two other ways.
By Fatou's lemma, if the densities of the arms of `ν` are at most the lower limits of those of
bandits `κ i`, then a bound on the probability of an event under every `κ i` holds under `ν`: this
extends the guarantees of an algorithm from a set of bandits to its limits. By the Cauchy–Schwarz
inequality, `P_ν(E) ^ 2` is at most the expectation under `ν₀`, on `E`, of the product over the
rounds of the second moments `∫ g a dν a` of the densities, which are `1` for the arms that have the
same law in the two bandits. If the bandits differ at one arm only, the number of pulls of that arm
bounds the cost of the change of measure.

## Main definitions

* `LMLExplore.armLikelihoodRatio ν ν₀ (a, y)`: the likelihood ratio `(dν(a) / dν₀(a))(y)` of one
  observation, taken finite.
* `LMLExplore.histLikelihoodRatio ν ν₀ n h`: the likelihood ratio
  `∏_{t < n} (dν(a_t) / dν₀(a_t))(y_t)` of the observations of the `n`-round history `h`.

## Main statements

* `LMLExplore.histLikelihoodRatio_succ`: the recursion `L_{n+1}(h) = L_n(h|_n) · ρ(a_n, y_n)`.
* `LMLExplore.log_toReal_histLikelihoodRatio`: the logarithm of a nonzero likelihood ratio of the
  history is the sum of the log-likelihood ratios `llr` of its observations.
* `LMLExplore.measurable_histLikelihoodRatio`: its measurability, for countably many arms.
* `LMLExplore.measurable_prod_round`, `LMLExplore.measurable_prod_round_param`,
  `LMLExplore.measurable_sigma_sum_round`, `LMLExplore.measurable_sum_mul_llr`,
  `LMLExplore.measurable_sigma_sum_llr`: the measurability of a product, also jointly in a
  parameter, and of a sum of a function of the rounds of a history, of the weighted log-likelihood
  ratio of an observation, and of the log-likelihood ratio of a history.
* `Learning.stepKernel_bandit_eq_withDensity`: if `ν a` has the density `g a` with respect to
  `ν₀ a` for every arm, the step kernel of a run against `ν` is the step kernel against `ν₀` with
  the density `g` of the action and the observation of the round.
* `Learning.IsAlgEnvSeq.hasLaw_history_withDensity_bandit`: the law of the history against `ν` is
  the law of the history against `ν₀` with density `∏_{t < n} g(a_t, y_t)`, which is
  `histLikelihoodRatio ν ν₀ n` for the likelihood ratios of the arms when `ν a ≪ ν₀ a`.
* `Learning.setLIntegral_stoppedHistMeasure_bandit_eq`: the likelihood ratio identity at a stopping
  time, `E_ν[f(H_τ); τ < ∞] = E_{ν₀}[∏_{t < τ} g(a_t, y_t) f(H_τ); τ < ∞]`.
* `Learning.setLIntegral_stoppedHistMeasure_lintegral_prod_le`: for densities `g φ a` of
  probability measures with respect to `ν₀ a`, the mixture `∫ ∏_{t < τ} g φ (a_t, y_t) dπ(φ)` has
  expectation at most `π(univ)` against `ν₀` on the event that the stopping rule stops.
* `Learning.setLIntegral_stoppedHistMeasure_prod_le_one`: for functions `g a ≥ 0` with
  `∫⁻ g a ∂ν₀ a ≤ 1`, the product `∏_{t < τ} g(a_t, y_t)` has expectation at most `1` against `ν₀`
  on the event that the stopping rule stops.
* `Learning.setLIntegral_stoppedHistMeasure_bandit_le`: the change of measure towards a mixture of
  bandits `κ k` with weights `w k` [DK19, Lemma 19]:
  `E_ν[φ; τ < ∞] ≤ e^γ ∑_k w_k E_{κ k}[φ; τ < ∞] + E_ν[φ; τ < ∞, γ < Λ_τ]`, where `Λ_τ` is the
  weighted log-likelihood ratio of the stopped history. It rests on Jensen's inequality
  `e^{-∑_k w_k log L_k} ≤ ∑_k w_k / L_k`.
* `Learning.setLIntegral_stoppedHistMeasure_bandit_le_liminf`: Fatou's lemma for bandits: if the
  densities of the arms satisfy `g a y ≤ liminf_i G i a y` along a countably generated filter, then
  `E_ν[f(H_τ); τ < ∞] ≤ liminf_i E_{κ i}[f(H_τ); τ < ∞]`.
* `Learning.sq_setLIntegral_stoppedHistMeasure_bandit_le`: if `∫⁻ g a ∂ν a ≤ D a` for every arm,
  then `E_ν[f(H_τ); τ < ∞] ^ 2 ≤ E_{ν₀}[∏_{t < τ} D(a_t) f(H_τ) ^ 2; τ < ∞]`.

## Implementation notes

`setLIntegral_stoppedHistMeasure_bandit_le_liminf` is adapted from a step of the proof of
`setLIntegral_exp_neg_histLogLR_le` in
`EValuesResearch/Results/SecondOrderIdentification/Lemmas.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the arms are Gaussian. It is stated along a filter and for densities with
values in `ℝ≥0∞`, and needs no topology on the set of bandits.

## References

* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, supplementary material, Appendix C.2, Proposition 18, and Appendix C.4,
  Lemma 19.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset

open Filter (liminf liminf_const)

open scoped ENNReal

namespace LMLExplore

variable {α 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}

/-- The likelihood ratio `(dν(a) / dν₀(a))(y)` of one observation `y` of the arm `a`, taken
finite. -/
noncomputable def armLikelihoodRatio (ν ν₀ : Kernel α 𝓨) (p : α × 𝓨) : ℝ≥0∞ :=
  ((ν p.1).rnDeriv (ν₀ p.1) p.2).toNNReal

/-- The defining formula of `armLikelihoodRatio`. -/
lemma armLikelihoodRatio_def (ν ν₀ : Kernel α 𝓨) (p : α × 𝓨) :
    armLikelihoodRatio ν ν₀ p = ((ν p.1).rnDeriv (ν₀ p.1) p.2).toNNReal := (rfl)

/-- The likelihood ratio of one observation is finite. -/
lemma armLikelihoodRatio_ne_top (ν ν₀ : Kernel α 𝓨) (p : α × 𝓨) :
    armLikelihoodRatio ν ν₀ p ≠ ∞ :=
  ENNReal.coe_ne_top

/-- The real value of the likelihood ratio of one observation is the real value of the
Radon–Nikodym derivative, whose logarithm is the log-likelihood ratio `llr`. -/
lemma toReal_armLikelihoodRatio (ν ν₀ : Kernel α 𝓨) (p : α × 𝓨) :
    (armLikelihoodRatio ν ν₀ p).toReal = ((ν p.1).rnDeriv (ν₀ p.1) p.2).toReal := by
  rw [armLikelihoodRatio_def, ENNReal.coe_toReal, ENNReal.coe_toNNReal_eq_toReal]

/-- The likelihood ratio of one observation is measurable, for countably many arms. -/
@[fun_prop]
lemma measurable_armLikelihoodRatio [Countable α] [MeasurableSingletonClass α]
    (ν ν₀ : Kernel α 𝓨) : Measurable (armLikelihoodRatio ν ν₀) :=
  measurable_from_prod_countable_right fun a ↦ by
    simpa only [armLikelihoodRatio_def] using
      (Measure.measurable_rnDeriv (ν a) (ν₀ a)).ennreal_toNNReal.coe_nnreal_ennreal

/-- Against `ν₀ a`, the likelihood ratio of the observations of the arm `a` is a density of `ν a`,
when `ν a ≪ ν₀ a`. -/
lemma withDensity_armLikelihoodRatio (ν ν₀ : Kernel α 𝓨) [IsFiniteKernel ν] [IsFiniteKernel ν₀]
    {a : α}
    (hac : ν a ≪ ν₀ a) :
    (ν₀ a).withDensity (fun y ↦ armLikelihoodRatio ν ν₀ (a, y)) = ν a := by
  rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top (ν a) (ν₀ a)] with y hy
  rw [armLikelihoodRatio_def, ENNReal.coe_toNNReal hy]

/-- The likelihood ratio `∏_{t < n} (dν(a_t) / dν₀(a_t))(y_t)` of the observations of the
`n`-round history `h = (a_t, y_t)_{t < n}` between the stochastic bandits `ν` and `ν₀`. When
`ν a ≪ ν₀ a` for every arm, it is the density of the law of the history against `ν` with respect
to its law against `ν₀`, for every algorithm (`IsAlgEnvSeq.hasLaw_history_withDensity_bandit` with
the densities of `withDensity_armLikelihoodRatio`). -/
noncomputable def histLikelihoodRatio (ν ν₀ : Kernel α 𝓨) (n : ℕ) (h : Hist Unit α 𝓨 n) : ℝ≥0∞ :=
  ∏ i, armLikelihoodRatio ν ν₀ ((h i).action, (h i).feedback)

/-- The defining formula of `histLikelihoodRatio`. -/
lemma histLikelihoodRatio_def (ν ν₀ : Kernel α 𝓨) (n : ℕ) (h : Hist Unit α 𝓨 n) :
    histLikelihoodRatio ν ν₀ n h = ∏ i, armLikelihoodRatio ν ν₀ ((h i).action, (h i).feedback) :=
  (rfl)

/-- The likelihood ratio of the empty history is `1`. -/
@[simp]
lemma histLikelihoodRatio_zero (ν ν₀ : Kernel α 𝓨) (h : Hist Unit α 𝓨 0) :
    histLikelihoodRatio ν ν₀ 0 h = 1 := by
  simp [histLikelihoodRatio_def]

/-- The likelihood ratio of an `(n + 1)`-round history is that of its first `n` rounds times the
likelihood ratio of its last observation. -/
lemma histLikelihoodRatio_succ (ν ν₀ : Kernel α 𝓨) (n : ℕ) (h : Hist Unit α 𝓨 (n + 1)) :
    histLikelihoodRatio ν ν₀ (n + 1) h = histLikelihoodRatio ν ν₀ n (fun i ↦ h i.castSucc) *
      armLikelihoodRatio ν ν₀ ((h (Fin.last n)).action, (h (Fin.last n)).feedback) := by
  simp only [histLikelihoodRatio_def, Fin.prod_univ_castSucc]

/-- The likelihood ratio of the history is finite. -/
lemma histLikelihoodRatio_ne_top (ν ν₀ : Kernel α 𝓨) (n : ℕ) (h : Hist Unit α 𝓨 n) :
    histLikelihoodRatio ν ν₀ n h ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ ↦ armLikelihoodRatio_ne_top ν ν₀ _

/-- If the likelihood ratio of the history is not zero, its logarithm is the sum of the
log-likelihood ratios of the observations. -/
lemma log_toReal_histLikelihoodRatio {ν ν₀ : Kernel α 𝓨} {n : ℕ} {h : Hist Unit α 𝓨 n}
    (h0 : histLikelihoodRatio ν ν₀ n h ≠ 0) :
    Real.log (histLikelihoodRatio ν ν₀ n h).toReal =
      ∑ t, llr (ν (h t).action) (ν₀ (h t).action) (h t).feedback := by
  have hne := ENNReal.toReal_ne_zero.2 ⟨h0, histLikelihoodRatio_ne_top ν ν₀ n h⟩
  rw [histLikelihoodRatio_def, ENNReal.toReal_prod] at hne ⊢
  rw [Real.log_prod (Finset.prod_ne_zero_iff.1 hne)]
  simp only [toReal_armLikelihoodRatio, llr_def]

/-- The pair of the action and the observation of the round `t` of a history is a measurable
function of the history. -/
@[fun_prop]
lemma measurable_round_action_feedback {𝓞 : Type*} {m𝓞 : MeasurableSpace 𝓞} {n : ℕ}
    (t : Fin n) : Measurable fun h : Hist 𝓞 α 𝓨 n ↦ ((h t).action, (h t).feedback) := by
  fun_prop

/-- The product `∏_t g_φ(a_t, y_t)` of a function of a parameter `φ`, of the actions and of the
observations of the rounds of an `n`-round history, jointly measurable in the three, is jointly
measurable in the history and the parameter. -/
lemma measurable_prod_round_param {𝓞 Φ : Type*} {m𝓞 : MeasurableSpace 𝓞} {mΦ : MeasurableSpace Φ}
    {g : Φ → α → 𝓨 → ℝ≥0∞} (hg : Measurable fun p : Φ × α × 𝓨 ↦ g p.1 p.2.1 p.2.2) (n : ℕ) :
    Measurable fun p : Hist 𝓞 α 𝓨 n × Φ ↦ ∏ t, g p.2 (p.1 t).action (p.1 t).feedback :=
  Finset.measurable_prod _ fun t _ ↦
    hg.comp (measurable_snd.prodMk ((measurable_round_action_feedback t).comp measurable_fst))

/-- The product `∏_t g(a_t, y_t)` of a measurable function of the actions and the observations
of the rounds of an `n`-round history is measurable. -/
lemma measurable_prod_round {𝓞 : Type*} {m𝓞 : MeasurableSpace 𝓞} {g : α → 𝓨 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable fun h : Hist 𝓞 α 𝓨 n ↦ ∏ t, g (h t).action (h t).feedback :=
  Finset.measurable_prod _ fun t _ ↦ hg.comp (measurable_round_action_feedback t)

/-- The likelihood ratio of the history is measurable, for countably many arms. -/
@[fun_prop]
lemma measurable_histLikelihoodRatio [Countable α] [MeasurableSingletonClass α]
    (ν ν₀ : Kernel α 𝓨) (n : ℕ) : Measurable (histLikelihoodRatio ν ν₀ n) := by
  simp_rw [funext (histLikelihoodRatio_def ν ν₀ n)]
  exact measurable_prod_round (g := fun a y ↦ armLikelihoodRatio ν ν₀ (a, y))
    (measurable_armLikelihoodRatio ν ν₀) n

/-- The sum `∑_t g(a_t, y_t)` of a measurable function of the actions and the observations of the
rounds of a history of variable length is measurable. -/
lemma measurable_sigma_sum_round {𝓞 M : Type*} {m𝓞 : MeasurableSpace 𝓞} [AddCommMonoid M]
    [MeasurableSpace M] [MeasurableAdd₂ M] {g : α → 𝓨 → M}
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun x : Σ n : ℕ, Hist 𝓞 α 𝓨 n ↦ ∑ t, g (x.2 t).action (x.2 t).feedback :=
  measurable_sigma fun n ↦ by
    simpa only [Function.comp_def] using Finset.measurable_sum
      (f := fun t (h : Hist 𝓞 α 𝓨 n) ↦ g (h t).action (h t).feedback) Finset.univ
      fun t _ ↦ hg.comp (measurable_round_action_feedback t)

/-- The weighted log-likelihood ratio `∑_{k ∈ s} w_k log (dν(a) / dκ_k(a))(y)` of an observation
`y` of the arm `a` is measurable, for countably many arms. -/
lemma measurable_sum_mul_llr [Countable α] [MeasurableSingletonClass α] {ι : Type*}
    (ν : Kernel α 𝓨) (κ : ι → Kernel α 𝓨) (s : Finset ι) (w : ι → ℝ) :
    Measurable fun p : α × 𝓨 ↦ ∑ k ∈ s, w k * llr (ν p.1) (κ k p.1) p.2 :=
  measurable_from_prod_countable_right fun a ↦
    Finset.measurable_sum _ fun k _ ↦ (measurable_llr (ν a) (κ k a)).const_mul (w k)

/-- The log-likelihood ratio `∑_t log (dν(a_t) / dκ(a_t))(y_t)` of the observations of a history of
variable length is measurable, for countably many arms. -/
lemma measurable_sigma_sum_llr [Countable α] [MeasurableSingletonClass α] {𝓞 : Type*}
    {m𝓞 : MeasurableSpace 𝓞} (ν κ : Kernel α 𝓨) :
    Measurable fun x : Σ n : ℕ, Hist 𝓞 α 𝓨 n ↦
      ∑ t, llr (ν (x.2 t).action) (κ (x.2 t).action) (x.2 t).feedback :=
  measurable_sigma_sum_round (g := fun a ↦ llr (ν a) (κ a))
    (measurable_from_prod_countable_right fun a ↦ measurable_llr (ν a) (κ a))

end LMLExplore

namespace Learning

open LMLExplore

variable {α 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {ν ν₀ : Kernel α 𝓨} [IsMarkovKernel ν] [IsMarkovKernel ν₀] {alg : Algorithm Unit α 𝓨}

/-- If every arm law of `ν` has the density `g a` with respect to that of `ν₀`, then against `ν₀`
the step kernel of a run against `ν` has the density `g` of the action and the observation of the
round. -/
lemma stepKernel_bandit_eq_withDensity {g : α → 𝓨 → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hν : ∀ a, ν a = (ν₀ a).withDensity (g a)) (n : ℕ) :
    stepKernel alg (Environment.bandit ν) n = (stepKernel alg (Environment.bandit ν₀) n).withDensity
      (fun _ r ↦ g r.action r.feedback) := by
  have hρ : Measurable (Function.uncurry fun (p : (Hist Unit α 𝓨 n × Unit) × α) (y : 𝓨) ↦
      g p.2 y) :=
    hg.comp (measurable_fst.snd.prodMk measurable_snd)
  -- the feedback kernel against `ν` has density `g` against `ν₀`
  have h_fb : ν.prodMkLeft (Hist Unit α 𝓨 n × Unit) = (ν₀.prodMkLeft _).withDensity
      (fun p y ↦ g p.2 y) := by
    ext p : 1
    rw [Kernel.withDensity_apply _ hρ, Kernel.prodMkLeft_apply, Kernel.prodMkLeft_apply]
    exact hν p.2
  have : IsMarkovKernel ((ν₀.prodMkLeft (Hist Unit α 𝓨 n × Unit)).withDensity
      (fun p y ↦ g p.2 y)) := by
    rw [← h_fb]
    infer_instance
  -- the policy is common to both runs
  have h_inner : alg.policy n ⊗ₖ ν.prodMkLeft (Hist Unit α 𝓨 n × Unit) =
      (alg.policy n ⊗ₖ ν₀.prodMkLeft _).withDensity (fun p ay ↦ g ay.1 ay.2) := by
    rw [h_fb, Kernel.compProd_withDensity hρ]
  have : IsMarkovKernel ((alg.policy n ⊗ₖ ν₀.prodMkLeft (Hist Unit α 𝓨 n × Unit)).withDensity
      (fun p ay ↦ g ay.1 ay.2)) := by
    rw [← h_inner]
    infer_instance
  -- `stepKernel alg (Environment.bandit ν₀) n` unfolds to the same composition with `ν₀`
  rw [stepKernel_bandit (ν := ν), h_inner]
  exact Kernel.compProd_withDensity (hg.comp (measurable_snd.fst.prodMk measurable_snd.snd))

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀}
  {P : Measure Ω} [IsProbabilityMeasure P] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
  {O₀ : ℕ → Ω₀ → Unit} {A₀ : ℕ → Ω₀ → α} {Y₀ : ℕ → Ω₀ → 𝓨}

/-- **Change of measure between two stochastic bandits.** Run the algorithm `alg` against the
stochastic bandits `ν` and `ν₀`, where every arm law `ν a` has the density `g a` with respect to
`ν₀ a`. The law of the history of the first `n` rounds against `ν` is the law of that history
against `ν₀` with density `∏_{t < n} g(a_t, y_t)`. With `g` the likelihood ratio of the arms, when
`ν a ≪ ν₀ a` (`withDensity_armLikelihoodRatio`), this density is `histLikelihoodRatio ν ν₀ n`. -/
lemma IsAlgEnvSeq.hasLaw_history_withDensity_bandit
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (h₀ : IsAlgEnvSeq O₀ A₀ Y₀ alg (Environment.bandit ν₀) P₀) {g : α → 𝓨 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hν : ∀ a, ν a = (ν₀ a).withDensity (g a)) (n : ℕ) :
    HasLaw (history O A Y n) ((P₀.map (history O₀ A₀ Y₀ n)).withDensity
      fun h ↦ ∏ t, g (h t).action (h t).feedback) P where
  aemeasurable := (h.measurable_history n).aemeasurable
  map_eq := by
    induction n with
    | zero =>
      rw [(hasLaw_history_zero O A Y).map_eq, (hasLaw_history_zero O₀ A₀ Y₀).map_eq]
      simp
    | succ n ih =>
      have hs := stepKernel_bandit_eq_withDensity (alg := alg) hg hν n
      have : IsMarkovKernel ((stepKernel alg (Environment.bandit ν₀) n).withDensity
          (fun _ r ↦ g r.action r.feedback)) := by
        rw [← hs]
        infer_instance
      simp_rw [history_succ]
      rw [← Measure.map_map (by fun_prop) (h.measurable_history n |>.prodMk (h.measurable_step n)),
        ← Measure.map_map (by fun_prop) (h₀.measurable_history n |>.prodMk
          (h₀.measurable_step n)),
        (h.hasCondDistrib_step n).map_eq, (h₀.hasCondDistrib_step n).map_eq, ih, hs,
        Measure.withDensity_compProd_withDensity (measurable_prod_round hg n)
          (g := fun (_ : Hist Unit α 𝓨 n) (r : Round Unit α 𝓨) ↦ g r.action r.feedback)
          (hg.comp (by fun_prop)),
        map_equiv_withDensity (by fun_prop)]
      congr 1
      funext x
      simp [Fin.prod_univ_castSucc]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] in
/-- **The likelihood ratio identity at a stopping time.** Run the algorithm `alg` against the
stochastic bandits `ν` and `ν₀`, where every arm law `ν a` has the density `g a` with respect to
`ν₀ a`, until the stopping rule `S` stops. On the stopping rule, the law of the stopped history
against `ν` is its law against `ν₀` with density `∏_{t < τ} g(a_t, y_t)`:
`E_ν[f(H_τ); τ < ∞] = E_{ν₀}[∏_{t < τ} g(a_t, y_t) f(H_τ); τ < ∞]`. With `g` the likelihood ratio
of the arms, when `ν a ≪ ν₀ a` (`withDensity_armLikelihoodRatio`), the density is the likelihood
ratio `histLikelihoodRatio ν ν₀` of the observations of the stopped history. -/
theorem setLIntegral_stoppedHistMeasure_bandit_eq {g : α → 𝓨 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hν : ∀ a, ν a = (ν₀ a).withDensity (g a))
    {S : Set (Σ n : ℕ, Hist Unit α 𝓨 n)} (hS : MeasurableSet S)
    {f : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in S, f x ∂stoppedHistMeasure alg (Environment.bandit ν) S =
      ∫⁻ x in S, (∏ t, g (x.2 t).action (x.2 t).feedback) * f x
        ∂stoppedHistMeasure alg (Environment.bandit ν₀) S := by
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hseq₀ := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν₀)
  rw [hseq.setLIntegral_stoppedHistMeasure_eq_tsum hS hf,
    hseq₀.setLIntegral_stoppedHistMeasure_eq_tsum hS
      (f := fun x ↦ (∏ t, g (x.2 t).action (x.2 t).feedback) * f x)
      ((measurable_sigma fun n ↦ measurable_prod_round hg n).mul hf)]
  refine tsum_congr fun n ↦ ?_
  rw [(hseq.hasLaw_history_withDensity_bandit hseq₀ hg hν n).map_eq,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (g := fun x ↦ f ⟨n, x⟩)
      (measurable_prod_round hg n) (hf.comp (measurable_sigmaMk n))
      ((measurableSet_notStoppedBeforeSet hS n).inter (measurable_sigmaMk n hS))]
  simp only [Pi.mul_apply]

/-- **Mixtures of likelihood ratios at a stopping time.** Let `g φ a` be, for each parameter `φ`
outside a `π`-null set, the density with respect to `ν₀ a` of a probability measure on the
observations of the arm `a`. Run the algorithm `alg` against `ν₀` until the stopping rule `S`
stops. Then the mixture `∫ ∏_{t < τ} g φ (a_t, y_t) dπ(φ)` of the likelihood ratios of the stopped
history has expectation at most `π(Φ)` on the event that the rule stops: for a probability measure
`π`, the mixture is an e-variable for the law of the stopped history against `ν₀`. -/
theorem setLIntegral_stoppedHistMeasure_lintegral_prod_le {Φ : Type*} {mΦ : MeasurableSpace Φ}
    {π : Measure Φ} [SFinite π] {g : Φ → α → 𝓨 → ℝ≥0∞}
    (hg : Measurable fun p : Φ × α × 𝓨 ↦ g p.1 p.2.1 p.2.2)
    (hprob : ∀ᵐ φ ∂π, ∀ a, IsProbabilityMeasure ((ν₀ a).withDensity (g φ a)))
    {S : Set (Σ n : ℕ, Hist Unit α 𝓨 n)} (hS : MeasurableSet S) :
    ∫⁻ x in S, ∫⁻ φ, ∏ t, g φ (x.2 t).action (x.2 t).feedback ∂π
      ∂stoppedHistMeasure alg (Environment.bandit ν₀) S ≤ π Set.univ := by
  have hseq₀ := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν₀)
  have hgφ (φ : Φ) : Measurable (Function.uncurry (g φ)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  -- the product of the densities is jointly measurable in the history and the parameter
  have hG (n : ℕ) : Measurable fun p : Hist Unit α 𝓨 n × Φ ↦
      ∏ t, g p.2 (p.1 t).action (p.1 t).feedback :=
    measurable_prod_round_param hg n
  have hF : Measurable fun x : Σ n : ℕ, Hist Unit α 𝓨 n ↦
      ∫⁻ φ, ∏ t, g φ (x.2 t).action (x.2 t).feedback ∂π :=
    measurable_sigma fun n ↦ (hG n).lintegral_prod_right'
  -- for almost every parameter, the likelihood ratio has expectation at most `1`
  have h_one : ∀ᵐ φ ∂π, ∫⁻ x in S, ∏ t, g φ (x.2 t).action (x.2 t).feedback
      ∂stoppedHistMeasure alg (Environment.bandit ν₀) S ≤ 1 := by
    filter_upwards [hprob] with φ hφ
    have : IsMarkovKernel (ν₀.withDensity (g φ)) :=
      ⟨fun a ↦ by rw [Kernel.withDensity_apply _ (hgφ φ)]; exact hφ a⟩
    have h := setLIntegral_stoppedHistMeasure_bandit_eq (alg := alg) (ν := ν₀.withDensity (g φ))
      (hgφ φ) (fun a ↦ Kernel.withDensity_apply _ (hgφ φ) a) hS (f := 1) measurable_const
    simp only [Pi.one_apply, mul_one, lintegral_one, Measure.restrict_apply_univ] at h
    rw [← h]
    exact prob_le_one
  calc ∫⁻ x in S, ∫⁻ φ, ∏ t, g φ (x.2 t).action (x.2 t).feedback ∂π
        ∂stoppedHistMeasure alg (Environment.bandit ν₀) S
  _ = ∫⁻ φ, ∫⁻ x in S, ∏ t, g φ (x.2 t).action (x.2 t).feedback
        ∂stoppedHistMeasure alg (Environment.bandit ν₀) S ∂π := by
      -- decompose along the stopping times, where the swap of the integrals is Tonelli's theorem
      rw [hseq₀.setLIntegral_stoppedHistMeasure_eq_tsum hS hF]
      have h_eq (φ : Φ) := hseq₀.setLIntegral_stoppedHistMeasure_eq_tsum hS
        (f := fun x ↦ ∏ t, g φ (x.2 t).action (x.2 t).feedback)
        (measurable_sigma fun n ↦ measurable_prod_round (hgφ φ) n)
      simp_rw [h_eq]
      rw [lintegral_tsum fun n ↦ (Measurable.lintegral_prod_right'
        (f := fun p : Φ × Hist Unit α 𝓨 n ↦ ∏ t, g p.1 (p.2 t).action (p.2 t).feedback)
        ((hG n).comp measurable_swap)).aemeasurable]
      exact tsum_congr fun n ↦ lintegral_lintegral_swap (hG n).aemeasurable
  _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono_ae h_one
  _ = π Set.univ := lintegral_one

/-- **Products along the history at a stopping time.** For each arm `a`, let `g a ≥ 0` be a
function of the observations with mean at most `1` under the law `ν₀ a`. Run the algorithm `alg`
against `ν₀` until the stopping rule `S` stops. Then the product `∏_{t < τ} g(a_t, y_t)` over the
rounds of the stopped history has expectation at most `1` on the event that the rule stops. -/
theorem setLIntegral_stoppedHistMeasure_prod_le_one {g : α → 𝓨 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hg1 : ∀ a, ∫⁻ y, g a y ∂(ν₀ a) ≤ 1)
    {S : Set (Σ n : ℕ, Hist Unit α 𝓨 n)} (hS : MeasurableSet S) :
    ∫⁻ x in S, ∏ t, g (x.2 t).action (x.2 t).feedback
      ∂stoppedHistMeasure alg (Environment.bandit ν₀) S ≤ 1 := by
  -- increased by a constant, `g a` is the density of a probability measure
  set G : α → 𝓨 → ℝ≥0∞ := fun a y ↦ g a y + (1 - ∫⁻ y, g a y ∂(ν₀ a))
  have hGm : Measurable (Function.uncurry G) :=
    hg.add ((measurable_const.sub hg.lintegral_kernel_prod_right).comp measurable_fst)
  have hG1 (a : α) : IsProbabilityMeasure ((ν₀ a).withDensity (G a)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ .univ, setLIntegral_univ, lintegral_add_right _ measurable_const]
    simp [add_tsub_cancel_of_le (hg1 a)]
  calc ∫⁻ x in S, ∏ t, g (x.2 t).action (x.2 t).feedback
        ∂stoppedHistMeasure alg (Environment.bandit ν₀) S
  _ ≤ ∫⁻ x in S, ∫⁻ _, ∏ t, G (x.2 t).action (x.2 t).feedback ∂(Measure.dirac ())
        ∂stoppedHistMeasure alg (Environment.bandit ν₀) S := by
      simp only [lintegral_dirac]
      gcongr
      exact le_self_add
  _ ≤ Measure.dirac () Set.univ := setLIntegral_stoppedHistMeasure_lintegral_prod_le
      (hGm.comp measurable_snd) (ae_of_all _ fun _ ↦ hG1) hS
  _ = 1 := measure_univ

/-- **Fatou's lemma for stochastic bandits.** Run the algorithm `alg` until the stopping rule `S`
stops, against the stochastic bandits `κ i`, where the arm law `κ i a` has the density `G i a` with
respect to `ν₀ a`, and against the bandit `ν` with densities `g a`. Suppose that for every arm `a`
and every observation `y`, `g a y` is at most the lower limit of `G i a y` along a countably
generated filter `l`. Then, for every measurable function `f ≥ 0` of the stopped history,
`E_ν[f(H_τ); τ < ∞] ≤ liminf_i E_{κ i}[f(H_τ); τ < ∞]`. So an upper bound on a probability under the
bandits `κ i` holds in the limit. -/
theorem setLIntegral_stoppedHistMeasure_bandit_le_liminf {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {κ : ι → Kernel α 𝓨} [∀ i, IsMarkovKernel (κ i)]
    {g : α → 𝓨 → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hν : ∀ a, ν a = (ν₀ a).withDensity (g a)) {G : ι → α → 𝓨 → ℝ≥0∞}
    (hG : ∀ i, Measurable (Function.uncurry (G i)))
    (hκ : ∀ i a, κ i a = (ν₀ a).withDensity (G i a))
    (hle : ∀ a y, g a y ≤ liminf (fun i ↦ G i a y) l)
    {S : Set (Σ n : ℕ, Hist Unit α 𝓨 n)} (hS : MeasurableSet S)
    {f : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in S, f x ∂stoppedHistMeasure alg (Environment.bandit ν) S ≤
      liminf (fun i ↦ ∫⁻ x in S, f x ∂stoppedHistMeasure alg (Environment.bandit (κ i)) S)
        l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  simp_rw [setLIntegral_stoppedHistMeasure_bandit_eq (alg := alg) hg hν hS hf,
    setLIntegral_stoppedHistMeasure_bandit_eq (alg := alg) (hG _) (hκ _) hS hf]
  refine (lintegral_mono fun x ↦ ?_).trans (lintegral_liminf_le fun i ↦
    (measurable_sigma fun n ↦ measurable_prod_round (hG i) n).mul hf)
  calc (∏ t, g (x.2 t).action (x.2 t).feedback) * f x
  _ ≤ liminf (fun i ↦ ∏ t, G i (x.2 t).action (x.2 t).feedback) l * liminf (fun _ ↦ f x) l := by
      rw [liminf_const]
      gcongr
      exact (Finset.prod_le_prod fun t _ ↦ hle _ _).trans (ENNReal.le_liminf_finsetProd _ _ _)
  _ ≤ liminf (fun i ↦ (∏ t, G i (x.2 t).action (x.2 t).feedback) * f x) l := ENNReal.le_liminf_mul

/-- **Change of measure with second moments** at a stopping time. Run the algorithm `alg` until the
stopping rule `S` stops, against the stochastic bandits `ν` and `ν₀`, where every arm law `ν a` has
the density `g a` with respect to `ν₀ a`, with `∫ g a dν a ≤ D a`. For every measurable function
`f ≥ 0` of the stopped history,
`E_ν[f(H_τ); τ < ∞] ^ 2 ≤ E_{ν₀}[∏_{t < τ} D(a_t) f(H_τ) ^ 2; τ < ∞]`. If the bandits differ at one
arm `c` only, one can take `D a = 1` for the other arms, and the product is `D c` to the power of
the number of pulls of `c`. -/
theorem sq_setLIntegral_stoppedHistMeasure_bandit_le {g : α → 𝓨 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hν : ∀ a, ν a = (ν₀ a).withDensity (g a))
    {D : α → ℝ≥0∞} (hD : ∀ a, ∫⁻ y, g a y ∂ν a ≤ D a)
    {S : Set (Σ n : ℕ, Hist Unit α 𝓨 n)} (hS : MeasurableSet S)
    {f : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in S, f x ∂stoppedHistMeasure alg (Environment.bandit ν) S) ^ 2 ≤
      ∫⁻ x in S, (∏ t, D (x.2 t).action) * f x ^ 2
        ∂stoppedHistMeasure alg (Environment.bandit ν₀) S := by
  have hD1 (a : α) : 1 ≤ ∫⁻ y, g a y ∂ν a := by
    rw [hν a]
    refine one_le_lintegral_withDensity_self hg.of_uncurry_left.aemeasurable ?_
    rw [← withDensity_apply_univ, ← hν a, measure_univ]
  -- it is enough to prove the bound for the weights `E a = ∫ g a dν a ≥ 1`
  set E : α → ℝ≥0∞ := fun a ↦ ∫⁻ y, g a y ∂ν a
  have hE0 (a : α) : E a ≠ 0 := (zero_lt_one.trans_le (hD1 a)).ne'
  have hEm : Measurable E := hg.lintegral_kernel_prod_right
  set P := (stoppedHistMeasure alg (Environment.bandit ν₀) S).restrict S
  set L : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞ := fun x ↦ ∏ t, g (x.2 t).action (x.2 t).feedback
  set W : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞ := fun x ↦ ∏ t, E (x.2 t).action
  have hLm : Measurable L := measurable_sigma fun n ↦ measurable_prod_round hg n
  have hWm : Measurable W := measurable_sigma fun n ↦
    measurable_prod_round (g := fun a _ ↦ E a) (hEm.comp measurable_fst) n
  have hW0 (x : Σ n : ℕ, Hist Unit α 𝓨 n) : W x ≠ 0 := prod_ne_zero_iff.2 fun t _ ↦ hE0 _
  refine le_trans ?_ (lintegral_mono fun x ↦ mul_le_mul_left (prod_le_prod fun t _ ↦ hD _) _)
  by_cases htop : ∫⁻ x, W x * f x ^ 2 ∂P = ∞
  · exact le_top.trans_eq htop.symm
  -- under `ν`, the likelihood ratio divided by the weights has expectation at most `1`
  have hLW : ∫⁻ x, L x ^ 2 / W x ∂P ≤ 1 := by
    have hgE : Measurable (Function.uncurry fun a y ↦ g a y / E a) :=
      hg.div (hEm.comp measurable_fst)
    have hprod (x : Σ n : ℕ, Hist Unit α 𝓨 n) : L x ^ 2 / W x =
        L x * ∏ t, g (x.2 t).action (x.2 t).feedback / E (x.2 t).action := by
      rw [sq, mul_div_assoc, ENNReal.prod_div_distrib fun _ _ _ _ _ ↦ .inl (hE0 _)]
    simp_rw [hprod]
    rw [← setLIntegral_stoppedHistMeasure_bandit_eq hg hν hS
      (measurable_sigma fun n ↦ measurable_prod_round hgE n)]
    refine setLIntegral_stoppedHistMeasure_prod_le_one hgE (fun a ↦ ?_) hS
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hg.of_uncurry_left]
    exact ENNReal.mul_inv_le_one _
  rw [setLIntegral_stoppedHistMeasure_bandit_eq hg hν hS hf]
  exact (sq_lintegral_mul_le_lintegral_div_mul_lintegral_mul hLm.aemeasurable hf.aemeasurable
    hWm.aemeasurable (ae_of_all _ hW0) htop).trans (mul_le_of_le_one_left' hLW)

end Learning

namespace LMLExplore

variable {α 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨} {ν : Kernel α 𝓨}

/-- If the weighted sum of the log-likelihood ratios of the observations of a history against the
bandits `κ k` is at most `γ`, the mixture of the inverse likelihood ratios is at least `e^{-γ}`:
`1 ≤ e^γ ∑_k w_k / L_k(h)`. This is Jensen's inequality for the exponential, `e^{-∑ w_k log L_k} ≤
∑ w_k / L_k`, or the trivial bound when some `L_k(h)` of positive weight vanishes. -/
private lemma one_le_ofReal_exp_mul_sum_inv_histLikelihoodRatio {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} (hw0 : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1) (κ : ι → Kernel α 𝓨) {n : ℕ}
    {h : Hist Unit α 𝓨 n} {γ : ℝ}
    (hγ : ∑ t, ∑ k ∈ s, w k * llr (ν (h t).action) (κ k (h t).action) (h t).feedback ≤ γ) :
    1 ≤ ENNReal.ofReal (Real.exp γ) *
      ∑ k ∈ s, ENNReal.ofReal (w k) * (histLikelihoodRatio ν (κ k) n h)⁻¹ := by
  by_cases h0 : ∃ k ∈ s, 0 < w k ∧ histLikelihoodRatio ν (κ k) n h = 0
  · -- a likelihood ratio of positive weight vanishes: the mixture is infinite
    obtain ⟨k, hk, hwk, hL⟩ := h0
    have h_top : ∑ k ∈ s, ENNReal.ofReal (w k) * (histLikelihoodRatio ν (κ k) n h)⁻¹ = ∞ :=
      ENNReal.sum_eq_top.2 ⟨k, hk, by rw [hL, ENNReal.inv_zero,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hwk).ne']⟩
    rw [h_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos γ)).ne']
    exact le_top
  simp only [not_exists, not_and] at h0
  set ℓ : ι → ℝ := fun k ↦ (histLikelihoodRatio ν (κ k) n h).toReal with hℓ
  have hℓpos (k : ι) (hk : k ∈ s) (hwk : 0 < w k) : 0 < ℓ k :=
    ENNReal.toReal_pos (h0 k hk hwk) (histLikelihoodRatio_ne_top _ _ n h)
  have hwlog : ∑ k ∈ s, w k * Real.log (ℓ k) =
      ∑ t, ∑ k ∈ s, w k * llr (ν (h t).action) (κ k (h t).action) (h t).feedback := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases (hw0 k hk).eq_or_lt with hwk | hwk
    · simp [← hwk]
    · rw [log_toReal_histLikelihoodRatio (h0 k hk hwk), Finset.mul_sum]
  -- Jensen's inequality for the exponential
  have hJ : Real.exp (-γ) ≤ ∑ k ∈ s, w k * (ℓ k)⁻¹ := by
    calc Real.exp (-γ) ≤ Real.exp (∑ k ∈ s, w k • (-Real.log (ℓ k))) := by
          refine Real.exp_le_exp.2 ?_
          simp only [smul_eq_mul, mul_neg, Finset.sum_neg_distrib, hwlog, neg_le_neg_iff, hγ]
    _ ≤ ∑ k ∈ s, w k • Real.exp (-Real.log (ℓ k)) :=
          convexOn_exp.map_sum_le hw0 hw1 fun _ _ ↦ Set.mem_univ _
    _ = ∑ k ∈ s, w k * (ℓ k)⁻¹ := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rcases (hw0 k hk).eq_or_lt with hwk | hwk
          · simp [← hwk]
          · rw [smul_eq_mul, Real.exp_neg, Real.exp_log (hℓpos k hk hwk)]
  have hsum : ∑ k ∈ s, ENNReal.ofReal (w k) * (histLikelihoodRatio ν (κ k) n h)⁻¹ =
      ENNReal.ofReal (∑ k ∈ s, w k * (ℓ k)⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk ↦ mul_nonneg (hw0 k hk)
      (inv_nonneg.2 ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases (hw0 k hk).eq_or_lt with hwk | hwk
    · simp [← hwk]
    · rw [ENNReal.ofReal_mul (hw0 k hk), ENNReal.ofReal_inv_of_pos (hℓpos k hk hwk)]
      simp only [hℓ, ENNReal.ofReal_toReal (histLikelihoodRatio_ne_top _ _ n h)]
  rw [hsum, ← ENNReal.ofReal_mul (Real.exp_pos γ).le, ENNReal.one_le_ofReal]
  calc (1 : ℝ) = Real.exp γ * Real.exp (-γ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  _ ≤ _ := mul_le_mul_of_nonneg_left hJ (Real.exp_pos γ).le

end LMLExplore

namespace Learning

open LMLExplore

variable {α 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  [Countable α] [MeasurableSingletonClass α] {ν : Kernel α 𝓨} [IsMarkovKernel ν]
  {alg : Algorithm Unit α 𝓨}

/-- **Change of measure towards a mixture of bandits** [DK19, Lemma 19]. Run the algorithm `alg`
until the stopping rule `S` stops, against the stochastic bandit `ν` and against the bandits
`κ k`, `k ∈ s`, with `ν a ≪ κ k a` for every arm, and let `w` be weights on `s`. For every
measurable `φ ≥ 0` of the stopped history and every `γ`,
`E_ν[φ; τ < ∞] ≤ e^γ ∑_k w_k E_{κ k}[φ; τ < ∞] + E_ν[φ; τ < ∞, γ < Λ_τ]`, where
`Λ_τ = ∑_{t < τ} ∑_k w_k log (dν(a_t) / dκ_k(a_t))(y_t)` is the weighted log-likelihood ratio of
the stopped history. If `φ` is the indicator of an event of probability at most `δ` under every
`κ k`, the event has probability at most `e^γ δ + P_ν(γ < Λ_τ)` under `ν`. -/
theorem setLIntegral_stoppedHistMeasure_bandit_le {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw0 : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1) (κ : ι → Kernel α 𝓨)
    [∀ k, IsMarkovKernel (κ k)] (hac : ∀ k ∈ s, ∀ a, ν a ≪ κ k a)
    {S : Set (Σ n : ℕ, Hist Unit α 𝓨 n)} (hS : MeasurableSet S)
    {φ : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ≥0∞} (hφ : Measurable φ) (γ : ℝ) :
    ∫⁻ x in S, φ x ∂stoppedHistMeasure alg (Environment.bandit ν) S ≤
      ENNReal.ofReal (Real.exp γ) * ∑ k ∈ s, ENNReal.ofReal (w k) *
          ∫⁻ x in S, φ x ∂stoppedHistMeasure alg (Environment.bandit (κ k)) S +
        ∫⁻ x in S ∩ {x | γ < ∑ t, ∑ k ∈ s,
          w k * llr (ν (x.2 t).action) (κ k (x.2 t).action) (x.2 t).feedback},
          φ x ∂stoppedHistMeasure alg (Environment.bandit ν) S := by
  set Λ : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ := fun x ↦ ∑ t, ∑ k ∈ s,
    w k * llr (ν (x.2 t).action) (κ k (x.2 t).action) (x.2 t).feedback with hΛ
  set G := {x : Σ n : ℕ, Hist Unit α 𝓨 n | γ < Λ x} with hG
  have hΛm : Measurable Λ := measurable_sigma_sum_round
    (g := fun a y ↦ ∑ k ∈ s, w k * llr (ν a) (κ k a) y) (measurable_sum_mul_llr ν κ s w)
  have hGm : MeasurableSet G := measurableSet_lt measurable_const hΛm
  have hL (k : ι) : Measurable fun x : Σ n : ℕ, Hist Unit α 𝓨 n ↦
      (histLikelihoodRatio ν (κ k) x.1 x.2)⁻¹ * φ x :=
    (measurable_sigma (f := fun x : Σ n : ℕ, Hist Unit α 𝓨 n ↦
      (histLikelihoodRatio ν (κ k) x.1 x.2)⁻¹) fun n ↦
        (measurable_histLikelihoodRatio ν (κ k) n).inv).mul hφ
  -- off `G`, `φ ≤ e^γ ∑_k w_k φ / L_k`
  have h_pt (x : Σ n : ℕ, Hist Unit α 𝓨 n) : φ x ≤ ENNReal.ofReal (Real.exp γ) *
      ∑ k ∈ s, ENNReal.ofReal (w k) * ((histLikelihoodRatio ν (κ k) x.1 x.2)⁻¹ * φ x) +
        G.indicator φ x := by
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      exact le_add_self
    · rw [Set.indicator_of_notMem hx, add_zero]
      simp_rw [← mul_assoc, ← Finset.sum_mul, ← mul_assoc]
      exact le_mul_of_one_le_left' (one_le_ofReal_exp_mul_sum_inv_histLikelihoodRatio hw0 hw1 κ
        (not_lt.1 hx))
  -- under `ν`, `φ / L_k` integrates to at most the integral of `φ` under `κ k`
  have h_k (k : ι) (hk : k ∈ s) :
      ∫⁻ x in S, (histLikelihoodRatio ν (κ k) x.1 x.2)⁻¹ * φ x
          ∂stoppedHistMeasure alg (Environment.bandit ν) S ≤
        ∫⁻ x in S, φ x ∂stoppedHistMeasure alg (Environment.bandit (κ k)) S := by
    rw [setLIntegral_stoppedHistMeasure_bandit_eq (g := fun a y ↦ armLikelihoodRatio ν (κ k) (a, y))
      (measurable_armLikelihoodRatio ν (κ k))
      (fun a ↦ (withDensity_armLikelihoodRatio ν (κ k) (hac k hk a)).symm) hS (hL k)]
    refine setLIntegral_mono hφ fun x _ ↦ ?_
    rw [← histLikelihoodRatio_def, ← mul_assoc]
    exact mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)
  calc ∫⁻ x in S, φ x ∂stoppedHistMeasure alg (Environment.bandit ν) S
  _ ≤ ∫⁻ x in S, (ENNReal.ofReal (Real.exp γ) *
        ∑ k ∈ s, ENNReal.ofReal (w k) * ((histLikelihoodRatio ν (κ k) x.1 x.2)⁻¹ * φ x) +
          G.indicator φ x) ∂stoppedHistMeasure alg (Environment.bandit ν) S :=
      lintegral_mono h_pt
  _ = ENNReal.ofReal (Real.exp γ) * ∑ k ∈ s, ENNReal.ofReal (w k) *
        ∫⁻ x in S, (histLikelihoodRatio ν (κ k) x.1 x.2)⁻¹ * φ x
          ∂stoppedHistMeasure alg (Environment.bandit ν) S +
        ∫⁻ x in S ∩ G, φ x ∂stoppedHistMeasure alg (Environment.bandit ν) S := by
      have hm_sum : Measurable fun x ↦ ∑ k ∈ s, ENNReal.ofReal (w k) *
          ((histLikelihoodRatio ν (κ k) x.1 x.2)⁻¹ * φ x) :=
        Finset.measurable_sum _ fun k _ ↦ (hL k).const_mul _
      rw [lintegral_add_right _ (hφ.indicator hGm), lintegral_const_mul _ hm_sum,
        lintegral_finsetSum _ fun k _ ↦ (hL k).const_mul _, lintegral_indicator hGm,
        Measure.restrict_restrict hGm, Set.inter_comm]
      simp_rw [lintegral_const_mul _ (hL _)]
  _ ≤ _ := add_le_add_left (mul_le_mul_right
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_right (h_k k hk) _) _) _

end Learning
