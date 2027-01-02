/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ConditionalProbability
public import LMLExplore.Probability.Martingale.CondEVariable
public import LMLExplore.Probability.Moments.SubGaussian.Conditional
public import LMLExplore.Probability.Process.BernsteinIncrements
public import LMLExplore.SequentialLearning.Algorithm
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.Probability.Martingale.Hoeffding
import LMLExplore.Probability.Martingale.LikelihoodRatio.Predictor
import LMLExplore.Probability.Martingale.SubGaussian
import LMLExplore.SequentialLearning.Means

/-!
# Feedbacks of a stochastic bandit along a run

This file studies the feedbacks of a run of an algorithm against a stochastic bandit
`Environment.bandit ν`, given the past and the action of their round.

**Blocks of rounds with predetermined actions.** Consider an event `F` known when the action of
round `n` is chosen (an event of `h.filtrationAction n`). Suppose that on `F` the actions of the
rounds `n, n + 1, …, n + L - 1` are almost surely the predetermined arms `a 0, …, a (L - 1)`.
Then, conditionally on `F`, the feedbacks of these `L` rounds are independent, the feedback of
round `n + j` having law `ν (a j)`. In the same way, weighted by a nonnegative function `Z` known
at the start of the block, with the actions of the block predetermined where `Z ≠ 0`, the
feedbacks of the block have the product law `⊗_j ν (a j)`:
`∫ Z G(Y_n, …, Y_{n+L-1}) = ∫ Z * ∫ G d(⊗_j ν (a j))`. The actions may depend on the feedbacks of
the block: only their values on `F` are fixed. For `L = 1` this is LML's
`Learning.IsAlgEnvSeq.hasLaw_feedback_cond_bandit`, the law of the feedback of one round given the
past and the action of that round.

This is how the observations of an algorithm that commits to a sequence of arms in advance, such as
a phase of a phased-elimination algorithm, are analyzed: given the information at the start of the
block, the block is a sample from the product of the laws of its arms.

**Conditional means.** Given the past and the action `A k` of round `k`, the feedback has
conditional law `ν (A k)`, and a function `g (A k, Y k)` of the action and the feedback, integrable
or with values in `[0, ∞]`, has conditional mean `∫ y, g (A k, y) ∂(ν (A k))`. If these means are
`0` for all the arms, then the sums of the `g (A k, Y k)` are a martingale.

**Concentration around the conditional means.** For bounded functions `g k (A k, Y k)`, the
deviations from their conditional means are martingale differences, and the Azuma–Hoeffding
inequality bounds their sum. This compares a quantity realized along the run with its version
averaged over the feedbacks given the actions, such as a regret at the realized feedbacks with a
pseudo-regret.

**Maximal inequalities after a given round, on an event of the past.** Let `f a` be a function of
the feedback of the arm `a`, and `F` an event known when the action of round `u` is chosen. Along a
run of any algorithm, the sums `∑ k < n, f (A (u + k)) (Y (u + k))` over the rounds that follow `u`
satisfy three maximal inequalities on `F`: one at all times if `exp (f a)` has mean at most `1`
under `ν a` for every arm `a`, one up to a number `N` of rounds if every `f a` is sub-Gaussian under
`ν a`, and one up to `N` rounds, for the absolute values of the sums, if every `f a` is
sub-exponential with the same parameters `(V, b)` under `ν a`. The last one is stated as Bernstein
tails of the increments of the sums (`LMLExplore.HasBernsteinIncrements`). The bounds are
proportional to `P(F)`. As `F` is arbitrary, they bound the conditional probability given the past,
and they can be summed over the values `u` of a stopping time. This controls the noise of a run
between two times in the second-order analysis of identification [EVR26, Note 67]. The weighted
noise `w (A k) (Y k - m (A k))` of real feedbacks with means `m a` is the case
`f a y = w a * (y - m a)`.

## Main statements

* `Learning.IsAlgEnvSeq.measure_inter_forall_feedback_mem_bandit`:
  `P(F ∩ {∀ j < L, Y_{n+j} ∈ B j}) = P(F) ∏_{j < L} ν (a j) (B j)`.
* `Learning.IsAlgEnvSeq.hasLaw_pi_feedback_cond_bandit`: the vector `(Y_{n+j})_{j < L}` has law the
  product measure `Measure.pi fun j ↦ ν (a j)` under `P[|F]`.
* `Learning.IsAlgEnvSeq.lintegral_mul_comp_feedback_bandit`: for `Z ≥ 0` known when the action of
  round `n` is chosen, with the actions of the block predetermined where `Z ≠ 0`,
  `∫ Z G(Y_n, …, Y_{n+L-1}) = ∫ Z * ∫ G d(⊗_j ν (a j))`.
* `Learning.IsAlgEnvSeq.hasCondLaw_feedback_bandit`: given the past and the action of round `n`,
  the feedback of round `n` has conditional law `ν (A n)`.
* `Learning.IsAlgEnvSeq.condExp_comp_action_feedback_bandit`: the conditional expectation of
  `g (A n, Y n)`, with values in a Banach space, given the past and the action of round `n` is
  `∫ y, g (A n, y) ∂(ν (A n))`. On an event `F` known when the action of round `n` is chosen, only
  `𝟙_F g (A n, Y n)` has to be integrable:
  `Learning.IsAlgEnvSeq.condExp_indicator_comp_action_feedback_bandit`.
* `Learning.IsAlgEnvSeq.condExp_comp_feedback_bandit`: for a function `F ω y` whose dependence on
  `ω` is known when the action of round `n` is chosen, the conditional expectation of `F ω (Y n ω)`
  given the past and the action of round `n` is `∫ y, F ω y ∂(ν (A n ω))`.
* `Learning.IsAlgEnvSeq.condLExp_comp_action_feedback_bandit`: for `g ≥ 0`, without integrability,
  the conditional expectation of `g (A n, Y n)` is `∫⁻ y, g (A n, y) ∂(ν (A n))`.
* `Learning.IsAlgEnvSeq.lintegral_comp_action_feedback_bandit`: for `g ≥ 0`, the expectation of
  `g (A n, Y n)` is that of `∫⁻ y, g (A n, y) ∂(ν (A n))`.
* `Learning.IsAlgEnvSeq.integrable_comp_action_feedback_bandit`: for finitely many arms,
  `g (A n, Y n)` is integrable if `g (a, ·)` is integrable under `ν a` for every arm `a`.
* `Learning.IsAlgEnvSeq.martingale_sum_comp_action_feedback_bandit`: for finitely many arms, if
  moreover `g (a, ·)` has mean `0` under `ν a` for every `a`, then the sums
  `∑ k < n, g (A k, Y k)`, with values in a Banach space, are a martingale.
* `Learning.IsAlgEnvSeq.measureReal_le_abs_sum_integral_sub_le_bandit`: for `g k` with values in
  `[a k, b k]`, the Azuma–Hoeffding bound
  `P(ε ≤ |∑ k < n, (∫ y, g k (A k, y) ∂(ν (A k)) - g k (A k, Y k))|)
    ≤ 2 exp (-2 ε ^ 2 / ∑ k < n, (b k - a k) ^ 2)`.
* `Learning.IsAlgEnvSeq.le_measureReal_abs_sum_integral_sub_le_bandit`: its `1 - δ` form, with
  probability at least `1 - δ` the sum of the deviations is at most
  `√(∑ k < n, (b k - a k) ^ 2 * log (2 / δ) / 2)` in absolute value.
* `Learning.IsAlgEnvSeq.isCondEVar_comp_action_feedback_bandit`: for `g ≥ 0` with
  `∫⁻ y, g (a, y) ∂(ν a) ≤ 1` for every arm `a`, `g (A n, Y n)` is a conditional e-variable given
  the past and the action of round `n`.
* `Learning.IsAlgEnvSeq.isCondSubPsi_comp_action_feedback_bandit`: if the moment generating function
  of `f a` under `ν a` is at most `exp ψ` on `Λ` for every arm `a`, then `f (A n) (Y n)` is
  conditionally sub-`ψ` on `Λ` given the past and the action of round `n`.
* `Learning.IsAlgEnvSeq.isCondSubgaussian_comp_action_feedback_bandit`: if `f a` is `c`-sub-Gaussian
  under `ν a` for every arm `a`, then `f (A n) (Y n)` is conditionally `c`-sub-Gaussian given the
  past and the action of round `n`.
* `Learning.IsAlgEnvSeq.measure_inter_exists_le_sum_le_bandit`: if `∫⁻ y, exp (f a y) ∂(ν a) ≤ 1`
  for every arm `a`, and `F` is known when the action of round `u` is chosen,
  `P(F ∩ {∃ n, x ≤ ∑ k < n, f (A (u + k)) (Y (u + k))}) ≤ exp (-x) P(F)`.
* `Learning.IsAlgEnvSeq.measure_inter_exists_le_sum_le_of_hasSubgaussianMGF_bandit`: if `f a` is
  `c`-sub-Gaussian under `ν a` for every arm `a`, for the same events `F` and `ε ≥ 0`,
  `P(F ∩ {∃ n ≤ N, ε ≤ ∑ k < n, f (A (u + k)) (Y (u + k))}) ≤ exp (-ε ^ 2 / (2 N c)) P(F)`.
* `Learning.IsAlgEnvSeq.hasBernsteinIncrements_sum_bandit`: if `f a` is sub-exponential with the
  parameters `(V, b)` under `ν a` for every arm `a`, then the increments of the sums
  `∑ k < n, f (A k) (Y k)` have Bernstein tails given the past, with the constants `2` and
  `1 / (2 max V b)`.

## Implementation notes

The first two maximal inequalities are adapted from
`EValuesResearch/ForLMLExplore/SequentialLearning/BanditNoise.lean` and
`EValuesResearch/ForLMLExplore/SequentialLearning/BanditMaximal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the sub-Gaussian one is stated for
weighted real feedbacks. The sub-exponential one is adapted from
`EValuesResearch/Results/SecondOrderIdentification/ExpFamilyNoise.lean` in the same repository, at
the same commit, where it is stated for the statistics of the arms. The three are special cases of
results for any filtration, `LMLExplore.measure_inter_exists_le_sum_le_of_isCondEVar`,
`LMLExplore.measure_inter_exists_le_sum_le_of_isCondSubgaussian` and
`LMLExplore.hasBernsteinIncrements_of_isCondSubPsi`, which also apply to functions that depend on
the past.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, inequality (E) in the proof of Lemma 5.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real

open scoped ENNReal NNReal

namespace Learning

open LMLExplore

variable {𝓐 𝓨 Ω : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable {alg : Algorithm Unit 𝓐 𝓨} {ν : Kernel 𝓐 𝓨} [IsMarkovKernel ν]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨}

/-- **Feedbacks of a block of rounds with predetermined actions.** Along a run against the
stochastic bandit `Environment.bandit ν`, let `F` be an event known when the action of round `n`
is chosen, on which the actions of the rounds `n + j`, `j < L`, are almost surely `a j`. Then the
probability that `F` holds and that the feedback of round `n + j` lies in `B j` for every `j < L`
is `P(F) ∏_{j < L} ν (a j) (B j)`. -/
theorem IsAlgEnvSeq.measure_inter_forall_feedback_mem_bandit [SFinite P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {n L : ℕ} {F : Set Ω}
    (hF : MeasurableSet[h.filtrationAction n] F) {a : Fin L → 𝓐}
    (ha : ∀ j : Fin L, ∀ᵐ ω ∂P, ω ∈ F → A (n + j) ω = a j) {B : Fin L → Set 𝓨}
    (hB : ∀ j, MeasurableSet (B j)) :
    P (F ∩ {ω | ∀ j, Y (n + j) ω ∈ B j}) = P F * ∏ j, ν (a j) (B j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    -- The event of the first `L` rounds of the block, known when the action of round `n + L` is
    -- chosen.
    set G := F ∩ {ω | ∀ j : Fin L, Y (n + j) ω ∈ B j.castSucc} with hG_def
    have hG : MeasurableSet[h.filtrationAction (n + L)] G := by
      refine (h.filtrationAction.mono (Nat.le_add_right n L) _ hF).inter ?_
      simp only [Set.ofPred_forall]
      exact .iInter fun j ↦ h.measurable_feedback_filtrationAction_of_lt (by omega) (hB _)
    have h_eq : F ∩ {ω | ∀ j, Y (n + j) ω ∈ B j} = G ∩ Y (n + L) ⁻¹' B (Fin.last L) := by
      ext ω
      simp only [Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last, hG_def, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Set.mem_preimage, and_assoc]
    have hY : Measurable (Y (n + L)) := h.measurable_feedback (n + L)
    -- On `G`, the feedback of round `n + L` has law `ν (a (Fin.last L))`.
    have h_last : P (G ∩ Y (n + L) ⁻¹' B (Fin.last L)) = P G * ν (a (Fin.last L)) (B (Fin.last L))
        := by
      calc P (G ∩ Y (n + L) ⁻¹' B (Fin.last L))
          = ∫⁻ ω in G, (B (Fin.last L)).indicator 1 (Y (n + L) ω) ∂P := by
            rw [Set.inter_comm, ← Measure.restrict_apply (hY (hB _)),
              ← lintegral_indicator_one (hY (hB _))]
            exact lintegral_congr fun ω ↦ Set.indicator_comp_right (g := 1) (Y (n + L))
        _ = ∫⁻ ω in G, ν (A (n + L) ω) (B (Fin.last L)) ∂P := by
            rw [h.setLIntegral_comp_feedback hG (measurable_one.indicator (hB _))]
            simp [Environment.feedbackKernel, feedback_bandit, lintegral_indicator_one (hB _)]
        _ = ∫⁻ _ in G, ν (a (Fin.last L)) (B (Fin.last L)) ∂P := by
            refine setLIntegral_congr_fun_ae (h.filtrationAction.le _ _ hG) ?_
            filter_upwards [ha (Fin.last L)] with ω hω hωG
            have hA := hω hωG.1
            rw [Fin.val_last] at hA
            rw [hA]
        _ = P G * ν (a (Fin.last L)) (B (Fin.last L)) := by rw [setLIntegral_const, mul_comm]
    rw [h_eq, h_last, ih (fun j ↦ ha j.castSucc) (fun j ↦ hB j.castSucc),
      Fin.prod_univ_castSucc, mul_assoc]

/-- **Feedbacks of a block of rounds with predetermined actions**, law form. Along a run against
the stochastic bandit `Environment.bandit ν`, let `F` be an event of positive probability, known
when the action of round `n` is chosen, on which the actions of the rounds `n + j`, `j < L`, are
almost surely `a j`. Then under `P` conditioned on `F`, the feedbacks of these rounds are
independent, the feedback of round `n + j` having law `ν (a j)`. -/
theorem IsAlgEnvSeq.hasLaw_pi_feedback_cond_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {n L : ℕ} {F : Set Ω}
    (hF : MeasurableSet[h.filtrationAction n] F) (hPF : P F ≠ 0) {a : Fin L → 𝓐}
    (ha : ∀ j : Fin L, ∀ᵐ ω ∂P, ω ∈ F → A (n + j) ω = a j) :
    HasLaw (fun ω (j : Fin L) ↦ Y (n + j) ω) (Measure.pi fun j ↦ ν (a j)) P[|F] :=
  hasLaw_pi_cond_of_measure_inter_forall_mem (Z := fun ω (j : Fin L) ↦ Y (n + j) ω)
    (Measurable.of_eval fun j ↦ h.measurable_feedback (n + j)) hPF (measure_ne_top P F)
    fun _ hB ↦ h.measure_inter_forall_feedback_mem_bandit hF ha hB

/-- **Functions of the feedbacks of a block of rounds with predetermined actions.** Along a run
against the stochastic bandit `Environment.bandit ν`, let `Z ≥ 0` be known when the action of
round `n` is chosen, such that wherever `Z ≠ 0` the actions of the rounds `n + j`, `j < L`, are
almost surely `a j`. Then for every measurable `G ≥ 0` of the feedbacks of these rounds,
`∫ Z G(Y_n, …, Y_{n+L-1}) = ∫ Z * ∫ G d(⊗_j ν (a j))`. -/
theorem IsAlgEnvSeq.lintegral_mul_comp_feedback_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {n L : ℕ} {Z : Ω → ℝ≥0∞}
    (hZ : Measurable[h.filtrationAction n] Z) {a : Fin L → 𝓐}
    (ha : ∀ j : Fin L, ∀ᵐ ω ∂P, Z ω ≠ 0 → A (n + j) ω = a j) {G : (Fin L → 𝓨) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, Z ω * G (fun j ↦ Y (n + j) ω) ∂P =
      (∫⁻ ω, Z ω ∂P) * ∫⁻ x, G x ∂(Measure.pi fun j ↦ ν (a j)) := by
  have hle := h.filtrationAction.le n
  have hGY : Measurable fun ω ↦ G (fun j : Fin L ↦ Y (n + j) ω) :=
    hG.comp (Measurable.of_eval fun j ↦ h.measurable_feedback (n + j))
  -- the indicator of an event on which the actions are predetermined
  have key {F : Set Ω} (hF : MeasurableSet[h.filtrationAction n] F)
      (hFa : ∀ j : Fin L, ∀ᵐ ω ∂P, ω ∈ F → A (n + j) ω = a j) :
      ∫⁻ ω in F, G (fun j ↦ Y (n + j) ω) ∂P =
        P F * ∫⁻ x, G x ∂(Measure.pi fun j ↦ ν (a j)) := by
    rcases eq_or_ne (P F) 0 with hF0 | hF0
    · rw [Measure.restrict_eq_zero.2 hF0, lintegral_zero_measure, hF0, zero_mul]
    rw [← (h.hasLaw_pi_feedback_cond_bandit hF hF0 hFa).lintegral_comp hG.aemeasurable,
      ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hF0 (measure_ne_top P F), one_mul]
  revert ha
  refine Measurable.ennreal_induction (mα := h.filtrationAction n) (motive := fun Z ↦
    (∀ j : Fin L, ∀ᵐ ω ∂P, Z ω ≠ 0 → A (n + j) ω = a j) →
      ∫⁻ ω, Z ω * G (fun j ↦ Y (n + j) ω) ∂P =
        (∫⁻ ω, Z ω ∂P) * ∫⁻ x, G x ∂(Measure.pi fun j ↦ ν (a j))) ?_ ?_ ?_ hZ
  · -- an indicator: the constant times `key`
    intro c F hF hFa
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [Set.indicator_zero, zero_mul, lintegral_zero]
    have hFa' (j : Fin L) : ∀ᵐ ω ∂P, ω ∈ F → A (n + j) ω = a j := by
      filter_upwards [hFa j] with ω hω hωF
      exact hω (by simpa [Set.indicator_of_mem hωF] using hc)
    have hind : (fun ω ↦ F.indicator (fun _ ↦ c) ω * G fun j ↦ Y (n + j) ω) =
        F.indicator fun ω ↦ c * G fun j ↦ Y (n + j) ω := by
      funext ω
      by_cases hω : ω ∈ F <;> simp [hω]
    rw [hind, lintegral_indicator (hle _ hF), lintegral_indicator_const (hle _ hF),
      lintegral_const_mul _ hGY, key hF hFa', mul_assoc]
  · -- a sum: both sides are additive
    intro f₁ f₂ _ hf₁ hf₂ h₁ h₂ hfa
    have hfa₁ (j : Fin L) : ∀ᵐ ω ∂P, f₁ ω ≠ 0 → A (n + j) ω = a j := by
      filter_upwards [hfa j] with ω hω h0 using hω (by simp [h0])
    have hfa₂ (j : Fin L) : ∀ᵐ ω ∂P, f₂ ω ≠ 0 → A (n + j) ω = a j := by
      filter_upwards [hfa j] with ω hω h0 using hω (by simp [h0])
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left (f := fun ω ↦ f₁ ω * G fun j ↦ Y (n + j) ω)
        ((hf₁.mono hle le_rfl).mul hGY), lintegral_add_left (hf₁.mono hle le_rfl), h₁ hfa₁,
      h₂ hfa₂, add_mul]
  · -- a monotone limit: monotone convergence on both sides
    intro f hf hmono hf' hfa
    have hfa' (k : ℕ) (j : Fin L) : ∀ᵐ ω ∂P, f k ω ≠ 0 → A (n + j) ω = a j := by
      filter_upwards [hfa j] with ω hω h0
      exact hω fun h0' ↦ h0 (le_antisymm ((le_iSup (fun k ↦ f k ω) k).trans h0'.le) zero_le)
    simp_rw [ENNReal.iSup_mul]
    rw [lintegral_iSup (f := fun k ω ↦ f k ω * G fun j ↦ Y (n + j) ω)
        (fun k ↦ ((hf k).mono hle le_rfl).mul hGY)
        fun k k' hkk' ω ↦ mul_le_mul_left (hmono hkk' ω) _,
      lintegral_iSup (fun k ↦ (hf k).mono hle le_rfl) hmono, ENNReal.iSup_mul]
    exact iSup_congr fun k ↦ hf' k (hfa' k)

/-! ### Conditional means given the past and the action of the round -/

/-- **Conditional law of the feedback of a stochastic bandit.** Along a run against the stochastic
bandit `Environment.bandit ν`, under a finite measure, the feedback of round `n` has conditional law
`ν (A n)` given the past and the action of round `n`. -/
lemma IsAlgEnvSeq.hasCondLaw_feedback_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ) :
    HasCondLaw (Y n) (fun ω ↦ ν (A n ω)) (h.filtrationAction n) P := by
  simpa only [Environment.feedbackKernel_bandit] using h.hasCondLaw_feedback n

/-- **Conditional mean of a function of the past, of the action and of the feedback.** Along a run
against the stochastic bandit `Environment.bandit ν`, under a finite measure, let `F ω y`, with
values in a Banach space, be a function of the past and the action of round `n` and of a feedback
`y`, jointly strongly measurable, such that `F ω (Y n ω)` is integrable. Then its conditional
expectation given the past and the action of round `n` is `∫ y, F ω y ∂(ν (A n ω))`. -/
theorem IsAlgEnvSeq.condExp_comp_feedback_bandit [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {n : ℕ} {F : Ω → 𝓨 → E}
    (hF : StronglyMeasurable[(h.filtrationAction n).prod m𝓨] (Function.uncurry F))
    (hint : Integrable (fun ω ↦ F ω (Y n ω)) P) :
    P[fun ω ↦ F ω (Y n ω) | h.filtrationAction n] =ᵐ[P] fun ω ↦ ∫ y, F ω y ∂(ν (A n ω)) := by
  have hle := h.filtrationAction.le n
  have hcd : HasCondDistrib (m𝓧 := h.filtrationAction n) (Y n) id
      (ν.comap (A n) (h.adapted_action_filtrationAction n)) P :=
    (hasCondDistrib_id_iff_hasCondLaw hle (h.measurable_feedback n).aemeasurable).2
      (h.hasCondLaw_feedback_bandit n)
  simpa only [Kernel.comap_apply] using hcd.condExp_id_comp_ae_eq_integral hle hF hint

/-- **Conditional mean of a function of the action and the feedback, on an event of the past.**
Along a run against the stochastic bandit `Environment.bandit ν`, under a finite measure, let `F` be
an event known when the action of round `n` is chosen, and let `g`, with values in a Banach space,
be strongly measurable, such that `𝟙_F g (A n, Y n)` is integrable. Then the conditional expectation
of `𝟙_F g (A n, Y n)` given the past and the action of round `n` is
`𝟙_F ∫ y, g (A n, y) ∂(ν (A n))`. -/
theorem IsAlgEnvSeq.condExp_indicator_comp_action_feedback_bandit [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {n : ℕ} {F : Set Ω}
    (hF : MeasurableSet[h.filtrationAction n] F) {g : 𝓐 × 𝓨 → E} (hg : StronglyMeasurable g)
    (hint : Integrable (F.indicator fun ω ↦ g (A n ω, Y n ω)) P) :
    P[F.indicator fun ω ↦ g (A n ω, Y n ω) | h.filtrationAction n] =ᵐ[P]
      F.indicator fun ω ↦ ∫ y, g (A n ω, y) ∂(ν (A n ω)) := by
  have hm : StronglyMeasurable[(h.filtrationAction n).prod m𝓨]
      (Function.uncurry fun ω y ↦ F.indicator (fun ω ↦ g (A n ω, y)) ω) :=
    (hg.comp_measurable (((h.adapted_action_filtrationAction n).comp measurable_fst).prodMk
      measurable_snd)).indicator (measurable_fst hF)
  refine (h.condExp_comp_feedback_bandit hm hint).trans (ae_of_all _ fun ω ↦ ?_)
  by_cases hω : ω ∈ F <;> simp [hω]

/-- **Conditional mean of a function of the action and the feedback.** Along a run against the
stochastic bandit `Environment.bandit ν`, under a finite measure, let `g`, with values in a Banach
space, be strongly measurable, such that `g (A n, Y n)` is integrable. Given the past and the action
of round `n`, the function `g (A n, Y n)` of the action and the feedback of round `n` has
conditional expectation `∫ y, g (A n, y) ∂(ν (A n))`. -/
theorem IsAlgEnvSeq.condExp_comp_action_feedback_bandit [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ) {g : 𝓐 × 𝓨 → E}
    (hg : StronglyMeasurable g) (hint : Integrable (fun ω ↦ g (A n ω, Y n ω)) P) :
    P[fun ω ↦ g (A n ω, Y n ω) | h.filtrationAction n] =ᵐ[P]
      fun ω ↦ ∫ y, g (A n ω, y) ∂(ν (A n ω)) := by
  simpa only [Set.indicator_univ] using
    h.condExp_indicator_comp_action_feedback_bandit (F := .univ) .univ hg (by simpa using hint)

/-- **Conditional mean of a nonnegative function of the action and the feedback.** Along a run
against the stochastic bandit `Environment.bandit ν`, under a finite measure, let `g`, with values
in `[0, ∞]`, be measurable. Given the past and the action of round `n`, the function `g (A n, Y n)`
of the action and the feedback of round `n` has conditional expectation
`∫⁻ y, g (A n, y) ∂(ν (A n))`, in the sense of `condLExp`. -/
theorem IsAlgEnvSeq.condLExp_comp_action_feedback_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ) {g : 𝓐 × 𝓨 → ℝ≥0∞}
    (hg : Measurable g) :
    P⁻[fun ω ↦ g (A n ω, Y n ω) | h.filtrationAction n] =ᵐ[P]
      fun ω ↦ ∫⁻ y, g (A n ω, y) ∂(ν (A n ω)) := by
  have hA := h.adapted_action_filtrationAction n
  refine (ae_eq_condLExp (h.filtrationAction.le n) P _
    ((hg.lintegral_kernel_prod_right' (κ := ν)).comp hA) fun s hs ↦ ?_).symm
  exact ((h.hasCondLaw_feedback_bandit n).setLIntegral_comp (g := fun ω y ↦ g (A n ω, y))
    (h.filtrationAction.le n) (hg.comp ((hA.comp measurable_fst).prodMk measurable_snd)) hs).symm

/-- **Mean of a nonnegative function of the action and the feedback.** Along a run against the
stochastic bandit `Environment.bandit ν`, under an s-finite measure, let `g`, with values in
`[0, ∞]`, be measurable. The expectation of the function `g (A n, Y n)` of the action and the
feedback of round `n` is the expectation of `∫⁻ y, g (A n, y) ∂(ν (A n))`. -/
theorem IsAlgEnvSeq.lintegral_comp_action_feedback_bandit [SFinite P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ) {g : 𝓐 × 𝓨 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g (A n ω, Y n ω) ∂P = ∫⁻ ω, ∫⁻ y, g (A n ω, y) ∂(ν (A n ω)) ∂P := by
  rw [(h.hasCondDistrib_feedback_bandit n).lintegral_comp hg.aemeasurable,
    Measure.lintegral_compProd hg, lintegral_map (hg.lintegral_kernel_prod_right' (κ := ν))
      (h.measurable_action n)]

/-- **Integrability of a function of the action and the feedback.** Along a run against the
stochastic bandit `Environment.bandit ν` with finitely many arms, under a finite measure, let `g` be
strongly measurable such that `g (a, ·)` is integrable under `ν a` for every arm `a`. Then
`g (A n, Y n)` is integrable. -/
theorem IsAlgEnvSeq.integrable_comp_action_feedback_bandit [Finite 𝓐] [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ)
    {g : 𝓐 × 𝓨 → E} (hg : StronglyMeasurable g)
    (hint : ∀ a, Integrable (fun y ↦ g (a, y)) (ν a)) :
    Integrable (fun ω ↦ g (A n ω, Y n ω)) P := by
  have := Fintype.ofFinite 𝓐
  refine ⟨(hg.comp_measurable
    ((h.measurable_action n).prodMk (h.measurable_feedback n))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, h.lintegral_comp_action_feedback_bandit n hg.eNorm]
  calc ∫⁻ ω, ∫⁻ y, ‖g (A n ω, y)‖ₑ ∂(ν (A n ω)) ∂P
  _ ≤ ∫⁻ _, ∑ a, ∫⁻ y, ‖g (a, y)‖ₑ ∂(ν a) ∂P := lintegral_mono fun ω ↦
    single_le_sum (f := fun a ↦ ∫⁻ y, ‖g (a, y)‖ₑ ∂(ν a)) (fun _ _ ↦ zero_le) (mem_univ (A n ω))
  _ < ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.sum_lt_top.2 fun a _ ↦ (hint a).2) (measure_lt_top P _)

/-- **The sums of centered functions of the action and the feedback are martingales.** Along a run
against the stochastic bandit `Environment.bandit ν` with finitely many arms, under a finite
measure, let `g`, with values in a Banach space, be strongly measurable such that `g (a, ·)` is
integrable with mean `0` under `ν a` for every arm `a`. Then the sums `∑ k < n, g (A k, Y k)` are a
martingale for the filtration of the past and the action of the current round. -/
theorem IsAlgEnvSeq.martingale_sum_comp_action_feedback_bandit [Finite 𝓐] [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {g : 𝓐 × 𝓨 → E} (hg : StronglyMeasurable g)
    (hint : ∀ a, Integrable (fun y ↦ g (a, y)) (ν a)) (hg0 : ∀ a, ∫ y, g (a, y) ∂(ν a) = 0) :
    Martingale (fun n ω ↦ ∑ k ∈ range n, g (A k ω, Y k ω)) h.filtrationAction P :=
  martingale_sum_range_of_condExp_eq_zero
    (fun n ↦ hg.comp_measurable
      (h.measurable_action_feedback_filtrationAction_of_lt n.lt_succ_self))
    (fun n ↦ h.integrable_comp_action_feedback_bandit n hg hint) fun n ↦
      (h.condExp_comp_action_feedback_bandit n hg
        (h.integrable_comp_action_feedback_bandit n hg hint)).trans
          (ae_of_all _ fun ω ↦ hg0 (A n ω))

/-! ### Concentration around the conditional means -/

/-- **Azuma–Hoeffding inequality for the feedbacks of a stochastic bandit.** Along a run against
`Environment.bandit ν`, let `g k` be measurable with values in `[a k, b k]`. Then for `ε ≥ 0`, the
sum of the deviations of `g k (A k, Y k)` from their conditional means
`∫ y, g k (A k, y) ∂(ν (A k))` satisfies
`P(ε ≤ |∑ k < n, (∫ y, g k (A k, y) ∂(ν (A k)) - g k (A k, Y k))|)
  ≤ 2 exp (-2 ε ^ 2 / ∑ k < n, (b k - a k) ^ 2)`. -/
theorem IsAlgEnvSeq.measureReal_le_abs_sum_integral_sub_le_bandit [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {g : ℕ → 𝓐 × 𝓨 → ℝ}
    (hg : ∀ k, Measurable (g k)) {a b : ℕ → ℝ} (hgab : ∀ k p, g k p ∈ Set.Icc (a k) (b k))
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤
        |∑ k ∈ range n, (∫ y, g k (A k ω, y) ∂(ν (A k ω)) - g k (A k ω, Y k ω))|} ≤
      2 * exp (-2 * ε ^ 2 / ∑ k ∈ range n, (b k - a k) ^ 2) := by
  -- `g k (A k, Y k)` is known after round `k`, that is when the action of round `k + 1` is chosen
  have hX : ∀ k, Measurable[h.filtrationAction (k + 1)] fun ω ↦ g k (A k ω, Y k ω) := fun k ↦
    (hg k).comp (h.measurable_action_feedback_filtrationAction_of_lt k.lt_succ_self)
  have hce : ∀ k, P[fun ω ↦ g k (A k ω, Y k ω) | h.filtrationAction k] =ᵐ[P]
      fun ω ↦ ∫ y, g k (A k ω, y) ∂(ν (A k ω)) := fun k ↦
    h.condExp_comp_action_feedback_bandit k (hg k).stronglyMeasurable
      (.of_mem_Icc (a k) (b k) ((hX k).mono (h.filtrationAction.le _) le_rfl).aemeasurable
        (.of_forall fun ω ↦ hgab k _))
  exact LMLExplore.measureReal_le_abs_sum_sub_le_of_condExp_ae_eq hX n
    (fun k _ ↦ .of_forall fun ω ↦ hgab k _) (fun k _ ↦ hce k) hε

/-- **Azuma–Hoeffding inequality for the feedbacks of a stochastic bandit, with probability
`1 - δ`.** Along a run against `Environment.bandit ν`, let `g k` be measurable with values in
`[a k, b k]`. Then for `δ > 0`, with probability at least `1 - δ`, the sum of the deviations of
`g k (A k, Y k)` from their conditional means `∫ y, g k (A k, y) ∂(ν (A k))` is at most
`√(∑ k < n, (b k - a k) ^ 2 * log (2 / δ) / 2)` in absolute value. -/
theorem IsAlgEnvSeq.le_measureReal_abs_sum_integral_sub_le_bandit [IsProbabilityMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {g : ℕ → 𝓐 × 𝓨 → ℝ}
    (hg : ∀ k, Measurable (g k)) {a b : ℕ → ℝ} (hgab : ∀ k p, g k p ∈ Set.Icc (a k) (b k))
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω |
      |∑ k ∈ range n, (∫ y, g k (A k ω, y) ∂(ν (A k ω)) - g k (A k ω, Y k ω))| ≤
        √((∑ k ∈ range n, (b k - a k) ^ 2) * log (2 / δ) / 2)} := by
  set D : Ω → ℝ := fun ω ↦ ∑ k ∈ range n, (∫ y, g k (A k ω, y) ∂(ν (A k ω)) - g k (A k ω, Y k ω))
  set S := ∑ k ∈ range n, (b k - a k) ^ 2
  set ε := √(S * log (2 / δ) / 2)
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.2 hδ1).trans measureReal_nonneg
  have hlog : 0 < log (2 / δ) := log_pos (by rw [lt_div_iff₀ hδ]; linarith)
  have hS : 0 ≤ S := sum_nonneg fun k _ ↦ sq_nonneg _
  -- either `|D| ≤ ε`, or `ε ≤ |D|`, which has probability at most `δ`
  have hu := measureReal_union_le (μ := P) {ω | |D ω| ≤ ε} {ω | ε ≤ |D ω|}
  rw [show {ω | |D ω| ≤ ε} ∪ {ω | ε ≤ |D ω|} = Set.univ from
    Set.eq_univ_of_forall fun ω ↦ le_total (|D ω|) ε, probReal_univ] at hu
  rcases hS.eq_or_lt with hS0 | hSpos
  · -- if every range is a point, then every `g k` is constant and every deviation is `0`
    have hba : ∀ k ∈ range n, b k = a k := fun k hk ↦ by
      have := (sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (b k - a k)).1 hS0.symm k hk
      linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this]
    have hga : ∀ k ∈ range n, ∀ p, g k p = a k := fun k hk p ↦
      le_antisymm ((hgab k p).2.trans_eq (hba k hk)) (hgab k p).1
    refine (sub_le_self _ hδ.le).trans_eq ?_
    rw [← probReal_univ (μ := P)]
    congr 1
    refine (Set.eq_univ_of_forall fun ω ↦ ?_).symm
    rw [Set.mem_ofPred_eq, sum_eq_zero fun k hk ↦ by simp [hga k hk], abs_zero]
    positivity
  -- at this level, the tail bound is exactly `δ`
  have hexp : 2 * exp (-2 * ε ^ 2 / S) = δ := by
    rw [sq_sqrt (by positivity),
      show -2 * (S * log (2 / δ) / 2) / S = -log (2 / δ) by field_simp,
      exp_neg, exp_log (by positivity)]
    field_simp
  have htail := h.measureReal_le_abs_sum_integral_sub_le_bandit hg hgab n (ε := ε) (by positivity)
  linarith

/-! ### Maximal inequalities after a given round, on an event of the past -/

/-- **Conditional e-variables of a bandit run.** Along a run against the stochastic bandit
`Environment.bandit ν`, let `g ≥ 0` be a measurable function of the action and the feedback with
`∫⁻ y, g (a, y) ∂(ν a) ≤ 1` for every arm `a`. Then `g (A n, Y n)` is a conditional e-variable given
the past and the action of round `n`. -/
theorem IsAlgEnvSeq.isCondEVar_comp_action_feedback_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ) {g : 𝓐 × 𝓨 → ℝ≥0∞}
    (hg : Measurable g) (hg1 : ∀ a, ∫⁻ y, g (a, y) ∂(ν a) ≤ 1) :
    IsCondEVar (fun ω ↦ g (A n ω, Y n ω)) (h.filtrationAction n) {P} :=
  (h.hasCondLaw_feedback_bandit n).isCondEVar_comp (r := fun ω y ↦ g (A n ω, y))
    (h.filtrationAction.le n) (h.measurable_feedback n)
    (hg.comp (((h.adapted_action_filtrationAction n).comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun ω ↦ hg1 (A n ω))

/-- **Functions of the action and the feedback of a bandit run are conditionally sub-`ψ`.** Along a
run against the stochastic bandit `Environment.bandit ν`, let `f` be a measurable function of the
action and the feedback such that the moment generating function of `f a` under `ν a` is at most
`exp ψ` on `Λ`, for every arm `a`. Then `f (A n) (Y n)` is conditionally sub-`ψ` on `Λ` given the
past and the action of round `n`. -/
theorem IsAlgEnvSeq.isCondSubPsi_comp_action_feedback_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ) {f : 𝓐 → 𝓨 → ℝ}
    (hf : Measurable (Function.uncurry f)) {ψ : ℝ → ℝ} {Λ : Set ℝ}
    (hfψ : ∀ a, HasMGFBound (f a) ψ Λ (ν a)) :
    IsCondSubPsi (h.filtrationAction n) (fun ω ↦ f (A n ω) (Y n ω)) ψ Λ P :=
  isCondSubPsi_iff.2 fun t ht ↦ h.isCondEVar_comp_action_feedback_bandit n
    ((hf.const_mul t).sub_const (ψ t)).exp.ennreal_ofReal fun a ↦
      (hasMGFBound_iff_lintegral_exp_mul_sub_le_one hf.of_uncurry_left.aemeasurable).1 (hfψ a) t ht

/-- **The noise of a bandit run is conditionally sub-Gaussian.** Along a run against the stochastic
bandit `Environment.bandit ν`, let `f` be a measurable function of the action and the feedback such
that `f a` is `c`-sub-Gaussian under `ν a` for every arm `a`. Then `f (A n) (Y n)` is conditionally
`c`-sub-Gaussian given the past and the action of round `n`. -/
theorem IsAlgEnvSeq.isCondSubgaussian_comp_action_feedback_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (n : ℕ) {f : 𝓐 → 𝓨 → ℝ}
    (hf : Measurable (Function.uncurry f)) {c : ℝ≥0} (hfc : ∀ a, HasSubgaussianMGF (f a) c (ν a)) :
    IsCondSubgaussian (h.filtrationAction n) (fun ω ↦ f (A n ω) (Y n ω)) c P :=
  isCondSubPsi_iff_isCondSubgaussian.1 <| h.isCondSubPsi_comp_action_feedback_bandit n hf
    fun a ↦ hasMGFBound_iff_hasSubgaussianMGF.2 (hfc a)

/-- **Ville's inequality given the past, along a bandit run.** Along a run of any algorithm against
the stochastic bandit `Environment.bandit ν`, let `f` be a measurable function of the action and
the feedback with `∫⁻ y, exp (f a y) ∂(ν a) ≤ 1` for every arm `a`. Then for every event `F` known
when the action of round `u` is chosen and every `x : ℝ`,
`P(F ∩ {∃ n, x ≤ ∑ k < n, f (A (u + k)) (Y (u + k))}) ≤ exp (-x) P(F)`. -/
theorem IsAlgEnvSeq.measure_inter_exists_le_sum_le_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {f : 𝓐 → 𝓨 → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hf1 : ∀ a, ∫⁻ y, ENNReal.ofReal (exp (f a y)) ∂(ν a) ≤ 1) {u : ℕ} {F : Set Ω}
    (hF : MeasurableSet[h.filtrationAction u] F) (x : ℝ) :
    P (F ∩ {ω | ∃ n, x ≤ ∑ k ∈ range n, f (A (u + k) ω) (Y (u + k) ω)}) ≤
      ENNReal.ofReal (exp (-x)) * P F :=
  measure_inter_exists_le_sum_le_of_isCondEVar (Z := fun n ω ↦ f (A n ω) (Y n ω))
    (fun n _ ↦ hf.comp (h.measurable_action_feedback_filtrationAction_of_lt n.lt_succ_self))
    (fun n _ ↦ h.isCondEVar_comp_action_feedback_bandit n hf.exp.ennreal_ofReal hf1) hF x

/-- **Maximal inequality for the sub-Gaussian noise of a bandit run, given the past.** Along a run
of any algorithm against the stochastic bandit `Environment.bandit ν`, let `f` be a measurable
function of the action and the feedback such that `f a` is `c`-sub-Gaussian under `ν a` for every
arm `a`. Then for every event `F` known when the action of round `u` is chosen, every `ε ≥ 0` and
every number `N` of rounds,
`P(F ∩ {∃ n ≤ N, ε ≤ ∑ k < n, f (A (u + k)) (Y (u + k))}) ≤ exp (-ε ^ 2 / (2 N c)) P(F)`. -/
theorem IsAlgEnvSeq.measure_inter_exists_le_sum_le_of_hasSubgaussianMGF_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {f : 𝓐 → 𝓨 → ℝ}
    (hf : Measurable (Function.uncurry f)) {c : ℝ≥0} (hfc : ∀ a, HasSubgaussianMGF (f a) c (ν a))
    {u : ℕ} {F : Set Ω} (hF : MeasurableSet[h.filtrationAction u] F) {ε : ℝ} (hε : 0 ≤ ε)
    (N : ℕ) :
    P (F ∩ {ω | ∃ n ≤ N, ε ≤ ∑ k ∈ range n, f (A (u + k) ω) (Y (u + k) ω)}) ≤
      ENNReal.ofReal (exp (-ε ^ 2 / (2 * N * c))) * P F :=
  measure_inter_exists_le_sum_le_of_isCondSubgaussian (Y := fun n ω ↦ f (A n ω) (Y n ω))
    (fun n _ ↦ hf.comp (h.measurable_action_feedback_filtrationAction_of_lt n.lt_succ_self))
    (fun n _ ↦ h.isCondSubgaussian_comp_action_feedback_bandit n hf hfc) hF hε N

/-- **The increments of the sub-exponential noise of a bandit run have Bernstein tails given the
past.** Along a run of any algorithm against the stochastic bandit `Environment.bandit ν`, let `f`
be a measurable function of the action and the feedback such that `f a` is sub-exponential with the
parameters `(V, b)` under `ν a` for every arm `a`. Then the increments of the process
`n ↦ ∑ k < n, f (A k) (Y k)` have Bernstein tails given the past and the action of the current round
(`HasBernsteinIncrements`), with the constants `2` and `1 / (2 max V b)`. -/
theorem IsAlgEnvSeq.hasBernsteinIncrements_sum_bandit [IsFiniteMeasure P]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {f : 𝓐 → 𝓨 → ℝ}
    (hf : Measurable (Function.uncurry f)) {V b : ℝ}
    (hfV : ∀ a, HasSubexponentialMGF (f a) V b (ν a)) :
    HasBernsteinIncrements h.filtrationAction (fun n ω ↦ ∑ k ∈ range n, f (A k ω) (Y k ω)) 2
      (2 * max V b)⁻¹ P := by
  refine hasBernsteinIncrements_of_isCondSubPsi (fun n ↦ ?_) fun n ↦ ?_ <;>
    simp only [sum_range_succ, add_sub_cancel_left]
  · exact hf.comp (h.measurable_action_feedback_filtrationAction_of_lt n.lt_succ_self)
  · exact h.isCondSubPsi_comp_action_feedback_bandit n hf fun a ↦
      hasMGFBound_iff_hasSubexponentialMGF.2 (hfV a)

end Learning
