/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FeedbackMartingale
public import LMLExplore.SequentialLearning.HistoryDensity
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Probability.Distributions.Gaussian.Real
import LMLExplore.InformationTheory.KullbackLeibler.Gaussian
import LMLExplore.LinearAlgebra.Matrix.DotProduct
import LMLExplore.Probability.HasCondDistrib
import LMLExplore.SequentialLearning.Algorithm
import LMLExplore.SequentialLearning.FeedbackMartingale

/-!
# The log-likelihood ratio of a run between two bandits

The log-likelihood ratio of the first `n` rounds of a run between two bandits `ν` and `κ` is the sum
of the log-likelihood ratios `llr (ν (A t)) (κ (A t)) (Y t)` of the observations `Y t` of the arms
`A t` played at the rounds `t < n`. The rule that chooses the arms does not appear, as it is the
same under the two bandits.

If the arms of the two bandits are Gaussian with the same variances, `ν a = 𝒩(μ a, v a)` and
`κ a = 𝒩(l a, v a)`, then this sum is a function of the numbers of pulls `N_a` of the arms and of
their noises `M_a = ∑_{t < n, A t = a} (Y t - μ a)`. Along a run against `ν`, almost surely and at
all times, it is `∑ a, (N_a (μ a - l a) ^ 2 / (2 v a) + (μ a - l a) / v a * M_a)`. The first term is
the sum over the rounds of the relative entropies between the laws of the arms played, and the
second one is a martingale. The function `Learning.gaussianLLR` of the vectors `N` and `M` in this
formula is defined for all real vectors.

## Main definitions

* `Learning.sumLLR ν κ A Y n`: the log-likelihood ratio of the first `n` rounds of the run `A, Y`
  between the bandits `ν` and `κ`.
* `Learning.gaussianLLR v μ l n M`: the value of this log-likelihood ratio for the bandits with arms
  `𝒩(μ a, v a)` and `𝒩(l a, v a)`, as a function of the numbers of pulls `n` and of the noises `M`.

## Main statements

* `Learning.sumLLR_eq_sum_history`: it is a function of the history of the first `n` rounds.
* `Learning.log_toReal_histLikelihoodRatio_history_eq_sumLLR`: it is the logarithm of the likelihood
  ratio `LMLExplore.histLikelihoodRatio` of this history, if that ratio is not zero.
* `Learning.IsAlgEnvSeq.adapted_sumLLR`: along a run, for countably many arms, it is adapted to the
  filtration `IsAlgEnvSeq.filtrationAction`.
* `Learning.measurable_sumLLR`: it is measurable, for countably many arms.
* `Learning.abs_gaussianLLR_sub_gaussianLLR_le`: two vectors of noises at distance at most `ρ` at
  every arm give values of `gaussianLLR` at distance at most `(∑ a, |(μ a - l a) / v a|) ρ`.
* `Learning.IsAlgEnvSeq.ae_forall_sumLLR_eq_of_gaussianReal`: for finitely many Gaussian arms with
  the same nonzero variances in the two bandits, along a run against the first one, `sumLLR` is
  `gaussianLLR` at the numbers of pulls and the noises of the run.

## Implementation notes

The log-likelihood ratio of Mathlib is defined with a Radon–Nikodym derivative, so that the Gaussian
formula holds almost surely. It holds for all the numbers of rounds `n` on one event of probability
one, hence also at every random time.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/Lemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms are Gaussian with variance one
and the log-likelihood ratio is defined by the formula. The function `gaussianLLR` is adapted from
`countLogLR` of `GaussianCounts.lean` in the same directory, at commit `d64e10e`, where the numbers
of pulls are deterministic.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 1.
-/

public section

open MeasureTheory ProbabilityTheory Finset

open scoped NNReal

namespace Learning

variable {α 𝓨 Ω : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨} {ν κ : Kernel α 𝓨}
  {A : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}

/-! ### Definition -/

/-- The **log-likelihood ratio of a run** between the bandits `ν` and `κ`: the sum over the rounds
`t < n` of the log-likelihood ratios `llr (ν (A t ω)) (κ (A t ω)) (Y t ω)` of the observations. -/
noncomputable def sumLLR (ν κ : Kernel α 𝓨) (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ range n, llr (ν (A t ω)) (κ (A t ω)) (Y t ω)

/-- The defining formula of `sumLLR`. -/
lemma sumLLR_def (ν κ : Kernel α 𝓨) (A : ℕ → Ω → α) (Y : ℕ → Ω → 𝓨) (n : ℕ) (ω : Ω) :
    sumLLR ν κ A Y n ω = ∑ t ∈ range n, llr (ν (A t ω)) (κ (A t ω)) (Y t ω) := (rfl)

/-- The log-likelihood ratio of zero rounds is `0`. -/
@[simp]
lemma sumLLR_zero : sumLLR ν κ A Y 0 = 0 := by
  ext ω
  simp [sumLLR_def]

/-- The log-likelihood ratio of `n + 1` rounds is that of the first `n` rounds plus that of the last
observation. -/
lemma sumLLR_add_one (n : ℕ) (ω : Ω) :
    sumLLR ν κ A Y (n + 1) ω = sumLLR ν κ A Y n ω + llr (ν (A n ω)) (κ (A n ω)) (Y n ω) := by
  simp only [sumLLR_def, sum_range_succ]

/-- The log-likelihood ratio of the first `n` rounds is a function of their history. -/
lemma sumLLR_eq_sum_history {𝓞 : Type*} (O : ℕ → Ω → 𝓞) (n : ℕ) (ω : Ω) :
    sumLLR ν κ A Y n ω = ∑ t, llr (ν (history O A Y n ω t).action)
      (κ (history O A Y n ω t).action) (history O A Y n ω t).feedback := by
  simp only [sumLLR_def, history_apply, Round.action_mk, Round.feedback_mk,
    ← Fin.sum_univ_eq_sum_range fun t ↦ llr (ν (A t ω)) (κ (A t ω)) (Y t ω)]

/-- If the likelihood ratio `histLikelihoodRatio` of the history of the first `n` rounds is not
zero, its logarithm is the log-likelihood ratio of these rounds. -/
lemma log_toReal_histLikelihoodRatio_history_eq_sumLLR {O : ℕ → Ω → Unit} {n : ℕ} {ω : Ω}
    (h0 : LMLExplore.histLikelihoodRatio ν κ n (history O A Y n ω) ≠ 0) :
    Real.log (LMLExplore.histLikelihoodRatio ν κ n (history O A Y n ω)).toReal =
      sumLLR ν κ A Y n ω := by
  rw [LMLExplore.log_toReal_histLikelihoodRatio h0, sumLLR_eq_sum_history O]

/-- The log-likelihood ratio of the first `n` rounds is measurable, for countably many arms, if the
actions and the observations of these rounds are. -/
@[fun_prop]
lemma measurable_sumLLR [Countable α] [MeasurableSingletonClass α] {mΩ : MeasurableSpace Ω} {n : ℕ}
    (hA : ∀ t < n, Measurable (A t)) (hY : ∀ t < n, Measurable (Y t)) :
    Measurable (sumLLR ν κ A Y n) := by
  have h : Measurable fun p : α × 𝓨 ↦ llr (ν p.1) (κ p.1) p.2 :=
    measurable_from_prod_countable_right fun a ↦ measurable_llr (ν a) (κ a)
  simp only [funext (sumLLR_def ν κ A Y n)]
  exact Finset.measurable_fun_sum _ fun t ht ↦
    h.comp ((hA t (mem_range.1 ht)).prodMk (hY t (mem_range.1 ht)))

/-- Along a run of an algorithm, for countably many arms, the log-likelihood ratios of the first
rounds are adapted to the filtration `h.filtrationAction`, which contains at time `n` the history of
the first `n` rounds. -/
lemma IsAlgEnvSeq.adapted_sumLLR [Countable α] [MeasurableSingletonClass α]
    {mΩ : MeasurableSpace Ω} {𝓞 : Type*} {m𝓞 : MeasurableSpace 𝓞} {O : ℕ → Ω → 𝓞}
    {alg : Algorithm 𝓞 α 𝓨} {env : Environment 𝓞 α 𝓨} {P : Measure Ω}
    (h : IsAlgEnvSeq O A Y alg env P) : Adapted h.filtrationAction (sumLLR ν κ A Y) := fun _ ↦
  measurable_sumLLR
    (fun _ ht ↦ (h.measurable_action_feedback_filtrationAction_of_lt ht).fst)
    (fun _ ht ↦ h.measurable_feedback_filtrationAction_of_lt ht)

/-! ### Gaussian arms -/

section GaussianLLR

variable {α : Type*} [Fintype α]

/-- The **log-likelihood ratio between two Gaussian bandits** with arms `𝒩(μ a, v a)` and
`𝒩(l a, v a)`, as a function of the numbers of pulls `n` and of the noises `M` of the arms:
`∑ a, (n a * ((μ a - l a) ^ 2 / (2 * v a)) + (μ a - l a) / v a * M a)`. If the variances are not
zero, for the numbers of pulls and the noises of a run against the first bandit, it is almost surely
the log-likelihood ratio `sumLLR` of the run, by `IsAlgEnvSeq.ae_forall_sumLLR_eq_of_gaussianReal`.
-/
noncomputable def gaussianLLR (v : α → ℝ≥0) (μ l n M : α → ℝ) : ℝ :=
  ∑ a, (n a * ((μ a - l a) ^ 2 / (2 * v a)) + (μ a - l a) / v a * M a)

/-- The defining formula of `gaussianLLR`. -/
lemma gaussianLLR_def (v : α → ℝ≥0) (μ l n M : α → ℝ) : gaussianLLR v μ l n M =
    ∑ a, (n a * ((μ a - l a) ^ 2 / (2 * v a)) + (μ a - l a) / v a * M a) := (rfl)

/-- Without noise, `gaussianLLR` is the sum of the `(μ a - l a) ^ 2 / (2 * v a)` with the weights
`n a`. For `v a ≠ 0`, these are the relative entropies between the laws of the arms. -/
@[simp]
lemma gaussianLLR_zero (v : α → ℝ≥0) (μ l n : α → ℝ) :
    gaussianLLR v μ l n 0 = ∑ a, n a * ((μ a - l a) ^ 2 / (2 * v a)) := by
  simp [gaussianLLR_def]

/-- `gaussianLLR` is a continuous function of the noises. -/
@[fun_prop]
lemma continuous_gaussianLLR (v : α → ℝ≥0) (μ l n : α → ℝ) : Continuous (gaussianLLR v μ l n) := by
  unfold gaussianLLR
  fun_prop

/-- If two vectors of noises `M` and `M'` satisfy `|M a - M' a| ≤ ρ` for every arm `a`, then the
values of `gaussianLLR` at `M` and at `M'`, for the same numbers of pulls, differ by at most
`(∑ a, |(μ a - l a) / v a|) * ρ`. -/
lemma abs_gaussianLLR_sub_gaussianLLR_le (v : α → ℝ≥0) (μ l n : α → ℝ) {M M' : α → ℝ} {ρ : ℝ}
    (h : ∀ a, |M a - M' a| ≤ ρ) :
    |gaussianLLR v μ l n M - gaussianLLR v μ l n M'| ≤ (∑ a, |(μ a - l a) / v a|) * ρ := by
  have h_eq : gaussianLLR v μ l n M - gaussianLLR v μ l n M' =
      (fun a ↦ (μ a - l a) / v a) ⬝ᵥ (M - M') := by
    simp only [gaussianLLR_def, dotProduct, Pi.sub_apply, mul_sub, ← sum_sub_distrib,
      add_sub_add_left_eq_sub]
  rw [h_eq]
  exact LMLExplore.abs_dotProduct_le_sum_abs_mul _ h

end GaussianLLR

/-- **The log-likelihood ratio of a run between two Gaussian bandits.** Consider finitely many arms,
with laws `𝒩(μ a, v a)` in the bandit `ν` and `𝒩(l a, v a)` in the bandit `κ`, with `v a ≠ 0`. Along
a run of any algorithm against `ν`, almost surely, for every number of rounds `n`, the
log-likelihood ratio of the first `n` rounds is
`∑ a, (N_a (μ a - l a) ^ 2 / (2 v a) + (μ a - l a) / v a * M_a)`, where `N_a` is the number of pulls
of `a` and `M_a` its noise: it is `gaussianLLR v μ l N M`. -/
theorem IsAlgEnvSeq.ae_forall_sumLLR_eq_of_gaussianReal [Fintype α] [DecidableEq α]
    [MeasurableSingletonClass α] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
    {alg : Algorithm Unit α ℝ} {ν κ : Kernel α ℝ} [IsMarkovKernel ν] {O : ℕ → Ω → Unit}
    {Y : ℕ → Ω → ℝ} (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) {v : α → ℝ≥0}
    (hv : ∀ a, v a ≠ 0) {μ l : α → ℝ} (hν : ∀ a, ν a = gaussianReal (μ a) (v a))
    (hκ : ∀ a, κ a = gaussianReal (l a) (v a)) :
    ∀ᵐ ω ∂P, ∀ n, sumLLR ν κ A Y n ω = gaussianLLR v μ l (fun a ↦ pullCount A a n ω)
      fun a ↦ noiseSum (Environment.bandit ν) O A Y a n ω := by
  -- the log-likelihood ratio of one observation, for almost all of them
  have h_llr (a : α) : ∀ᵐ y ∂(ν a), llr (ν a) (κ a) y =
      (μ a - l a) ^ 2 / (2 * v a) + (μ a - l a) / v a * (y - μ a) := by
    rw [hν, hκ]
    exact LMLExplore.llr_gaussianReal_gaussianReal_same_var (hv a)
  -- hence that of all the observations of the run, almost surely
  have h_run : ∀ᵐ ω ∂P, ∀ t, llr (ν (A t ω)) (κ (A t ω)) (Y t ω) =
      (μ (A t ω) - l (A t ω)) ^ 2 / (2 * v (A t ω)) +
        (μ (A t ω) - l (A t ω)) / v (A t ω) * (Y t ω - μ (A t ω)) := by
    refine ae_all_iff.2 fun t ↦ ((h.hasCondDistrib_feedback_bandit t).ae_comp_prodMk_iff
      (p := fun x ↦ llr (ν x.1) (κ x.1) x.2 = (μ x.1 - l x.1) ^ 2 / (2 * v x.1) +
        (μ x.1 - l x.1) / v x.1 * (x.2 - μ x.1)) ?_).2 (.of_forall fun ω ↦ h_llr (A t ω))
    exact measurableSet_eq_fun
      (measurable_from_prod_countable_right fun a ↦ measurable_llr (ν a) (κ a))
      (measurable_from_prod_countable_right fun a ↦ by fun_prop)
  filter_upwards [h_run] with ω hω n
  have h_noise := sum_smul_noiseSum (Environment.bandit ν) O (A := A) (Y := Y)
    (fun a ↦ (μ a - l a) / v a) n ω
  simp only [smul_eq_mul, means_bandit, hν, id_eq, integral_id_gaussianReal] at h_noise
  rw [sumLLR_def, sum_congr rfl fun t _ ↦ hω t, gaussianLLR_def, sum_add_distrib, sum_add_distrib,
    h_noise, sum_pullCount_mul]

end Learning
