/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.Laplace.Markov
public import LMLExplore.InformationTheory.ShannonEntropy.Rate
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Dynamics.Ergodic.Ergodic
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.InformationTheory.ShannonEntropy.MarkovCrossEntropy
import LMLExplore.InformationTheory.ShannonEntropy.ShannonMcMillanBreiman

/-!
# The universal law of sequences attains the entropy rate

Let `α` be a finite alphabet, and let `U = LMLExplore.universalMarkovMeasure α w` be the mixture
over the orders `k`, with weights `w k`, of the laws of sequences that Laplace's rule for Markov
chains of order `k` defines. This measure depends on no law of the letters. This file proves that
its likelihood has the best possible exponent for every stationary ergodic law at once: if the
weights have a finite sum and infinitely many of them are not zero, then for every law `Q` of
sequences for which the shift is ergodic, `-(1/n) log U(X_0, …, X_{n-1})` tends to the entropy rate
of `Q`, almost surely under `Q`. This is the exponent of the likelihood of `Q` itself
(`InformationTheory.ae_tendsto_neg_log_wordProb_div_entropyRate`), and no finite measure on the
sequences has a smaller one (`InformationTheory.ae_expGrowthSup_wordProb_le_neg_entropyRate`).

## Main statements

* `ProbabilityTheory.IsMarkovLaw.expGrowthInf_wordProb_le_universalMarkovMeasure`: along every
  sequence, the likelihood of a finite measure that is a Markov law of order `k`, with a Markov
  kernel, grows at most as fast as the one of `U`, in the sense of the lower exponential growth, if
  `w k ≠ 0`.
* `LMLExplore.ae_tendsto_neg_log_wordProb_universalMarkovMeasure_div`: the exponent of the
  likelihood of `U` along a sequence of a stationary ergodic law is the entropy rate of this law, if
  the weights have a finite sum and infinitely many of them are not zero.

## Implementation notes

The upper bound on the exponent compares `U`, for every order `k` with `w k ≠ 0`, with the Markov
law of order `k` that has the law under `Q` of the first `k` letters and the conditional law under
`Q` of the letter `X_k` given the `k` letters before it. The exponent of the likelihood of this
Markov law is the conditional entropy `H(X_k | X_0, …, X_{k-1})`, which tends to the entropy rate.

Adapted from `EValuesResearch/Results/DependentNulls/Universal.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the weights of the orders are
`2 ^ (-(k + 1))`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 4.
-/

public section

open ExpGrowth Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace LMLExplore

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {w : ℕ → ℝ≥0∞}

/-- **The universal law of sequences loses no exponential factor against a Markov law of any
order.** Let the finite measure `P` be a Markov law of order `k`, with a Markov kernel, on a finite
alphabet, and let `w k ≠ 0`. Along every sequence of letters, the lower exponential growth of the
probabilities of the first `n` letters under `P` is at most the one under
`universalMarkovMeasure α w`. -/
theorem _root_.ProbabilityTheory.IsMarkovLaw.expGrowthInf_wordProb_le_universalMarkovMeasure
    {k : ℕ} {κ : Kernel (Fin k → α) α} [IsMarkovKernel κ] {P : Measure (ℕ → α)} [IsFiniteMeasure P]
    (hP : IsMarkovLaw k κ P) (hw : w k ≠ 0) (x : ℕ → α) :
    expGrowthInf (fun n ↦ wordProb P n x) ≤
      expGrowthInf fun n ↦ wordProb (universalMarkovMeasure α w) n x := by
  set m := (Fintype.card α : ℝ≥0∞)
  set p := Fintype.card α ^ k * (Fintype.card α - 1)
  set U := fun n ↦ wordProb (universalMarkovMeasure α w) n x
  -- the loss is at most a constant times a power of the number of letters
  have h : ∀ᶠ n : ℕ in atTop,
      w k * wordProb P n x ≤ P Set.univ * (m ^ k * 2 ^ p) * ((n : ℝ≥0∞) ^ p * U n) := by
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_succ_le hn)
    have hj : (j + 1 : ℝ≥0∞) ≤ 2 * (j + k : ℕ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * (j + k))
    calc w k * wordProb P (j + k) x
      _ = wordProb P k x * (w k * ∏ t ∈ Finset.range j,
            κ (initSeg k ((shift α)^[t] x)) {x (t + k)}) := by
        rw [hP.wordProb_add]
        ring
      _ ≤ P Set.univ * (m ^ k * (j + 1) ^ p * U (j + k)) := by
        gcongr ?_ * ?_
        · exact wordProb_le_measure_univ P k x
        · exact mul_prod_le_mul_wordProb_universalMarkovMeasure w (κ := κ) (fun u ↦ prob_le_one) j x
      _ ≤ P Set.univ * (m ^ k * (2 * (j + k : ℕ)) ^ p * U (j + k)) := by gcongr
      _ = _ := by ring
  calc expGrowthInf (fun n ↦ wordProb P n x)
    _ ≤ expGrowthInf ((fun n : ℕ ↦ (n : ℝ≥0∞) ^ p) * U) :=
      (expGrowthInf_of_eventually_ge hw h).trans
        (expGrowthInf_le_of_eventually_le (by finiteness) (.of_forall fun _ ↦ le_rfl))
    _ = expGrowthInf U := expGrowthInf_mul_of_tendsto_zero (tendsto_log_natCast_pow_div p)

/-- **The universal law of sequences attains the entropy rate of every stationary ergodic law**
[EVR26, Note 62, Section 4]. Let the weights `w` of the orders have a finite sum, infinitely many of
them not zero, and let `Q` be a stationary ergodic law of sequences of letters of a finite alphabet,
that is, a probability measure for which the shift is ergodic. For `Q`-almost every sequence `ω`,
`-(1/n) log U(ω 0, …, ω (n - 1))` tends to the entropy rate of `Q`, for the measure
`U = universalMarkovMeasure α w`, which does not depend on `Q`. -/
theorem ae_tendsto_neg_log_wordProb_universalMarkovMeasure_div {Q : Measure (ℕ → α)}
    [IsProbabilityMeasure Q] (hQ : Ergodic (shift α) Q) (hw : ∃ᶠ k in atTop, w k ≠ 0)
    (hw_sum : ∑' k, w k ≠ ∞) :
    ∀ᵐ ω ∂Q, Tendsto (fun n : ℕ ↦
      -ENNReal.log (wordProb (universalMarkovMeasure α w) n ω) / (n : EReal)) atTop
        (𝓝 (entropyRate Q : EReal)) := by
  have hQ0 := shannonEntropy_ne_top (Q.map fun ω ↦ ω 0)
  have : IsFiniteMeasure (universalMarkovMeasure α w) := by
    refine ⟨?_⟩
    simpa [universalMarkovMeasure_def, Measure.sum_apply, lt_top_iff_ne_top] using hw_sum
  -- the Markov law of order `k` with the conditional laws of `Q`
  choose P hP _ using fun k : ℕ ↦ existsUnique_isMarkovLaw
    (condDistrib (fun ω : ℕ → α ↦ ω k) (initSeg k) Q) (Q.map (initSeg k))
  have hP_fin (k : ℕ) : IsFiniteMeasure (P k) := by
    rw [← Measure.isFiniteMeasure_map_iff (measurable_initSeg k).aemeasurable, (hP k).2]
    infer_instance
  filter_upwards [ae_expGrowthSup_wordProb_le_neg_entropyRate hQ hQ0 (universalMarkovMeasure α w),
    ae_forall_wordProb_ne_zero Q, ae_all_iff.2 fun k ↦
      ae_forall_kernel_tendsto_neg_log_wordProb_div hQ k] with ω hω hQω hlim
  refine tendsto_neg_log_div_iff_expGrowth.2 ⟨?_, hω⟩
  -- the exponents of these laws, the conditional entropies, tend to the entropy rate
  refine le_of_tendsto_of_frequently ((continuous_coe_ennreal_ereal.tendsto _).comp
    (tendsto_condEntropy_entropyRate hQ.toMeasurePreserving hQ0)).neg (hw.mono fun k hk ↦ ?_)
  have hPk : wordProb (P k) k ω ≠ 0 := by
    rw [wordProb_eq_map, (hP k).2, ← wordProb_eq_map]
    exact hQω k
  have h := tendsto_neg_log_div_iff_expGrowth.1 (hlim k _ (P k) (hP k).1 hPk)
  rw [markovCrossEntropy_condDistrib] at h
  exact h.1.trans ((hP k).1.expGrowthInf_wordProb_le_universalMarkovMeasure hk ω)

end LMLExplore
