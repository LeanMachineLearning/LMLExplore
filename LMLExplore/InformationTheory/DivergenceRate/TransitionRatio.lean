/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.DivergenceRate.Basic
public import LMLExplore.Probability.Process.WordProb
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.InformationTheory.DivergenceRate.Countable
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.Probability.Kernel.Basic
import LMLExplore.Probability.MarkovChain.LikelihoodRatio

/-!
# The likelihood ratio of a law of sequences to a transition kernel

Let `Q` be a finite measure on the sequences of letters of an alphabet `A`, and let `κ` be a finite
kernel from `A` to `A`, seen as the matrix `κ x {y}`, whose rows can have a mass less than one. The
likelihood ratio of `Q` to `κ` after `n` transitions, `transitionRatio Q κ n ω`, is the probability
of the first `n + 1` letters of `ω` under `Q`, divided by the probability of the first letter under
`Q` times the product of the entries `κ (ω t) {ω (t + 1)}` of the `n` transitions.

For a Markov kernel `κ`, it is the ratio of the probabilities of the first `n + 1` letters under `Q`
and under the chain of `κ` that starts from the law of the first letter under `Q`. If the rows have
a mass less than one, no law of sequences has this likelihood: the products of the entries lose mass
with `n`. Such kernels are limits of Markov kernels, entry by entry, and the ratio is continuous in
the entries.

The mean of the logarithm of the ratio after `n` transitions is the sum of the first `n` conditional
relative entropies `klStep Q κ k`, hence at most `n * klRate Q κ`.

## Main definitions

* `ProbabilityTheory.transitionRatio Q κ n ω`: the likelihood ratio of `Q` to `κ` after `n`
  transitions.

## Main statements

The measure `Q` and the kernel `κ` are finite.

* `ProbabilityTheory.transitionRatio_succ`: the factor of one more transition, where the first
  letters have a positive probability.
* `ProbabilityTheory.tendsto_transitionRatio`: the ratio is continuous in the entries of the kernel.
* `ProbabilityTheory.transitionRatio_eq_wordProb_div_markovChainLaw`: for a Markov kernel `κ`, the
  ratio is a ratio of probabilities of words under two laws of sequences, for any measure `Q` and
  any alphabet with measurable singletons.
* `ProbabilityTheory.eintegral_log_transitionRatio`,
  `ProbabilityTheory.eintegral_log_transitionRatio_le`: on a countable alphabet with measurable
  singletons, the mean under `Q` of the logarithm of the ratio after `n` transitions is
  `∑ k < n, klStep Q κ k`, at most `n * klRate Q κ`.

## Implementation notes

`ProbabilityTheory.transitionRatio` is adapted from `matrixRatio` in
`EValuesResearch/Results/DependentNulls/CountableUpper.lean` of `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the kernels are matrices. The mean of its logarithm is computed there with
real integrals, for a finite rate; here it is an extended integral, with no condition on the rate.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 7.
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] {Q : Measure (ℕ → A)} {κ : Kernel A A} {n : ℕ} {ω : ℕ → A}

/-! ### The ratio -/

/-- **The likelihood ratio of a law of sequences to a transition kernel** after `n` transitions: the
probability under `Q` of the first `n + 1` letters of `ω`, divided by the probability under `Q` of
the first one times the product of the entries `κ (ω t) {ω (t + 1)}` for `t < n`. -/
noncomputable def transitionRatio (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) (ω : ℕ → A) :
    ℝ≥0∞ :=
  wordProb Q (n + 1) ω / (wordProb Q 1 ω * ∏ t ∈ Finset.range n, κ (ω t) {ω (t + 1)})

/-- Unfolding lemma for `transitionRatio`. -/
lemma transitionRatio_def (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) (ω : ℕ → A) :
    transitionRatio Q κ n ω =
      wordProb Q (n + 1) ω / (wordProb Q 1 ω * ∏ t ∈ Finset.range n, κ (ω t) {ω (t + 1)}) := (rfl)

/-- With no transition, the likelihood ratio is `1`, for a finite measure and a first letter of
positive probability. -/
lemma transitionRatio_zero [IsFiniteMeasure Q] (h : wordProb Q 1 ω ≠ 0) :
    transitionRatio Q κ 0 ω = 1 := by
  simp [transitionRatio_def, ENNReal.div_self h (wordProb_ne_top Q 1 ω)]

/-- **One more transition** multiplies the likelihood ratio by the ratio of the conditional
probability of the new letter under `Q` to the entry of `κ`, for a finite measure, a finite kernel
and first letters of positive probability. -/
lemma transitionRatio_succ [IsFiniteMeasure Q] [IsFiniteKernel κ] (h : wordProb Q (n + 1) ω ≠ 0) :
    transitionRatio Q κ (n + 1) ω = transitionRatio Q κ n ω *
      (wordProb Q (n + 2) ω / (wordProb Q (n + 1) ω * κ (ω n) {ω (n + 1)})) := by
  have htop := wordProb_ne_top Q (n + 1) ω
  rw [transitionRatio_def, transitionRatio_def, Finset.prod_range_succ, ← mul_assoc]
  set a := wordProb Q 1 ω * ∏ t ∈ Finset.range n, κ (ω t) {ω (t + 1)}
  have ha : a ≠ ∞ := ENNReal.mul_ne_top (wordProb_ne_top Q 1 ω)
    (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (.inr (measure_ne_top _ _)) (.inl ha), ENNReal.mul_inv (.inl h) (.inl htop)]
  calc _ = (wordProb Q (n + 1) ω * (wordProb Q (n + 1) ω)⁻¹) *
        (wordProb Q (n + 1 + 1) ω * (a⁻¹ * (κ (ω n) {ω (n + 1)})⁻¹)) := by
        rw [ENNReal.mul_inv_cancel h htop, one_mul]
    _ = _ := by ring

/-- For a finite measure, the likelihood ratio is continuous in the entries of the kernel, at a
finite kernel. -/
lemma tendsto_transitionRatio [IsFiniteMeasure Q] [IsFiniteKernel κ] {ι : Type*} {l : Filter ι}
    {κs : ι → Kernel A A} (h : ∀ x y, Tendsto (fun i ↦ κs i x {y}) l (𝓝 (κ x {y}))) (n : ℕ)
    (ω : ℕ → A) :
    Tendsto (fun i ↦ transitionRatio Q (κs i) n ω) l (𝓝 (transitionRatio Q κ n ω)) := by
  simp only [transitionRatio_def]
  exact ENNReal.Tendsto.const_div (ENNReal.Tendsto.const_mul
    (ENNReal.tendsto_finsetProd_of_ne_top _ (fun t _ ↦ h _ _) fun _ _ ↦ measure_ne_top _ _)
    (.inr (wordProb_ne_top Q 1 ω))) (.inr (wordProb_ne_top Q _ ω))

variable [MeasurableSingletonClass A]

/-- **A Markov kernel.** The likelihood ratio of `Q` to a Markov kernel `κ` is the ratio of the
probabilities of the first `n + 1` letters under `Q` and under the chain of `κ` that starts from the
law of the first letter under `Q`. -/
lemma transitionRatio_eq_wordProb_div_markovChainLaw [IsMarkovKernel κ] (n : ℕ) (ω : ℕ → A) :
    transitionRatio Q κ n ω =
      wordProb Q (n + 1) ω / wordProb (markovChainLaw (Q.map fun η ↦ η 0) κ) (n + 1) ω := by
  rw [transitionRatio_def, wordProb_markovChainLaw_add_one, wordProb_one]

variable [Countable A]

/-- The likelihood ratio after `n` transitions is a function of the first `n + 1` letters. -/
lemma measurable_piLT_transitionRatio (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) :
    Measurable[Filtration.piLT (X := fun _ : ℕ ↦ A) (n + 1)] (transitionRatio Q κ n) := by
  refine Filtration.measurable_piLT_of_dependsOn_of_countable fun ω ω' h ↦ ?_
  rw [transitionRatio_def, transitionRatio_def, dependsOn_wordProb Q (n + 1) h,
    dependsOn_wordProb Q 1 fun i hi ↦ h i (hi.trans_le (Nat.le_add_left 1 n))]
  congr 2
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have ht := Finset.mem_range.1 ht
  rw [h t (Nat.lt_succ_of_lt ht), h (t + 1) (Nat.succ_lt_succ ht)]

/-- The likelihood ratio is a measurable function of the sequence. -/
@[fun_prop]
lemma measurable_transitionRatio (Q : Measure (ℕ → A)) (κ : Kernel A A) (n : ℕ) :
    Measurable (transitionRatio Q κ n) :=
  (measurable_piLT_transitionRatio Q κ n).mono (Filtration.piLT.le _) le_rfl

/-! ### The mean of the logarithm -/

/-- **The chain rule.** On a countable alphabet with measurable singletons, for a finite measure `Q`
and a finite kernel `κ`, the mean under `Q` of the logarithm of the likelihood ratio after `n`
transitions is the sum over `k < n` of the relative entropies `klStep Q κ k` of a letter given the
`k + 1` letters before it. -/
theorem eintegral_log_transitionRatio [IsFiniteMeasure Q] [IsFiniteKernel κ] (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (transitionRatio Q κ n ω) ∂Q = ∑ k ∈ Finset.range n, klStep Q κ k := by
  simp_rw [klStep_eq_eintegral_log_wordProb]
  rw [← eintegral_finsetSum]
  · refine eintegral_congr_ae ?_
    filter_upwards [ae_forall_wordProb_ne_zero Q] with ω hω
    induction n with
    | zero => simp [transitionRatio_zero (hω 1)]
    | succ n ih => rw [transitionRatio_succ (hω _), ENNReal.log_mul_add, ih, Finset.sum_range_succ]
  · intro k _
    have hκ : Measurable fun ω : ℕ → A ↦ κ (ω k) {ω (k + 1)} :=
      κ.measurable_apply_singleton.comp (f := fun ω : ℕ → A ↦ (ω k, ω (k + 1))) (by fun_prop)
    exact ((measurable_wordProb Q _).div
      ((measurable_wordProb Q _).mul hκ)).ennreal_log.aemeasurable
  · intro k _
    rw [← klStep_eq_eintegral_log_wordProb]
    exact klStep_ne_bot _ _ _

/-- On a countable alphabet with measurable singletons, for a finite measure `Q` and a finite kernel
`κ`, the mean under `Q` of the logarithm of the likelihood ratio after `n` transitions is at most
`n * klRate Q κ`. -/
theorem eintegral_log_transitionRatio_le [IsFiniteMeasure Q] [IsFiniteKernel κ] (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (transitionRatio Q κ n ω) ∂Q ≤ n * klRate Q κ := by
  rw [eintegral_log_transitionRatio]
  exact (Finset.sum_le_sum fun k _ ↦ klStep_le_klRate Q κ k).trans_eq (by simp)

/-- On a countable alphabet with measurable singletons, for a finite measure `Q` and a finite kernel
`κ`, the mean under `Q` of the logarithm of the likelihood ratio after `n` transitions is not
`⊥`. -/
lemma eintegral_log_transitionRatio_ne_bot (Q : Measure (ℕ → A)) (κ : Kernel A A)
    [IsFiniteMeasure Q] [IsFiniteKernel κ] (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (transitionRatio Q κ n ω) ∂Q ≠ ⊥ := by
  rw [eintegral_log_transitionRatio]
  exact EReal.sum_ne_bot.2 fun k _ ↦ klStep_ne_bot Q κ k

end ProbabilityTheory
