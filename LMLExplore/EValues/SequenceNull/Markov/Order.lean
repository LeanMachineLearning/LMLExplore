/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.DivergenceRate.MarkovOrder
public import Mathlib.Analysis.Asymptotics.ExpGrowth
import LMLExplore.EValues.SequenceNull.LikelihoodRatio
import TauCeti.Data.EReal.Operations

/-!
# E-values against Markov laws of order `k`, for a stationary ergodic alternative

The observations are the letters of a sequence in a countable set `A`, with the filtration
`Filtration.piLT`, whose time `n` has seen the first `n` letters. The null is the set of the laws
`P i`, for `i` in any type: Markov laws of order `k` with transition kernels `κ i`. The alternative
`Q` is a stationary ergodic law of sequences, a probability measure for which the shift is ergodic.

The largest rate of the evidence is `𝐝 = InformationTheory.markovPathDivRate Q P κ`, a function of
the first `k` letters: the infimum of the cross-entropies of the kernels `κ i` under `Q`, minus the
entropy rate of `Q`, over the laws of the null that charge the first `k` letters. This file proves
that no sequence of e-variables grows faster.

The universal likelihood ratio has the numerator `LMLExplore.universalMarkovMeasure A w`, the
mixture over the orders `j`, with weights `w j`, of the laws of sequences of Laplace's rule for
Markov chains of order `j`, and does not depend on `Q`. On a finite alphabet, it attains the rate
`𝐝`, almost surely under `Q`, if the `P i` have mass at most `1` and the weights `w` have a finite
sum, infinitely many of them not zero
(`InformationTheory.ae_tendsto_log_wordProb_universalMarkovMeasure_div_maxWordProb`). It is an
e-process for the null if the weights have a sum at most `1`
(`ProbabilityTheory.isEProcess_wordProb_div_maxWordProb`).

## Main statements

* `ProbabilityTheory.ae_expGrowthSup_le_markovPathDivRate`: if the entropy of a letter under `Q` is
  finite, the `P i` are finite measures and the `κ i` are Markov kernels, then a sequence of
  e-variables of the first `n` letters has, almost surely under `Q`, an upper exponential growth at
  most `𝐝`.

## Implementation notes

The rate is the one of a countable subfamily of the null. For each law `P i` of this subfamily, the
e-variables grow at most as fast as the likelihood ratio of `Q` to `P i`, whose rate is the
divergence rate of `Q` from `κ i`.

Adapted from `EValuesResearch/Results/DependentNulls/StationaryRate.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the alphabet is finite.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 4,
  Theorem 5.
-/

public section

open ExpGrowth InformationTheory MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

variable {A ι : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] {k : ℕ}
  {Q : Measure (ℕ → A)} [IsProbabilityMeasure Q] {P : ι → Measure (ℕ → A)}
  [∀ i, IsFiniteMeasure (P i)] {κ : ι → Kernel (Fin k → A) A} [∀ i, IsMarkovKernel (κ i)]

/-- **No sequence of e-variables grows faster than the rate**, the second half of
[EVR26, Note 62, Theorem 5 (a)], on a countable alphabet. Let `Q` be a stationary ergodic law of
sequences `X_0, X_1, …` of letters of a countable alphabet, that is, a probability measure for which
the shift is ergodic, with `H(X_0) < ∞`, and let the null be any set of finite measures `P i` that
are Markov laws of order `k` with Markov kernels `κ i`. If, for every `n`, `M n` is an e-variable
for the null that is a function of the first `n` letters, then almost surely under `Q` the `limsup`
of `(1/n) log (M n)` is at most the rate `markovPathDivRate Q P κ` along the sequence. -/
theorem ae_expGrowthSup_le_markovPathDivRate (hQ : Ergodic (shift A) Q)
    (hQ0 : shannonEntropy (Q.map fun ω ↦ ω 0) ≠ ∞) (hP : ∀ i, IsMarkovLaw k (κ i) (P i))
    {M : ℕ → (ℕ → A) → ℝ≥0∞} (hM : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) M)
    (hMN : ∀ n, IsEVar (M n) (Set.range P)) :
    ∀ᵐ ω ∂Q, expGrowthSup (fun n ↦ M n ω) ≤ markovPathDivRate Q P κ ω := by
  obtain ⟨s, hs, hrate⟩ := exists_countable_markovPathDivRate_eq Q P κ
  have := hs.to_subtype
  filter_upwards [ae_all_iff.2 fun i : s ↦
      ae_expGrowthSup_le_expGrowthSup_wordProb_div (Set.mem_range_self (i : ι)) hM hMN,
    ae_all_iff.2 fun i : s ↦ ae_forall_tendsto_log_wordProb_div_wordProb hQ hQ0 (κ i)] with ω h1 h2
  simp only [← hrate, markovPathDivRate_def, EReal.coe_ennreal_iInf, le_iInf_iff]
  exact fun i hi ↦ (h1 i).trans_eq (h2 i (P i) (hP i) hi).limsup_eq

end ProbabilityTheory
