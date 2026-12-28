/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.Probability.MarkovChain.PathRate
import LMLExplore.EValues.DependentNulls.StoppingTime
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.SequenceNull.LikelihoodRatio
import LMLExplore.Probability.Process.LevelCrossing

/-!
# The rate of the e-values against a null of Markov laws, for a Markov alternative

The observations are the letters of a sequence in a finite set `A`, with the filtration
`Filtration.piLT`, whose time `n` has seen the first `n` letters. The null is the set of the laws of
the Markov chains with initial measures `μ i` and transition kernels `κ i`, for `i` in any type. The
alternative `Q` is the law of a Markov chain with initial measure `ν` and transition kernel `η`,
with any communicating classes and any period.

The largest rate of the evidence is the random variable `𝐝 = η.markovPathRate μ κ`: the infimum of
the conditional relative entropies of `η` with respect to `κ i`, for the invariant law of the class
in which the path ends, over the laws of the null that charge the first letter and the transitions
of the path. If the `μ i` have mass at most `1`, the likelihood ratio of `Q` to the null grows at
the rate `𝐝`, almost surely under `Q`
(`ProbabilityTheory.ae_tendsto_log_wordProb_div_maxWordProb_markovChainLaw`), and it is an e-process
for the null if `Q` is a probability measure
(`ProbabilityTheory.isEProcess_wordProb_div_maxWordProb`). This file proves that no sequence of
e-variables grows faster. It also proves that the level-`α` tests stop after at least about
`E_Q[1 / 𝐝] * log (1/α)` letters in expectation, when `α` tends to `0`, and that the first time at
which the likelihood ratio reaches `1/α` attains this bound.

## Main statements

* `ProbabilityTheory.ae_expGrowthSup_le_markovPathRate`: for finite `ν` and `μ i`, a sequence of
  e-variables of the first `n` letters has, almost surely under `Q`, an upper exponential growth at
  most `𝐝`.
* `ProbabilityTheory.lintegral_inv_markovPathRate_le_liminf_lintegral_div_log`: for finite `ν` and
  `μ i`, tests `τ α` of level `α` have `E_Q[1 / 𝐝] ≤ liminf_{α → 0} E_Q[τ α] / log (1/α)`.
* `ProbabilityTheory.tendsto_lintegral_hittingAfter_wordProb_div_maxWordProb_div_log`: for a
  probability measure `ν` and `μ i` of mass at most `1`, the first time `τ α` at which the
  likelihood ratio reaches `1/α` has `E_Q[τ α] / log (1/α) → E_Q[1 / 𝐝]`.

## Implementation notes

The upper bounds compare the null with one law: a countable mixture of the laws of the null
(`ProbabilityTheory.exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le`), for which the
e-variables and the tests for the null are valid.

The file is adapted from `EValuesResearch/Results/DependentNulls/Markov.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62, Theorem 1.
-/

public section

open ExpGrowth Filter MeasureTheory TauCeti.Probability Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {A ι : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
  (ν : Measure A) (η : Kernel A A) [IsMarkovKernel η] {μ : ι → Measure A} {κ : ι → Kernel A A}
  [∀ i, IsMarkovKernel (κ i)]

/-- **No sequence of e-variables grows faster than the rate.** Let `Q` be the law of a Markov chain
on a finite set, with a finite initial measure `ν` and transition kernel `η`, and let the null be
any set of Markov laws, with finite initial measures `μ i` and transition kernels `κ i`. If, for
every `n`, `M n` is an e-variable for the null that is a function of the first `n` letters, then
almost surely under `Q` the `limsup` of `(1/n) log (M n)` is at most the rate `η.markovPathRate μ κ`
along the path. -/
theorem ae_expGrowthSup_le_markovPathRate [IsFiniteMeasure ν] [∀ i, IsFiniteMeasure (μ i)]
    {M : ℕ → (ℕ → A) → ℝ≥0∞} (hM : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) M)
    (hMN : ∀ n, IsEVar (M n) (Set.range fun i ↦ markovChainLaw (μ i) (κ i))) :
    ∀ᵐ ω ∂markovChainLaw ν η, expGrowthSup (fun n ↦ M n ω) ≤ η.markovPathRate μ κ ω := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨P, hP, hPQ⟩ := exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le ν η μ κ
  filter_upwards [hPQ, ae_expGrowthSup_le_expGrowthSup_wordProb_div (N := effectiveSet _)
    (isSigmaConvex_effectiveSet.sigmaConvexHull_subset subset_effectiveSet hP) hM
      fun n ↦ isEVar_effectiveSet_iff.2 (hMN n)] with ω h1 h2 using h2.trans h1

/-- **Tests of a null of Markov laws stop late, in expectation.** Let `Q` be the law of a Markov
chain on a finite set, with a finite initial measure `ν` and transition kernel `η`, and let the null
be any set of Markov laws, with finite initial measures `μ i` and transition kernels `κ i`. If `τ α`
is a sequential test of level `α` of the null for all small `α > 0`, then
`E_Q[1 / 𝐝] ≤ liminf_{α → 0} E_Q[τ α] / log (1/α)`, for the random rate
`𝐝 = η.markovPathRate μ κ`. -/
theorem lintegral_inv_markovPathRate_le_liminf_lintegral_div_log [IsFiniteMeasure ν]
    [∀ i, IsFiniteMeasure (μ i)] {τ : ℝ≥0∞ → (ℕ → A) → WithTop ℕ}
    (hτ : ∀ᶠ α in 𝓝[>] 0, IsLevelStoppingTime (τ α) Filtration.piLT
      (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) α) :
    ∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η ≤
      liminf (fun α ↦ (∫⁻ ω, ENat.toENNReal (τ α ω) ∂markovChainLaw ν η) /
        (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨P, hP, hPQ⟩ := exists_mem_sigmaConvexHull_ae_expGrowthSup_wordProb_div_le ν η μ κ
  have hτP : ∀ᶠ α in 𝓝[>] 0, IsLevelStoppingTime (τ α) Filtration.piLT {P} α :=
    hτ.mono fun α h ↦ ⟨h.isStoppingTime, Set.forall_mem_singleton.2
      (measure_le_of_mem_sigmaConvexHull h.measure_lt_top_le hP)⟩
  simpa using lintegral_inv_toENNReal_le_liminf_lintegral_div_log_of_isLevelStoppingTime
    (L := fun ω ↦ (η.markovPathRate μ κ ω : EReal)) (Set.countable_singleton P) subset_rfl
    (hPQ.mono fun ω hω ↦ ⟨P, rfl, hω⟩) hτP

/-- **The likelihood ratio test of a null of Markov laws attains the bound.** Let `Q` be the law of
a Markov chain on a finite set, with an initial probability measure `ν` and transition kernel `η`,
and let the null be any set of Markov laws, with initial measures `μ i` of mass at most `1` and
transition kernels `κ i`. The first time `τ α` at which the ratio of the probability of the first
`n` letters under `Q` to the supremum of their probabilities under the null reaches `1/α` satisfies
`E_Q[τ α] / log (1/α) → E_Q[1 / 𝐝]` as `α → 0`, for the random rate `𝐝 = η.markovPathRate μ κ`. The
limit is infinite if `𝐝 = 0` with a positive probability. -/
theorem tendsto_lintegral_hittingAfter_wordProb_div_maxWordProb_div_log [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ i Set.univ ≤ 1) :
    Tendsto (fun α ↦ (∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦
        wordProb (markovChainLaw ν η) n ω /
          maxWordProb (Set.range fun i ↦ markovChainLaw (μ i) (κ i)) n ω) (Set.Ici α⁻¹) 0 ω)
        ∂markovChainLaw ν η) / (ENNReal.log α⁻¹).toENNReal) (𝓝[>] 0)
      (𝓝 (∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η)) := by
  have hfin (i : ι) : IsFiniteMeasure (μ i) := ⟨(hμ i).trans_lt ENNReal.one_lt_top⟩
  have hE := isEProcess_wordProb_div_maxWordProb (Q := markovChainLaw ν η) (by simp)
    (Set.range fun i ↦ markovChainLaw (μ i) (κ i))
  refine tendsto_of_le_liminf_of_limsup_le (lintegral_inv_markovPathRate_le_liminf_lintegral_div_log
    ν η (.of_forall fun α ↦ hE.isLevelStoppingTime_hittingAfter α)) ?_
  by_cases hI : ∫⁻ ω, (η.markovPathRate μ κ ω)⁻¹ ∂markovChainLaw ν η = ∞
  · rw [hI]
    exact le_top
  have hrate : ∀ᵐ ω ∂markovChainLaw ν η, η.markovPathRate μ κ ω ≠ 0 :=
    (ae_lt_top (by fun_prop) hI).mono fun _ h ↦ ENNReal.inv_ne_top.1 h.ne
  simpa using limsup_lintegral_hittingAfter_div_log_le_lintegral_inv
    (L := fun ω ↦ (η.markovPathRate μ κ ω : EReal)) (by fun_prop) fun c _ hc K hK ↦ by
      rw [lintegral_encard_setOf_eq_tsum _ fun k ↦ measurableSet_lt (by fun_prop) (by fun_prop)]
      exact tsum_measure_log_wordProb_div_maxWordProb_lt_mul_min_ne_top ν η hμ hrate hc hK

end ProbabilityTheory
