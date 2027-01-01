/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.MarkovChain.HittingTime
public import Statlib.Divergence.KullbackLeibler.CondKL

import LMLExplore.InformationTheory.KullbackLeibler.DataProcessing
import LMLExplore.InformationTheory.KullbackLeibler.Sequence
import LMLExplore.Probability.MarkovChain.MarkovProperty
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Relative entropy of the laws of two Markov chains, up to a stopping time

Let `Q = markovChainLaw ν η` and `P = markovChainLaw μ κ` be the laws of two Markov chains
`X 0, X 1, …`, with initial laws `ν`, `μ` and transition kernels `η`, `κ`, on a countably generated
space of states. The relative entropy of `Q` from `P` for the states observed until a stopping time
`σ`, that is, between the restrictions of the two laws to the σ-algebra of `σ`, is
`KL(ν ‖ μ) + E_Q[∑ n < σ, KL(η (X n) ‖ κ (X n))]`. The second term is the integral of
`x ↦ KL(η x ‖ κ x)` for the occupation measure of `X` before `σ` under `Q`.

Let `π` be an invariant law of `η`, and `D = condKL η κ π = ∫ KL(η x ‖ κ x) dπ`. If the initial law
`ν` is `π`, the relative entropy of the first `n + 1` states is `KL(π ‖ μ) + n D`. If `η` is
irreducible on a countable space, then for every initial law and every stopping time the relative
entropy is at most `KL(ν ‖ μ) + D (E_Q[σ] + H)`, with `H` the largest mean hitting time of a state
from a state for the chain `Q`.

## Main statements

* `InformationTheory.klDiv_trim_stoppingTime_markovChainLaw`: the relative entropy of two Markov
  chains observed until a stopping time.
* `InformationTheory.klDiv_map_initSeg_succ_markovChainLaw_of_invariant`: the relative entropy of
  the first `n + 1` states, for an invariant initial law of the first chain.
* `InformationTheory.klDiv_trim_stoppingTime_markovChainLaw_le`,
  `InformationTheory.klDiv_map_initSeg_succ_markovChainLaw_le`: the upper bounds for an irreducible
  first chain, until a stopping time and for the first `n + 1` states.

## Implementation notes

The time `n` of the filtration `Filtration.piLE` knows the states `X 0, …, X n`: the states observed
until `σ` are `X 0, …, X σ`, and `σ` counts the transitions. The equality holds in `[0, ∞]`, for
every stopping time, which may be infinite. On a finite space, the masses of the occupation measure
are known exactly (`TauCeti.Probability.IsMarkovChain.occupationMeasure_singleton_eq_mul_sub`).

The upper bound is adapted from the proof of the Wald inequality in
`EValuesResearch/Results/DependentNulls/MarkovWald.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, which bounds the mean of the logarithm of the likelihood ratio on a finite space.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, `results/62-dependent-nulls.md`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped ENNReal

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α] {ν μ π : Measure α} {η κ : Kernel α α} [IsMarkovKernel η]
  [IsMarkovKernel κ] {σ : (ℕ → α) → WithTop ℕ}

variable [MeasurableSpace.CountablyGenerated α]

/-- **The relative entropy of two Markov chains observed until a stopping time.** Let `ν` and `μ`
be finite measures and `η` and `κ` Markov kernels on a countably generated space, and `σ` a stopping
time of the filtration of the path, which may be infinite. The relative entropy between the
restrictions of the laws of the chains `(ν, η)` and `(μ, κ)` to the σ-algebra of `σ` is
`klDiv ν μ`, plus the integral of `x ↦ klDiv (η x) (κ x)` for the occupation measure of the first
chain before `σ`. -/
theorem klDiv_trim_stoppingTime_markovChainLaw (ν μ : Measure α) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (η κ : Kernel α α) [IsMarkovKernel η] [IsMarkovKernel κ]
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) σ) :
    klDiv ((markovChainLaw ν η).trim hσ.measurableSpace_le)
        ((markovChainLaw μ κ).trim hσ.measurableSpace_le) =
      klDiv ν μ +
        ∫⁻ x, klDiv (η x) (κ x) ∂(markovChainLaw ν η).occupationMeasure (fun n ω ↦ ω n) σ := by
  rw [klDiv_trim_stoppingTime_eq_add_tsum hσ Measure.hasCondDistrib_eval_succ_markovChainLaw
      Measure.hasCondDistrib_eval_succ_markovChainLaw,
    markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
  rw [Measure.occupationMeasure_def, lintegral_sum_measure]
  refine congrArg _ (tsum_congr fun k ↦ ?_)
  rw [lintegral_map (Kernel.measurable_klDiv η κ) (measurable_pi_apply k)]
  simp

/-- **The relative entropy of the first states of two Markov chains, for an invariant initial
law.** On a countably generated space, let `π` be a finite invariant measure of the Markov kernel
`η`, `μ` a finite measure and `κ` a Markov kernel. The relative entropy between the laws of the
first `n + 1` states of the chains `(π, η)` and `(μ, κ)` is `klDiv π μ + n * condKL η κ π`. -/
theorem klDiv_map_initSeg_succ_markovChainLaw_of_invariant [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hπ : η.Invariant π) (n : ℕ) :
    klDiv ((markovChainLaw π η).map (initSeg (n + 1)))
        ((markovChainLaw μ κ).map (initSeg (n + 1))) =
      klDiv π μ + n * condKL η κ π := by
  -- every state of the first chain has law `π`
  have h (k : ℕ) : ∫⁻ ω, klDiv (η (ω k)) (κ (ω k)) ∂markovChainLaw π η = condKL η κ π := by
    rw [condKL_eq_lintegral]
    nth_rw 2 [← hπ.markovChainLaw_map_eval_of_stationary k]
    rw [lintegral_map (Kernel.measurable_klDiv η κ) (measurable_pi_apply k)]
  rw [klDiv_map_initSeg_succ_eq_add_sum n
      (fun _ _ ↦ Measure.hasCondDistrib_eval_succ_markovChainLaw _)
      (fun _ _ ↦ Measure.hasCondDistrib_eval_succ_markovChainLaw _),
    markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
  simp [h]

omit [MeasurableSpace.CountablyGenerated α] in
/-- **An upper bound on the relative entropy of two Markov chains until a stopping time.** On a
countable space with measurable singletons, let `η` be an irreducible Markov kernel with invariant
probability measure `π`, `κ` a Markov kernel, `ν` a probability measure and `μ` a finite measure.
For every stopping time `σ` of the filtration of the path, the relative entropy between the
restrictions of the laws of the chains `(ν, η)` and `(μ, κ)` to the σ-algebra of `σ` is at most
`klDiv ν μ + condKL η κ π * (E[σ] + H)`, with the mean of `σ` under the first chain and `H` its
largest mean hitting time. The terms may be infinite, with `0 * ∞ = 0`. -/
theorem klDiv_trim_stoppingTime_markovChainLaw_le [Countable α] [MeasurableSingletonClass α]
    [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [IsProbabilityMeasure π]
    [η.IsIrreducible Measure.count] (hπ : η.Invariant π)
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) σ) :
    klDiv ((markovChainLaw ν η).trim hσ.measurableSpace_le)
        ((markovChainLaw μ κ).trim hσ.measurableSpace_le) ≤
      klDiv ν μ + condKL η κ π *
        (∫⁻ ω, ENat.toENNReal (σ ω) ∂markovChainLaw ν η + η.maxMeanHittingTime) := by
  rw [klDiv_trim_stoppingTime_markovChainLaw, condKL_eq_lintegral, mul_comm,
    ← smul_eq_mul, ← lintegral_smul_measure]
  gcongr
  exact (isMarkovChain_markovChainLaw ν η).occupationMeasure_le_smul hσ hπ

omit [MeasurableSpace.CountablyGenerated α] in
/-- **An upper bound on the relative entropy of the first states of two Markov chains.** On a
countable space with measurable singletons, let `η` be an irreducible Markov kernel with invariant
probability measure `π` and largest mean hitting time `H`, `κ` a Markov kernel, `ν` a probability
measure and `μ` a finite measure. The relative entropy between the laws of the first `n + 1` states
of the chains `(ν, η)` and `(μ, κ)` is at most `klDiv ν μ + condKL η κ π * (n + H)`. -/
theorem klDiv_map_initSeg_succ_markovChainLaw_le [Countable α] [MeasurableSingletonClass α]
    [IsProbabilityMeasure ν] [IsFiniteMeasure μ] [IsProbabilityMeasure π]
    [η.IsIrreducible Measure.count] (hπ : η.Invariant π) (n : ℕ) :
    klDiv ((markovChainLaw ν η).map (initSeg (n + 1)))
        ((markovChainLaw μ κ).map (initSeg (n + 1))) ≤
      klDiv ν μ + condKL η κ π * (n + η.maxMeanHittingTime) := by
  -- the first `n + 1` states are those observed until the constant time `n`
  have hσ := isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ α)) n
  have h := klDiv_trim_stoppingTime_markovChainLaw_le (ν := ν) (μ := μ) (κ := κ) hπ hσ
  rw [klDiv_trim_eq_klDiv_map _ _ (measurable_initSeg (n + 1)) (by
    rw [IsStoppingTime.measurableSpace_const, ← Filtration.piLT_add_one,
      Filtration.piLT_eq_comap_initSeg])] at h
  simpa [← Nat.cast_withTop] using h

end InformationTheory
