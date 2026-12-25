/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.MarkovChain.HittingTime
public import Statlib.Divergence.KullbackLeibler.CondKL

import LMLExplore.InformationTheory.KullbackLeibler.Sequence
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Relative entropy of the laws of two Markov chains, up to a stopping time

Let `Q = markovChainLaw ν η` and `P = markovChainLaw μ κ` be the laws of two Markov chains
`X 0, X 1, …`, with initial laws `ν`, `μ` and transition kernels `η`, `κ`, on a countably generated
space of states. The relative entropy of `Q` from `P` for the states observed until a stopping time
`σ`, that is, between the restrictions of the two laws to the σ-algebra of `σ`, is
`KL(ν ‖ μ) + E_Q[∑ n < σ, KL(η (X n) ‖ κ (X n))]`. The second term is the integral of
`x ↦ KL(η x ‖ κ x)` for the occupation measure of `X` before `σ` under `Q`.

If `η` is irreducible on a countable space, with invariant probability measure `π`, then for every
initial law and every stopping time the relative entropy is at most `KL(ν ‖ μ) + D (E_Q[σ] + H)`,
with `D = condKL η κ π = ∫ KL(η x ‖ κ x) dπ` and `H` the largest mean hitting time of a state from a
state for the chain `Q`.

## Main statements

* `InformationTheory.klDiv_trim_stoppingTime_markovChainLaw`: the relative entropy of two Markov
  chains observed until a stopping time.
* `InformationTheory.klDiv_trim_stoppingTime_markovChainLaw_le`: the upper bound for an irreducible
  first chain.

## Implementation notes

The time `n` of the filtration `Filtration.piLE` knows the states `X 0, …, X n`: the states observed
until `σ` are `X 0, …, X σ`, and `σ` counts the transitions. The equality holds in `[0, ∞]`, for
every stopping time, which may be infinite. On a finite space, the masses of the occupation measure
are known exactly (`TauCeti.Probability.IsMarkovChain.occupation_singleton_eq_mul_sub`).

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

/-- The next state of a Markov chain has conditional law the transition kernel at the last state,
given the first states as an initial segment of the path. -/
private lemma hasCondDistrib_initSeg_markovChainLaw (ν : Measure α) [IsFiniteMeasure ν]
    (η : Kernel α α) [IsMarkovKernel η] (n : ℕ) :
    HasCondDistrib (fun ω ↦ ω (n + 1)) (initSeg (n + 1))
      (η.comap (fun w : Fin (n + 1) → α ↦ w (Fin.last n)) (measurable_pi_apply _))
      (markovChainLaw ν η) := by
  rw [initSeg_def]
  exact ⟨by fun_prop, markovChainLaw_map_prefix_succ_eq_compProd ν η n⟩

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
        ∫⁻ x, klDiv (η x) (κ x) ∂(markovChainLaw ν η).occupation (fun n ω ↦ ω n) σ := by
  rw [klDiv_trim_stoppingTime_eq_add_tsum hσ (hasCondDistrib_initSeg_markovChainLaw ν η)
      (hasCondDistrib_initSeg_markovChainLaw μ κ),
    markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
  rw [Measure.occupation_def, lintegral_sum_measure]
  refine congrArg _ (tsum_congr fun k ↦ ?_)
  rw [lintegral_map (Kernel.measurable_klDiv η κ) (measurable_pi_apply k)]
  simp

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
  exact (isMarkovChain_markovChainLaw ν η).occupation_le_smul hσ hπ

end InformationTheory
