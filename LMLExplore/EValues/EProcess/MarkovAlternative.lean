/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Exchangeable
public import LMLExplore.InformationTheory.MarkovMixture
public import TauCeti.Probability.Kernel.Reachability
public import TauCeti.Probability.Process.MarkovChain
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Probability.MarkovChain.TransitionFrequency

/-!
# Testing exchangeability against Markov alternatives

Let `α` be a finite alphabet of `m` letters. The process `ProbabilityTheory.markovEProcess` on the
sequences of letters divides the likelihood of the first `n` letters under the Krichevsky–Trofimov
mixture of the Markov chains (independent Jeffreys priors on the transition probabilities from each
letter, a uniform first letter) by their maximum likelihood among the i.i.d. laws. It is an
e-process for the exchangeable probability laws [RRLK22, Theorem 6].

It has power against every sequence whose transition frequencies converge to the masses of a finite
measure `ρ` on `α × α` [RRLK22, Theorem 7]: `log E_n / n` converges to the mutual information of
`ρ`, and `E_n` tends to `∞` unless `ρ` is the product of its marginals. For an irreducible Markov
chain with transition kernel `κ` and invariant probability measure `π`, started from any law, this
holds almost surely with `ρ = π ⊗ₘ κ`, and the rate is positive unless `κ b = π` for every letter
`b`, that is, unless the letters after the first one are i.i.d. with law `π`.

## Main definitions

* `ProbabilityTheory.markovEProcess`: the e-process for exchangeability against Markov alternatives.

## Main statements

* `ProbabilityTheory.isEProcess_markovEProcess`: it is an e-process for the exchangeable probability
  laws [RRLK22, Theorem 6].
* `ProbabilityTheory.tendsto_log_markovEProcess_div`,
  `ProbabilityTheory.tendsto_markovEProcess_nhds_top`: its growth rate along a sequence whose
  transition frequencies converge, and its divergence when the rate is positive [RRLK22, Theorem 7].
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_log_markovEProcess_div`,
  `ProbabilityTheory.Kernel.Invariant.ae_tendsto_markovEProcess_nhds_top`: the same almost surely
  under an irreducible Markov chain.

## Implementation notes

[RRLK22] treats the alphabet `{0, 1}`, and Markov chains without absorbing states, which on two
letters are the irreducible ones. The convergence of `E_n` to `0` under the null, the last assertion
of [RRLK22, Theorem 7], is not proved here.

## References

* [RRLK22] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Testing exchangeability: fork-convexity,
  supermartingales and e-processes*, Int. J. Approx. Reason. 141 (2022), arXiv:2102.00630.
-/

public section

open MeasureTheory Filter Topology TauCeti.Probability LMLExplore InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The **e-process for exchangeability against Markov alternatives** [RRLK22, (6)]: after `n`
letters, the Krichevsky–Trofimov likelihood of a Markov chain divided by the maximum likelihood of
the i.i.d. laws. -/
noncomputable def markovEProcess (n : ℕ) (x : ℕ → α) : ℝ≥0∞ :=
  ENNReal.ofReal (markovLikelihoodRatio (fun t y ↦ y t) n x)

lemma markovEProcess_def (n : ℕ) (x : ℕ → α) :
    markovEProcess n x = ENNReal.ofReal (markovLikelihoodRatio (fun t y ↦ y t) n x) := (rfl)

@[simp]
lemma markovEProcess_zero (x : ℕ → α) : markovEProcess 0 x = 1 := by simp [markovEProcess_def]

lemma markovEProcess_pos (n : ℕ) (x : ℕ → α) : 0 < markovEProcess n x :=
  ENNReal.ofReal_pos.2 (markovLikelihoodRatio_pos n x)

lemma markovEProcess_ne_top (n : ℕ) (x : ℕ → α) : markovEProcess n x ≠ ∞ := ENNReal.ofReal_ne_top

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **An e-process for exchangeability** [RRLK22, Theorem 6]: `markovEProcess` is an e-process for
the exchangeable probability laws. -/
theorem isEProcess_markovEProcess :
    IsEProcess markovEProcess (Filtration.piLT (X := fun _ : ℕ ↦ α))
      (exchangeableProbabilityMeasures α) := by
  have h := isEProcess_prod_div_iidMaxLikelihood (q := markovPredictor fun t (x : ℕ → α) ↦ x t)
    (fun t a ↦ measurable_markovPredictor (m := Filtration.piLT t) (n := t)
      (ξ := fun t (x : ℕ → α) ↦ x t) (fun _ hs ↦ Filtration.measurable_piLT_apply hs) a)
    (fun t x a ↦ (markovPredictor_pos t x a).le) fun t x ↦ (sum_markovPredictor t x).le
  simpa only [← markovLikelihoodRatio_def, ← markovEProcess_def] using h

/-- **The growth rate along a path** [RRLK22, Theorem 7]: if the transition frequencies of a
sequence of letters converge to the masses of a finite measure `ρ` on `α × α`, then
`log E_n / n` converges to the mutual information of `ρ`, where `E` is `markovEProcess`. -/
theorem tendsto_log_markovEProcess_div {ρ : Measure (α × α)} [IsFiniteMeasure ρ] {x : ℕ → α}
    (hρ : ∀ p, Tendsto (fun n : ℕ ↦ (TauCeti.visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n)
      atTop (𝓝 (ρ.real {p}))) :
    Tendsto (fun n : ℕ ↦ ENNReal.log (markovEProcess n x) / n) atTop (𝓝 (mutualInfo ρ)) := by
  have h := tendsto_log_markovLikelihoodRatio_div (ξ := fun t (y : ℕ → α) ↦ y t) (ω := x) (ρ := ρ)
    (by simpa only [pullCount_eq_visitCount, transition_apply] using hρ)
  rw [← EReal.coe_ennreal_toReal mutualInfo_ne_top]
  refine ((EReal.tendsto_coe.2 h).congr fun n ↦ ?_)
  rw [markovEProcess_def, ENNReal.log_ofReal_of_pos (markovLikelihoodRatio_pos n x), EReal.coe_div,
    EReal.coe_natCast]

/-- **The e-process diverges along a path with dependent transitions** [RRLK22, Theorem 7]: if the
transition frequencies of a sequence of letters converge to the masses of a finite measure `ρ` on
`α × α` that is not the product of its marginals, then `markovEProcess` tends to `∞`. -/
theorem tendsto_markovEProcess_nhds_top {ρ : Measure (α × α)} [IsFiniteMeasure ρ] {x : ℕ → α}
    (hρ : ∀ p, Tendsto (fun n : ℕ ↦ (TauCeti.visitCount (fun k ↦ (x k, x (k + 1))) p n : ℝ) / n)
      atTop (𝓝 (ρ.real {p}))) (hne : ρ ≠ ρ.fst.prod ρ.snd) :
    Tendsto (fun n ↦ markovEProcess n x) atTop (𝓝 ∞) := by
  refine ENNReal.tendsto_nhds_top_of_liminf_log_div_pos ?_
  rwa [(tendsto_log_markovEProcess_div hρ).liminf_eq, EReal.coe_ennreal_pos, pos_iff_ne_zero, Ne,
    mutualInfo, klDiv_eq_zero_iff]

section MarkovChain

variable {κ : Kernel α α} [IsMarkovKernel κ] [Kernel.IsIrreducible Measure.count κ] {π : Measure α}
  [IsProbabilityMeasure π]

/-- **The growth rate under a Markov chain** [RRLK22, Theorem 7]: for an irreducible Markov chain
with transition kernel `κ`, invariant probability measure `π` and any initial law, almost surely
`log E_n / n` converges to the mutual information of `π ⊗ₘ κ`, the joint law of two consecutive
letters of the stationary chain, where `E` is `markovEProcess`. -/
theorem _root_.ProbabilityTheory.Kernel.Invariant.ae_tendsto_log_markovEProcess_div
    (hπ : κ.Invariant π) (ν : Measure α) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ ↦ ENNReal.log (markovEProcess n x) / n) atTop
        (𝓝 (mutualInfo (π ⊗ₘ κ))) := by
  filter_upwards [ae_all_iff.2 fun p ↦ hπ.ae_tendsto_visitCount_transition_div ν p] with x hx
  exact tendsto_log_markovEProcess_div hx

/-- **The e-process has power one against Markov chains** [RRLK22, Theorem 7]: under an irreducible
Markov chain with transition kernel `κ`, invariant probability measure `π` and any initial law,
`markovEProcess` tends almost surely to `∞`, unless `κ b = π` for every letter `b`. -/
theorem _root_.ProbabilityTheory.Kernel.Invariant.ae_tendsto_markovEProcess_nhds_top
    (hπ : κ.Invariant π) (hκ : ∃ b, κ b ≠ π) (ν : Measure α) [IsFiniteMeasure ν] :
    ∀ᵐ x ∂markovChainLaw ν κ, Tendsto (fun n ↦ markovEProcess n x) atTop (𝓝 ∞) := by
  -- the rate vanishes only if `κ b = π` for `π`-almost every `b`, and `π` charges every letter
  have hne : mutualInfo (π ⊗ₘ κ) ≠ 0 := by
    rw [Ne, mutualInfo_compProd_eq_zero_iff, hπ.def, ae_iff_of_countable]
    simpa [(hπ.apply_singleton_pos _).ne'] using hκ
  filter_upwards [ae_all_iff.2 fun p ↦ hπ.ae_tendsto_visitCount_transition_div ν p] with x hx
  exact tendsto_markovEProcess_nhds_top hx fun h ↦ hne (by rwa [mutualInfo, klDiv_eq_zero_iff])

end MarkovChain

end ProbabilityTheory
