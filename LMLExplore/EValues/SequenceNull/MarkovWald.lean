/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.SequenceNull.LogGrowth
public import LMLExplore.Probability.MarkovChain.HittingTime
public import Statlib.Divergence.KullbackLeibler.CondKL
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral

import LMLExplore.EValues.KLInf.Basic
import LMLExplore.InformationTheory.KullbackLeibler.MarkovChain
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.Process.Stopping
import TauCeti.Data.EReal.Operations

/-!
# The Wald inequality for nulls that contain Markov laws

The observations are the letters `X 0, X 1, …` of a sequence in `A`, with the filtration
`Filtration.piLT`, so that `τ` letters have been observed at a time `τ`. Under the alternative `Q`
they are a Markov chain with initial law `ν` and transition kernel `η`, and the null contains the
law `P` of the Markov chain with initial law `μ` and kernel `κ`. It may contain any other law of
sequences. Write `D(η ‖ κ) = condKL η κ π = ∫ KL(η x ‖ κ x) dπ` for an invariant probability measure
`π` of `η`, and `H` for the largest mean hitting time of a state from a state under `η`
(`ProbabilityTheory.Kernel.maxMeanHittingTime`), which is finite if `η` is irreducible and `A` is
finite.

The **Wald inequality** [EVR26, Note 62]: if `η` is irreducible on a countable space, then for every
stopping time `τ` and every variable `Y ≥ 0` known at `τ` with `E_P[Y] ≤ 1`,
`E_Q[log Y] ≤ KL(ν ‖ μ) + D(η ‖ κ) (E_Q[τ] - 1 + H)`.
It applies to the value of an e-process at a stopping time that is almost surely finite under `Q`.
On a countably generated space, for every `η`, the last term is the mean under `Q` of the sum of the
`KL(η (X n) ‖ κ (X n))` over the `n < τ - 1`, that is, over the transitions observed before `τ`.

Let the null contain the Markov laws of the kernels `κ i` with the initial law of `Q`, and let
`d = ⨅ i, D(η ‖ κ i)`. If `η` is irreducible on a countable space, then every sequential test of
level `α < 1` satisfies `log (1/α) / d + 1 ≤ E_Q[τ] + H`. Let `a n` be the largest expected
logarithm of an e-variable of the first `n` letters (`ProbabilityTheory.seqLogGrowth`). If `η` is
irreducible on a countable space and `H < ∞`, then `a (n + 1) ≤ d (n + H)`. If the initial law is
the invariant one, then `a (n + 1) ≤ d n`, for every `η` on a countably generated space.

## Main statements

* `ProbabilityTheory.eintegral_log_le_klDiv_add_lintegral_occupation`: the bound with the occupation
  measure of the alternative, on a countably generated space.
* `ProbabilityTheory.eintegral_log_le_klDiv_add_condKL_mul`: the Wald inequality for an irreducible
  alternative on a countable space, for a variable known at a stopping time.
* `ProbabilityTheory.IsEProcess.eintegral_log_stoppedValue_le_klDiv_add_condKL_mul`: the Wald
  inequality for the value of an e-process at a stopping time.
* `ProbabilityTheory.toENNReal_log_inv_div_iInf_condKL_add_one_le`: the lower bound on the expected
  number of observations of a sequential test.
* `ProbabilityTheory.seqLogGrowth_succ_markovChainLaw_le`,
  `ProbabilityTheory.seqLogGrowth_succ_markovChainLaw_le_of_invariant`: the upper bounds on the
  largest expected logarithm for the first `n + 1` letters, for an irreducible alternative on a
  countable space with `H < ∞`, and for an invariant initial law.

## Implementation notes

The expected logarithm of a variable known at `τ` is at most the relative entropy between the
restrictions of `Q` and `P` to the σ-algebra of `τ`
(`ProbabilityTheory.eintegral_log_le_klDiv_trim`). The file
`LMLExplore/InformationTheory/KullbackLeibler/MarkovChain.lean` computes this relative entropy for
the time that counts the observed transitions: a stopping time `τ` of `Filtration.piLT` gives the
stopping time `τ - 1` of `Filtration.piLE`. The mean number of visits to each state comes from the
Poisson equation of the mean hitting times (`LMLExplore/Probability/MarkovChain/HittingTime.lean`).

The expected logarithms are Statlib's extended integrals, valued in `EReal`, which are `⊥` when the
positive and negative parts of the logarithm have infinite integrals. The bounds are in `[0, ∞]`,
where `0 * ∞ = 0`.

Adapted from `EValuesResearch/Results/DependentNulls/MarkovWald.lean` and
`EValuesResearch/Results/DependentNulls/Markov.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, which prove the inequalities on a finite space, for the e-processes and through the
likelihood ratio.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, `results/62-dependent-nulls.md`, Proposition 3.
-/

public section

open InformationTheory MeasureTheory TauCeti.Probability

open scoped ENNReal

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] {ν μ π : Measure A} [IsProbabilityMeasure ν]
  {η κ : Kernel A A} [IsMarkovKernel η] [IsMarkovKernel κ] {τ : (ℕ → A) → WithTop ℕ}
  {Y : (ℕ → A) → ℝ≥0∞} {N : Set (Measure (ℕ → A))}

/-! ### Alternatives with any transition kernel -/

/-- **The Wald inequality for two Markov laws, with the occupation measure.** Let `ν` and `μ` be
probability measures and `η` and `κ` Markov kernels on a countably generated space, `τ` a stopping
time of `Filtration.piLT` and `Y` a variable known at `τ`, with integral at most `1` under the law
of the chain `(μ, κ)`. Under the law of the chain `(ν, η)`, the expected logarithm of `Y` is at most
`klDiv ν μ`, plus the integral of `x ↦ klDiv (η x) (κ x)` for the occupation measure before `τ - 1`,
which is the mean of the sum of the `klDiv (η (ω n)) (κ (ω n))` over the `n < τ ω - 1`. The stopping
time may be infinite. -/
theorem eintegral_log_le_klDiv_add_lintegral_occupation [MeasurableSpace.CountablyGenerated A]
    [IsProbabilityMeasure μ] (hτ : IsStoppingTime Filtration.piLT τ)
    (hY : Measurable[hτ.measurableSpace] Y) (hYμ : ∫⁻ ω, Y ω ∂markovChainLaw μ κ ≤ 1) :
    ∫ᵉ ω, ENNReal.log (Y ω) ∂markovChainLaw ν η ≤
      ((klDiv ν μ + ∫⁻ x, klDiv (η x) (κ x)
        ∂(markovChainLaw ν η).occupation (fun n ω ↦ ω n) (fun ω ↦ τ ω - 1) : ℝ≥0∞) : EReal) := by
  have hσ := hτ.sub_one Filtration.piLT_add_one
  rw [← klDiv_trim_stoppingTime_markovChainLaw ν μ η κ hσ]
  exact eintegral_log_le_klDiv_trim hσ.measurableSpace_le
    (hY.mono (hτ.measurableSpace_le_sub_one Filtration.piLT_add_one) le_rfl) hYμ

/-- **The evidence of the first letters, for an invariant initial law.** On a countably generated
space, let `π` be an invariant probability measure of the Markov kernel `η`, and let the null `N`
contain the laws of the Markov chains with initial law `π` and kernels `κ i`, for a nonempty family.
Under the law of the chain `(π, η)`, the largest expected logarithm of an e-variable of the first
`n + 1` letters is at most `(⨅ i, condKL η (κ i) π) * n`. -/
theorem seqLogGrowth_succ_markovChainLaw_le_of_invariant [MeasurableSpace.CountablyGenerated A]
    [IsProbabilityMeasure π] {ι : Type*} [Nonempty ι] {κ : ι → Kernel A A}
    [∀ i, IsMarkovKernel (κ i)] (hπ : η.Invariant π) (hN : ∀ i, markovChainLaw π (κ i) ∈ N)
    (n : ℕ) :
    seqLogGrowth Filtration.piLT (markovChainLaw π η) N (n + 1) ≤
      (((⨅ i, condKL η (κ i) π) * n : ℝ≥0∞) : EReal) := by
  rw [ENNReal.iInf_mul (by simp), EReal.coe_ennreal_iInf]
  refine le_iInf fun i ↦ (seqLogGrowth_piLT_le_klDiv_map (hN i) (n + 1)).trans_eq ?_
  rw [klDiv_map_initSeg_succ_markovChainLaw_of_invariant hπ, klDiv_self, zero_add, mul_comm]

/-! ### Irreducible alternatives -/

variable [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure π]
  [η.IsIrreducible Measure.count]

/-- **The Wald inequality for an irreducible Markov alternative**, for a variable known at a
stopping time. On a countable space with measurable singletons, let `η` be an irreducible Markov
kernel with invariant probability measure `π` and largest mean hitting time `H`, `κ` a Markov
kernel, and `ν` and `μ` probability measures. Let `τ` be a stopping time of `Filtration.piLT` and
`Y` a variable known at `τ`, with integral at most `1` under the law of the chain `(μ, κ)`. Then
the expected logarithm of `Y` under the law of the chain `(ν, η)` is at most
`klDiv ν μ + condKL η κ π * (E[τ] - 1 + H)`, with the mean of `τ` under the same law.

The stopping time may be infinite. The subtraction is truncated only for `τ = 0`: a stopping time of
`Filtration.piLT` is `0` everywhere or at least `1` everywhere. If `condKL η κ π = 0`, the bound is
`klDiv ν μ`, even if `E[τ]` or `H` is infinite. -/
theorem eintegral_log_le_klDiv_add_condKL_mul [IsProbabilityMeasure μ] (hπ : η.Invariant π)
    (hτ : IsStoppingTime Filtration.piLT τ) (hY : Measurable[hτ.measurableSpace] Y)
    (hYμ : ∫⁻ ω, Y ω ∂markovChainLaw μ κ ≤ 1) :
    ∫ᵉ ω, ENNReal.log (Y ω) ∂markovChainLaw ν η ≤
      ((klDiv ν μ + condKL η κ π * (∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η - 1 +
        η.maxMeanHittingTime) : ℝ≥0∞) : EReal) := by
  have hσ := hτ.sub_one Filtration.piLT_add_one
  -- `E[τ - 1] = E[τ] - 1`, since `τ` is `0` everywhere or at least `1` everywhere
  have hτ1 : ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η - 1 =
      ∫⁻ ω, ENat.toENNReal (τ ω - 1 : WithTop ℕ) ∂markovChainLaw ν η := by
    rcases hτ.eq_zero_or_exists_eq_add_one Filtration.piLT_zero Filtration.piLT_add_one with
      rfl | ⟨σ, -, rfl⟩
    · simp
    · simp [lintegral_add_right]
  refine (eintegral_log_le_klDiv_add_lintegral_occupation hτ hY hYμ).trans ?_
  rw [hτ1, ← klDiv_trim_stoppingTime_markovChainLaw ν μ η κ hσ]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (klDiv_trim_stoppingTime_markovChainLaw_le hπ hσ)

/-- **The Wald inequality for an irreducible Markov alternative**, for e-processes. On a countable
space with measurable singletons, let `η` be an irreducible Markov kernel with invariant probability
measure `π` and largest mean hitting time `H`, and `ν` a probability measure. Let the null `N`
contain the law of the Markov chain `(μ, κ)`, for a probability measure `μ` and a Markov kernel `κ`.
For every e-process `M` for `N` and `Filtration.piLT`, and every stopping time `τ` that is almost
surely finite under the law of the chain `(ν, η)`, the expected logarithm of `M` at `τ` under this
law is at most `klDiv ν μ + condKL η κ π * (E[τ] - 1 + H)`. The mean `E[τ]` may be infinite. -/
theorem IsEProcess.eintegral_log_stoppedValue_le_klDiv_add_condKL_mul [IsProbabilityMeasure μ]
    (hπ : η.Invariant π) {M : ℕ → (ℕ → A) → ℝ≥0∞} (hM : IsEProcess M Filtration.piLT N)
    (hN : markovChainLaw μ κ ∈ N) (hτ : IsStoppingTime Filtration.piLT τ)
    (hτ_top : ∀ᵐ ω ∂markovChainLaw ν η, τ ω ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (stoppedValue M τ ω) ∂markovChainLaw ν η ≤
      ((klDiv ν μ + condKL η κ π * (∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η - 1 +
        η.maxMeanHittingTime) : ℝ≥0∞) : EReal) := by
  have hs : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    hτ.measurable (measurableSet_singleton ⊤).compl
  -- the variable `M_τ 𝟙{τ < ∞}` has integral at most `1` under the null
  refine le_of_eq_of_le (eintegral_congr_ae ?_) (eintegral_log_le_klDiv_add_condKL_mul hπ hτ
    ((hM.adapted.measurable_stoppedValue hτ).indicator hs) ?_)
  · filter_upwards [hτ_top] with ω hω
    simp [hω]
  · rw [lintegral_indicator (hτ.measurableSpace_le _ hs)]
    exact hM.setLIntegral_stoppedValue_le_one hτ hN

/-- **The lower bound on the expected number of observations, for an irreducible Markov
alternative.** On a countable space with measurable singletons, let `η` be an irreducible Markov
kernel with invariant probability measure `π` and largest mean hitting time `H`, and `ν` a
probability measure. Let the null `N` contain the laws of the Markov chains with initial law `ν` and
kernels `κ i`, for a nonempty family, and let `d = ⨅ i, condKL η (κ i) π`. Every sequential test `τ`
of `N` of level `α < 1`, for `Filtration.piLT`, satisfies `log (1/α) / d + 1 ≤ E[τ] + H`, with the
mean of `τ` under the law of the chain `(ν, η)`.

If `H < ∞`, for instance on a finite space, this is `E[τ] ≥ log (1/α) / d + 1 - H`, and `E[τ] = ∞`
if `d = 0`. If `d = ∞`, the first term is `0`. -/
theorem toENNReal_log_inv_div_iInf_condKL_add_one_le {ι : Type*} [Nonempty ι] {κ : ι → Kernel A A}
    [∀ i, IsMarkovKernel (κ i)] (hπ : η.Invariant π) (hN : ∀ i, markovChainLaw ν (κ i) ∈ N)
    {α : ℝ≥0∞} (hα : α < 1) (hτ : IsLevelStoppingTime τ Filtration.piLT N α) :
    (ENNReal.log α⁻¹).toENNReal / (⨅ i, condKL η (κ i) π) + 1 ≤
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η + η.maxMeanHittingTime := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set m := ∫⁻ ω, ENat.toENNReal (τ ω) ∂markovChainLaw ν η
  rcases eq_or_ne m ∞ with htop | htop
  · simp [htop]
  rcases eq_or_ne η.maxMeanHittingTime ∞ with hH | hH
  · simp [hH]
  have hm1 : 1 ≤ m := by
    have h1 := hτ.one_le Filtration.piLT_zero (hN i₀) (by simpa using hα)
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂markovChainLaw ν η := by simp
    _ ≤ m := lintegral_mono fun ω ↦ by simpa using ENat.toENNReal_mono (h1 ω)
  -- a test with a finite expected number of observations stops almost surely
  have hτ_top : ∀ᵐ ω ∂markovChainLaw ν η, τ ω ≠ ⊤ :=
    ae_ne_top_of_lintegral_toENNReal_ne_top hτ.isStoppingTime.measurable'.aemeasurable htop
  -- the Wald inequality for the e-process `α⁻¹ 𝟙{τ ≤ n}` of the test
  have hle (i : ι) : (ENNReal.log α⁻¹).toENNReal ≤
      condKL η (κ i) π * (m - 1 + η.maxMeanHittingTime) := by
    have h := hτ.isEProcess_inv_mul_indicator.eintegral_log_stoppedValue_le_klDiv_add_condKL_mul
      hπ (hN i) hτ.isStoppingTime hτ_top
    have hc : ∀ᵐ ω ∂markovChainLaw ν η, ENNReal.log (stoppedValue
        (fun (n : ℕ) ω ↦ α⁻¹ * {ω | τ ω ≤ n}.indicator 1 ω) τ ω) = ENNReal.log α⁻¹ := by
      filter_upwards [hτ_top] with ω hω
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 hω
      simp [stoppedValue, ← hk]
    rw [eintegral_congr_ae hc, eintegral_const, measure_univ, EReal.coe_ennreal_one, mul_one,
      klDiv_self, zero_add] at h
    simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal h
  have ht : m - 1 + η.maxMeanHittingTime ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top htop tsub_le_self, hH⟩
  calc (ENNReal.log α⁻¹).toENNReal / (⨅ i, condKL η (κ i) π) + 1
  _ ≤ (m - 1 + η.maxMeanHittingTime) + 1 := by
    gcongr
    refine ENNReal.div_le_of_le_mul' ?_
    rw [ENNReal.iInf_mul (by simp [ht])]
    exact le_iInf hle
  _ = m + η.maxMeanHittingTime := by rw [add_right_comm, tsub_add_cancel_of_le hm1]

/-- **The evidence of the first letters, for an irreducible Markov alternative.** On a countable
space with measurable singletons, let `η` be an irreducible Markov kernel with invariant probability
measure `π` and largest mean hitting time `H < ∞`, for instance on a finite space, and `ν` a
probability measure. Let the null `N` contain the laws of the Markov chains with initial law `ν` and
kernels `κ i`, for a nonempty family. Under the law of the chain `(ν, η)`, the largest expected
logarithm of an e-variable of the first `n + 1` letters is at most
`(⨅ i, condKL η (κ i) π) * (n + H)`. -/
theorem seqLogGrowth_succ_markovChainLaw_le {ι : Type*} [Nonempty ι] {κ : ι → Kernel A A}
    [∀ i, IsMarkovKernel (κ i)] (hπ : η.Invariant π) (hH : η.maxMeanHittingTime ≠ ∞)
    (hN : ∀ i, markovChainLaw ν (κ i) ∈ N) (n : ℕ) :
    seqLogGrowth Filtration.piLT (markovChainLaw ν η) N (n + 1) ≤
      (((⨅ i, condKL η (κ i) π) * (n + η.maxMeanHittingTime) : ℝ≥0∞) : EReal) := by
  rw [ENNReal.iInf_mul (by simp [hH]), EReal.coe_ennreal_iInf]
  refine le_iInf fun i ↦ (seqLogGrowth_piLT_le_klDiv_map (hN i) (n + 1)).trans ?_
  have h := klDiv_map_initSeg_succ_markovChainLaw_le (ν := ν) (μ := ν) (κ := κ i) hπ n
  rw [klDiv_self, zero_add] at h
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 h

end ProbabilityTheory
