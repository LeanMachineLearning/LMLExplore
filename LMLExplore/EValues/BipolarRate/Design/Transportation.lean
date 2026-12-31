/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Algorithm

/-!
# The transportation lemma for e-variables at a stopping time

An algorithm `alg : Learning.Algorithm Unit α 𝓧` chooses at each round which of finitely many
sources `a : α` to observe, and an instance `ν`, a Markov kernel from `α` to `𝓧`, gives the law
`ν a` of the observations of each source. A variable `Y` known at a stopping time `τ` of the run
is an *e-variable at `τ`* for a set `Λ` of instances if `∫⁻ Y * 𝟙{τ < ⊤} ∂P_ν ≤ 1` for every
`ν ∈ Λ`, with `P_ν` the law of the run against `ν`.

If `τ` has a finite mean under the instance `μ`, the expected logarithm of `Y` is at most the sum
of the relative entropies of the sources, weighted by their expected numbers of observations, for
every instance of `Λ` [EVR26, Note 41, Section 2]:

  `𝔼_μ[log Y] ≤ ⨅ ν ∈ Λ, ∑ a, 𝔼_μ[N_a τ] * klDiv (μ a) (ν a)`,

with `N_a τ` the number of observations of the source `a` by the time `τ` and `0 * ⊤ = 0`. This
is the transportation lemma of bandit theory [KCG16, Lemma 1] for stopping times of finite mean,
written for e-variables at `τ` rather than for events.

It is the Wald inequality with a design `𝔼_μ[log Y] ≤ designGrowth μ Λ (𝔼_μ[N τ])`, with
`designGrowth μ Λ` the growth of the designs proportional to a vector
(`LMLExplore.Bandits.SeedRule.eintegral_log_le_designGrowth`), followed by the entropy bound
`designGrowth μ Λ x ≤ ⨅ ν ∈ Λ, ∑ a, x a * klDiv (μ a) (ν a)`
(`ProbabilityTheory.designGrowth_le_weightedKLInf`). On a finite space of observations the
two bounds are equal (`ProbabilityTheory.designGrowth_eq_weightedKLInf_of_finite`); on an
infinite one the bound by `designGrowth μ Λ` can be strictly smaller [EVR26, Note 41].

## Main statements

* `LMLExplore.Bandits.SeedRule.eintegral_log_le_iInf_sum_mul_klDiv`: the bound in the array model,
  for a stopping time that may use the seeds, a stopping time of
  `LMLExplore.Bandits.SeedRule.runFiltration`.
* `Learning.IsAlgEnvSeq.eintegral_log_le_iInf_sum_mul_klDiv`: the bound for any
  algorithm–environment sequence of a bandit, at the hitting time of a stopping rule, for an
  e-variable that is a function of the stopped history.

## Implementation notes

The growth of the designs takes a vector of `ℝ≥0`, and the bounds with the growth of the designs
take the expected numbers of observations through `ENNReal.toNNReal`. That truncation is at most
the identity, and the entropy bound is monotone in the weights, so the bound with the relative
entropies holds at the expected numbers of observations themselves, in `ℝ≥0∞`
(`ProbabilityTheory.designGrowth_toNNReal_le_iInf_sum_mul_klDiv`).

The statements and proofs are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/AlgorithmGrowth.lean` in the paper
project `RemyDegenne/evalues_research`, which formalizes [EVR26, Note 41, Section 2], rewritten on
the API of LMLExplore.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [KCG16] E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, J. Mach. Learn. Res. 17 (2016), arXiv:1407.4443.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 41, *The lower bound at the bipolar rate, with several arms*.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning
open scoped ENNReal

namespace LMLExplore.Bandits.SeedRule

variable {𝓤 𝓢 α 𝓧 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓢 : MeasurableSpace 𝓢}
  {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧} [DecidableEq α] {R : SeedRule 𝓤 𝓢 α 𝓧}
  {ρ : Measure 𝓤} [IsProbabilityMeasure ρ] {τ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → WithTop ℕ}
  {Y : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℝ≥0∞}

/-- **The transportation lemma for e-variables** [DS26, Corollary 6.6], in the array model. Let `R`
be a seed rule on finitely many sources, with seeds of law `ρ`, `κ` an instance and `Λ` a set of
instances. Let `τ` be a stopping time of the filtration of the run and `Y` a variable known at that
time which is an e-variable at `τ` for `Λ`: `𝔼_ν[Y 𝟙{τ < ⊤}] ≤ 1` for every `ν ∈ Λ`. If `τ` has a
finite mean under `κ`, then `𝔼_κ[log Y] ≤ ⨅ ν ∈ Λ, ∑ a, 𝔼_κ[N_a τ] * klDiv (κ a) (ν a)`, where
`N_a τ` is the number of observations of the source `a` by the time `τ`, with `0 * ⊤ = 0`.

The expected logarithm is Statlib's extended integral. The bound
`LMLExplore.Bandits.SeedRule.eintegral_log_le_designGrowth` by the growth of the designs is sharper.
-/
theorem eintegral_log_le_iInf_sum_mul_klDiv [Fintype α] [MeasurableSingletonClass α]
    (κ : Kernel α 𝓧) [IsMarkovKernel κ] {Λ : Set (Kernel α 𝓧)} (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν)
    (hτ : IsStoppingTime R.runFiltration τ) (hY : Measurable[hτ.measurableSpace] Y)
    (hYΛ : ∀ ν ∈ Λ, ∫⁻ ω in {ω | τ ω ≠ ⊤}, Y ω ∂arrayLaw ρ ν ≤ 1)
    (hτκ : ∫⁻ ω, ENat.toENNReal (τ ω) ∂arrayLaw ρ κ ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (Y ω) ∂arrayLaw ρ κ ≤
      ((⨅ ν ∈ Λ, ∑ a, (∫⁻ ω, (pullCount R.action a (τ ω).untopA ω : ℝ≥0∞)
        ∂arrayLaw ρ κ) * klDiv (κ a) (ν a) : ℝ≥0∞) : EReal) :=
  (eintegral_log_le_designGrowth κ hΛ hτ hY hYΛ hτκ).trans
    ((designGrowth_toNNReal_le_iInf_sum_mul_klDiv
      (Kernel.isProbabilityMeasure_of_mem_image hΛ) _).trans_eq (by rw [iInf_image]))

end LMLExplore.Bandits.SeedRule

namespace Learning

variable {α 𝓧 Ω : Type*} {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧}
  {mΩ : MeasurableSpace Ω} {alg : Algorithm Unit α 𝓧} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
  {R : ℕ → Ω → 𝓧} {P : Measure Ω} {S : Set (Σ n, Hist Unit α 𝓧 n)}

/-- **The transportation lemma for e-variables** [DS26, Corollary 6.6], for an algorithm
and the hitting time `τ` of a stopping rule. Let `alg` be an algorithm on finitely many sources,
run against the instance `κ` (`IsAlgEnvSeq O A R alg (Environment.bandit κ) P`), and let `Λ` be a
set of instances. Let `S` be a stopping rule, a set of histories, with hitting time `τ`, and `G` a
function of the stopped history which is an e-variable at `τ` for `Λ`: under the law
`stoppedHistMeasure alg (Environment.bandit ν) S` of the stopped history against `ν ∈ Λ`, the
expectation of `G` on `S` (where the run stops) is at most `1`. If `τ` has a finite mean, then
`𝔼[log G] ≤ ⨅ ν ∈ Λ, ∑ a, 𝔼[N_a τ] * klDiv (κ a) (ν a)`, where `N_a τ` is the number of pulls of
the source `a` before `τ`, with `0 * ⊤ = 0`. The space of observations is any measurable space.

This is the transportation lemma of bandit theory [KCG16, Lemma 1] for stopping times of finite
mean, written for e-variables at `τ` rather than for events. The bound
`Learning.IsAlgEnvSeq.eintegral_log_le_designGrowth` by the growth of the designs is sharper. -/
theorem IsAlgEnvSeq.eintegral_log_le_iInf_sum_mul_klDiv [Fintype α] [DecidableEq α]
    [StandardBorelSpace α] [IsProbabilityMeasure P] {κ : Kernel α 𝓧} [IsMarkovKernel κ]
    (h : IsAlgEnvSeq O A R alg (Environment.bandit κ) P) {Λ : Set (Kernel α 𝓧)}
    (hΛ : ∀ ν ∈ Λ, IsMarkovKernel ν) (hS : MeasurableSet S)
    {G : (Σ n, Hist Unit α 𝓧 n) → ℝ≥0∞} (hG : Measurable G)
    (hGΛ : ∀ (ν : Kernel α 𝓧) [IsMarkovKernel ν], ν ∈ Λ →
      ∫⁻ x in S, G x ∂stoppedHistMeasure alg (Environment.bandit ν) S ≤ 1)
    (hτ : ∫⁻ ω, ENat.toENNReal (Function.hittingAfter (sigmaHistory O A R · ω) S 0) ∂P ≠ ⊤) :
    ∫ᵉ ω, ENNReal.log (G (stoppedValue (sigmaHistory O A R)
        (fun ω ↦ Function.hittingAfter (sigmaHistory O A R · ω) S 0) ω)) ∂P ≤
      ((⨅ ν ∈ Λ, ∑ a, (∫⁻ ω,
        (pullCount A a (Function.hittingAfter (sigmaHistory O A R · ω) S 0).untopA ω
        : ℝ≥0∞) ∂P) * klDiv (κ a) (ν a) : ℝ≥0∞) : EReal) :=
  (h.eintegral_log_le_designGrowth hΛ hS hG hGΛ hτ).trans
    ((designGrowth_toNNReal_le_iInf_sum_mul_klDiv
      (Kernel.isProbabilityMeasure_of_mem_image hΛ) _).trans_eq (by rw [iInf_image]))

end Learning
