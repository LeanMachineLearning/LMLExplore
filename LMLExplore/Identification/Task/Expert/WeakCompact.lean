/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Expert.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.EValues.BipolarRate.Design.WeakCompact
import LMLExplore.Identification.Task.Expert.TestFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import LMLExplore.Topology.Bases

/-!
# Experts that determine `D*` where the alternatives lie in a weakly compact set

For an identification task with at least one arm and a nonempty countable set of answers, write
`D*(θ, ¬i)` for the rate of the designs of the laws of the arms at the model `θ` against the laws
of the arms at the alternatives to the answer `i`. Let the observations live in a separable
pseudo-metrizable space `𝓨` with its Borel σ-algebra, and give `α → ProbabilityMeasure 𝓨` the
product of the topologies of convergence in distribution. One sequence of experts, depending on
the task only, determines `D*` at every model `θ` for the answer `i` such that the laws of the
arms at the alternatives to `i` lie in a compact set `K` of instances and, at the laws of the arms
at `θ`, `Ψ_w = ⨅ λ, ∑ a, w a KL(ν_a(θ), λ a)` is the same for `λ` in `K` and for `λ` the laws at
the alternatives to `i`, for every allocation `w` with rational coordinates [DS26, Corollary 6.19].
Compact sets of alternatives are the case of `K` the set of their laws.

At such a model `D* = D(θ, ¬i)`, and `D* = 1 / T*(θ)` when `i` is the single correct answer
(`LMLExplore.Identification.IdentTask.designRate_eq_answerValue_of_isCompact`,
`LMLExplore.Identification.IdentTask.designRate_eq_inv_charTime_of_isCompact`). The growth of the
designs is `D(x) = Ψ_x` when the infima are the same at all the allocations
(`ProbabilityTheory.designGrowth_eq_weightedKLInf_of_isCompact`).

## Main statements

* `IdentTask.exists_isExpert_determinesDesignRate_of_isCompact`, in the namespace
  `LMLExplore.Identification`: one sequence of experts determines `D*` at every model whose
  alternatives lie in a weakly compact set with the same weighted entropy infima.

## Implementation notes

The statement and proof are adapted from `EValuesResearch/Results/DesignWeak.lean` (commit
`cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore. The experts are those of a countable set of bounded continuous test functions whose
integrals induce the topology of convergence in distribution, which is second countable
(`MeasureTheory.instSecondCountableTopologyProbabilityMeasure`). [EVR26, Note 55] assumes a
metrizable space.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Corollary 9.
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} [TopologicalSpace 𝓨]
  [PseudoMetrizableSpace 𝓨] [SeparableSpace 𝓨] [MeasurableSpace 𝓨] [BorelSpace 𝓨]
  (task : IdentTask α Θ ℐ 𝓨)

/-- **Experts for the models whose alternatives lie in a weakly compact set** [DS26, Corollary
6.19]. Let the task have at least one arm and a nonempty countable set of answers. On a separable
pseudo-metrizable observation space with its Borel σ-algebra, some sequence of experts, depending on
the task only, determines `D*` at every model `θ` for the answer `i` such that the laws of the arms
at the alternatives to `i` lie in a set `K` of instances that is compact for the product of the
topologies of convergence in distribution, with
`⨅ λ ∈ K, ∑ a, w a KL(ν_a(θ), λ a) = ⨅ λ ∈ ¬i, ∑ a, w a KL(ν_a(θ), ν_a(λ))` for every allocation `w`
with rational coordinates. -/ theorem exists_isExpert_determinesDesignRate_of_isCompact [Nonempty α]
[Countable ℐ]
    [Nonempty ℐ] :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧ ∀ (θ : Θ) (i : ℐ)
        (K : Set (α → ProbabilityMeasure 𝓨)), IsCompact K →
        (fun θ' a ↦ task.ν θ' a) '' task.alt i ⊆ (fun ν a ↦ (ν a : Measure 𝓨)) '' K →
        (∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
          weightedKLInf (fun a ↦ task.ν θ a) ((fun ν a ↦ (ν a : Measure 𝓨)) '' K)
              (fun a ↦ (w a).toNNReal) =
            weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
              (fun a ↦ (w a).toNNReal)) →
        task.DeterminesDesignRate j S g θ i := by
  obtain ⟨s, hsc, hs⟩ := (ProbabilityMeasure.isInducing_integral_boundedContinuousFunction
    (X := 𝓨)).exists_countable_isInducing
  have : Countable s := hsc.to_subtype
  obtain ⟨j, S, g, hg, hdet⟩ := task.exists_isExpert_determinesDesignRate_of_testEnvelope_eq
    (G := fun _ ↦ Set.range fun f : s ↦ ((f : 𝓨 →ᵇ ℝ) : 𝓨 → ℝ)) (fun _ ↦ Set.countable_range _)
    (fun _ ↦ Set.forall_mem_range.2 fun f ↦ f.val.continuous.measurable)
    (fun _ _ _ _ ↦ Set.forall_mem_range.2 fun f ↦ f.val.integrable _)
  exact ⟨j, S, g, hg, fun θ i K hK hΛK hw ↦ hdet θ i fun w hw_mem hwq ↦
    testEnvelope_eq_weightedKLInf_of_isCompact hs hK hΛK (hw w hw_mem hwq)⟩

end LMLExplore.Identification.IdentTask
