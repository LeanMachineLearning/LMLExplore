/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Expert.Basic
public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Basic
import LMLExplore.Identification.Task.DesignRate.VecExpFamily
import LMLExplore.Identification.Task.Expert.TestFunction
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Experts for tasks on exponential families with vector statistics

Consider an identification task with countably many answers, at least one, and finitely many arms,
at least one, and a set `S` of models at which every arm has a law in an exponential family with a
measurable vector statistic, with a natural parameter in the interior of the natural parameters
(`LMLExplore/Identification/Task/DesignRate/VecExpFamily.lean`). Let the alternatives to every
answer be in `S`. One sequence of experts determines the rate `D*(θ, ¬i)` of the designs at every
model `θ ∈ S`, for every answer `i`: the experts of the boxes of the coordinates of the statistics
in orthonormal bases (`LMLExplore/Identification/Task/Expert/TestFunction.lean`), of which the
envelopes are the costs of the alternatives.

## Main statements

* `LMLExplore.Identification.IdentTask.exists_isExpert_determinesDesignRate_vecExpFamily`: one
  sequence of experts determines `D*` at every model of `S`, for every answer.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {E : α → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [∀ a, FiniteDimensional ℝ (E a)] [∀ a, MeasurableSpace (E a)] [∀ a, BorelSpace (E a)]
  (task : IdentTask α Θ ℐ 𝓨) {ρ : α → Measure 𝓨} {T : (a : α) → 𝓨 → E a} {η : Θ → (a : α) → E a}
  {S : Set Θ}

/-- **Experts for arms with vector statistics** [EVR26, Note 71]. For a task with at least one arm
and a nonempty countable set of answers, whose arms are at the models of `S` in exponential families
with measurable vector statistics, with natural parameters in the interior, let the alternatives to
every answer be in `S`. Some sequence of experts, depending on the task and the statistics only,
determines `D*` at every model of `S`, for every answer. -/
theorem exists_isExpert_determinesDesignRate_vecExpFamily [Nonempty α] [Countable ℐ] [Nonempty ℐ]
    (hT : ∀ a, Measurable (T a))
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = (ρ a).vecExpFamily (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior ((ρ a).vecIntegrableExpSet (T a)))
    (h_alt : ∀ j, task.alt j ⊆ S) :
    ∃ (j : ℕ → ℐ) (N : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (N e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (N e) (g e)) ∧
        ∀ θ ∈ S, ∀ i, task.DeterminesDesignRate j N g θ i := by
  have b (a : α) := stdOrthonormalBasis ℝ (E a)
  obtain ⟨j, N, g, hg, h⟩ := task.exists_isExpert_determinesDesignRate_of_testEnvelope_eq
    (G := fun a ↦ range fun j y ↦ ⟪b a j, T a y⟫) (fun a ↦ countable_range _)
    (by rintro a _ ⟨j, rfl⟩; exact (hT a).const_inner)
    (by rintro i θ hθ a _ ⟨j, rfl⟩; exact integrable_inner_vecExpFamily b hν hη (h_alt i hθ) a j)
  exact ⟨j, N, g, hg, fun θ hθ i ↦ h θ i fun w _ _ ↦
    testEnvelope_eq_weightedKLInf_vecExpFamily b hν hη (h_alt i) hθ _⟩

end LMLExplore.Identification.IdentTask
