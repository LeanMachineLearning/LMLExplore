/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.TransportationCost
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Statistics.ExponentialFamily.Basic
import LMLExplore.Identification.Task.Continuity
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.KullbackLeibler

/-!
# The cost of the alternatives on exponential families with vector statistics

Consider an identification task and a set `S` of models at which every arm `a` has a law in an
exponential family with a vector statistic: for a measure `ρ a` and a statistic `T a` with values in
a finite-dimensional real inner product space `E a`, the law of the arm `a` at the model `θ ∈ S` is
the member of natural parameter `η θ a` of the family of `ρ a` and `T a`, in the interior of
`TauCeti.naturalParameterSpace (ρ a) (T a)`. This is the setting of
`LMLExplore/Identification/Task/DesignRate/VecExpFamily.lean`. Let the alternatives to the answer
`i` be in `S`. If the natural parameters are continuous functions of the model on `S`, then the
relative entropies `θ ↦ KL(ν_a(θ), ν_a(θ'))` are finite and continuous on `S` for every `θ' ∈ S`,
and the cost `(θ, w) ↦ D(θ, w, ¬i)` of the alternatives is upper semicontinuous on `S ×ˢ univ`.

This is the hypothesis of `LMLExplore/Identification/Task/OptAllocSelection.lean`, which gives
measurable plug-in targets `w(θ)`. The targets of a tracking algorithm on exponential families are
their values at an estimate of the model with values in `S`. When the models are the vectors of
natural parameters, `Learning.expFamilyEstimate` is such an estimate if its default value `η₀` is in
the interiors of the sets `TauCeti.naturalParameterSpace (ρ a) (T a)` and `S` contains all the
vectors in these interiors.

## Main statements

* `LMLExplore.Identification.IdentTask.upperSemicontinuousOn_altCost_exponentialFamilyMeasure`: the
  upper semicontinuity of the cost of the alternatives to an answer `i` on `S ×ˢ univ`, if these
  alternatives are in `S` and the natural parameters, in the interiors, are continuous on `S`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyPlugIn.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the models are the vectors of natural
parameters of regular minimal families.
-/

public section

open MeasureTheory InformationTheory Set TauCeti

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {E : α → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [∀ a, FiniteDimensional ℝ (E a)] {task : IdentTask α Θ ℐ 𝓨} {ρ : α → Measure 𝓨}
  {T : (a : α) → 𝓨 → E a} [TopologicalSpace Θ] {η : Θ → (a : α) → E a} {S : Set Θ} {i : ℐ}

/-- **The cost of the alternatives is upper semicontinuous on exponential families.** At the models
`θ` of a set `S`, let the finitely many arms have laws in exponential families with statistics in
finite-dimensional real inner product spaces, with natural parameters `η θ a` in the interiors of
`naturalParameterSpace (ρ a) (T a)` that are continuous functions of `θ` on `S`, and let the
alternatives to `i` be in `S`. Then `(θ, w) ↦ D(θ, w, ¬i)` is upper semicontinuous on
`S ×ˢ univ`. -/
theorem upperSemicontinuousOn_altCost_exponentialFamilyMeasure
    (hν : ∀ θ ∈ S, ∀ a, task.ν θ a = exponentialFamilyMeasure (ρ a) (T a) (η θ a))
    (hη : ∀ θ ∈ S, ∀ a, η θ a ∈ interior (naturalParameterSpace (ρ a) (T a)))
    (hη_cont : ContinuousOn η S) (h_alt : task.alt i ⊆ S) :
    UpperSemicontinuousOn (fun p : Θ × (α → ℝ) ↦ task.altCost p.1 p.2 i) (S ×ˢ univ) := by
  simp_rw [altCost_def]
  refine task.upperSemicontinuousOn_biInf_cost (fun θ' hθ' a ↦ ?_) fun θ' hθ' θ hθ a ↦ ?_
  · have hθ'a := interior_subset (hη θ' (h_alt hθ') a)
    refine ContinuousOn.congr ?_ fun θ hθ ↦ by rw [hν θ hθ a, hν θ' (h_alt hθ') a]
    exact (Measure.continuousOn_klDiv_exponentialFamilyMeasure_left hθ'a).comp
      ((continuous_apply a).comp_continuousOn hη_cont) fun θ hθ ↦ hη θ hθ a
  · have hθ'a := interior_subset (hη θ' (h_alt hθ') a)
    rw [hν θ hθ a, hν θ' (h_alt hθ') a, Measure.klDiv_exponentialFamilyMeasure (hη θ hθ a) hθ'a]
    exact ENNReal.ofReal_ne_top

end LMLExplore.Identification.IdentTask
