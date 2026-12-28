/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.CorrectnessOnStop
import LMLExplore.Identification.ChangeOfMeasure

/-!
# `δ`-correct algorithms at the limits of the alternatives

The alternatives to an answer `i` of an identification task are the admissible models for which `i`
is not correct. An algorithm that is `δ`-correct when it stops answers `i` with probability at most
`δ` on each of them. The lower bounds on its sample complexity compare a model with its closest
alternatives, which are often in the closure of the set of alternatives and not in this set: for
best arm identification, where the admissible models have a unique best arm, they are models in
which two arms are tied for the best, and `δ`-correctness says nothing about them.

This file proves that the bound extends to these models: if the topology of the space of models is
first countable and the arm laws of the task have densities with respect to fixed laws, lower
semicontinuous in the model, then the algorithm stops and answers `i` with probability at most `δ`
on every model of the closure of the alternatives to `i`. This is Fatou's lemma for the likelihood
ratio of the stopped history.

## Main statements

* `IdentTask.IsDeltaCorrectOnStop.measureReal_histOutputMeasure_le_of_mem_closure_alt`: the bound on
  the closure of the alternatives, for a first-countable space of models and arm laws with densities
  that are lower semicontinuous in the model.

## Implementation notes

The densities are only required at the model of interest and at the alternatives to `i`. This covers
tasks whose arm laws are given by a formula on a part of the models, such as the restriction of a
task to the domain of an exponential family.

The statement is adapted from the lemma `setLIntegral_exp_neg_histLogLR_le` of
`EValuesResearch/Results/SecondOrderIdentification/Lemmas.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, which is about the best arm of Gaussian arms of variance one and approximates the
limit model by an explicit sequence.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 67 and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory ProbabilityTheory Learning Filter Topology

open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  {mℐ : MeasurableSpace ℐ} {task : IdentTask α Θ ℐ 𝓨} {A : IdentAlg Unit α 𝓨 ℐ} {δ : ℝ}
  {θ : Θ} {i : ℐ}

/-- **An algorithm that is `δ`-correct when it stops errs with probability at most `δ` at the limits
of the alternatives** [EVR26, Note 67, Lemma 2]. Let the space of models `Θ` have a first-countable
topology, let the singletons of the space of answers be measurable, and let `θ` be a model in the
closure of the alternatives to the answer `i`. Suppose that at `θ` and at every alternative `θ'` to
`i`, the law of every arm `a` has the density `g θ' a` with respect to a law `ν₀ a`, where `g θ'` is
measurable in the arm and the observation, and that for every arm `a` and every observation `y`, the
density `g θ' a y` is lower semicontinuous at `θ` as a function of `θ'` in the set of alternatives.
Then on `θ`, the algorithm stops and answers `i` with probability at most `δ`. The model `θ` need
not be admissible. -/
theorem IsDeltaCorrectOnStop.measureReal_histOutputMeasure_le_of_mem_closure_alt
    [TopologicalSpace Θ] [FirstCountableTopology Θ] [MeasurableSingletonClass ℐ]
    (h : task.IsDeltaCorrectOnStop A δ) {ν₀ : Kernel α 𝓨} [IsMarkovKernel ν₀]
    {g : Θ → α → 𝓨 → ℝ≥0∞}
    (hg : ∀ θ' ∈ insert θ (task.alt i), Measurable (Function.uncurry (g θ')))
    (hν : ∀ θ' ∈ insert θ (task.alt i), ∀ a, task.ν θ' a = (ν₀ a).withDensity (g θ' a))
    (hlsc : ∀ a y, LowerSemicontinuousWithinAt (fun θ' ↦ g θ' a y) (task.alt i) θ)
    (hθ : θ ∈ closure (task.alt i)) :
    (histOutputMeasure A (Environment.bandit (task.ν θ))).real {p | p.1 ∈ A.stopSet ∧ p.2 = i}
      ≤ δ := by
  -- the filter of the neighbourhoods of `θ` in the set of alternatives
  set l : Filter (task.alt i) := Filter.comap (↑) (𝓝 θ)
  have hl : l.NeBot := mem_closure_iff_comap_neBot.1 hθ
  have hreal (θ' : task.alt i) := h.measureReal_histOutputMeasure_le θ'.property
  obtain ⟨θ₀⟩ := hl.nonempty
  have hδ : 0 ≤ δ := measureReal_nonneg.trans (hreal θ₀)
  have hle (θ' : task.alt i) : histOutputMeasure A (Environment.bandit (task.ν θ'))
      {p | p.1 ∈ A.stopSet ∧ p.2 = i} ≤ ENNReal.ofReal δ :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ).2 (hreal θ')
  refine ENNReal.toReal_le_of_le_ofReal hδ ?_
  refine (histOutputMeasure_bandit_le_liminf (l := l) (κ' := fun θ' ↦ task.ν θ')
    (hg θ (Set.mem_insert θ _)) (hν θ (Set.mem_insert θ _))
    (fun θ' ↦ hg θ' (Set.mem_insert_of_mem θ θ'.property))
    (fun θ' ↦ hν θ' (Set.mem_insert_of_mem θ θ'.property)) (fun a y ↦ ?_)
    (A.measurableSet_mem_stopSet_and_eq i) fun p hp ↦ hp.1).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hle).frequently)
  refine (lowerSemicontinuousWithinAt_iff_le_liminf.1 (hlsc a y)).trans_eq ?_
  rw [nhdsWithin, ← map_comap_setCoe_val, ← liminf_comp, Function.comp_def]

end LMLExplore.Identification.IdentTask
