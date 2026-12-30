/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.Filtration
import LMLExplore.Bandits.ArrayModel.Basic
import LMLExplore.SequentialLearning.HistoryDensity

/-!
# Products of densities along a run in the array model

In the array model of a seed rule `R` (`LMLExplore.Bandits.SeedRule`), a run reads in its first `t`
rounds some entries `ω.2 i a` of the table of feedbacks: the first `N_a(t)` entries of the row of
each action `a`. For functions `g a` of a feedback, one for each action, such as the densities of
the laws of the actions of one instance with respect to those of another, this file defines the
product `LMLExplore.Bandits.SeedRule.runDensity R g t ω` of the `g a (ω.2 i a)` over these entries.

## Main definitions

* `LMLExplore.Bandits.SeedRule.runDensity R g t`: the product of `g` over the feedbacks of the first
  `t` rounds, `∏ s < t, g (R.action s) (R.feedback s)`.

## Main statements

* `LMLExplore.Bandits.SeedRule.runDensity_eq_prod_prod`: it is the product over the actions `a` of
  the products of `g a (ω.2 i a)` over the entries `i < N_a(t)` that the run has read, for a finite
  set of actions that contains the actions played;
  `LMLExplore.Bandits.SeedRule.runDensity_eq_tableProd`: for finitely many actions, it is the
  product `ProbabilityTheory.tableProd` over these entries.
* `LMLExplore.Bandits.SeedRule.adapted_runDensity`: for countably many actions with measurable
  singletons and measurable `g a`, it is adapted to the filtration of the run
  (`LMLExplore.Bandits.SeedRule.runFiltration`).

## Implementation notes

The definition takes the product over the rounds, which makes sense for any number of actions, and
`runDensity_eq_prod_prod` rewrites it over the entries of the table for any finite set of actions
that contains the actions played, such as `Finset.univ` for finitely many actions.

At a stopping time `τ` of the filtration of the run, the product over the entries read by the time
`τ` is `stoppedValue (R.runDensity g) τ`. By `adapted_runDensity` and
`Adapted.measurable_stoppedValue`, it is measurable for the σ-algebra of `τ`.

The product over the entries of the table is adapted from
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Table.lean` and
`EValuesResearch/Results/SingleLetterRate/StoppingTime.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where it is stated for finitely many sources and an array of numbers of entries.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset
open scoped ENNReal

namespace LMLExplore.Bandits.SeedRule

variable {𝓤 𝓢 α 𝓧 : Type*} {m𝓤 : MeasurableSpace 𝓤} {m𝓢 : MeasurableSpace 𝓢}
  {mα : MeasurableSpace α} {m𝓧 : MeasurableSpace 𝓧} [DecidableEq α] {g : α → 𝓧 → ℝ≥0∞} {t : ℕ}
  {ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)}

/-- The **product of densities along a run**: the product over the first `t` rounds of `g a x`,
where `a` is the action and `x` the feedback of the round. By `runDensity_eq_prod_prod`, it is
the product of the `g a (ω.2 i a)` over the entries `(i, a)` of the table that these rounds
read. -/
noncomputable def runDensity (R : SeedRule 𝓤 𝓢 α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ)
    (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) : ℝ≥0∞ :=
  ∏ s ∈ range t, g (R.action s ω) (R.feedback s ω)

/-- The defining formula of `runDensity`. -/
lemma runDensity_def (R : SeedRule 𝓤 𝓢 α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    R.runDensity g t ω = ∏ s ∈ range t, g (R.action s ω) (R.feedback s ω) :=
  (rfl)

@[simp]
lemma runDensity_zero (R : SeedRule 𝓤 𝓢 α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    R.runDensity g 0 ω = 1 := by
  rw [runDensity_def, prod_range_zero]

lemma runDensity_add_one (R : SeedRule 𝓤 𝓢 α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ)
    (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    R.runDensity g (t + 1) ω = R.runDensity g t ω * g (R.action t ω) (R.feedback t ω) := by
  simp only [runDensity_def, prod_range_succ]

/-- **The product along a run is the product over the entries that it reads.** The product
`R.runDensity g t` is the product over the actions `a` of the products of `g a (ω.2 i a)` over the
feedbacks of `a` read in the first `t` rounds. The product over the actions is over any finite
set that contains the actions of these rounds. -/
lemma runDensity_eq_prod_prod (R : SeedRule 𝓤 𝓢 α 𝓧) (g : α → 𝓧 → ℝ≥0∞) {S : Finset α}
    (hS : ∀ s < t, R.action s ω ∈ S) :
    R.runDensity g t ω =
      ∏ a ∈ S, ∏ i ∈ range (pullCount R.action a t ω), g a (ω.2 i a) := by
  rw [runDensity_def, R.prod_range_action_feedback g hS]

/-- For finitely many actions, the product `R.runDensity g t` is the product
`ProbabilityTheory.tableProd` of `g` over the feedbacks of each action read in the first `t`
rounds. -/
lemma runDensity_eq_tableProd [Fintype α] (R : SeedRule 𝓤 𝓢 α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ)
    (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    R.runDensity g t ω = tableProd g (fun a ↦ pullCount R.action a t ω) ω.2 := by
  rw [R.runDensity_eq_prod_prod g fun _ _ ↦ mem_univ _, tableProd_def]

/-- The product `R.runDensity g t` is a function of the history of the first `t` rounds. -/
lemma runDensity_eq_prod_hist (R : SeedRule 𝓤 𝓢 α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ)
    (ω : (ℕ → 𝓤) × (ℕ → α → 𝓧)) :
    R.runDensity g t ω = ∏ i, g (R.hist ω t i).action (R.hist ω t i).feedback := by
  simp only [runDensity_def, hist_eq_history, history_apply, Round.action_mk, Round.feedback_mk]
  exact (Fin.prod_univ_eq_prod_range (fun s ↦ g (R.action s ω) (R.feedback s ω)) t).symm

variable [Countable α] [MeasurableSingletonClass α]

/-- For countably many actions and measurable functions `g a`, the product of `g` along a run is
adapted to the filtration of the run. -/
lemma adapted_runDensity (R : SeedRule 𝓤 𝓢 α 𝓧) (hg : ∀ a, Measurable (g a)) :
    Adapted R.runFiltration (R.runDensity g) := fun t ↦ by
  rw [funext (R.runDensity_eq_prod_hist g t)]
  exact (measurable_prod_round (measurable_from_prod_countable_right hg) t).comp
    (R.measurable_hist_runFiltration le_rfl)

/-- For countably many actions and measurable functions `g a`, the product of `g` along a run is
measurable. -/
@[fun_prop]
lemma measurable_runDensity (R : SeedRule 𝓤 𝓢 α 𝓧) (hg : ∀ a, Measurable (g a)) (t : ℕ) :
    Measurable (R.runDensity g t) :=
  (R.adapted_runDensity hg t).mono (R.runFiltration.le t) le_rfl

end LMLExplore.Bandits.SeedRule
