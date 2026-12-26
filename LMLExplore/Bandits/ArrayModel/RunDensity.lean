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

In LML's array model (`Bandits.ArrayModel`), a run of an algorithm reads in its first `t` rounds
some entries `ω.2 i a` of the table of observations: the first `N_a(t)` entries of the row of each
source `a`. For functions `g a` of an observation, one for each source, such as the densities of the
laws of the sources of one instance with respect to those of another, this file defines the product
`Bandits.ArrayModel.runDensity alg g t ω` of the `g a (ω.2 i a)` over these entries.

## Main definitions

* `Bandits.ArrayModel.runDensity alg g t`: the product of `g` over the observations of the first
  `t` rounds, `∏ s < t, g (action alg s) (reward alg s)`.

## Main statements

* `Bandits.ArrayModel.runDensity_eq_prod_prod`: it is the product over the sources `a` of the
  products of `g a (ω.2 i a)` over the entries `i < N_a(t)` that the run has read, for a finite set
  of sources that contains the sources observed.
* `Bandits.ArrayModel.adapted_runDensity`: for countably many sources and measurable `g a`, it is
  adapted to the filtration of the run (`Bandits.ArrayModel.runFiltration`).

## Implementation notes

The definition takes the product over the rounds, which makes sense for any number of sources, and
`runDensity_eq_prod_prod` rewrites it over the entries of the table for any finite set of sources
that contains the sources observed, such as `Finset.univ` for finitely many sources.

At a stopping time `τ` of the filtration of the run, the product over the entries read by the time
`τ` is `stoppedValue (runDensity alg g) τ`. By `adapted_runDensity` and
`Adapted.measurable_stoppedValue`, it is measurable for the σ-algebra of `τ`.

The product over the entries of the table is adapted from
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Table.lean` and
`EValuesResearch/Results/SingleLetterRate/StoppingTime.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where it is stated for finitely many sources and an array of numbers of entries.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset
open scoped ENNReal

namespace Bandits.ArrayModel

variable {α 𝓧 : Type*} [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [StandardBorelSpace α] {m𝓧 : MeasurableSpace 𝓧} {alg : Algorithm Unit α 𝓧}
  {g : α → 𝓧 → ℝ≥0∞} {t : ℕ} {ω : ProbSpace α 𝓧}

/-- The **product of densities along a run**: the product over the first `t` rounds of `g a x`,
where `a` is the source and `x` the observation of the round. By `runDensity_eq_prod_prod`, it is
the product of the `g a (ω.2 i a)` over the entries `(i, a)` of the table that these rounds
read. -/
noncomputable def runDensity (alg : Algorithm Unit α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ)
    (ω : ProbSpace α 𝓧) : ℝ≥0∞ :=
  ∏ s ∈ range t, g (action alg s ω) (reward alg s ω)

/-- The defining formula of `runDensity`. -/
lemma runDensity_def (alg : Algorithm Unit α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ) (ω : ProbSpace α 𝓧) :
    runDensity alg g t ω = ∏ s ∈ range t, g (action alg s ω) (reward alg s ω) :=
  (rfl)

@[simp]
lemma runDensity_zero (alg : Algorithm Unit α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (ω : ProbSpace α 𝓧) :
    runDensity alg g 0 ω = 1 := by
  rw [runDensity_def, prod_range_zero]

lemma runDensity_add_one (alg : Algorithm Unit α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ)
    (ω : ProbSpace α 𝓧) :
    runDensity alg g (t + 1) ω = runDensity alg g t ω * g (action alg t ω) (reward alg t ω) := by
  simp only [runDensity_def, prod_range_succ]

/-- **The product along a run is the product over the entries that it reads.** The product
`runDensity alg g t` is the product over the sources `a` of the products of `g a (ω.2 i a)` over the
observations of `a` read in the first `t` rounds. The product over the sources is over any finite
set that contains the sources of these rounds. -/
lemma runDensity_eq_prod_prod (alg : Algorithm Unit α 𝓧) (g : α → 𝓧 → ℝ≥0∞) {S : Finset α}
    (hS : ∀ s < t, action alg s ω ∈ S) :
    runDensity alg g t ω =
      ∏ a ∈ S, ∏ i ∈ range (pullCount (action alg) a t ω), g a (ω.2 i a) := by
  rw [runDensity_def, prod_range_action_reward alg g hS]

/-- The product `runDensity alg g t` is a function of the history of the first `t` rounds. -/
lemma runDensity_eq_prod_hist (alg : Algorithm Unit α 𝓧) (g : α → 𝓧 → ℝ≥0∞) (t : ℕ)
    (ω : ProbSpace α 𝓧) :
    runDensity alg g t ω = ∏ i, g (hist alg ω t i).action (hist alg ω t i).feedback := by
  simp only [runDensity_def, hist_eq, Round.action_mk, Round.feedback_mk]
  exact (Fin.prod_univ_eq_prod_range (fun s ↦ g (action alg s ω) (reward alg s ω)) t).symm

variable [Countable α]

/-- For countably many sources and measurable functions `g a`, the product of `g` along a run is
adapted to the filtration of the run. -/
lemma adapted_runDensity (alg : Algorithm Unit α 𝓧) (hg : ∀ a, Measurable (g a)) :
    Adapted (runFiltration alg) (runDensity alg g) := fun t ↦ by
  rw [funext (runDensity_eq_prod_hist alg g t)]
  exact (LMLExplore.measurable_prod_round (measurable_from_prod_countable_right hg) t).comp
    (measurable_hist_runFiltration alg le_rfl)

/-- For countably many sources and measurable functions `g a`, the product of `g` along a run is
measurable. -/
@[fun_prop]
lemma measurable_runDensity (alg : Algorithm Unit α 𝓧) (hg : ∀ a, Measurable (g a)) (t : ℕ) :
    Measurable (runDensity alg g t) :=
  (adapted_runDensity alg hg t).mono ((runFiltration alg).le t) le_rfl

end Bandits.ArrayModel
