/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.Expert.Basic
public import LMLExplore.Identification.Task.TransportationCost
public import LMLExplore.Probability.Distributions.ExponentialFamily.Mean
import LMLExplore.Identification.Task.DesignRate.ExpFamily
import LMLExplore.Identification.Task.Expert.TestFunction

/-!
# Experts that determine `D*` in exponential families

For an identification task, write `D*(θ, ¬i)` for the rate of the designs of the laws of the arms
at the model `θ` against the laws of the arms at the alternatives to the answer `i`. Let the task
have countably many answers, at least one, and finitely many arms, at least one, and be on vectors
of means of per-arm exponential families: for every arm `a`, `S a` is a set of means of the
exponential family of a measure `ρ a` and a measurable statistic `T a`, the law of the arm `a` at a
vector of means `μ ∈ ∏ a, S a` is the member of mean `μ a` of that family, and the alternatives to
all the answers are vectors of means in `∏ a, S a`.

One sequence of experts, depending on the task and the statistics only, determines `D*` at every
vector of means `θ` for the answer `i` such that every `S a` is a neighbourhood of `θ a` and
`θ' ↦ D(θ', w, ¬i)` is lower semicontinuous at `θ` on `∏ a, S a` for every allocation `w` with
rational coordinates (`LMLExplore.Identification.IdentTask.DeterminesDesignRate`), which generalizes
[EVR26, Note 55, Corollary 10]. Its experts are those of the boxes of the statistics `T a`, the only
test functions (`LMLExplore/Identification/Task/Expert/TestFunction.lean`): at such a `θ` the
envelope of the statistics is the cost of the alternatives
(`LMLExplore.Identification.IdentTask.testEnvelope_eq_weightedKLInf_expFamily`). There
`D* = D(θ, ¬i)`, and `D* = 1 / T*(θ)` when `i` is the single correct answer of `θ`
(`LMLExplore.Identification.IdentTask.designRate_eq_inv_charTime_expFamily`).

When every `S a` is the set of all the means of the family and the divergence `d_a(y, z)` is
unbounded as `z` moves away from `y` on either side within the means, these experts determine `D*`
at every vector of means, for every answer.

## Main statements

In the namespace `LMLExplore.Identification`:

* `IdentTask.exists_isExpert_determinesDesignRate_expFamily`: one sequence of experts determines
  `D*` at the vectors of means, for the answers, at which the costs of the alternatives are lower
  semicontinuous.
* `IdentTask.exists_isExpert_determinesDesignRate_expFamily_of_unbounded`: for divergences unbounded
  on each side of every mean, one sequence of experts determines `D*` at every vector of means, for
  every answer.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignExpFamily.lean` (commit
`cb8238f`) in the paper project `RemyDegenne/evalues_research`, which treats best arm
identification in one exponential family, rewritten on the API of LMLExplore for every task on
per-arm exponential families.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Corollary 10.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace LMLExplore.Identification.IdentTask

variable {α ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α (α → ℝ) ℐ 𝓨) {ρ : α → Measure 𝓨} {T : α → 𝓨 → ℝ} {S : α → Set ℝ}

/-- One sequence of experts determines `D*` at every model and answer at which the envelope of the
statistics is `Ψ_w` for the allocations `w` with rational coordinates. -/
private lemma exists_isExpert_determinesDesignRate_expFamily_of_testEnvelope_eq [Nonempty α]
    [Countable ℐ] [Nonempty ℐ] (hT : ∀ a, Measurable (T a))
    (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ j, ∀ θ ∈ task.alt j, ∀ a, θ a ∈ S a) :
    ∃ (j : ℕ → ℐ) (N : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (N e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (N e) (g e)) ∧ ∀ θ i,
        (∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ range ((↑) : ℚ → ℝ)) →
          testEnvelope (fun a ↦ {T a}) (fun a ↦ task.ν θ a)
              ((fun θ' a ↦ task.ν θ' a) '' task.alt i) (fun a ↦ (w a).toNNReal) =
            weightedKLInf (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' task.alt i)
              (fun a ↦ (w a).toNNReal)) →
        task.DeterminesDesignRate j N g θ i :=
  task.exists_isExpert_determinesDesignRate_of_testEnvelope_eq (fun _ ↦ countable_singleton _)
    (by simpa using hT)
    fun j θ hθ ↦ by simpa using integrable_statistic_expFamily hS hν (h_alt j θ hθ)

/-- **Experts for exponential families**, generalizing [EVR26, Note 55, Corollary 10] to every task.
For a task with countably many answers on per-arm exponential families with measurable statistics,
let the alternatives to every answer be in `∏ a, S a`. Some sequence of experts, depending on the
task and the statistics only, determines `D*` at every vector of means `θ` for the answer `i` such
that `S a` is a neighbourhood of `θ a` for every arm `a` and `θ' ↦ D(θ', w, ¬i)` is lower
semicontinuous at `θ` on `∏ a, S a` for every allocation `w` with rational coordinates. -/
theorem exists_isExpert_determinesDesignRate_expFamily [Nonempty α] [Countable ℐ] [Nonempty ℐ]
    (hT : ∀ a, Measurable (T a)) (hS : ∀ a, S a ⊆ (ρ a).expFamilyMeans (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ S a) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_alt : ∀ j, ∀ θ ∈ task.alt j, ∀ a, θ a ∈ S a) :
    ∃ (j : ℕ → ℐ) (N : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (N e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (N e) (g e)) ∧ ∀ θ i, (∀ a, S a ∈ 𝓝 (θ a)) →
        (∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ range ((↑) : ℚ → ℝ)) →
          LowerSemicontinuousWithinAt (fun θ' ↦ task.altCost θ' w i) (univ.pi S) θ) →
        task.DeterminesDesignRate j N g θ i := by
  obtain ⟨j, N, g, hg, h⟩ :=
    task.exists_isExpert_determinesDesignRate_expFamily_of_testEnvelope_eq hT hS hν h_alt
  exact ⟨j, N, g, hg, fun θ i hθ hlsc ↦ h θ i fun w hw hwq ↦
    testEnvelope_eq_weightedKLInf_expFamily hS hν (h_alt i) hθ (hlsc w hw hwq)⟩

/-- **Experts for exponential families with unbounded divergences.** For a task with countably many
answers on per-arm exponential families with measurable statistics whose divergences `d_a(y, z)` are
unbounded as `z` moves away from `y` on either side within the means, let the alternatives to every
answer be vectors of means. Some sequence of experts, depending on the task and the statistics only,
determines `D*` at every vector of means, for every answer. -/
theorem exists_isExpert_determinesDesignRate_expFamily_of_unbounded [Nonempty α] [Countable ℐ]
    [Nonempty ℐ] (hT : ∀ a, Measurable (T a))
    (hν : ∀ μ : α → ℝ, (∀ a, μ a ∈ (ρ a).expFamilyMeans (T a)) →
      ∀ a, task.ν μ a = (ρ a).expFamily (T a) ((ρ a).natParam (T a) (μ a)))
    (h_lt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), z < y ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_gt : ∀ a, ∀ y ∈ (ρ a).expFamilyMeans (T a), ∀ r : ℝ,
      ∃ z ∈ (ρ a).expFamilyMeans (T a), y < z ∧ r < (ρ a).expFamilyDiv (T a) y z)
    (h_alt : ∀ j, ∀ θ ∈ task.alt j, ∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) :
    ∃ (j : ℕ → ℐ) (N : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (N e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (N e) (g e)) ∧
        ∀ θ : α → ℝ, (∀ a, θ a ∈ (ρ a).expFamilyMeans (T a)) →
          ∀ i, task.DeterminesDesignRate j N g θ i := by
  obtain ⟨j, N, g, hg, h⟩ := task.exists_isExpert_determinesDesignRate_expFamily_of_testEnvelope_eq
    hT (fun _ ↦ subset_rfl) hν h_alt
  exact ⟨j, N, g, hg, fun θ hθ i ↦ h θ i fun w _ _ ↦
    testEnvelope_eq_weightedKLInf_expFamily_of_unbounded hν h_lt h_gt (h_alt i) hθ w⟩

end LMLExplore.Identification.IdentTask
