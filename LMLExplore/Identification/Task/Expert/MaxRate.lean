/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.DesignRate.Basic
public import LMLExplore.Identification.Task.Expert.Basic
import LMLExplore.Identification.Task.Expert.Countable

/-!
# Experts that determine the largest rate of an answer

A model `θ` of an identification task can have several correct answers. The largest rate of an
answer, `D_max(θ) = ⨆ i, D*(θ, ¬i)` (`LMLExplore.Identification.IdentTask.maxRate`), is the rate
that matters then: any correct answer may be given. A sequence of experts *determines `D_max` at
`θ`* if the values at `θ` of its experts, whatever their answers, have supremum `D_max(θ)`
[EVR26, Note 59, Section 5].

The best experts of such a sequence need not have the same answer. If, for every `t < D_max(θ)`, at
least two answers have a rate above `t` at `θ`, for instance if two answers have the rate
`D_max(θ)`, then some sequence of experts determines `D_max` at `θ`, has values at `θ` that strictly
increase, and changes its answer from each expert to the next one.

## Main definitions

* `LMLExplore.Identification.IdentTask.DeterminesMaxRate task S g θ`: the values at `θ` of the
  functions `g e` of the blocks of shapes `S e`, `e : ℕ`, have supremum `D_max(θ)`.

## Main statements

* `LMLExplore.Identification.IdentTask.determinesMaxRate_iff_forall_lt`: a sequence of experts
  determines `D_max` at `θ` exactly when every real below `D_max(θ)` is below the value at `θ` of
  one of its experts.
* `LMLExplore.Identification.IdentTask.determinesMaxRate_of_forall_determinesDesignRate`: a sequence
  of experts that determines `D*` at `θ` for every answer determines `D_max` at `θ`.
* `LMLExplore.Identification.IdentTask.exists_isExpert_determinesMaxRate_strictMono_ne`: experts of
  increasing values, of answers that change at each step, that determine `D_max` at `θ`.

## Implementation notes

The definition is adapted from `EValuesResearch/Results/SeveralAnswers/Basic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The experts whose answers change are explicit
in `EValuesResearch/Results/SeveralAnswers/UpperBound.lean` of the same project, for one task with
two Bernoulli arms.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 5.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace LMLExplore.Identification.IdentTask

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨) {θ : Θ}

/-- The sequence `(S e, g e)`, `e : ℕ`, of block shapes and functions of the experts *determines
`D_max` at the model `θ`*: the values of the experts at `θ`, whatever their answers, have supremum
the largest rate `D_max(θ)` of an answer [EVR26, Note 59, Section 5]. -/
structure DeterminesMaxRate (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ)
    (θ : Θ) : Prop where
  /-- The values of the experts at `θ` have supremum `D_max(θ)`. -/
  iSup_eq : ⨆ e, (task.expertValue (S e) (g e) θ : EReal) = task.maxRate θ

variable {task} {j : ℕ → ℐ} {S : ℕ → α → ℕ} {g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ}

/-- The value of an expert is at most the largest rate of an answer, at every model. -/
theorem IsExpert.expertValue_le_maxRate {i : ℐ} {s : α → ℕ} {f : ((Σ a, Fin (s a)) → 𝓨) → ℝ}
    (hf : task.IsExpert i s f) (θ : Θ) : (task.expertValue s f θ : EReal) ≤ task.maxRate θ :=
  ((hf.expertValue_le_designRate θ).trans_eq (task.answerRate_def θ i).symm).trans
    (task.answerRate_le_maxRate θ i)

/-- A sequence of experts determines `D_max` at `θ` exactly when every real below `D_max(θ)` is
below the value at `θ` of one of its experts: the values are at most `D_max(θ)`. -/
theorem determinesMaxRate_iff_forall_lt (hg : ∀ e, task.IsExpert (j e) (S e) (g e)) :
    task.DeterminesMaxRate S g θ ↔
      ∀ t : ℝ, (t : EReal) < task.maxRate θ → ∃ e, t < task.expertValue (S e) (g e) θ := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ⟨le_antisymm (iSup_le fun e ↦ (hg e).expertValue_le_maxRate θ)
    (EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_)⟩⟩
  · rw [← h.iSup_eq] at ht
    obtain ⟨e, he⟩ := lt_iSup_iff.1 ht
    exact ⟨e, EReal.coe_lt_coe_iff.1 he⟩
  · obtain ⟨e, he⟩ := h t ht
    exact (EReal.coe_le_coe_iff.2 he.le).trans
      (le_iSup (fun e ↦ (task.expertValue (S e) (g e) θ : EReal)) e)

/-- A sequence of experts that determines `D*` at `θ` for every answer determines `D_max` at
`θ`. -/
theorem determinesMaxRate_of_forall_determinesDesignRate
    (h : ∀ i, task.DeterminesDesignRate j S g θ i) : task.DeterminesMaxRate S g θ where
  iSup_eq := by
    simp_rw [maxRate_def, answerRate_def, ← (h _).iSup_eq]
    rw [iSup_comm]
    simp

variable (task) in
/-- **Experts whose answers change** (generalizing a step of [EVR26, Note 59, Proposition 11]). Let
at least two answers have a rate above `t` at the model `θ`, for every `t` below the largest rate
`D_max(θ)`. Then some sequence of experts `(j e, S e, g e)` determines `D_max` at `θ`, with strictly
increasing values at `θ` and with `j (e + 1) ≠ j e` for every `e`. -/
theorem exists_isExpert_determinesMaxRate_strictMono_ne [Nonempty α] [Nonempty ℐ]
    (h : ∀ t < task.maxRate θ, {i | t < task.answerRate θ i}.Nontrivial) :
    ∃ (j : ℕ → ℐ) (S : ℕ → α → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → 𝓨) → ℝ),
      (∀ e, task.IsExpert (j e) (S e) (g e)) ∧ task.DeterminesMaxRate S g θ ∧
        StrictMono (fun e ↦ task.expertValue (S e) (g e) θ) ∧ ∀ e, j (e + 1) ≠ j e := by
  -- the values `v e` increase to `D_max`
  obtain ⟨v, hv, hvmem, hvlim⟩ := exists_seq_strictMono_tendsto'
    (EReal.bot_lt_zero.trans_le (task.maxRate_nonneg θ))
  lift v to ℕ → ℝ using fun e ↦ ⟨((hvmem e).2.trans_le le_top).ne, (hvmem e).1.ne'⟩
  -- the answer of the expert `e + 1` has a rate above `v (e + 1)`, and is not that of `e`
  choose F hF hFne using fun e i ↦ (h _ (hvmem e).2).exists_ne i
  let j : ℕ → ℐ := fun e ↦ e.rec (F 0 (Classical.arbitrary ℐ)) fun e i ↦ F (e + 1) i
  have hj (e : ℕ) : (v e : EReal) < task.answerRate θ (j e) := by
    cases e <;> exact hF _ _
  choose S g hg hgv using fun e ↦ task.exists_isExpert_expertValue_eq
    ((hj e).trans_eq (task.answerRate_def θ (j e)))
  refine ⟨j, S, g, hg, ⟨?_⟩, ?_, fun e ↦ hFne _ _⟩
  · simp only [hgv]
    exact iSup_eq_of_tendsto hv.monotone hvlim
  · simp only [hgv]
    exact fun e e' hee' ↦ EReal.coe_lt_coe_iff.1 (hv hee')

end LMLExplore.Identification.IdentTask
