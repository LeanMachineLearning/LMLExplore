/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.DesignRate.Basic
import LMLExplore.Identification.Task.Expert.Basic

/-!
# The rate of random answers in an identification task

At a model `θ` of an identification task with several correct answers, a `δ`-correct algorithm can
choose its answer at random, and with infinitely many correct answers this can make the probability
of each answer small. The constant of the lower bound on the sample complexity of [EVR26, Note 59,
Theorem 18] (`LMLExplore.Identification.IdentTask.inv_randRate_le_liminf_sampleComplexity_div_log`)
is then not the largest rate `D_max(θ) = ⨆ i, D*_i(θ)` of an answer
(`LMLExplore.Identification.IdentTask.maxRate`) but the constant `D_rand(θ)` defined in this file.

The blocks of shape `r : α → ℕ` are independent tables of the design `r`, and their rate
`d_r(Λ)` against a set `Λ` of models is the bipolar rate of the law of such a table at `θ` against
its laws at the models of `Λ`. One draws an answer `i` and a design `r ≠ 0` at random with a law
`P`. A nonempty set `Λ` of models is dangerous for `(i, r)` at the speed `s` if its members are all
alternatives to `i` and if the blocks of shape `r` reject it slowly, `d_r(Λ) < s |r|` with
`|r| = ∑ a, r a`. Let `ω(θ, s)` be the infimum over `P` of the largest probability that a set `Λ` is
dangerous. Then `D_rand(θ)` is the infimum of the speeds `s > 0` with `ω(θ, s) > 0`: below it, some
random choices of an answer and of a design make every set of alternatives dangerous with an
arbitrarily small probability only. A deterministic choice shows that `D_max(θ) ≤ D_rand(θ)`. There
is equality if, for every `s > D_max(θ)`, finitely many measurable sets of answers cover the answers
and each of them has a set of alternatives to all its answers against which the rate of the designs
is smaller than `s`. This holds for instance at an admissible model with finitely many correct
answers, if the singletons of the space of answers are measurable.

## Main definitions

* `LMLExplore.Identification.IdentTask.blockRate task θ r Λ`: the rate `d_r(Λ)` of the blocks of
  shape `r` against the set `Λ` of models.
* `LMLExplore.Identification.IdentTask.slowDesigns task θ s Λ`: the designs `r ≠ 0` with
  `d_r(Λ) < s |r|`.
* `LMLExplore.Identification.IdentTask.dangerProb task θ s`: the function `ω(θ, s)`.
* `LMLExplore.Identification.IdentTask.randRate task θ`: the constant `D_rand(θ)`.

## Main statements

* `LMLExplore.Identification.IdentTask.dangerProb_eq_iInf_iSup_setOf`: if for every nonempty set
  `Λ` of models the set of the answers to which all the members of `Λ` are alternatives is
  measurable, `ω(θ, s)` is the infimum over `P` of the largest probability of the event that a set
  `Λ` is dangerous.
* `LMLExplore.Identification.IdentTask.dangerProb_eq_zero_iff`: `ω(θ, s) = 0` if and only if some
  laws `P` make the probability that `Λ` is dangerous uniformly small.
* `LMLExplore.Identification.IdentTask.le_randRate_iff`: `c ≤ D_rand(θ)` if and only if
  `ω(θ, s) = 0` for every `s > 0` smaller than `c`.
* `LMLExplore.Identification.IdentTask.maxRate_le_randRate`: `D_max(θ) ≤ D_rand(θ)`.
* `LMLExplore.Identification.IdentTask.inv_card_le_dangerProb`: if `m` sets of models, against
  which the rates of the designs are smaller than `s`, are sets of alternatives to all the answers
  of `m` measurable sets that cover the answers, then `ω(θ, s) ≥ 1 / m`.
* `LMLExplore.Identification.IdentTask.randRate_eq_toENNReal_maxRate`: `D_rand(θ) = D_max(θ)` if for
  every `s > D_max(θ)` there are finitely many such sets.
* `LMLExplore.Identification.IdentTask.randRate_eq_toENNReal_maxRate_of_finite_correct`: this
  equality at an admissible model with finitely many correct answers, if the singletons of the
  space of answers are measurable.
* `LMLExplore.Identification.IdentTask.charTime_le_inv_randRate_of_finite_correct`:
  `T*(θ) ≤ 1 / D_rand(θ)` under the same hypotheses.
* `LMLExplore.Identification.IdentTask.randRate_le_randRate_restrict`,
  `LMLExplore.Identification.IdentTask.randRate_le_randRate_comap`: `D_rand(θ)` can only increase
  when the admissible models are restricted, or when the task is pulled back along a map of models.

## Implementation notes

The answers live in a measurable space, and the set of the answers to which all the members of `Λ`
are alternatives need not be measurable. So the supremum in the definition of `ω` is over the pairs
of a set `Λ` and of a measurable set `C` of such answers.

The definitions and results are adapted from `EValuesResearch/Results/SeveralAnswers/Basic.lean` and
`EValuesResearch/Results/SeveralAnswers/RandomAnswers.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, and the equality `D_rand(θ) = D_max(θ)` from the second file at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Sections 1 and 7.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace LMLExplore.Identification.IdentTask

variable {α Θ Θ' ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} {m𝓨 : MeasurableSpace 𝓨}
  (task : IdentTask α Θ ℐ 𝓨) {θ : Θ} {i : ℐ} {r : α → ℕ} {Λ Λ' : Set Θ} {s s' : ℝ}

/-! ### The rate of the blocks -/

/-- The rate `d_r(Λ)` at the model `θ` of the blocks of shape `r` against the set `Λ` of models: the
bipolar rate of the law at `θ` of the table of the design `r` against the laws of this table at the
models of `Λ` [EVR26, Note 59, Section 1]. -/
noncomputable def blockRate (θ : Θ) (r : α → ℕ) (Λ : Set Θ) : EReal :=
  bipolarRate (designLaw (fun a ↦ task.ν θ a) r)
    ((fun ν ↦ designLaw ν r) '' ((fun θ' a ↦ task.ν θ' a) '' Λ))

lemma blockRate_def (θ : Θ) (r : α → ℕ) (Λ : Set Θ) : task.blockRate θ r Λ =
    bipolarRate (designLaw (fun a ↦ task.ν θ a) r)
      ((fun ν ↦ designLaw ν r) '' ((fun θ' a ↦ task.ν θ' a) '' Λ)) := (rfl)

/-- The rate of the blocks is antitone in the set of models. -/
@[gcongr]
lemma blockRate_anti (h : Λ ⊆ Λ') : task.blockRate θ r Λ' ≤ task.blockRate θ r Λ :=
  bipolarRate_anti (Set.image_mono (Set.image_mono h))

lemma blockRate_nonneg (θ : Θ) (r : α → ℕ) (Λ : Set Θ) : 0 ≤ task.blockRate θ r Λ :=
  bipolarRate_nonneg _ (task.designLaw_univ_le_one_of_mem_image Λ r)

/-- The rate of the blocks against the empty set of models is `⊤`. -/
@[simp]
lemma blockRate_empty (θ : Θ) (r : α → ℕ) : task.blockRate θ r ∅ = ⊤ := by
  simp only [blockRate_def, Set.image_empty, bipolarRate_empty]

/-- The rate of the blocks of shape `r` is at most `|r|` times the rate of the designs. -/
lemma blockRate_le_mul_designRate (θ : Θ) (hr : r ≠ 0) (Λ : Set Θ) :
    task.blockRate θ r Λ ≤ ((∑ a, r a : ℕ) : EReal) *
      designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' Λ) :=
  bipolarRate_designLaw_le _
    (fun ν hν a ↦ have := task.isProbabilityMeasure_of_mem_image Λ ν hν a; inferInstance) hr

/-- If `s ≥ 0` is smaller than the rate of the designs against the laws of the arms at the models of
`Λ`, the blocks of some shape `r ≠ 0` reject `Λ` faster than at the speed `s` per observation. -/
lemma exists_mul_lt_blockRate (hs : 0 ≤ s)
    (h : s < designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' Λ)) :
    ∃ r : α → ℕ, r ≠ 0 ∧ ((s * (∑ a, r a : ℕ) : ℝ) : EReal) < task.blockRate θ r Λ := by
  cases isEmpty_or_nonempty α
  · -- without arms, the only design is the empty one and the rate of the designs is `0`
    simp only [designRate_def, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero,
      EReal.div_zero, iSup_const] at h
    exact absurd (EReal.coe_nonneg.2 hs) h.not_ge
  · rw [designRate_eq_iSup_bipolarRate _ fun ν hν a ↦
      have := task.isProbabilityMeasure_of_mem_image Λ ν hν a; inferInstance] at h
    simpa only [blockRate_def, mul_comm s] using
      exists_ne_zero_mul_lt_of_lt_iSup_div (task.blockRate_nonneg θ 1 Λ) h

@[simp]
lemma blockRate_restrict (S : Set Θ) (θ : Θ) (r : α → ℕ) (Λ : Set Θ) :
    (task.restrict S).blockRate θ r Λ = task.blockRate θ r Λ := by
  simp only [blockRate_def, ν_restrict]

/-- The rate of the blocks against a set of models in a pullback is their rate against its image. -/
@[simp]
lemma blockRate_comap (f : Θ' → Θ) (θ : Θ') (r : α → ℕ) (Λ : Set Θ') :
    (task.comap f).blockRate θ r Λ = task.blockRate (f θ) r (f '' Λ) := by
  simp only [blockRate_def, ν_comap, Set.image_image]

/-! ### The designs that reject a set of models slowly -/

/-- The designs `r ≠ 0` whose blocks reject the set `Λ` of models slowly at the model `θ`, at a rate
`d_r(Λ)` smaller than the speed `s` per observation: `d_r(Λ) < s |r|`, with `|r| = ∑ a, r a`. -/
def slowDesigns (θ : Θ) (s : ℝ) (Λ : Set Θ) : Set {r : α → ℕ // r ≠ 0} :=
  {r | task.blockRate θ r Λ < ((s * (∑ a, r.val a : ℕ) : ℝ) : EReal)}

@[simp]
lemma mem_slowDesigns_iff {r : {r : α → ℕ // r ≠ 0}} : r ∈ task.slowDesigns θ s Λ ↔
    task.blockRate θ r Λ < ((s * (∑ a, r.val a : ℕ) : ℝ) : EReal) := Iff.rfl

/-- More designs reject a larger set of models slowly, and at a larger speed. -/
@[gcongr]
lemma slowDesigns_mono (hs : s ≤ s') (h : Λ ⊆ Λ') :
    task.slowDesigns θ s Λ ⊆ task.slowDesigns θ s' Λ' := fun r hr ↦
  (task.blockRate_anti h).trans_lt (hr.trans_le (EReal.coe_le_coe_iff.2 (by gcongr)))

lemma measurableSet_slowDesigns (θ : Θ) (s : ℝ) (Λ : Set Θ) :
    MeasurableSet (task.slowDesigns θ s Λ) := (Set.to_countable _).measurableSet

/-- If the rate of the designs against the laws of the arms at the models of `Λ` is smaller than
`s`, every design rejects `Λ` slowly at the speed `s`. -/
lemma slowDesigns_eq_univ
    (h : designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' Λ) < s) :
    task.slowDesigns θ s Λ = Set.univ := by
  obtain ⟨t, ht, hts⟩ := EReal.lt_iff_exists_real_btwn.1 h
  refine Set.eq_univ_of_forall fun r ↦ task.mem_slowDesigns_iff.2 ?_
  have hr : 0 < ∑ a, r.val a := Fintype.sum_pos (pos_iff_ne_zero.2 r.property)
  calc task.blockRate θ r Λ
  _ ≤ ((∑ a, r.val a : ℕ) : EReal) *
      designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' Λ) :=
    task.blockRate_le_mul_designRate θ r.property Λ
  _ ≤ ((t * (∑ a, r.val a : ℕ) : ℝ) : EReal) := by
    rw [mul_comm t, EReal.coe_mul, EReal.coe_natCast]
    gcongr
  _ < ((s * (∑ a, r.val a : ℕ) : ℝ) : EReal) :=
    EReal.coe_lt_coe_iff.2 (mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.1 hts)
      (Nat.cast_pos.2 hr))

@[simp]
lemma slowDesigns_restrict (S : Set Θ) (θ : Θ) (s : ℝ) (Λ : Set Θ) :
    (task.restrict S).slowDesigns θ s Λ = task.slowDesigns θ s Λ := by
  ext; simp

@[simp]
lemma slowDesigns_comap (f : Θ' → Θ) (θ : Θ') (s : ℝ) (Λ : Set Θ') :
    (task.comap f).slowDesigns θ s Λ = task.slowDesigns (f θ) s (f '' Λ) := by
  ext; simp

/-! ### The largest probability of a dangerous set -/

variable [MeasurableSpace ℐ]

/-- The function `ω(θ, s)` of [EVR26, Note 59, Section 7]. An answer `i` and a design `r ≠ 0` are
drawn at random with a law `P`. A nonempty set `Λ` of models is dangerous for `(i, r)` if all its
members are alternatives to `i`, hence admissible, and if the blocks of shape `r` reject `Λ` slowly,
`d_r(Λ) < s |r|`. Then `ω(θ, s)` is the infimum over `P` of the largest probability that a set `Λ`
is dangerous. The supremum is over the pairs of a set `Λ` and of a measurable set `C` of answers to
which all the members of `Λ` are alternatives (see `dangerProb_eq_iInf_iSup_setOf` for the case
where the set of all these answers is measurable). -/
noncomputable def dangerProb (θ : Θ) (s : ℝ) : ℝ≥0∞ :=
  ⨅ (P : Measure (ℐ × {r : α → ℕ // r ≠ 0})) (_ : IsProbabilityMeasure P),
    ⨆ (Λ : Set Θ) (C : Set ℐ) (_ : Λ.Nonempty) (_ : MeasurableSet C)
      (_ : ∀ i ∈ C, Λ ⊆ task.alt i), P (C ×ˢ task.slowDesigns θ s Λ)

lemma dangerProb_def (θ : Θ) (s : ℝ) : task.dangerProb θ s =
    ⨅ (P : Measure (ℐ × {r : α → ℕ // r ≠ 0})) (_ : IsProbabilityMeasure P),
      ⨆ (Λ : Set Θ) (C : Set ℐ) (_ : Λ.Nonempty) (_ : MeasurableSet C)
        (_ : ∀ i ∈ C, Λ ⊆ task.alt i), P (C ×ˢ task.slowDesigns θ s Λ) := (rfl)

/-- Assume that for every nonempty set `Λ` of models, the set of the answers to which all the
members of `Λ` are alternatives is measurable, for instance that all sets of answers are measurable.
Then `ω(θ, s)` is the infimum over the laws `P` of an answer `i` and of a design `r ≠ 0` of the
supremum over the nonempty sets `Λ` of the probability that all the members of `Λ` are alternatives
to `i` and that `d_r(Λ) < s |r|`. -/
theorem dangerProb_eq_iInf_iSup_setOf
    (h : ∀ Λ : Set Θ, Λ.Nonempty → MeasurableSet {i | Λ ⊆ task.alt i}) (θ : Θ) (s : ℝ) :
    task.dangerProb θ s =
      ⨅ (P : Measure (ℐ × {r : α → ℕ // r ≠ 0})) (_ : IsProbabilityMeasure P),
        ⨆ (Λ : Set Θ) (_ : Λ.Nonempty), P {p | Λ ⊆ task.alt p.1 ∧
          task.blockRate θ p.2 Λ < ((s * (∑ a, p.2.val a : ℕ) : ℝ) : EReal)} := by
  refine iInf_congr fun P ↦ iInf_congr fun _ ↦ iSup_congr fun Λ ↦
    le_antisymm ?_ (iSup_le fun hΛ ↦ ?_)
  · refine iSup_le fun C ↦ iSup₂_le fun hΛ _ ↦ iSup_le fun hC ↦ ?_
    exact le_iSup_of_le hΛ (measure_mono fun p hp ↦ ⟨hC p.1 hp.1, hp.2⟩)
  · exact le_iSup_of_le {i | Λ ⊆ task.alt i} (le_iSup₂_of_le hΛ (h Λ hΛ)
      (le_iSup_of_le (fun _ h ↦ h) le_rfl))

variable {task}

/-- An upper bound on the probabilities that a set is dangerous for one law `P` is an upper bound on
`ω(θ, s)`. -/
lemma dangerProb_le (P : Measure (ℐ × {r : α → ℕ // r ≠ 0})) [IsProbabilityMeasure P] {η : ℝ≥0∞}
    (h : ∀ Λ : Set Θ, Λ.Nonempty → ∀ C, MeasurableSet C → (∀ i ∈ C, Λ ⊆ task.alt i) →
      P (C ×ˢ task.slowDesigns θ s Λ) ≤ η) :
    task.dangerProb θ s ≤ η :=
  iInf₂_le_of_le P inferInstance
    (iSup₂_le fun Λ C ↦ iSup₂_le fun hΛ hC ↦ iSup_le fun hCΛ ↦ h Λ hΛ C hC hCΛ)

/-- If for every law `P` of an answer and of a design some set of models is dangerous with
probability at least `c`, then `c ≤ ω(θ, s)`. -/
lemma le_dangerProb {c : ℝ≥0∞}
    (h : ∀ P : Measure (ℐ × {r : α → ℕ // r ≠ 0}), IsProbabilityMeasure P →
      ∃ Λ : Set Θ, Λ.Nonempty ∧ ∃ C, MeasurableSet C ∧ (∀ i ∈ C, Λ ⊆ task.alt i) ∧
        c ≤ P (C ×ˢ task.slowDesigns θ s Λ)) :
    c ≤ task.dangerProb θ s := by
  refine le_iInf₂ fun P hP ↦ ?_
  obtain ⟨Λ, hΛ, C, hC, hCΛ, hc⟩ := h P hP
  exact hc.trans (le_iSup₂_of_le Λ C (le_iSup₂_of_le hΛ hC (le_iSup_of_le hCΛ le_rfl)))

/-- For every law `P` of an answer and of a design, some set of models is dangerous with a
probability larger than any `c < ω(θ, s)`. -/
lemma exists_lt_of_lt_dangerProb {c : ℝ≥0∞} (h : c < task.dangerProb θ s)
    (P : Measure (ℐ × {r : α → ℕ // r ≠ 0})) [IsProbabilityMeasure P] :
    ∃ Λ : Set Θ, Λ.Nonempty ∧ ∃ C, MeasurableSet C ∧ (∀ i ∈ C, Λ ⊆ task.alt i) ∧
      c < P (C ×ˢ task.slowDesigns θ s Λ) := by
  by_contra! hP
  exact h.not_ge (dangerProb_le P hP)

variable (task) in
/-- The function `ω(θ, ·)` is nondecreasing. -/
lemma monotone_dangerProb (θ : Θ) : Monotone (task.dangerProb θ) := fun _ _ hs ↦
  iInf₂_mono fun _ _ ↦ iSup₂_mono fun _ _ ↦ iSup₂_mono fun _ _ ↦ iSup_mono fun _ ↦
    measure_mono (Set.prod_mono_right (task.slowDesigns_mono hs subset_rfl))

/-- The function `ω(θ, ·)` vanishes at `s` if and only if, for every `η > 0`, some law `P` of an
answer and of a design makes every set of models dangerous with probability at most `η`. -/
lemma dangerProb_eq_zero_iff : task.dangerProb θ s = 0 ↔
    ∀ η : ℝ≥0∞, 0 < η → ∃ P : Measure (ℐ × {r : α → ℕ // r ≠ 0}), IsProbabilityMeasure P ∧
      ∀ Λ : Set Θ, Λ.Nonempty → ∀ C, MeasurableSet C → (∀ i ∈ C, Λ ⊆ task.alt i) →
        P (C ×ˢ task.slowDesigns θ s Λ) ≤ η := by
  refine ⟨fun h η hη ↦ ?_, fun h ↦ le_antisymm (le_of_forall_gt fun η hη ↦ ?_) zero_le⟩
  · by_contra! hP
    refine (h ▸ hη).not_ge (le_dangerProb fun P hP' ↦ ?_)
    obtain ⟨Λ, hΛ, C, hC, hCΛ, hlt⟩ := hP P hP'
    exact ⟨Λ, hΛ, C, hC, hCΛ, hlt.le⟩
  · obtain ⟨η', hη', hηη'⟩ := exists_between hη
    obtain ⟨P, _, hP⟩ := h η' hη'
    exact (dangerProb_le P hP).trans_lt hηη'

variable (task) in
/-- Restricting the admissible models can only decrease `ω(θ, s)`. -/
lemma dangerProb_restrict_le (S : Set Θ) (θ : Θ) (s : ℝ) :
    (task.restrict S).dangerProb θ s ≤ task.dangerProb θ s := by
  refine iInf₂_mono fun P _ ↦ iSup₂_mono fun Λ C ↦ iSup₂_mono fun _ _ ↦ iSup_mono' fun h ↦ ?_
  simp only [alt_restrict, Set.subset_inter_iff] at h
  exact ⟨fun i hi ↦ (h i hi).1, by rw [slowDesigns_restrict]⟩

variable (task) in
/-- The alternatives of a pullback are mapped into the alternatives of the task, so `ω(θ, s)` in the
pullback is at most `ω(f θ, s)` in the task. -/
lemma dangerProb_comap_le (f : Θ' → Θ) (θ : Θ') (s : ℝ) :
    (task.comap f).dangerProb θ s ≤ task.dangerProb (f θ) s := by
  refine iInf₂_mono fun P _ ↦ iSup₂_le fun Λ C ↦ iSup₂_le fun hΛ hC ↦ iSup_le fun h ↦ ?_
  simp only [alt_comap, ← Set.image_subset_iff] at h
  rw [slowDesigns_comap]
  exact le_iSup₂_of_le (f '' Λ) C <| le_iSup₂_of_le (hΛ.image f) hC <|
    le_iSup_of_le h le_rfl

/-- If every alternative to an answer is the image of a model under `f`, the function `ω(θ, ·)` of
the pullback is the function `ω(f θ, ·)` of the task. -/
lemma dangerProb_comap_of_alt_subset_range {f : Θ' → Θ} (hf : ∀ i, task.alt i ⊆ Set.range f)
    (θ : Θ') (s : ℝ) : (task.comap f).dangerProb θ s = task.dangerProb (f θ) s := by
  refine (task.dangerProb_comap_le f θ s).antisymm <|
    iInf₂_mono fun P _ ↦ iSup₂_le fun Λ C ↦ iSup₂_le fun hΛ hC ↦ iSup_le fun h ↦ ?_
  obtain rfl | ⟨i, hi⟩ := C.eq_empty_or_nonempty
  · simp
  have hΛf : f '' (f ⁻¹' Λ) = Λ := Set.image_preimage_eq_of_subset ((h i hi).trans (hf i))
  refine le_iSup₂_of_le (f ⁻¹' Λ) C <| le_iSup₂_of_le (.of_image (hΛf ▸ hΛ)) hC <|
    le_iSup_of_le (fun j hj ↦ by rw [alt_comap]; exact Set.preimage_mono (h j hj)) ?_
  rw [slowDesigns_comap, hΛf]

/-! ### The rate of random answers -/

variable (task) in
/-- The constant `D_rand(θ)` of [EVR26, Note 59, Section 7]: the infimum of the speeds `s > 0` with
`ω(θ, s) > 0`, equal to `∞` if there are none. -/
noncomputable def randRate (θ : Θ) : ℝ≥0∞ :=
  ⨅ (s : ℝ) (_ : 0 < s) (_ : 0 < task.dangerProb θ s), ENNReal.ofReal s

variable (task) in
lemma randRate_def (θ : Θ) : task.randRate θ =
    ⨅ (s : ℝ) (_ : 0 < s) (_ : 0 < task.dangerProb θ s), ENNReal.ofReal s := (rfl)

lemma randRate_le (hs : 0 < s) (h : 0 < task.dangerProb θ s) :
    task.randRate θ ≤ ENNReal.ofReal s :=
  iInf₂_le_of_le s hs (iInf_le _ h)

/-- Above `D_rand(θ)` the function `ω(θ, ·)` is positive. -/
lemma dangerProb_pos_of_randRate_lt (h : task.randRate θ < ENNReal.ofReal s) :
    0 < task.dangerProb θ s := by
  simp only [randRate_def, iInf_lt_iff] at h
  obtain ⟨s', _, hω, hlt⟩ := h
  exact hω.trans_le (task.monotone_dangerProb θ (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1.le)

/-- `D_rand(θ)` is at least `c` if and only if `ω(θ, s) = 0` for every `s > 0` smaller than `c`. -/
lemma le_randRate_iff {c : ℝ≥0∞} :
    c ≤ task.randRate θ ↔ ∀ s : ℝ, 0 < s → ENNReal.ofReal s < c → task.dangerProb θ s = 0 := by
  simp only [randRate_def, le_iInf_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [pos_iff_ne_zero, ← not_lt]
  exact not_imp_not

variable (task) in
/-- Restricting the admissible models can only increase `D_rand(θ)`. -/
lemma randRate_le_randRate_restrict (S : Set Θ) (θ : Θ) :
    task.randRate θ ≤ (task.restrict S).randRate θ :=
  le_randRate_iff.2 fun s hs hlt ↦ nonpos_iff_eq_zero.1 <|
    (task.dangerProb_restrict_le S θ s).trans_eq (le_randRate_iff.1 le_rfl s hs hlt)

variable (task) in
/-- The constant `D_rand(θ)` of a pullback is at least the constant `D_rand(f θ)` of the task. -/
lemma randRate_le_randRate_comap (f : Θ' → Θ) (θ : Θ') :
    task.randRate (f θ) ≤ (task.comap f).randRate θ :=
  le_randRate_iff.2 fun s hs hlt ↦ nonpos_iff_eq_zero.1 <|
    (task.dangerProb_comap_le f θ s).trans_eq (le_randRate_iff.1 le_rfl s hs hlt)

/-- If every alternative to an answer is the image of a model under `f`, the constant `D_rand(θ)` of
the pullback is the constant `D_rand(f θ)` of the task. -/
lemma randRate_comap_of_alt_subset_range {f : Θ' → Θ} (hf : ∀ i, task.alt i ⊆ Set.range f)
    (θ : Θ') : (task.comap f).randRate θ = task.randRate (f θ) := by
  simp only [randRate_def, dangerProb_comap_of_alt_subset_range hf]

variable (task) in
/-- **`D_max ≤ D_rand`** [EVR26, Note 59, Section 7]. At every model `θ`, admissible or not, the
largest rate `D_max(θ)` of an answer is at most the rate `D_rand(θ)` of random answers. -/
theorem maxRate_le_randRate (θ : Θ) : (task.maxRate θ).toENNReal ≤ task.randRate θ := by
  -- For `s < D_max(θ)`, some answer `i` has `s < D*_i(θ)`, and the blocks of some shape `r` reject
  -- the alternatives to `i` faster than at the speed `s`: no set is dangerous for `(i, r)`.
  refine le_randRate_iff.2 fun s hs hlt ↦ ?_
  have hlt' : (s : EReal) < task.maxRate θ := by
    contrapose! hlt
    simpa using EReal.toENNReal_le_toENNReal hlt
  rw [maxRate_def, lt_iSup_iff] at hlt'
  obtain ⟨i, hi⟩ := hlt'
  rw [answerRate_def] at hi
  obtain ⟨r, hr, hri⟩ := task.exists_mul_lt_blockRate hs.le hi
  refine le_antisymm (dangerProb_le (.dirac (i, ⟨r, hr⟩)) fun Λ _ C hC hCΛ ↦ ?_) zero_le
  rw [Measure.dirac_apply' _ (hC.prod (task.measurableSet_slowDesigns θ s Λ)),
    Set.indicator_of_notMem]
  exact fun h ↦ (hri.trans_le (task.blockRate_anti (hCΛ i h.1))).not_gt h.2

/-! ### Finitely many sets of alternatives that cover the answers -/

/-- Let `S` be a finite set of pairs `(Λ, C)` of a set `Λ` of models and of a measurable set `C` of
answers to which all the members of `Λ` are alternatives. If the sets `C` cover the answers and the
rates of the designs against the sets `Λ` are smaller than `s`, then `ω(θ, s) ≥ 1 / #S`: whatever
the law of the answer, one of the sets `Λ` is dangerous with probability at least `1 / #S`. -/
lemma inv_card_le_dangerProb {S : Finset (Set Θ × Set ℐ)} (hSm : ∀ p ∈ S, MeasurableSet p.2)
    (hSalt : ∀ p ∈ S, ∀ i ∈ p.2, p.1 ⊆ task.alt i) (hScover : ∀ i, ∃ p ∈ S, i ∈ p.2)
    (hSs : ∀ p ∈ S, designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' p.1) < s) :
    (S.card : ℝ≥0∞)⁻¹ ≤ task.dangerProb θ s := by
  refine le_dangerProb fun P hP ↦ ?_
  -- there are an answer and an arm, since there is a law of an answer and of a design `r ≠ 0`
  obtain ⟨i, r, hr⟩ := P.nonempty_of_neZero
  obtain ⟨a, -⟩ := Function.ne_iff.1 hr
  have : Nonempty α := ⟨a⟩
  have hne : S.Nonempty := (hScover i).imp fun p hp ↦ hp.1
  obtain ⟨p, hp, hle⟩ : ∃ p ∈ S, (S.card : ℝ≥0∞)⁻¹ ≤ P (p.2 ×ˢ Set.univ) := by
    refine ENNReal.exists_le_of_sum_le hne ?_
    calc ∑ _p ∈ S, (S.card : ℝ≥0∞)⁻¹
    _ = P Set.univ := by
      rw [Finset.sum_const, nsmul_eq_mul, measure_univ,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hne.card_ne_zero) (ENNReal.natCast_ne_top _)]
    _ ≤ P (⋃ p ∈ S, p.2 ×ˢ Set.univ) := measure_mono fun x _ ↦ by
      simpa using hScover x.1
    _ ≤ ∑ p ∈ S, P (p.2 ×ˢ Set.univ) := measure_biUnion_finset_le S _
  exact ⟨p.1, (nonempty_of_designRate_ne_top (ne_top_of_lt (hSs p hp))).of_image, p.2, hSm p hp,
    hSalt p hp, by rwa [task.slowDesigns_eq_univ (hSs p hp)]⟩

/-- **`D_rand = D_max` under a finite cover of the answers** [EVR26, Note 59, Proposition 19].
Suppose that for every `s > D_max(θ)` there are finitely many pairs `(Λ, C)` of a set `Λ` of models
and of a measurable set `C` of answers to which all the members of `Λ` are alternatives, such that
the sets `C` cover the answers and that the rate of the designs against every `Λ` is smaller than
`s`. Then drawing the answer at random does not increase the rate: `D_rand(θ) = D_max(θ)`. -/
theorem randRate_eq_toENNReal_maxRate
    (h : ∀ s : ℝ, task.maxRate θ < s → ∃ S : Finset (Set Θ × Set ℐ),
      (∀ p ∈ S, MeasurableSet p.2) ∧ (∀ p ∈ S, ∀ i ∈ p.2, p.1 ⊆ task.alt i) ∧
      (∀ i, ∃ p ∈ S, i ∈ p.2) ∧
      ∀ p ∈ S, designRate (fun a ↦ task.ν θ a) ((fun θ' a ↦ task.ν θ' a) '' p.1) < s) :
    task.randRate θ = (task.maxRate θ).toENNReal := by
  refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (task.maxRate_le_randRate θ)
  obtain ⟨s, -, hs, hs'⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hmax : task.maxRate θ < s := by
    contrapose! hs
    simpa using EReal.toENNReal_le_toENNReal hs
  obtain ⟨S, hSm, hSalt, hScover, hSs⟩ := h s hmax
  refine hs'.not_ge (randRate_le (ENNReal.ofReal_pos.1 (bot_le.trans_lt hs)) ?_)
  exact (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)).trans_le
    (inv_card_le_dangerProb hSm hSalt hScover hSs)

/-- **`D_rand = D_max` for finitely many correct answers** [EVR26, Note 59, Proposition 19]. At an
admissible model `θ` with finitely many correct answers, in a space of answers whose singletons are
measurable, `D_rand(θ) = D_max(θ)`. -/
theorem randRate_eq_toENNReal_maxRate_of_finite_correct [MeasurableSingletonClass ℐ]
    (hθ : θ ∈ task.M) (hfin : (task.correct θ).Finite) :
    task.randRate θ = (task.maxRate θ).toENNReal := by
  classical
  refine randRate_eq_toENNReal_maxRate fun s hs ↦ ?_
  cases isEmpty_or_nonempty ℐ
  · exact ⟨∅, by simp, by simp, isEmptyElim, by simp⟩
  -- the set `{θ}` covers the wrong answers, and the alternatives to each correct answer cover it
  refine ⟨insert ({θ}, (task.correct θ)ᶜ) (hfin.toFinset.image fun i ↦ (task.alt i, {i})),
    ?_, ?_, fun i ↦ ?_, ?_⟩
  · simpa using hfin.measurableSet
  · simp +contextual [task.mem_alt_iff, hθ]
  · by_cases hi : i ∈ task.correct θ <;> simp [hi]
  · simp only [Finset.forall_mem_insert, Finset.forall_mem_image, Set.image_singleton,
      ← answerRate_def, designRate_eq_zero_of_mem (Set.mem_singleton _)]
    exact ⟨(task.maxRate_nonneg θ).trans_lt hs,
      fun i _ ↦ (task.answerRate_le_maxRate θ i).trans_lt hs⟩

/-- At an admissible model `θ` with finitely many correct answers, in a space of answers whose
singletons are measurable, `T*(θ) ≤ 1 / D_rand(θ)`. -/
lemma charTime_le_inv_randRate_of_finite_correct [MeasurableSingletonClass ℐ]
    (hθ : θ ∈ task.M) (hfin : (task.correct θ).Finite) :
    task.charTime θ ≤ (task.randRate θ)⁻¹ := by
  -- `D_rand(θ) = D_max(θ) ≤ D(θ) = T*(θ)⁻¹`
  rw [charTime_def, ENNReal.inv_le_inv, randRate_eq_toENNReal_maxRate_of_finite_correct hθ hfin]
  simpa using EReal.toENNReal_le_toENNReal (task.maxRate_le_gameValue hθ)

end LMLExplore.Identification.IdentTask
