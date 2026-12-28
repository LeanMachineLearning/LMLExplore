/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.WordProb

/-!
# The largest probability of the first letters of a sequence under a set of measures

For a set `N` of measures on the sequences `ℕ → A`, `maxWordProb N n ω = ⨆ P ∈ N, wordProb P n ω` is
the supremum over `N` of the probability of the first `n` letters of `ω`, the maximal likelihood of
these letters under the statistical model `N`. The set `N` is arbitrary, possibly uncountable. On a
countable alphabet with measurable singletons, `maxWordProb N n` is measurable at time `n` of
`Filtration.piLT`, since it is a function of the first `n` letters.

## Main definitions

* `ProbabilityTheory.maxWordProb N n ω`: the supremum over `P ∈ N` of the probability under `P` of
  the first `n` letters of `ω`.

## Main statements

* `ProbabilityTheory.maxWordProb_mono`: it is monotone in the set of measures, and
  `ProbabilityTheory.antitone_maxWordProb`: antitone in the number of letters.
* `ProbabilityTheory.maxWordProb_le_one`: it is at most `1` for measures of mass at most `1`.
* `ProbabilityTheory.adapted_maxWordProb`: on a countable alphabet with measurable singletons, it is
  adapted to `Filtration.piLT`.

## Implementation notes

Adapted from `EValuesResearch/Results/DependentNulls/Basic.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`, where the function is named `supWordProb`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] {N N' : Set (Measure (ℕ → A))} {P : Measure (ℕ → A)}

/-- The **largest probability of the first `n` letters** of `ω` under a set `N` of measures on
sequences: the maximal likelihood of these letters under the model `N`. -/
noncomputable def maxWordProb (N : Set (Measure (ℕ → A))) (n : ℕ) (ω : ℕ → A) : ℝ≥0∞ :=
  ⨆ P ∈ N, wordProb P n ω

lemma maxWordProb_def (N : Set (Measure (ℕ → A))) (n : ℕ) (ω : ℕ → A) :
    maxWordProb N n ω = ⨆ P ∈ N, wordProb P n ω := (rfl)

lemma maxWordProb_le_iff {n : ℕ} {ω : ℕ → A} {c : ℝ≥0∞} :
    maxWordProb N n ω ≤ c ↔ ∀ P ∈ N, wordProb P n ω ≤ c :=
  iSup₂_le_iff

/-- The probability of the first letters under a member of `N` is at most the largest one. -/
lemma wordProb_le_maxWordProb (hP : P ∈ N) (n : ℕ) (ω : ℕ → A) :
    wordProb P n ω ≤ maxWordProb N n ω :=
  maxWordProb_le_iff.1 le_rfl P hP

@[simp]
lemma maxWordProb_empty (n : ℕ) (ω : ℕ → A) :
    maxWordProb (∅ : Set (Measure (ℕ → A))) n ω = 0 := by
  simp [maxWordProb_def]

@[simp]
lemma maxWordProb_singleton (P : Measure (ℕ → A)) (n : ℕ) (ω : ℕ → A) :
    maxWordProb {P} n ω = wordProb P n ω := by
  simp [maxWordProb_def]

/-- The largest probability of the first letters is monotone in the set of measures. -/
@[gcongr]
lemma maxWordProb_mono (hN : N ⊆ N') (n : ℕ) (ω : ℕ → A) :
    maxWordProb N n ω ≤ maxWordProb N' n ω :=
  maxWordProb_le_iff.2 fun _ hP ↦ wordProb_le_maxWordProb (hN hP) n ω

/-- For measures of mass at most `1`, the largest probability of the first letters is at most
`1`. -/
lemma maxWordProb_le_one (hN : ∀ P ∈ N, P univ ≤ 1) (n : ℕ) (ω : ℕ → A) : maxWordProb N n ω ≤ 1 :=
  maxWordProb_le_iff.2 fun P hP ↦
    ((antitone_wordProb P ω n.zero_le).trans_eq (wordProb_zero P ω)).trans (hN P hP)

/-- A longer word has a smaller largest probability. -/
lemma antitone_maxWordProb (N : Set (Measure (ℕ → A))) (ω : ℕ → A) :
    Antitone fun n ↦ maxWordProb N n ω :=
  fun _ _ hmn ↦ iSup₂_mono fun P _ ↦ antitone_wordProb P ω hmn

/-- The largest probability of the first `n` letters of a sequence only depends on these letters. -/
lemma dependsOn_maxWordProb (N : Set (Measure (ℕ → A))) (n : ℕ) :
    DependsOn (maxWordProb N n) (Iio n) :=
  fun _ _ h ↦ iSup_congr fun P ↦ iSup_congr fun _ ↦ dependsOn_wordProb P n h

variable [Countable A] [MeasurableSingletonClass A]

/-- On a countable alphabet, the largest probability of the first `n` letters under any set of
measures is measurable at time `n` of `Filtration.piLT`. -/
lemma adapted_maxWordProb (N : Set (Measure (ℕ → A))) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) (maxWordProb N) :=
  fun n ↦ Filtration.measurable_piLT_of_dependsOn_of_countable (dependsOn_maxWordProb N n)

/-- On a countable alphabet, the largest probability of the first `n` letters is a measurable
function of the sequence. -/
@[fun_prop]
lemma measurable_maxWordProb (N : Set (Measure (ℕ → A))) (n : ℕ) : Measurable (maxWordProb N n) :=
  (adapted_maxWordProb N n).mono (Filtration.piLT.le n) le_rfl

end ProbabilityTheory
