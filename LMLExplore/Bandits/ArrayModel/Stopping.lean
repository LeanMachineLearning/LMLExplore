/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ArrayModel.Filtration
public import LMLExplore.Probability.ProductMeasure.Table
public import Mathlib.Probability.Process.Stopping
import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.Process.StoppedValue

/-!
# Stopping times in the array model

In LML's array model (`Bandits.ArrayModel`), a point is a pair of seeds `ω.1 t`, from which the
algorithm draws its actions, and of a table `ω.2 i a` of observations, the observation number `i`
of the source `a`. A stopping time `τ` of the filtration of the run
(`Bandits.ArrayModel.runFiltration`) reads the seeds and the observations that the algorithm has
read so far. This file shows that the run stopped at `min τ k` is a bounded round of the table, in
the sense of `ProbabilityTheory.DependsOnBelow`: its shape, the numbers of seeds and of
observations of each source that it reads, and the variables known at time `τ` on `{τ ≤ k}`, with
values in a space whose singletons are measurable, are determined by the entries below that shape.

The link between the filtration and the entries of the table is the pointwise notion of a stopped
variable, `Bandits.ArrayModel.IsStoppedVar`: at two points with the same seeds and the same history
up to the time `τ`, the time and the variable have the same values. For countably many sources, it
is related to the filtration in two directions. A stopping time and a variable known at that time
form a stopped variable if the variable has values in a space whose singletons are measurable.
Conversely, if `τ` and `f` are measurable and form a stopped variable, then `τ` is a stopping time
and `f`, replaced by `0` on `{τ = ⊤}`, is known at that time.

The filtration of the run is defined for countably many sources, and all statements about it assume
`[Countable α]`.

## Main definitions

* `Bandits.ArrayModel.IsStoppedVar alg τ f`: `τ` and `f` are determined, on the event `{τ = t}`,
  by the seeds `ω.1 0, …, ω.1 t` and the history of the first `t` rounds of `alg`.
* `Bandits.ArrayModel.stoppedShape alg τ k`: the seeds and the observations of each source that
  the run of `alg` reads by the time `min τ k`.

## Main statements

* `MeasureTheory.IsStoppingTime.isStoppedVar`: a stopping time of the filtration of the run and a
  variable known at that time, with values in a space whose singletons are measurable, form a
  stopped variable.
* `Bandits.ArrayModel.IsStoppedVar.isStoppingTime`,
  `Bandits.ArrayModel.IsStoppedVar.measurable_indicator_ne_top`: conversely, if `τ` and `f` form a
  stopped variable and are measurable, `τ` is a stopping time of the filtration of the run and `f`,
  replaced by `0` on `{τ = ⊤}`, is known at that time.
* `MeasureTheory.IsStoppingTime.dependsOnBelow_stoppedShape`,
  `MeasureTheory.IsStoppingTime.dependsOnBelow_indicator`: for a stopping time `τ` of the
  filtration of the run, the shape of the run stopped at `min τ k`, and, on `{τ ≤ k}`, a variable
  known at the time `τ` with values in a space whose singletons are measurable, are determined by
  the entries below that shape.
* `Bandits.ArrayModel.arrayMeasure_eq_arrayLaw`: the array measure of LML is
  `ProbabilityTheory.arrayLaw` for the uniform law of the seeds.

## Implementation notes

The definitions and proofs are adapted from the draft `notes/lean-wip/SeveralArms.lean` of the
paper project `RemyDegenne/evalues_research`, which formalizes [EVR26, Note 41], and
`MeasureTheory.IsStoppingTime.isStoppedVar` from
`EValuesResearch/ForLMLExplore/Bandits/ArrayModel/Filtration.lean` in the same repository at commit
`6db2ef6`.

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 41,
  `results/41-several-arms-bipolar-rate.md`.
-/

public section

open MeasureTheory ProbabilityTheory Learning

namespace Bandits.ArrayModel

variable {α 𝓧 β : Type*} [DecidableEq α] [Nonempty α] {mα : MeasurableSpace α}
  [StandardBorelSpace α] {m𝓧 : MeasurableSpace 𝓧} {alg : Algorithm Unit α 𝓧}
  {τ : ProbSpace α 𝓧 → WithTop ℕ}

/-! ### Stopping times and stopped variables in the array model -/

/-- In the array model, `τ` and `f` are determined, on the event `{τ = t}`, by the seeds
`ω.1 0, …, ω.1 t` and the history of the first `t` rounds of the algorithm `alg`. See
`MeasureTheory.IsStoppingTime.isStoppedVar` and `Bandits.ArrayModel.IsStoppedVar.isStoppingTime`
for the relation to the stopping times of the filtration of the run. -/
def IsStoppedVar (alg : Algorithm Unit α 𝓧) (τ : ProbSpace α 𝓧 → WithTop ℕ)
    (f : ProbSpace α 𝓧 → β) : Prop :=
  ∀ (ω ω' : ProbSpace α 𝓧) (t : ℕ), τ ω = t → (∀ i ≤ t, ω.1 i = ω'.1 i) →
    hist alg ω t = hist alg ω' t → τ ω' = t ∧ f ω' = f ω

lemma isStoppedVar_iff {f : ProbSpace α 𝓧 → β} :
    IsStoppedVar alg τ f ↔ ∀ (ω ω' : ProbSpace α 𝓧) (t : ℕ), τ ω = t →
      (∀ i ≤ t, ω.1 i = ω'.1 i) → hist alg ω t = hist alg ω' t → τ ω' = t ∧ f ω' = f ω :=
  Iff.rfl

/-- A stopping time of the filtration of a run and a variable known at that time, with values in a
space whose singletons are measurable, form a stopped variable: they are determined, on the event
`{τ = t}`, by the seeds up to time `t` and the history of the first `t` rounds. -/
lemma _root_.MeasureTheory.IsStoppingTime.isStoppedVar [Countable α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : ProbSpace α 𝓧 → β}
    (hτ : IsStoppingTime (runFiltration alg) τ) (hf : Measurable[hτ.measurableSpace] f) :
    IsStoppedVar alg τ f := by
  refine isStoppedVar_iff.2 fun ω ω' t ht hseed hhist ↦ ?_
  -- the event `{τ = t} ∩ {f = f ω}` is known at time `t` and contains `ω`
  have hA := (hτ.measurableSet_inter_eq_iff _ t).1
    ((hf (measurableSet_singleton (f ω))).inter (hτ.measurableSet_eq' t))
  have h := (measurableSet_runFiltration_iff.1 hA).2 ω ω' hseed hhist ⟨rfl, ht⟩
  exact ⟨h.2, h.1⟩

/-- If a measurable random time `τ` and a variable form a stopped variable, then `τ` is a stopping
time of the filtration of the run. -/
lemma IsStoppedVar.isStoppingTime [Countable α] {f : ProbSpace α 𝓧 → β}
    (h : IsStoppedVar alg τ f) (hτ : Measurable τ) : IsStoppingTime (runFiltration alg) τ := by
  intro t
  rw [← Nat.cast_withTop]
  refine measurableSet_runFiltration_iff.2
    ⟨measurableSet_le hτ measurable_const, fun ω ω' hseed hhist hω ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨s, hs⟩ := WithTop.exists_eq_natCast_of_ne_top (WithTop.ne_top_of_le_natCast hω)
  have hst : s ≤ t := by
    rw [hs] at hω
    exact_mod_cast hω
  -- the information at time `t` determines the information at the time `s = τ ω`
  have hs' := ((isStoppedVar_iff.1 h) ω ω' s hs (fun i hi ↦ hseed i (hi.trans hst))
    (by rw [hist_eq_castLE alg hst, hist_eq_castLE alg hst, hhist])).1
  rwa [hs', ← hs]

/-- If a measurable random time `τ` and a measurable variable `f` form a stopped variable, then
`f`, replaced by `0` on the event `{τ = ⊤}`, is known at the stopping time `τ` of the filtration of
the run. -/
lemma IsStoppedVar.measurable_indicator_ne_top [Countable α] [Zero β] [MeasurableSpace β]
    {f : ProbSpace α 𝓧 → β} (h : IsStoppedVar alg τ f) (hτ : Measurable τ) (hf : Measurable f) :
    Measurable[(h.isStoppingTime hτ).measurableSpace] ({ω | τ ω ≠ ⊤}.indicator f) := by
  have hτ' := h.isStoppingTime hτ
  intro B hB
  -- decompose along the values of `τ`
  have h_eq : {ω | τ ω ≠ ⊤}.indicator f ⁻¹' B =
      (⋃ t : ℕ, f ⁻¹' B ∩ {ω | τ ω = t}) ∪ ({ω | τ ω = ⊤} ∩ {_ω | (0 : β) ∈ B}) := by
    ext ω
    by_cases hω : τ ω = ⊤
    · simp [hω]
    · obtain ⟨t, ht⟩ := WithTop.exists_eq_natCast_of_ne_top hω
      simp [ht]
  rw [h_eq]
  refine (MeasurableSet.iUnion fun t ↦ ?_).union
    ((hτ'.measurable (measurableSet_singleton ⊤)).inter (.const _))
  refine (hτ'.measurableSet_inter_eq_iff _ t).2 (measurableSet_runFiltration_iff.2
    ⟨(hf hB).inter (hτ (measurableSet_singleton _)), fun ω ω' hseed hhist hω ↦ ?_⟩)
  obtain ⟨ht, hfω⟩ := (isStoppedVar_iff.1 h) ω ω' t hω.2 hseed hhist
  exact ⟨by simpa only [Set.mem_preimage, hfω] using hω.1, ht⟩

/-- The shape of the run of `alg` stopped at the time `min τ k`: the seeds
`ω.1 0, …, ω.1 (min τ k)` and, for each source, the observations read by that time. -/
noncomputable def stoppedShape (alg : Algorithm Unit α 𝓧) (τ : ProbSpace α 𝓧 → WithTop ℕ) (k : ℕ)
    (ω : ProbSpace α 𝓧) : ℕ × (α → ℕ) :=
  ((min (τ ω) k).untopA + 1, fun a ↦ pullCount (action alg) a (min (τ ω) k).untopA ω)

lemma stoppedShape_def (alg : Algorithm Unit α 𝓧) (τ : ProbSpace α 𝓧 → WithTop ℕ) (k : ℕ)
    (ω : ProbSpace α 𝓧) :
    stoppedShape alg τ k ω =
      ((min (τ ω) k).untopA + 1, fun a ↦ pullCount (action alg) a (min (τ ω) k).untopA ω) :=
  (rfl)

/-- The run stopped at `min τ k` reads at most `k` observations of each source. -/
lemma stoppedShape_snd_le (alg : Algorithm Unit α 𝓧) (τ : ProbSpace α 𝓧 → WithTop ℕ) (k : ℕ)
    (ω : ProbSpace α 𝓧) (a : α) : (stoppedShape alg τ k ω).2 a ≤ k :=
  (pullCount_le a _ ω).trans (WithTop.untopA_le (min_le_right _ _))

/-- The run stopped at `min τ k` reads `min τ k` observations. -/
lemma sum_stoppedShape_snd [Fintype α] (alg : Algorithm Unit α 𝓧) (τ : ProbSpace α 𝓧 → WithTop ℕ)
    (k : ℕ) (ω : ProbSpace α 𝓧) : ∑ a, (stoppedShape alg τ k ω).2 a = (min (τ ω) k).untopA :=
  sum_pullCount

lemma measurable_stoppedShape [Countable α] (alg : Algorithm Unit α 𝓧) (hτ : Measurable τ) (k : ℕ) :
    Measurable (stoppedShape alg τ k) := by
  have ht : Measurable fun ω ↦ (min (τ ω) k).untopA :=
    (hτ.min measurable_const).untopA
  refine (ht.add measurable_const).prodMk (measurable_pi_iff.2 fun a ↦ ?_)
  exact measurable_apply_of_countable
    (fun t ↦ measurable_pullCount (measurable_action alg) a t) ht

/-- Two points with the same entries below the shape of the run stopped at `min τ k` have the
same time `min τ k`, the same histories up to that time, and the same stopped variable if
`τ ≤ k`. -/
private lemma IsStoppedVar.eq_of_agreeBelow {f : ProbSpace α 𝓧 → β}
    (h : IsStoppedVar alg τ f) {k : ℕ} {ω ω' : ProbSpace α 𝓧}
    (hag : AgreeBelow (stoppedShape alg τ k ω) ω ω') :
    (min (τ ω') k).untopA = (min (τ ω) k).untopA ∧ (τ ω' ≤ k ↔ τ ω ≤ k) ∧
      (τ ω ≤ k → f ω' = f ω) ∧
      hist alg ω' (min (τ ω) k).untopA = hist alg ω (min (τ ω) k).untopA := by
  rw [agreeBelow_iff] at hag
  set t := (min (τ ω) k).untopA with ht
  have hcoe : (t : WithTop ℕ) = min (τ ω) k :=
    WithTop.natCast_untopA (WithTop.ne_top_of_le_natCast (min_le_right _ _))
  have htk : t ≤ k := WithTop.untopA_le (min_le_right _ _)
  have hseed (i : ℕ) (hi : i ≤ t) : ω.1 i = ω'.1 i :=
    hag.1 i (by simp only [stoppedShape_def]; omega)
  have hhist (j : ℕ) (hj : j ≤ t) : hist alg ω j = hist alg ω' j :=
    hist_congr alg j (fun i hi ↦ hseed i (by omega))
      fun i a hi ↦ hag.2 a i (hi.trans_le (pullCount_mono a hj ω))
  by_cases hle : τ ω ≤ k
  · have hτ : τ ω = t := by rw [hcoe, min_eq_left hle]
    obtain ⟨hτ', hf⟩ := (isStoppedVar_iff.1 h) ω ω' t hτ hseed (hhist t le_rfl)
    refine ⟨?_, by rw [hτ', hτ], fun _ ↦ hf, (hhist t le_rfl).symm⟩
    rw [hτ', min_eq_left (by exact_mod_cast htk), WithTop.untopA_natCast]
  · have hkt : t = k := by
      rw [ht, min_eq_right (not_le.1 hle).le, WithTop.untopA_natCast]
    have hle' : ¬ τ ω' ≤ k := by
      intro hle'
      obtain ⟨t', ht'⟩ := WithTop.exists_eq_natCast_of_ne_top (WithTop.ne_top_of_le_natCast hle')
      have ht'k : t' ≤ k := by rw [ht'] at hle'; exact_mod_cast hle'
      obtain ⟨hτ, -⟩ := (isStoppedVar_iff.1 h) ω' ω t' ht'
        (fun i hi ↦ (hseed i (by omega)).symm) (hhist t' (by omega)).symm
      exact hle (by rw [hτ]; exact_mod_cast ht'k)
    refine ⟨?_, by simp [hle, hle'], fun h' ↦ absurd h' hle, (hhist t le_rfl).symm⟩
    rw [min_eq_right (not_le.1 hle').le, hkt, WithTop.untopA_natCast]

/-- For a stopping time `τ` of the filtration of the run, the shape of the run stopped at
`min τ k` is determined by the entries below itself. -/
lemma _root_.MeasureTheory.IsStoppingTime.dependsOnBelow_stoppedShape [Countable α]
    (hτ : IsStoppingTime (runFiltration alg) τ) (k : ℕ) :
    DependsOnBelow (stoppedShape alg τ k) (stoppedShape alg τ k) := by
  refine dependsOnBelow_iff.2 fun ω ω' hag ↦ ?_
  obtain ⟨ht, -, -, hhist⟩ :=
    (hτ.isStoppedVar (f := fun _ ↦ ()) measurable_const).eq_of_agreeBelow hag
  simp only [stoppedShape_def, ht, Prod.mk.injEq, true_and]
  funext a
  rw [pullCount_action_eq, pullCount_action_eq, hhist]

/-- A variable known at a stopping time `τ` of the filtration of the run, with values in a space
whose singletons are measurable, is determined, on the event `{τ ≤ k}`, by the entries below the
shape of the run stopped at `min τ k`. -/
lemma _root_.MeasureTheory.IsStoppingTime.dependsOnBelow_indicator [Countable α] [Zero β]
    [MeasurableSpace β] [MeasurableSingletonClass β] {f : ProbSpace α 𝓧 → β}
    (hτ : IsStoppingTime (runFiltration alg) τ) (hf : Measurable[hτ.measurableSpace] f) (k : ℕ) :
    DependsOnBelow (stoppedShape alg τ k) ({ω | τ ω ≤ k}.indicator f) := by
  refine dependsOnBelow_iff.2 fun ω ω' hag ↦ ?_
  obtain ⟨-, hiff, hf, -⟩ := (hτ.isStoppedVar hf).eq_of_agreeBelow hag
  by_cases hle : τ ω ≤ k
  · rw [Set.indicator_of_mem (s := {ω | τ ω ≤ k}) hle,
      Set.indicator_of_mem (s := {ω | τ ω ≤ k}) (hiff.2 hle), hf hle]
  · rw [Set.indicator_of_notMem (s := {ω | τ ω ≤ k}) hle,
      Set.indicator_of_notMem (s := {ω | τ ω ≤ k}) (mt hiff.1 hle)]

omit [DecidableEq α] [Nonempty α] [StandardBorelSpace α] in
/-- The array measure of LML is the law of the uniform seeds and of the table. -/
lemma arrayMeasure_eq_arrayLaw (ν : Kernel α 𝓧) :
    arrayMeasure ν = arrayLaw volume fun a ↦ ν a := by
  rw [arrayLaw_def, arrayMeasure, streamMeasure]

end Bandits.ArrayModel
