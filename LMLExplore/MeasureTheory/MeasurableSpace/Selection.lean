/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Semicontinuity.Basic
import LMLExplore.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Measurable selections from closed relations, and of constrained maximizers

Let `F ⊆ Z × W` be a closed relation between a space `Z` whose open sets are measurable and a
σ-compact Polish space `W`. The points `z` related to some `w` form a measurable set, and such a `w`
can be chosen measurably in `z`. For a Polish space `Z`, this is an elementary case of the theorem
of Arsenin and Kunugui on Borel sets with σ-compact sections [Kec95, Theorem 18.18].

It follows that the maximizers of an upper semicontinuous objective `f z` under the constraint
`(z, w) ∈ F` can be chosen measurably in `z`, with a measurable maximal value, as soon as they
exist. This is a measurable counterpart of Berge's maximum theorem
(`LMLExplore/Topology/Semicontinuity/Berge.lean`), with no compactness of the constraint sets.
[Cle26b, Lemma 6] uses such a choice to send each bet to a maximal bet that dominates it: among the
bets `w` that dominate a given bet, it takes one with the largest value at a well-chosen point.

## Main statements

* `IsClosed.measurableSet_setOf_exists_mem`: for `F` closed and `s` σ-compact, the points `z` such
  that `(z, w) ∈ F` for some `w ∈ s` form a measurable set.
* `IsClosed.exists_measurable_forall_mem`: a closed relation has a measurable selection, defined on
  the whole space and valid wherever the relation has a solution.
* `IsClosed.exists_measurable_forall_mem_isMaxOn`: a measurable choice of the maximizers of an upper
  semicontinuous function under closed constraints, with a measurable maximal value.
* `IsClosed.exists_measurable_infDist_eq_dist`: a measurable choice of the projections on a nonempty
  closed subset of a proper metric space.

## Implementation notes

The selections come from the Kuratowski–Ryll-Nardzewski theorem [Kec95, Theorem 12.13], Tau Ceti's
`TauCeti.exists_measurable_forall_mem`. Tau Ceti's `Continuous.exists_measurable_isMinOn` is the
selection of minimizers for a jointly continuous function and no constraint.

In the theorem on maximizers the data depend on `ω` through a measurable map `z : Ω → Z`, and a
maximizer is only assumed to exist at the points `z ω`. So the objective and the constraints may be
semicontinuous in some Borel function of the parameter without being so in the parameter itself, and
parameters without a maximizer are excluded by taking for `Ω` a subtype.

The selection from a closed relation is adapted from
`ForLMLExplore/MeasureTheory/Constructions/Polish/ClosedSelection.lean`, and the theorem on
maximizers from the proof of `ProbabilityTheory.exists_measurable_mem_maximalBets` in
`ForLMLExplore/EValues/MeanNull/Maximal.lean`, in `RemyDegenne/Clerico2026Sequential` at commit
`c62c15f484dbc113a95b01a1b12ee7ddc786f87c`. The theorem on projections generalizes
`exists_measurable_isMinOn_truncatedSimplex` of
`EValuesResearch/ForLMLExplore/Identification/SumTracking.lean`, in `RemyDegenne/evalues_research`
at commit `6db2ef6`.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
-/

public section

open Set

variable {Z W : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [TopologicalSpace W] {F : Set (Z × W)}

/-- For a closed `F ⊆ Z × W`, with `Z` a space whose open sets are measurable, and a σ-compact
`s ⊆ W`, the points `z` such that `(z, w) ∈ F` for some `w ∈ s` form a measurable set. -/
theorem IsClosed.measurableSet_setOf_exists_mem (hF : IsClosed F) {s : Set W}
    (hs : IsSigmaCompact s) : MeasurableSet {z | ∃ w ∈ s, (z, w) ∈ F} := by
  obtain ⟨K, hK, rfl⟩ := hs
  -- The set is by definition the preimage of `⋃ n, K n` by the relation `F`.
  change MeasurableSet (SetRel.preimage F (⋃ n, K n))
  rw [SetRel.preimage_iUnion]
  exact .iUnion fun n ↦ (hF.relPreimage_of_isCompact (hK n)).measurableSet

variable [PolishSpace W] [SigmaCompactSpace W] [MeasurableSpace W] [BorelSpace W]

/-- **Measurable selection from a closed relation**: for a closed `F ⊆ Z × W`, with `Z` a space
whose open sets are measurable and `W` a nonempty σ-compact Polish space, there is a measurable
`g : Z → W` such that `(z, g z) ∈ F` for every `z` for which some `w` satisfies `(z, w) ∈ F`. -/
theorem IsClosed.exists_measurable_forall_mem [Nonempty W] (hF : IsClosed F) :
    ∃ g : Z → W, Measurable g ∧ ∀ z, (∃ w, (z, w) ∈ F) → (z, g z) ∈ F := by
  classical
  have hD : MeasurableSet {z | ∃ w, (z, w) ∈ F} := by
    simpa using hF.measurableSet_setOf_exists_mem isSigmaCompact_univ
  -- On the measurable set of the points related to some `w`, select with the theorem of
  -- Kuratowski and Ryll-Nardzewski. Elsewhere, take a constant.
  obtain ⟨g, hg, hgF⟩ := TauCeti.exists_measurable_forall_mem
    (Z := {z | ∃ w, (z, w) ∈ F}) (M := fun z ↦ {w | (z.val, w) ∈ F})
    (fun z ↦ hF.preimage (by fun_prop)) (fun z ↦ z.property) fun U hU ↦ by
      convert measurable_subtypeVal (hF.measurableSet_setOf_exists_mem hU.isSigmaCompact) using 1
      ext z
      simp only [Set.Nonempty, mem_inter_iff, mem_ofPred_eq, mem_preimage, and_comm]
  refine ⟨fun z ↦ if hz : ∃ w, (z, w) ∈ F then g ⟨z, hz⟩ else Classical.arbitrary W,
    Measurable.dite hg measurable_const hD, fun z hz ↦ ?_⟩
  simpa only [hz, ↓reduceDIte, mem_ofPred_eq] using hgF ⟨z, hz⟩

/-- **Measurable selection of constrained maximizers.** Let `F ⊆ Z × W` be closed, with `Z` a space
whose open sets are measurable and `W` a σ-compact Polish space, let `f : Z → W → γ` be jointly
upper semicontinuous on `F`, with values in a linear order whose order topology is second countable,
and let `z : Ω → Z` be measurable. If, for every `ω`, the function `f (z ω)` has a maximizer on
`{w | (z ω, w) ∈ F}`, then a maximizer can be chosen measurably in `ω`, and the maximal value is
measurable in `ω`. -/
theorem IsClosed.exists_measurable_forall_mem_isMaxOn {Ω γ : Type*} [MeasurableSpace Ω]
    [LinearOrder γ] [TopologicalSpace γ] [OrderTopology γ] [SecondCountableTopology γ]
    [MeasurableSpace γ] [BorelSpace γ] (hF : IsClosed F) {f : Z → W → γ}
    (hf : UpperSemicontinuousOn ↿f F) {z : Ω → Z} (hz : Measurable z)
    (hmax : ∀ ω, ∃ w, (z ω, w) ∈ F ∧ IsMaxOn (f (z ω)) {w | (z ω, w) ∈ F} w) :
    ∃ g : Ω → W, Measurable g ∧ Measurable (fun ω ↦ f (z ω) (g ω)) ∧
      ∀ ω, (z ω, g ω) ∈ F ∧ IsMaxOn (f (z ω)) {w | (z ω, w) ∈ F} (g ω) := by
  simp only [isMaxOn_iff, mem_ofPred_eq] at hmax ⊢
  choose m hmF hm using hmax
  -- The `w` with `(z, w) ∈ F` and a value `f z w` at least `c`, as a closed relation between
  -- `(z, c)` and `w`.
  let G : Set ((Z × γ) × W) := {q | (q.1.1, q.2) ∈ F ∧ q.1.2 ≤ f q.1.1 q.2}
  have hG : IsClosed G := ((upperSemicontinuousOn_iff_isClosed_hypograph hF).1 hf).preimage
    (f := fun q : (Z × γ) × W ↦ ((q.1.1, q.2), q.1.2)) (by fun_prop)
  -- The maximal value is at least `c` at `ω` exactly when `(z ω, c)` is related to some `w`.
  have hval : Measurable fun ω ↦ f (z ω) (m ω) := by
    refine measurable_of_Ici fun c ↦ ?_
    convert (hz.prodMk (measurable_const (a := c)))
      (hG.measurableSet_setOf_exists_mem isSigmaCompact_univ) using 1
    ext ω
    simp only [G, mem_preimage, mem_Ici, mem_univ, true_and, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨m ω, hmF ω, h⟩, fun ⟨w, hw, h⟩ ↦ h.trans (hm ω w hw)⟩
  cases isEmpty_or_nonempty Ω
  · exact ⟨isEmptyElim, measurable_of_empty _, measurable_of_empty _, isEmptyElim⟩
  have : Nonempty W := ⟨m (Classical.arbitrary Ω)⟩
  -- Select a `w` whose value is at least the maximal one.
  obtain ⟨g, hg, hgG⟩ := hG.exists_measurable_forall_mem
  have hgF (ω : Ω) := hgG (z ω, f (z ω) (m ω)) ⟨m ω, hmF ω, le_rfl⟩
  refine ⟨fun ω ↦ g (z ω, f (z ω) (m ω)), hg.comp (hz.prodMk hval), ?_,
    fun ω ↦ ⟨(hgF ω).1, fun w hw ↦ (hm ω w hw).trans (hgF ω).2⟩⟩
  convert hval using 2 with ω
  exact le_antisymm (hm ω _ (hgF ω).1) (hgF ω).2

/-- **Measurable projections.** For a nonempty closed subset `s` of a proper metric space, there is
a measurable map that sends every point `x` to a point of `s` at smallest distance from `x`. Such a
point is not unique in general. -/
theorem IsClosed.exists_measurable_infDist_eq_dist {X : Type*} [MetricSpace X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ g : X → X, Measurable g ∧ ∀ x, g x ∈ s ∧ Metric.infDist x s = dist x (g x) := by
  have : Nonempty X := hne.to_type
  have hF : IsClosed {p : X × X | p.2 ∈ s ∧ Metric.infDist p.1 s = dist p.1 p.2} :=
    (hs.preimage continuous_snd).inter
      (isClosed_eq ((Metric.continuous_infDist_pt s).comp continuous_fst) continuous_dist)
  obtain ⟨g, hg, hgF⟩ := hF.exists_measurable_forall_mem
  exact ⟨g, hg, fun x ↦ hgF x (hs.exists_infDist_eq_dist hne x)⟩
