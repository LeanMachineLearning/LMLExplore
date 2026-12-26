/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.TotalVariation.Separable
public import Mathlib.Topology.EMetricSpace.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Sequences

/-!
# Sets of measures that are compact in total variation

A set of measures `𝒬` is *compact in total variation* (`MeasureTheory.IsTVCompact`) when every
sequence of members of `𝒬` has a subsequence that converges to a member of `𝒬` for Mathlib's total
variation distance `etvDist`, with values in `ℝ≥0∞`. Since `etvDist Q R = ∞` as soon as `Q` or `R`
is not finite, every member of a compact set is a finite measure
(`MeasureTheory.IsTVCompact.isFiniteMeasure`), and a finite set is compact when its members are
finite. The measurable space is arbitrary, and the masses of the members need not be equal.

Mathlib has no topology on the measures given by `etvDist`, which is not a pseudometric on all the
measures: the distance from an infinite measure to itself is `∞`. On the finite measures `etvDist`
is an extended distance, for which sequential compactness is compactness: for a map `κ` from an
extended pseudometric space to the measures that preserves the distances, `κ '' s` is compact in
total variation exactly when `s` is compact
(`MeasureTheory.isTVCompact_image_iff_of_edist_eq`). So Mathlib's theorems on compact spaces apply
to the sets compact in total variation, through `MeasureTheory.IsTVCompact.exists_compactSpace`.

## Main definitions

* `MeasureTheory.IsTVCompact 𝒬`: every sequence of `𝒬` has a subsequence that converges in `𝒬` for
  `etvDist`.

## Main statements

* `MeasureTheory.IsTVCompact.isFiniteMeasure`: the members of a set compact in total variation are
  finite measures.
* `Set.Finite.isTVCompact`: a finite set of finite measures is compact in total variation.
* `MeasureTheory.isTVCompact_image_iff_of_edist_eq`: for a map `κ` with
  `edist k k' = etvDist (κ k) (κ k')`, the set `κ '' s` is compact in total variation if and only if
  `s` is compact.
* `MeasureTheory.IsTVCompact.exists_compactSpace`: a set compact in total variation is the range of
  such a map on a compact extended metric space.
* `MeasureTheory.IsTVCompact.isTVSeparable`: a set compact in total variation is separable in total
  variation.
* `MeasureTheory.continuous_measure_of_etvDist_le_mul_edist`: for a map `κ` with
  `etvDist (κ k) (κ k') ≤ C * edist k k'` and a finite `C`, `κ k s` is continuous in `k` for every
  measurable `s`.

## Implementation notes

The definition is stated with sequences, as `MeasureTheory.IsTVSeparable` is stated with a countable
subset, so that no topology or type synonym for the measures is needed.

The definition, the lemmas on the members and on the finite sets,
`MeasureTheory.IsTVCompact.exists_compactSpace` and
`MeasureTheory.continuous_measure_of_etvDist_le_mul_edist`, stated there for a map that preserves
the distances, are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/TotalVariation/Compact.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

universe u

variable {X : Type u} {mX : MeasurableSpace X} {𝒬 : Set (Measure X)}

/-- A set of measures is **compact in total variation** when every sequence of its members has a
subsequence that converges to one of its members for `etvDist`. -/
def IsTVCompact (𝒬 : Set (Measure X)) : Prop :=
  ∀ P : ℕ → Measure X, (∀ n, P n ∈ 𝒬) →
    ∃ R ∈ 𝒬, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ etvDist (P (φ n)) R) atTop (𝓝 0)

/-- The definition of compactness in total variation. -/
lemma isTVCompact_iff :
    IsTVCompact 𝒬 ↔ ∀ P : ℕ → Measure X, (∀ n, P n ∈ 𝒬) →
      ∃ R ∈ 𝒬, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ etvDist (P (φ n)) R) atTop (𝓝 0) :=
  Iff.rfl

/-- The members of a set compact in total variation are finite measures. -/
lemma IsTVCompact.isFiniteMeasure (h : IsTVCompact 𝒬) {Q : Measure X} (hQ : Q ∈ 𝒬) :
    IsFiniteMeasure Q := by
  obtain ⟨R, -, φ, -, hφ⟩ := h (fun _ ↦ Q) fun _ ↦ hQ
  exact (etvDist_lt_top_iff.1
    ((tendsto_const_nhds_iff.1 hφ).trans_lt ENNReal.zero_lt_top)).1

/-- **A finite set of finite measures is compact in total variation.** -/
lemma _root_.Set.Finite.isTVCompact (h : 𝒬.Finite) (hfin : ∀ Q ∈ 𝒬, IsFiniteMeasure Q) :
    IsTVCompact 𝒬 := by
  intro P hP
  -- the sequence takes one of the finitely many values infinitely often
  obtain ⟨R, hR, hinf⟩ : ∃ R ∈ 𝒬, ∃ᶠ n in atTop, P n = R := by
    simpa using (h.frequently_exists (l := atTop) (p := fun R n ↦ P n = R)).1
      (Frequently.of_forall fun n ↦ ⟨P n, hP n, rfl⟩)
  obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hinf
  have := hfin R hR
  exact ⟨R, hR, φ, hφ, by simp [hφR]⟩

/-- The empty set is compact in total variation. -/
lemma isTVCompact_empty : IsTVCompact (∅ : Set (Measure X)) :=
  finite_empty.isTVCompact fun _ h ↦ absurd h (notMem_empty _)

/-- **Compactness in total variation is compactness for the distance `etvDist`.** For a map `κ` from
an extended pseudometric space to the measures such that the total variation distance of the values
is the distance of the arguments, the image of a set `s` is compact in total variation if and only
if `s` is compact. -/
theorem isTVCompact_image_iff_of_edist_eq {K : Type*} [PseudoEMetricSpace K] {κ : K → Measure X}
    (hκ : ∀ k k', edist k k' = etvDist (κ k) (κ k')) {s : Set K} :
    IsTVCompact (κ '' s) ↔ IsCompact s := by
  rw [isCompact_iff_isSeqCompact]
  refine ⟨fun h x hx ↦ ?_, fun h P hP ↦ ?_⟩
  · obtain ⟨_, ⟨a, ha, rfl⟩, φ, hφ, hlim⟩ := h (fun n ↦ κ (x n)) fun n ↦ mem_image_of_mem κ (hx n)
    exact ⟨a, ha, φ, hφ, tendsto_iff_edist_tendsto_0.2
      (by simpa only [hκ, Function.comp_apply] using hlim)⟩
  · choose x hx hxP using hP
    obtain ⟨a, ha, φ, hφ, hlim⟩ := h hx
    exact ⟨κ a, mem_image_of_mem κ ha, φ, hφ,
      by simpa only [hκ, hxP, Function.comp_apply] using tendsto_iff_edist_tendsto_0.1 hlim⟩

/-- **A set compact in total variation is the image of a compact space by a map that preserves the
distances**: it is the range of a map `κ` on a compact extended metric space `K`, such that the
distance on `K` is the total variation distance of the values of `κ`. -/
theorem IsTVCompact.exists_compactSpace (h : IsTVCompact 𝒬) :
    ∃ (K : Type u) (_ : EMetricSpace K) (_ : CompactSpace K) (κ : K → Measure X),
      range κ = 𝒬 ∧ ∀ k k', edist k k' = etvDist (κ k) (κ k') := by
  have hfin (P : 𝒬) : IsFiniteMeasure (P : Measure X) := h.isFiniteMeasure P.property
  -- the set itself, with the distance `etvDist`
  let inst : EMetricSpace 𝒬 :=
    { edist := fun P R ↦ etvDist (P : Measure X) R
      edist_self := fun P ↦ etvDist_self _
      edist_comm := fun P R ↦ etvDist_comm _ _
      edist_triangle := fun P R T ↦ etvDist_triangle _ _ _
      eq_of_edist_eq_zero := fun {P R} hPR ↦ Subtype.ext (etvDist_eq_zero_iff.1 hPR) }
  have hedist (P R : 𝒬) : edist P R = etvDist (P : Measure X) R := rfl
  refine ⟨𝒬, inst, ?_, Subtype.val, Subtype.range_val, hedist⟩
  rwa [← isCompact_univ_iff, ← isTVCompact_image_iff_of_edist_eq hedist, image_univ,
    Subtype.range_val]

/-- A set compact in total variation is separable in total variation. -/
lemma IsTVCompact.isTVSeparable (h : IsTVCompact 𝒬) : IsTVSeparable 𝒬 := by
  obtain ⟨K, _, _, κ, rfl, hκ⟩ := h.exists_compactSpace
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense K
  refine isTVSeparable_iff.2 ⟨κ '' D, image_subset_range κ D, hDc.image κ, ?_⟩
  rintro _ ⟨k, rfl⟩ ε hε
  obtain ⟨d, hd, hkd⟩ := EMetric.mem_closure_iff.1 (hD k) ε hε
  exact ⟨κ d, mem_image_of_mem κ hd, (hκ k d).symm.trans_lt hkd⟩

/-- **Setwise continuity from the total variation distance.** For a map `κ` from an extended
pseudometric space to the measures such that `etvDist (κ k) (κ k') ≤ C * edist k k'` for a finite
`C`, the measure `κ k s` of a measurable set `s` is a continuous function of `k`. -/
theorem continuous_measure_of_etvDist_le_mul_edist {K : Type*} [PseudoEMetricSpace K]
    {κ : K → Measure X} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hκ : ∀ k k', etvDist (κ k) (κ k') ≤ C * edist k k') {s : Set X} (hs : MeasurableSet s) :
    Continuous fun k ↦ κ k s := by
  refine continuous_iff_continuousAt.2 fun k ↦ tendsto_measure_of_tendsto_etvDist ?_ hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
    fun k' ↦ hκ k' k
  simpa using ENNReal.Tendsto.const_mul (tendsto_iff_edist_tendsto_0.1 (tendsto_id (x := 𝓝 k)))
    (.inr hC)

end MeasureTheory
