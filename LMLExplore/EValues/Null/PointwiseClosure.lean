/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.TotalVariation.Compact
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import LMLExplore.MeasureTheory.Measure.TotalVariation.Countable
import LMLExplore.Topology.Separation.Hausdorff
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Sequences

/-!
# The pointwise closure of a set of measures

On a countable space `𝓧`, a measure is determined by the masses `x ↦ R {x}` of its points
(`MeasureTheory.Measure.ext_of_singleton`). The pointwise closure of a set `S` of measures on `𝓧`
is the set of the measures `R` whose masses of points lie in the closure of those of the members
of `S`, for the product topology of `𝓧 → ℝ≥0∞`: the pointwise limits of sequences of members of
`S`. Mass may escape to infinity along such a sequence, but it cannot appear, so the members of
the pointwise closure of a set of measures of mass at most `c` have mass at most `c`, by Fatou's
lemma for sums; the pointwise closure of a set of probability measures can contain measures of
mass less than one.

An instance is a family `ν : α → Measure 𝓧` of measures, one for each source `a : α`. The pointwise
closure of a set `Λ` of instances is the set of the instances whose masses of points `ν a {x}` are
in the closure of those of the members of `Λ`, for the product topology of `α → 𝓧 → ℝ≥0∞`. With
countably many sources and a countable space, these are the limits of sequences of members of `Λ`,
where the masses of all the sources converge along the same sequence.

## Main definitions

* `ProbabilityTheory.pointwiseClosure S`: the measures whose masses of points are in the closure of
  those of the members of `S`.
* `ProbabilityTheory.instancePointwiseClosure Λ`: the pointwise closure of a set of instances.

## Main statements

* `ProbabilityTheory.mem_pointwiseClosure_iff_exists_seq`: on a countable space, the pointwise
  closure is the set of the measures whose masses of points are the limits of those of a sequence
  of members of `S`.
* `ProbabilityTheory.pointwiseClosure_pointwiseClosure`: the pointwise closure is idempotent.
* `Set.Finite.pointwiseClosure_eq`: on a countable space, a finite set is its own pointwise closure.
* `ProbabilityTheory.isCompact_image_pointwiseClosure`: on a space with measurable singletons, the
  masses of the points of the members of the pointwise closure form a compact subset of
  `𝓧 → ℝ≥0∞`.
* `ProbabilityTheory.exists_mem_pointwiseClosure_tendsto_subseq`: on a countable space with
  measurable singletons, every sequence of members of `S` has a subsequence whose masses of points
  converge to those of a member of the pointwise closure.
* `ProbabilityTheory.measure_univ_le_of_mem_pointwiseClosure`: on a countable space with
  measurable singletons, the members of the pointwise closure of a set of measures of mass at most
  `c` have mass at most `c`.
* `ProbabilityTheory.isFiniteMeasure_of_mem_pointwiseClosure`: for a finite bound `c`, they are
  finite measures.
* `ProbabilityTheory.measure_univ_eq_of_mem_pointwiseClosure`,
  `ProbabilityTheory.isProbabilityMeasure_of_mem_pointwiseClosure`: on a finite space
  with measurable singletons, the pointwise closure of a set of measures of mass `c`, or of
  probability measures, consists of such measures.
* `ProbabilityTheory.isTVCompact_pointwiseClosure`: on a countable space with measurable
  singletons, the pointwise closure is compact in total variation when its members have the same
  finite mass.
* `ProbabilityTheory.measurableSet_pointwiseClosure`: on a countable space with measurable
  singletons, the pointwise closure is a measurable set of measures.
* `ProbabilityTheory.pointwiseClosure_range_of_tendsto`: the pointwise closure of a sequence of
  measures whose masses of points converge to those of `R` adds `R` to the sequence.
* `ProbabilityTheory.instancePointwiseClosure_instancePointwiseClosure`: the pointwise closure of a
  set of instances is idempotent.
* `ProbabilityTheory.image_instancePointwiseClosure`,
  `ProbabilityTheory.exists_mem_instancePointwiseClosure_eq_of_tendsto`: on a space with measurable
  singletons, the limits of the masses of points of members of `Λ`, along any filter, are the masses
  of points of a member of the pointwise closure of `Λ`.
* `ProbabilityTheory.mem_instancePointwiseClosure_iff_exists_seq`: for countably many sources and a
  countable space, the pointwise closure of `Λ` is the set of the limits of the masses of points of
  sequences of members of `Λ`.
* `ProbabilityTheory.instancePointwiseClosure_range_of_tendsto`: on a countable space, the
  pointwise closure of a sequence of instances whose masses of points converge to those of `ν` adds
  `ν` to the sequence.
* `ProbabilityTheory.measure_univ_le_of_mem_instancePointwiseClosure`: on a countable space with
  measurable singletons, the members of the pointwise closure of `Λ` have masses at most a bound on
  those of `Λ`, and
  `ProbabilityTheory.isFiniteMeasure_of_mem_instancePointwiseClosure`: for a finite bound, they
  are instances of finite measures.

## Implementation notes

The closure is taken among all measures, with no condition on their masses. It is meant for a
countable space, where a measure is determined by the masses of its points and the product
topology of `𝓧 → ℝ≥0∞` is first countable; the bound on the masses also asks for measurable
singletons, for the mass of a measure to be the sum of the masses of its points. The compactness
asks for them too, on any space, for every function `𝓧 → ℝ≥0∞` to give the masses of the points of
a measure.

The definition and its first lemmas are adapted from
`EValuesResearch/Results/CountableAlphabetRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, which formalizes [DS26, Theorem 4.14], rewritten on the API of
LMLExplore. The converging subsequences and the results on finite spaces are adapted from
`EValuesResearch/ForLMLExplore/EValues/Null/PointwiseClosure.lean` (commit `7eebb86`) in the same
project, which has them for sets of probability measures on a finite alphabet, the subsequences
with real masses. `Set.Finite.pointwiseClosure_eq` and
`ProbabilityTheory.isTVCompact_pointwiseClosure` are adapted from
`EValuesResearch/Results/Atlas/FinitePairs.lean` and
`EValuesResearch/Results/Atlas/FiniteAlphabet.lean` (commit `d64e10e`) in the same project, the
second one stated there on a finite alphabet. The pointwise closure of a set of instances is adapted
from `EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) in the same project.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 41, *The lower bound at the bipolar rate, with several arms*,
  Section 8, and Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*, Section 2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S : Set (Measure 𝓧)} {R : Measure 𝓧}

/-- The pointwise closure of a set `S` of measures: the measures `R` whose masses of points
`x ↦ R {x}` are in the closure, for the product topology of `𝓧 → ℝ≥0∞`, of the masses of points
of the members of `S` [DS26, Theorem 4.14]. On a countable space it is the set of the
pointwise limits of sequences of members of `S` (`mem_pointwiseClosure_iff_exists_seq`). -/
def pointwiseClosure (S : Set (Measure 𝓧)) : Set (Measure 𝓧) :=
  {R | (fun x ↦ R {x}) ∈ closure ((fun P x ↦ P {x}) '' S)}

/-- A measure is in the pointwise closure of `S` exactly when its masses of points are in the
closure of those of the members of `S`. -/
theorem mem_pointwiseClosure_iff :
    R ∈ pointwiseClosure S ↔ (fun x ↦ R {x}) ∈ closure ((fun P x ↦ P {x}) '' S) :=
  Iff.rfl

/-- A set of measures is contained in its pointwise closure. -/
theorem subset_pointwiseClosure : S ⊆ pointwiseClosure S :=
  fun P hP ↦ subset_closure ⟨P, hP, rfl⟩

/-- The pointwise closure is monotone. -/
@[gcongr]
theorem pointwiseClosure_mono {T : Set (Measure 𝓧)} (h : S ⊆ T) :
    pointwiseClosure S ⊆ pointwiseClosure T :=
  fun _ hR ↦ closure_mono (image_mono h) hR

/-- The pointwise closure of the empty set is empty. -/
@[simp]
theorem pointwiseClosure_empty : pointwiseClosure (∅ : Set (Measure 𝓧)) = ∅ := by
  ext R
  simp [mem_pointwiseClosure_iff]

/-- The masses of the points of the members of the pointwise closure of `S` are in the closure of
those of the members of `S`. It is an equality on a space with measurable singletons
(`image_pointwiseClosure`). -/
theorem image_pointwiseClosure_subset :
    (fun (R : Measure 𝓧) x ↦ R {x}) '' pointwiseClosure S ⊆ closure ((fun P x ↦ P {x}) '' S) :=
  image_subset_iff.2 fun _ hR ↦ mem_pointwiseClosure_iff.1 hR

/-- The pointwise closure is closed for the pointwise closure. -/
@[simp]
theorem pointwiseClosure_pointwiseClosure :
    pointwiseClosure (pointwiseClosure S) = pointwiseClosure S := by
  refine Subset.antisymm (fun R hR ↦ mem_pointwiseClosure_iff.2 ?_) subset_pointwiseClosure
  exact closure_minimal image_pointwiseClosure_subset isClosed_closure
    (mem_pointwiseClosure_iff.1 hR)

/-- On a countable space, a finite set of measures is its own pointwise closure. -/
theorem _root_.Set.Finite.pointwiseClosure_eq [Countable 𝓧] (hS : S.Finite) :
    pointwiseClosure S = S := by
  refine Subset.antisymm (fun R hR ↦ ?_) subset_pointwiseClosure
  rw [mem_pointwiseClosure_iff, (hS.image _).isClosed.closure_eq] at hR
  obtain ⟨P, hP, h⟩ := hR
  rwa [← Measure.ext_of_singleton fun x ↦ congrFun h x]

/-- On a space with measurable singletons, every point of the closure of the masses of points of the
members of `S` consists of the masses of the points of a measure, a member of the pointwise
closure. -/
theorem image_pointwiseClosure [MeasurableSingletonClass 𝓧] :
    (fun (R : Measure 𝓧) x ↦ R {x}) '' pointwiseClosure S =
      closure ((fun P x ↦ P {x}) '' S) := by
  refine Subset.antisymm image_pointwiseClosure_subset fun r hr ↦ ?_
  have h : (fun x ↦ Measure.sum (fun a ↦ r a • Measure.dirac a) {x}) = r :=
    funext fun _ ↦ Measure.sum_smul_dirac_singleton
  exact ⟨_, mem_pointwiseClosure_iff.2 (by rwa [h]), h⟩

/-- **Compactness of the pointwise closure**: on a space with measurable singletons, the masses of
the points of the members of the pointwise closure form a compact set, for the product topology of
`𝓧 → ℝ≥0∞`. -/
theorem isCompact_image_pointwiseClosure [MeasurableSingletonClass 𝓧] :
    IsCompact ((fun (R : Measure 𝓧) x ↦ R {x}) '' pointwiseClosure S) := by
  rw [image_pointwiseClosure]
  exact isClosed_closure.isCompact

/-- On a countable space, the pointwise closure of `S` is the set of the measures whose masses of
points are the limits of those of a sequence of members of `S` [EVR26, Note 43, Section 2]. -/
theorem mem_pointwiseClosure_iff_exists_seq [Countable 𝓧] :
    R ∈ pointwiseClosure S ↔ ∃ P : ℕ → Measure 𝓧, (∀ k, P k ∈ S) ∧
      ∀ x, Tendsto (fun k ↦ P k {x}) atTop (𝓝 (R {x})) := by
  rw [mem_pointwiseClosure_iff, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨r, hr, hlim⟩
    choose P hPS hPr using hr
    refine ⟨P, hPS, fun x ↦ ?_⟩
    simpa [← hPr] using tendsto_pi_nhds.1 hlim x
  · rintro ⟨P, hPS, hlim⟩
    exact ⟨fun k x ↦ P k {x}, fun k ↦ ⟨P k, hPS k, rfl⟩, tendsto_pi_nhds.2 hlim⟩

/-- **Sequential compactness of the pointwise closure**: on a countable space with measurable
singletons, every sequence of members of `S` has a subsequence of which the masses of the points
tend to those of a member of the pointwise closure. No bound on the masses is needed. -/
theorem exists_mem_pointwiseClosure_tendsto_subseq [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    {P : ℕ → Measure 𝓧} (hP : ∀ k, P k ∈ S) :
    ∃ R ∈ pointwiseClosure S, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ x, Tendsto (fun k ↦ P (φ k) {x}) atTop (𝓝 (R {x})) := by
  obtain ⟨_, ⟨R, hR, rfl⟩, φ, hφ, hlim⟩ :=
    (isCompact_image_pointwiseClosure (S := S)).tendsto_subseq fun k ↦
      mem_image_of_mem (fun (R : Measure 𝓧) x ↦ R {x}) (subset_pointwiseClosure (hP k))
  exact ⟨R, hR, φ, hφ, tendsto_pi_nhds.1 hlim⟩

/-- On a countable space with measurable singletons, the members of the pointwise closure of a set
of measures of mass at most `c` have mass at most `c` [EVR26, Note 43, Section 2]. -/
theorem measure_univ_le_of_mem_pointwiseClosure [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    {c : ℝ≥0∞} (hS : ∀ P ∈ S, P univ ≤ c) (hR : R ∈ pointwiseClosure S) : R univ ≤ c := by
  obtain ⟨P, hPS, hPR⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  exact measure_le_of_tendsto_measure_singleton hPR (.of_forall fun k ↦ hS _ (hPS k))

/-- On a countable space with measurable singletons, the members of the pointwise closure of a set
of measures of mass at most a finite `c` are finite measures. -/
theorem isFiniteMeasure_of_mem_pointwiseClosure [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    {c : ℝ≥0∞} (hS : ∀ P ∈ S, P univ ≤ c) (hc : c ≠ ∞) (hR : R ∈ pointwiseClosure S) :
    IsFiniteMeasure R :=
  ⟨(measure_univ_le_of_mem_pointwiseClosure hS hR).trans_lt hc.lt_top⟩

/-- On a finite space with measurable singletons, no mass escapes: the members of the pointwise
closure of a set of measures of mass `c` have mass `c`. -/
theorem measure_univ_eq_of_mem_pointwiseClosure [Finite 𝓧] [MeasurableSingletonClass 𝓧]
    {c : ℝ≥0∞} (hS : ∀ P ∈ S, P univ = c) (hR : R ∈ pointwiseClosure S) : R univ = c := by
  have := Fintype.ofFinite 𝓧
  obtain ⟨P, hPS, hPR⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  have h := tendsto_finsetSum Finset.univ fun x _ ↦ hPR x
  simp only [sum_measure_singleton, Finset.coe_univ, hS _ (hPS _)] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- On a finite space with measurable singletons, the members of the pointwise closure of a set of
probability measures are probability measures. -/
theorem isProbabilityMeasure_of_mem_pointwiseClosure [Finite 𝓧] [MeasurableSingletonClass 𝓧]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hR : R ∈ pointwiseClosure S) :
    IsProbabilityMeasure R :=
  ⟨measure_univ_eq_of_mem_pointwiseClosure (fun P hP ↦ (hS P hP).measure_univ) hR⟩

/-- **Compactness in total variation of the pointwise closure**: on a countable space with
measurable singletons, if all the members of the pointwise closure of `S` have the same finite mass
`c`, then this closure is compact in total variation. For a set of probability measures, the
condition says that no mass escapes along the sequences of members of `S`, and it always holds on a
finite space. -/
theorem isTVCompact_pointwiseClosure [Countable 𝓧] [MeasurableSingletonClass 𝓧] {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hS : ∀ R ∈ pointwiseClosure S, R univ = c) :
    IsTVCompact (pointwiseClosure S) := by
  refine isTVCompact_iff.2 fun P hP ↦ ?_
  obtain ⟨R, hR, φ, hφ, hlim⟩ := exists_mem_pointwiseClosure_tendsto_subseq hP
  rw [pointwiseClosure_pointwiseClosure] at hR
  have : IsFiniteMeasure R := ⟨(hS R hR).trans_lt hc.lt_top⟩
  refine ⟨R, hR, φ, hφ, tendsto_etvDist_of_tendsto_measure_singleton hlim ?_⟩
  simp only [hS _ (hP _), hS R hR, tendsto_const_nhds]

/-- On a countable space with measurable singletons, the pointwise closure is a measurable set for
the σ-algebra of the measures. -/
theorem measurableSet_pointwiseClosure [Countable 𝓧] [MeasurableSingletonClass 𝓧] :
    MeasurableSet (pointwiseClosure S) :=
  -- the preimage of a closed set of `𝓧 → ℝ≥0∞` by the measurable map of the masses of the points
  measurable_pi_iff.2 (fun x ↦ Measure.measurable_coe (measurableSet_singleton x))
    isClosed_closure.measurableSet

/-- On a countable space, if the masses of the points under the measures `P j` tend to those under
`R`, the pointwise closure of the sequence `P` is the sequence with `R` added. -/
theorem pointwiseClosure_range_of_tendsto [Countable 𝓧]
    {P : ℕ → Measure 𝓧} (h : ∀ x, Tendsto (fun j ↦ P j {x}) atTop (𝓝 (R {x}))) :
    pointwiseClosure (range P) = insert R (range P) := by
  have hu : Tendsto (fun j x ↦ P j {x}) cofinite (𝓝 fun x ↦ R {x}) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pi_nhds.2 h
  ext μ
  rw [mem_pointwiseClosure_iff, ← range_comp, Function.comp_def, hu.closure_range_of_cofinite]
  simp only [mem_insert_iff, mem_range, funext_iff, Measure.ext_iff_singleton]

/-! ### The pointwise closure of a set of instances -/

section Instance

variable {α : Type*} {Λ Λ' : Set (α → Measure 𝓧)} {ν : α → Measure 𝓧}

/-- The pointwise closure `Λ^v` of a set `Λ` of instances: the instances `ν` whose masses of points
`(a, x) ↦ ν a {x}` are in the closure, for the product topology of `α → 𝓧 → ℝ≥0∞`, of the masses of
points of the members of `Λ` [EVR26, Note 41, Section 8]. The source `a` of a member of `Λ^v` is in
the pointwise closure of the laws of the source `a` in `Λ`
(`apply_mem_pointwiseClosure_of_mem_instancePointwiseClosure`). With countably many sources and a
countable space, `Λ^v` is the set of the limits of sequences of members of `Λ`, where the masses of
the points of all the sources converge along the same sequence
(`mem_instancePointwiseClosure_iff_exists_seq`). -/
def instancePointwiseClosure (Λ : Set (α → Measure 𝓧)) : Set (α → Measure 𝓧) :=
  {ν | (fun a x ↦ ν a {x}) ∈ closure ((fun ν' a x ↦ ν' a {x}) '' Λ)}

/-- An instance is in the pointwise closure of `Λ` exactly when its masses of points are in the
closure of those of the members of `Λ`. -/
theorem mem_instancePointwiseClosure_iff :
    ν ∈ instancePointwiseClosure Λ ↔
      (fun a x ↦ ν a {x}) ∈ closure ((fun ν' a x ↦ ν' a {x}) '' Λ) :=
  Iff.rfl

/-- A set of instances is contained in its pointwise closure. -/
theorem subset_instancePointwiseClosure : Λ ⊆ instancePointwiseClosure Λ :=
  fun ν hν ↦ subset_closure ⟨ν, hν, rfl⟩

/-- The pointwise closure of sets of instances is monotone. -/
@[gcongr]
theorem instancePointwiseClosure_mono (h : Λ ⊆ Λ') :
    instancePointwiseClosure Λ ⊆ instancePointwiseClosure Λ' :=
  fun _ hν ↦ closure_mono (image_mono h) hν

/-- The pointwise closure of the empty set of instances is empty. -/
@[simp]
theorem instancePointwiseClosure_empty :
    instancePointwiseClosure (∅ : Set (α → Measure 𝓧)) = ∅ := by
  ext ν
  simp [mem_instancePointwiseClosure_iff]

/-- The pointwise closure of a set of instances is closed for the pointwise closure. -/
@[simp]
theorem instancePointwiseClosure_instancePointwiseClosure :
    instancePointwiseClosure (instancePointwiseClosure Λ) = instancePointwiseClosure Λ := by
  refine Subset.antisymm (fun ν hν ↦ mem_instancePointwiseClosure_iff.2 ?_)
    subset_instancePointwiseClosure
  refine closure_minimal ?_ isClosed_closure (mem_instancePointwiseClosure_iff.1 hν)
  exact image_subset_iff.2 fun _ h ↦ mem_instancePointwiseClosure_iff.1 h

/-- On a space with measurable singletons, every point of the closure of the masses of points of the
members of `Λ` consists of the masses of the points of an instance, a member of the pointwise
closure. -/
theorem image_instancePointwiseClosure [MeasurableSingletonClass 𝓧] :
    (fun (ν : α → Measure 𝓧) a x ↦ ν a {x}) '' instancePointwiseClosure Λ =
      closure ((fun ν a x ↦ ν a {x}) '' Λ) := by
  refine Subset.antisymm (image_subset_iff.2 fun _ hν ↦ mem_instancePointwiseClosure_iff.1 hν)
    fun m hm ↦ ?_
  have h : (fun a x ↦ Measure.sum (fun y ↦ m a y • Measure.dirac y) {x}) = m :=
    funext₂ fun _ _ ↦ Measure.sum_smul_dirac_singleton
  exact ⟨fun a ↦ Measure.sum fun y ↦ m a y • Measure.dirac y,
    mem_instancePointwiseClosure_iff.2 (by rwa [h]), h⟩

/-- On a space with measurable singletons, if the masses of the points of instances `ν' i` that are
eventually in `Λ` converge along a filter, for every source, the limits are the masses of the points
of a member of the pointwise closure of `Λ`. -/
theorem exists_mem_instancePointwiseClosure_eq_of_tendsto [MeasurableSingletonClass 𝓧] {ι : Type*}
    {l : Filter ι} [l.NeBot] {ν' : ι → α → Measure 𝓧} {m : α → 𝓧 → ℝ≥0∞}
    (hν' : ∀ᶠ i in l, ν' i ∈ Λ) (h : ∀ a x, Tendsto (fun i ↦ ν' i a {x}) l (𝓝 (m a x))) :
    ∃ ν ∈ instancePointwiseClosure Λ, ∀ a x, ν a {x} = m a x := by
  have hm : m ∈ closure ((fun (ν : α → Measure 𝓧) a x ↦ ν a {x}) '' Λ) :=
    mem_closure_of_tendsto (tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 (h a))
      (hν'.mono fun _ ↦ mem_image_of_mem _)
  rw [← image_instancePointwiseClosure] at hm
  obtain ⟨ν, hν, rfl⟩ := hm
  exact ⟨ν, hν, fun _ _ ↦ rfl⟩

/-- On a countable space, the pointwise closure of a set of instances with an instance added is the
pointwise closure of the set with that instance added. -/
@[simp]
theorem instancePointwiseClosure_insert [Countable 𝓧] (ν : α → Measure 𝓧)
    (Λ : Set (α → Measure 𝓧)) :
    instancePointwiseClosure (insert ν Λ) = insert ν (instancePointwiseClosure Λ) := by
  ext ν'
  simp only [mem_instancePointwiseClosure_iff, insert_eq, image_union, image_singleton,
    closure_union, closure_singleton, mem_union, mem_singleton_iff, funext_iff,
    Measure.ext_iff_singleton]

/-- With countably many sources and a countable space, the pointwise closure of `Λ` is the set of
the instances whose masses of points are the limits of those of a sequence of members of `Λ`. -/
theorem mem_instancePointwiseClosure_iff_exists_seq [Countable α] [Countable 𝓧] :
    ν ∈ instancePointwiseClosure Λ ↔ ∃ ν' : ℕ → α → Measure 𝓧, (∀ k, ν' k ∈ Λ) ∧
      ∀ a x, Tendsto (fun k ↦ ν' k a {x}) atTop (𝓝 (ν a {x})) := by
  rw [mem_instancePointwiseClosure_iff, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨m, hm, hlim⟩
    choose ν' hν' hν'm using hm
    refine ⟨ν', hν', fun a x ↦ ?_⟩
    simpa [← hν'm] using tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim a) x
  · rintro ⟨ν', hν', hlim⟩
    exact ⟨fun k a x ↦ ν' k a {x}, fun k ↦ ⟨ν' k, hν' k, rfl⟩,
      tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 (hlim a)⟩

/-- On a countable space, if the masses of the points under every source of the instances `ν' j`
tend to those under the source of `ν`, the pointwise closure of the sequence `ν'` is the sequence
with `ν` added. -/
theorem instancePointwiseClosure_range_of_tendsto [Countable 𝓧] {ν' : ℕ → α → Measure 𝓧}
    (h : ∀ a x, Tendsto (fun j ↦ ν' j a {x}) atTop (𝓝 (ν a {x}))) :
    instancePointwiseClosure (range ν') = insert ν (range ν') := by
  have hu : Tendsto (fun j a x ↦ ν' j a {x}) cofinite (𝓝 fun a x ↦ ν a {x}) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 (h a)
  ext ν₁
  rw [mem_instancePointwiseClosure_iff, ← range_comp, Function.comp_def,
    hu.closure_range_of_cofinite]
  simp only [mem_insert_iff, mem_range, funext_iff, Measure.ext_iff_singleton]

/-- The source `a` of a member of the pointwise closure of `Λ` is in the pointwise closure of the
laws of the source `a` in `Λ`. -/
theorem apply_mem_pointwiseClosure_of_mem_instancePointwiseClosure
    (hν : ν ∈ instancePointwiseClosure Λ) (a : α) :
    ν a ∈ pointwiseClosure ((fun ν' ↦ ν' a) '' Λ) := by
  rw [mem_pointwiseClosure_iff]
  refine map_mem_closure (f := fun m : α → 𝓧 → ℝ≥0∞ ↦ m a) (continuous_apply a) hν ?_
  rintro _ ⟨ν', hν', rfl⟩
  exact ⟨ν' a, ⟨ν', hν', rfl⟩, rfl⟩

/-- On a countable space with measurable singletons, if the laws of the source `a` in `Λ` have mass
at most `c`, so has the source `a` of every member of the pointwise closure of `Λ`. -/
theorem measure_univ_le_of_mem_instancePointwiseClosure [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] {c : ℝ≥0∞} {a : α} (hΛ : ∀ ν' ∈ Λ, ν' a univ ≤ c)
    (hν : ν ∈ instancePointwiseClosure Λ) : ν a univ ≤ c :=
  measure_univ_le_of_mem_pointwiseClosure (by rintro _ ⟨ν', hν', rfl⟩; exact hΛ ν' hν')
    (apply_mem_pointwiseClosure_of_mem_instancePointwiseClosure hν a)

/-- On a countable space with measurable singletons, if the laws of the source `a` in `Λ` have mass
at most a finite `c`, the source `a` of every member of the pointwise closure of `Λ` is a finite
measure. -/
theorem isFiniteMeasure_of_mem_instancePointwiseClosure [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] {c : ℝ≥0∞} {a : α} (hΛ : ∀ ν' ∈ Λ, ν' a univ ≤ c) (hc : c ≠ ∞)
    (hν : ν ∈ instancePointwiseClosure Λ) : IsFiniteMeasure (ν a) :=
  ⟨(measure_univ_le_of_mem_instancePointwiseClosure hΛ hν).trans_lt hc.lt_top⟩

end Instance

end ProbabilityTheory
