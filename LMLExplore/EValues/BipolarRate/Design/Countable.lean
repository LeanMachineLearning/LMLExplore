/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.Data.EReal.Operations
import LMLExplore.EValues.BipolarRate.Countable
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Topology.Separation.Hausdorff

/-!
# The rate of the designs on a countable alphabet

Finitely many sources `a : α` produce observations in a common measurable space `𝓧`, an instance
is a family `μ : α → Measure 𝓧` of probability measures, and `Λ` is a set of such instances. The
rate `D* = designRate μ Λ` of the designs is at most the entropy constant
`⨆ w ∈ Δ, ⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)`, with equality on a finite alphabet
(`LMLExplore.EValues.BipolarRate.Design.Finite`). On a countable alphabet
with measurable singletons the rate of the designs is the same supremum with Statlib's divergence
`klIntegral` in place of `klDiv` and the pointwise closure `Λ^v` of `Λ` in place of `Λ`
[DS26, Proposition 6.14]:

  `D* = ⨆ w ∈ Δ, ⨅ ν ∈ Λ^v, ∑ a, w a * klIntegral (μ a) (ν a)`.

The pointwise closure `Λ^v` is the set of the instances whose masses of points are limits of those
of members of `Λ`, for the convergence of the masses of the points of every source along one
sequence. Mass may escape to infinity along such a sequence, so the members of `Λ^v` are instances
of measures of mass at most one, which `klIntegral` compares with no correction for the mass.

The bipolar rate of the tables of a design `r`, the observations of the design under `μ`, against
the tables under the instances of `Λ` is the smallest divergence from the table under `μ` to the
pointwise closure of the tables under `Λ`
(`ProbabilityTheory.bipolarRate_eq_klInf_pointwiseClosure`) [DS26, Theorem 4.14]. That
pointwise closure is the set of the tables under the members of `Λ^v`
(`ProbabilityTheory.pointwiseClosure_image_designLaw`): the masses of the points of a table are
finite products of masses of points, which converge with them, and conversely a sequence of
members of `Λ` has a subsequence whose masses of points converge for every source, by sequential
compactness. The divergence between tables is additive also for measures of mass at most one
(`ProbabilityTheory.klIntegral_designLaw`), so the bipolar rate of the tables of `r` is
`⨅ ν ∈ Λ^v, ∑ a, r a * klIntegral (μ a) (ν a)`, and the rate of the designs follows as on a finite
alphabet (`ProbabilityTheory.designRate_eq_iSup_iInf_of_bipolarRate_designLaw_eq`).

## Main definitions

* `ProbabilityTheory.instancePointwiseClosure Λ`: the pointwise closure `Λ^v` of a set of
  instances.

## Main statements

* `ProbabilityTheory.mem_instancePointwiseClosure_iff_exists_seq`: on a countable space, `Λ^v` is
  the set of the limits of the masses of points of sequences of members of `Λ`.
* `ProbabilityTheory.instancePointwiseClosure_range_of_tendsto`: on a countable space, the
  pointwise closure of a sequence of instances whose masses of points converge to those of `ν` adds
  `ν` to the sequence.
* `ProbabilityTheory.measure_univ_le_of_mem_instancePointwiseClosure`: on a countable space with
  measurable singletons, the members of `Λ^v` have masses at most a bound on those of `Λ`, and
  `ProbabilityTheory.isFiniteMeasure_of_mem_instancePointwiseClosure`: for a finite bound, they
  are instances of finite measures.
* `ProbabilityTheory.pointwiseClosure_image_designLaw`: on a countable space with measurable
  singletons, the pointwise closure of the tables under the members of `Λ` is the set of the
  tables under the members of `Λ^v`.
* `ProbabilityTheory.bipolarRate_designLaw_eq_iInf_sum_mul_klIntegral_of_countable`: on a
  countable space with measurable singletons, the bipolar rate of the tables of a design `r` is
  `⨅ ν ∈ Λ^v, ∑ a, r a * klIntegral (μ a) (ν a)`.
* `ProbabilityTheory.designRate_eq_iSup_iInf_sum_mul_klIntegral_of_countable`: on a countable
  space with measurable singletons, with at least one source, the rate of the designs is
  `⨆ w ∈ Δ, ⨅ ν ∈ Λ^v, ∑ a, w a * klIntegral (μ a) (ν a)`.

## Implementation notes

[DS26, Proposition 6.14] writes a minimum over `Λ^v`; its attainment is not stated here.
The statements and proofs are adapted from
`EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 41, *The lower bound at the bipolar rate, with several arms*,
  Section 8, and Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*, Theorem 2.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {α 𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Λ Λ' : Set (α → Measure 𝓧)}
  {ν : α → Measure 𝓧}

/-! ### The pointwise closure of a set of instances -/

/-- The pointwise closure `Λ^v` of a set `Λ` of instances: the instances `ν` whose masses of points
`(a, x) ↦ ν a {x}` are in the closure, for the product topology of `α → 𝓧 → ℝ≥0∞`, of the masses of
points of the members of `Λ` [EVR26, Note 41, Section 8]. On a countable space it is the set of the
limits of sequences of members of `Λ` for the convergence of the masses of the points of every
source (`mem_instancePointwiseClosure_iff_exists_seq`). The source `a` of a member of `Λ^v` is in
the pointwise closure of the laws of the source `a` in `Λ`, but the masses of all the sources
converge along one sequence. -/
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

/-! ### The tables of the designs -/

variable [Fintype α]

/-- On a countable space, the table of a design under a member of the pointwise closure of `Λ` is
in the pointwise closure of the tables under the members of `Λ`. -/
private lemma designLaw_mem_pointwiseClosure [Countable 𝓧] [∀ a, IsFiniteMeasure (ν a)]
    (hΛ : ∀ ν' ∈ Λ, ∀ a, SigmaFinite (ν' a)) (hν : ν ∈ instancePointwiseClosure Λ)
    (r : α → ℕ) : designLaw ν r ∈ pointwiseClosure ((fun ν' ↦ designLaw ν' r) '' Λ) := by
  obtain ⟨ν', hν', hlim⟩ := mem_instancePointwiseClosure_iff_exists_seq.1 hν
  have (k : ℕ) (a : α) : SigmaFinite (ν' k a) := hΛ _ (hν' k) a
  refine mem_pointwiseClosure_iff_exists_seq.2
    ⟨fun k ↦ designLaw (ν' k) r, fun k ↦ ⟨ν' k, hν' k, rfl⟩, fun y ↦ ?_⟩
  simp_rw [designLaw_def]
  exact Measure.tendsto_pi_singleton y fun p ↦ hlim p.1 (y p)

/-- On a countable space with measurable singletons, for a set `Λ` of instances of measures of
mass at most a finite `c`, every member of the pointwise closure of the tables of a design under
the members of `Λ` is the table under a member of the pointwise closure of `Λ`. -/
private lemma exists_mem_instancePointwiseClosure_designLaw_eq [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] {c : ℝ≥0∞} (hc : c ≠ ∞) (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ c)
    {r : α → ℕ} {R : Measure ((Σ a, Fin (r a)) → 𝓧)}
    (hR : R ∈ pointwiseClosure ((fun ν ↦ designLaw ν r) '' Λ)) :
    ∃ ν ∈ instancePointwiseClosure Λ, designLaw ν r = R := by
  obtain ⟨P, hP, hlim⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  choose ν' hν' hν'P using hP
  have (k : ℕ) (a : α) : IsFiniteMeasure (ν' k a) := ⟨(hΛ _ (hν' k) a).trans_lt hc.lt_top⟩
  -- along a subsequence, the masses of the points of every source converge
  obtain ⟨m, φ, hφ, hm⟩ := SeqCompactSpace.tendsto_subseq fun k (a : α) (x : 𝓧) ↦ ν' k a {x}
  set ν : α → Measure 𝓧 := fun a ↦ Measure.sum fun x ↦ m a x • Measure.dirac x
  have hνm (a : α) (x : 𝓧) : ν a {x} = m a x := Measure.sum_smul_dirac_singleton
  have hνmem : ν ∈ instancePointwiseClosure Λ := by
    rw [mem_instancePointwiseClosure_iff_exists_seq]
    refine ⟨fun k ↦ ν' (φ k), fun k ↦ hν' _, fun a x ↦ ?_⟩
    rw [hνm]
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hm a) x
  have (a : α) : IsFiniteMeasure (ν a) :=
    isFiniteMeasure_of_mem_instancePointwiseClosure (fun ν' hν' ↦ hΛ ν' hν' a) hc hνmem
  -- the masses of the points of the tables under `ν' (φ k)` tend to those of `R` and of the table
  -- under `ν`
  refine ⟨ν, hνmem, Measure.ext_of_singleton fun y ↦ tendsto_nhds_unique ?_
    ((hlim y).comp hφ.tendsto_atTop)⟩
  simp_rw [Function.comp_def, ← hν'P, designLaw_def]
  refine Measure.tendsto_pi_singleton y fun p ↦ ?_
  rw [hνm]
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hm p.1) (y p)

/-- **The pointwise closure of the tables of a design.** On a countable space with measurable
singletons, for a set `Λ` of instances of measures of mass at most a finite `c`, the pointwise
closure of the tables of a design `r` under the members of `Λ` is the set of the tables of `r`
under the members of the pointwise closure of `Λ` [EVR26, Note 41, Section 8]. -/
theorem pointwiseClosure_image_designLaw [Countable 𝓧] [MeasurableSingletonClass 𝓧] {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hΛ : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ c) (r : α → ℕ) :
    pointwiseClosure ((fun ν ↦ designLaw ν r) '' Λ) =
      (fun ν ↦ designLaw ν r) '' instancePointwiseClosure Λ := by
  refine subset_antisymm (fun R hR ↦ exists_mem_instancePointwiseClosure_designLaw_eq hc hΛ hR) ?_
  rintro _ ⟨ν, hν, rfl⟩
  have (a : α) : IsFiniteMeasure (ν a) :=
    isFiniteMeasure_of_mem_instancePointwiseClosure (fun ν' hν' ↦ hΛ ν' hν' a) hc hν
  exact designLaw_mem_pointwiseClosure
    (fun ν' hν' a ↦ have : IsFiniteMeasure (ν' a) := ⟨(hΛ ν' hν' a).trans_lt hc.lt_top⟩
      inferInstance) hν r

/-! ### The rate of the designs -/

variable [Countable 𝓧] [MeasurableSingletonClass 𝓧]

/-- **The bipolar rate of the tables of a design on a countable alphabet.** On a countable space
with measurable singletons, the bipolar rate of the tables of the design `r` under an instance `μ`
of probability measures against the tables under the instances of a set `Λ` of instances of
probability measures is `⨅ ν ∈ Λ^v, ∑ a, r a * klIntegral (μ a) (ν a)`, over the pointwise closure
`Λ^v` of `Λ` [EVR26, Note 41, Section 8]. -/
theorem bipolarRate_designLaw_eq_iInf_sum_mul_klIntegral_of_countable (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (r : α → ℕ) :
    bipolarRate (designLaw μ r) ((fun ν ↦ designLaw ν r) '' Λ) =
      ⨅ ν ∈ instancePointwiseClosure Λ, ∑ a, (r a : EReal) * klIntegral (μ a) (ν a) := by
  have hΛ1 : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1 := fun ν hν a ↦ (hΛ ν hν a).measure_univ.le
  rw [bipolarRate_eq_klInf_pointwiseClosure _ (by
      rintro _ ⟨ν, hν, rfl⟩
      have := hΛ ν hν
      infer_instance), pointwiseClosure_image_designLaw ENNReal.one_ne_top hΛ1 r, klInf_def,
    iInf_image]
  refine iInf_congr fun ν ↦ iInf_congr fun hν ↦ ?_
  have (a : α) : IsFiniteMeasure (ν a) :=
    isFiniteMeasure_of_mem_instancePointwiseClosure (fun ν' hν' ↦ hΛ1 ν' hν' a)
      ENNReal.one_ne_top hν
  exact klIntegral_designLaw μ ν r

/-- **The rate of the designs on a countable alphabet** [DS26, Proposition 6.14]. On a
countable space with measurable singletons, the rate of the designs of an instance `μ` of
probability measures against a set `Λ` of instances of probability measures is
`⨆ w ∈ Δ, ⨅ ν ∈ Λ^v, ∑ a, w a * klIntegral (μ a) (ν a)` over the probability vectors `w` and the
pointwise closure `Λ^v` of `Λ`, with `0 * ∞ = 0`. The members of `Λ^v` are instances of measures
of mass at most one. There is at least one source: with none, the supremum over the empty simplex
is `⊥` in `EReal`, while the rate of the designs is `0`. -/
theorem designRate_eq_iSup_iInf_sum_mul_klIntegral_of_countable [Nonempty α]
    (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) :
    designRate μ Λ = ⨆ w ∈ LMLExplore.simplex α, ⨅ ν ∈ instancePointwiseClosure Λ,
      ∑ a, (w a : EReal) * klIntegral (μ a) (ν a) := by
  -- the members of `Λ^v` have mass at most one, so the divergences from `μ` are nonnegative
  have hmass (ν : α → Measure 𝓧) (hν : ν ∈ instancePointwiseClosure Λ) (a : α) :
      ν a univ ≤ 1 :=
    measure_univ_le_of_mem_instancePointwiseClosure (fun ν' hν' ↦ (hΛ ν' hν' a).measure_univ.le) hν
  have hk (ν : α → Measure 𝓧) (hν : ν ∈ instancePointwiseClosure Λ) (a : α) :
      ((klIntegral (μ a) (ν a)).toENNReal : EReal) = klIntegral (μ a) (ν a) := by
    have : IsFiniteMeasure (ν a) := ⟨(hmass ν hν a).trans_lt ENNReal.one_lt_top⟩
    exact EReal.coe_toENNReal (klIntegral_nonneg ((hmass ν hν a).trans_eq measure_univ.symm))
  -- the weighted divergences, with weights in `ℝ≥0∞`, as values in `EReal`
  have hcoe (x : α → ℝ≥0∞) : ((⨅ ν ∈ instancePointwiseClosure Λ,
      ∑ a, x a * (klIntegral (μ a) (ν a)).toENNReal : ℝ≥0∞) : EReal) =
        ⨅ ν ∈ instancePointwiseClosure Λ, ∑ a, (x a : EReal) * klIntegral (μ a) (ν a) := by
    simp_rw [EReal.coe_ennreal_iInf]
    refine iInf_congr fun ν ↦ iInf_congr fun hν ↦ ?_
    simp_rw [EReal.coe_ennreal_finsetSum, EReal.coe_ennreal_mul, hk ν hν]
  rw [designRate_eq_iSup_iInf_of_bipolarRate_designLaw_eq μ hΛ (S := instancePointwiseClosure Λ)
      (k := fun ν a ↦ (klIntegral (μ a) (ν a)).toENNReal) fun r _ ↦ by
        rw [bipolarRate_designLaw_eq_iInf_sum_mul_klIntegral_of_countable μ hΛ r, hcoe]
        simp_rw [ENNReal.toEReal_natCast],
    EReal.coe_ennreal_biSup (LMLExplore.simplex_nonempty α)]
  refine iSup_congr fun w ↦ iSup_congr fun hw ↦ (hcoe _).trans ?_
  simp_rw [EReal.coe_ennreal_ofReal, max_eq_left ((LMLExplore.mem_simplex_iff.1 hw).1 _)]

end ProbabilityTheory
