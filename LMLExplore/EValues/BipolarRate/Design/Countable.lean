/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.EValues.Null.PointwiseClosure
import LMLExplore.EValues.BipolarRate.Countable
import LMLExplore.EValues.BipolarRate.Design.Saturation.Attainment
import LMLExplore.EValues.BipolarRate.Design.Saturation.Bound
import LMLExplore.EValues.BipolarRate.Design.Saturation.PointwiseClosure
import LMLExplore.MeasureTheory.Constructions.Pi

/-!
# The rate and the growth of the designs on a countable alphabet

Finitely many sources `a : α` produce observations in a common measurable space `𝓧`, an instance
is a family `μ : α → Measure 𝓧` of probability measures, and `Λ` is a set of such instances. The
rate `D* = designRate μ Λ` of the designs is at most the entropy constant
`⨆ w ∈ Δ, ⨅ ν ∈ Λ, ∑ a, w a * klDiv (μ a) (ν a)`, with equality on a finite alphabet
(`LMLExplore.EValues.BipolarRate.Design.Finite`). On a countable alphabet
with measurable singletons the rate of the designs is the same supremum with Statlib's divergence
`klIntegral` in place of `klDiv` and the pointwise closure `Λ^v` of `Λ` in place of `Λ`
[DS26, Proposition 6.14]:

  `D* = ⨆ w ∈ Δ, ⨅ ν ∈ Λ^v, ∑ a, w a * klIntegral (μ a) (ν a)`.

The pointwise closure `Λ^v` (`ProbabilityTheory.instancePointwiseClosure`) is the set of the
instances whose masses of points are limits of those of members of `Λ`, for the convergence of the
masses of the points of every source along one sequence. Mass may escape to infinity along such
a sequence, so the members of `Λ^v` are instances of measures of mass at most one, which
`klIntegral` compares with no correction for the mass.

The growth `designGrowth μ Λ x` of the designs proportional to `x : α → ℝ≥0` is the infimum
`⨅ ν ∈ Λ^v, ∑ a, x a * klIntegral (μ a) (ν a)`, and it is attained when `Λ` is nonempty
(`ProbabilityTheory.exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth`). The
rate of the designs is the supremum of the growths over the probability vectors
(`ProbabilityTheory.designRate_eq_iSup_designGrowth`), which gives the formula above. These are the
cases of a countable alphabet of the formulas over the design saturation of `Λ`
(`ProbabilityTheory.designGrowth_eq_iInf_designSaturation`), which hold on every measurable space.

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
`⨅ ν ∈ Λ^v, ∑ a, r a * klIntegral (μ a) (ν a)`.

## Main statements

* `ProbabilityTheory.pointwiseClosure_image_designLaw`: on a countable space with measurable
  singletons, the pointwise closure of the tables under the members of `Λ` is the set of the
  tables under the members of `Λ^v`.
* `ProbabilityTheory.bipolarRate_designLaw_eq_iInf_sum_mul_klIntegral_of_countable`: on a
  countable space with measurable singletons, the bipolar rate of the tables of a design `r` is
  `⨅ ν ∈ Λ^v, ∑ a, r a * klIntegral (μ a) (ν a)`.
* `ProbabilityTheory.designGrowth_eq_iInf_sum_mul_klIntegral_of_countable`: on a countable space
  with measurable singletons, the growth of the designs proportional to `x` is
  `⨅ ν ∈ Λ^v, ∑ a, x a * klIntegral (μ a) (ν a)`.
* `ProbabilityTheory.designRate_eq_iSup_iInf_sum_mul_klIntegral_of_countable`: on a countable
  space with measurable singletons, with at least one source, the rate of the designs is
  `⨆ w ∈ Δ, ⨅ ν ∈ Λ^v, ∑ a, w a * klIntegral (μ a) (ν a)`.

## Implementation notes

[DS26, Proposition 6.14] writes a minimum over `Λ^v`; the statements here use an infimum, and the
attainment is the separate statement
`ProbabilityTheory.exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth`.
The statements on the tables and their proofs are adapted from
`EValuesResearch/Results/DesignConstants.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research`, rewritten on the API of LMLExplore, as is the statement on the rate.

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
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {α 𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Λ : Set (α → Measure 𝓧)}

/-! ### The tables of the designs -/

variable [Fintype α]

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
  have hm (a : α) (x : 𝓧) : Tendsto (fun k ↦ ν' (φ k) a {x}) atTop (𝓝 (m a x)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hm a) x
  obtain ⟨ν, hν, hνm⟩ :=
    exists_mem_instancePointwiseClosure_eq_of_tendsto (.of_forall fun k ↦ hν' (φ k)) hm
  have (a : α) : IsFiniteMeasure (ν a) :=
    isFiniteMeasure_of_mem_instancePointwiseClosure (fun ν' hν' ↦ hΛ ν' hν' a) hc hν
  -- the masses of the points of the tables under `ν' (φ k)` tend to those of `R` and of the table
  -- under `ν`
  refine ⟨ν, hν, Measure.ext_of_singleton fun y ↦ tendsto_nhds_unique ?_
    ((hlim y).comp hφ.tendsto_atTop)⟩
  simp_rw [Function.comp_def, ← hν'P, designLaw_def]
  refine Measure.tendsto_pi_singleton y fun p ↦ ?_
  rw [hνm]
  exact hm p.1 (y p)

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

/-- **The growth of the designs on a countable alphabet** [DS26, Proposition 6.14]. On a countable
space with measurable singletons, the growth of the designs proportional to `x : α → ℝ≥0`, for an
instance `μ` of probability measures and a set `Λ` of instances of probability measures, is
`⨅ ν ∈ Λ^v, ∑ a, x a * klIntegral (μ a) (ν a)` over the pointwise closure `Λ^v` of `Λ`, with
`0 * ∞ = 0`. The infimum is attained when `Λ` is nonempty
(`exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth`). -/
theorem designGrowth_eq_iInf_sum_mul_klIntegral_of_countable (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (x : α → ℝ≥0) :
    designGrowth μ Λ x = ⨅ ν ∈ instancePointwiseClosure Λ,
      ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (ν a) := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · simp
  have hΛ1 : ∀ ν ∈ Λ, ∀ a, ν a univ ≤ 1 := fun ν hν a ↦ (hΛ ν hν a).measure_univ.le
  obtain ⟨ν, hν, h⟩ :=
    exists_mem_instancePointwiseClosure_sum_mul_klIntegral_eq_designGrowth μ hΛ hne x
  exact le_antisymm (le_iInf₂ fun ν hν ↦ designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation
    μ hΛ1 hne (instancePointwiseClosure_subset_designSaturation hΛ1 hν) x)
    ((iInf₂_le ν hν).trans_eq h)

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
  rw [designRate_eq_iSup_designGrowth μ hΛ]
  refine biSup_congr fun w hw ↦ ?_
  simp_rw [designGrowth_eq_iInf_sum_mul_klIntegral_of_countable μ hΛ,
    Real.coe_toNNReal _ ((LMLExplore.mem_simplex_iff.1 hw).1 _)]

end ProbabilityTheory
