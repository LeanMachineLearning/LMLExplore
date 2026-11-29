/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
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

## Main definitions

* `ProbabilityTheory.pointwiseClosure S`: the measures whose masses of points are in the closure of
  those of the members of `S`.

## Main statements

* `ProbabilityTheory.mem_pointwiseClosure_iff_exists_seq`: on a countable space, the pointwise
  closure is the set of the measures whose masses of points are the limits of those of a sequence
  of members of `S`.
* `ProbabilityTheory.measure_univ_le_of_mem_pointwiseClosure`: on a countable space with
  measurable singletons, the members of the pointwise closure of a set of measures of mass at most
  `c` have mass at most `c`.
* `ProbabilityTheory.isFiniteMeasure_of_mem_pointwiseClosure`: for a finite bound `c`, they are
  finite measures.
* `ProbabilityTheory.measurableSet_pointwiseClosure`: on a countable space with measurable
  singletons, the pointwise closure is a measurable set of measures.
* `ProbabilityTheory.sum_smul_dirac_mem_pointwiseClosure`: the measure with given real masses of
  points is in the pointwise closure when the masses are in the closure of those of the members.
* `ProbabilityTheory.pointwiseClosure_range_of_tendsto`: the pointwise closure of a sequence of
  measures whose masses of points converge to those of `R` adds `R` to the sequence.

## Implementation notes

The closure is taken among all measures, with no condition on their masses. It is meant for a
countable space, where a measure is determined by the masses of its points and the product
topology of `𝓧 → ℝ≥0∞` is first countable; the bound on the masses also asks for measurable
singletons, for the mass of a measure to be the sum of the masses of its points. The definition
and its first lemmas are adapted from `EValuesResearch/Results/CountableAlphabetRate.lean`
(commit `83205cb`) in the paper project `RemyDegenne/evalues_research`, which formalizes
[EVR26, Note 43, Theorem 2], rewritten on the API of LMLExplore.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 43, *Is the bipolar rate `KL_inf` to the i.i.d. saturation?*,
  Section 2.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S : Set (Measure 𝓧)} {R : Measure 𝓧}

/-- The pointwise closure of a set `S` of measures: the measures `R` whose masses of points
`x ↦ R {x}` are in the closure, for the product topology of `𝓧 → ℝ≥0∞`, of the masses of points
of the members of `S` [EVR26, Note 43, Section 2]. On a countable space it is the set of the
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

/-- On a countable space with measurable singletons, the members of the pointwise closure of a set
of measures of mass at most `c` have mass at most `c` [EVR26, Note 43, Section 2]. -/
theorem measure_univ_le_of_mem_pointwiseClosure [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    {c : ℝ≥0∞} (hS : ∀ P ∈ S, P univ ≤ c) (hR : R ∈ pointwiseClosure S) : R univ ≤ c := by
  obtain ⟨P, hPS, hPR⟩ := mem_pointwiseClosure_iff_exists_seq.1 hR
  have h := lintegral_le_liminf_of_tendsto_measure_singleton hPR fun _ ↦ 1
  simp only [lintegral_const, one_mul] at h
  exact h.trans (liminf_le_of_frequently_le' (.of_forall fun k ↦ hS _ (hPS k)))

/-- On a countable space with measurable singletons, the members of the pointwise closure of a set
of measures of mass at most a finite `c` are finite measures. -/
theorem isFiniteMeasure_of_mem_pointwiseClosure [Countable 𝓧] [MeasurableSingletonClass 𝓧]
    {c : ℝ≥0∞} (hS : ∀ P ∈ S, P univ ≤ c) (hc : c ≠ ∞) (hR : R ∈ pointwiseClosure S) :
    IsFiniteMeasure R :=
  ⟨(measure_univ_le_of_mem_pointwiseClosure hS hR).trans_lt hc.lt_top⟩

/-- On a countable space with measurable singletons, the pointwise closure is a measurable set for
the σ-algebra of the measures. -/
theorem measurableSet_pointwiseClosure [Countable 𝓧] [MeasurableSingletonClass 𝓧] :
    MeasurableSet (pointwiseClosure S) :=
  -- the preimage of a closed set of `𝓧 → ℝ≥0∞` by the measurable map of the masses of the points
  measurable_pi_iff.2 (fun x ↦ Measure.measurable_coe (measurableSet_singleton x))
    isClosed_closure.measurableSet

/-- On a space with measurable singletons, for a set `S` of finite measures, the measure
`∑ x, ENNReal.ofReal (r x) • δ_x` with the real masses of points `r` is in the pointwise closure
of `S` when `r` is in the closure, in `𝓧 → ℝ`, of the real masses of points of the members of
`S`. -/
theorem sum_smul_dirac_mem_pointwiseClosure [MeasurableSingletonClass 𝓧]
    (hS : ∀ P ∈ S, IsFiniteMeasure P) {r : 𝓧 → ℝ}
    (hr : r ∈ closure ((fun P x ↦ P.real {x}) '' S)) :
    Measure.sum (fun x ↦ ENNReal.ofReal (r x) • Measure.dirac x) ∈ pointwiseClosure S := by
  rw [mem_pointwiseClosure_iff]
  simp_rw [Measure.sum_smul_dirac_singleton]
  refine map_mem_closure (f := fun (r : 𝓧 → ℝ) x ↦ ENNReal.ofReal (r x))
    (continuous_pi fun x ↦ ENNReal.continuous_ofReal.comp (continuous_apply x)) hr ?_
  rintro _ ⟨P, hP, rfl⟩
  have := hS P hP
  exact ⟨P, hP, funext fun x ↦ (ofReal_measureReal (measure_ne_top P _)).symm⟩

/-- On a countable space, if the masses of the points under the measures `P j` tend to those under
`R`, the pointwise closure of the sequence `P` is the sequence with `R` added. -/
theorem pointwiseClosure_range_of_tendsto [Countable 𝓧]
    {P : ℕ → Measure 𝓧} (h : ∀ x, Tendsto (fun j ↦ P j {x}) atTop (𝓝 (R {x}))) :
    pointwiseClosure (range P) = insert R (range P) := by
  set M : Measure 𝓧 → 𝓧 → ℝ≥0∞ := fun μ x ↦ μ {x}
  have hu : Tendsto (M ∘ P) atTop (𝓝 (M R)) := tendsto_pi_nhds.2 h
  have hcl : closure (M '' range P) = insert (M R) (range (M ∘ P)) := by
    rw [← range_comp]
    refine subset_antisymm (closure_minimal (subset_insert _ _)
      hu.isCompact_insert_range.isClosed) (insert_subset ?_ subset_closure)
    exact mem_closure_of_tendsto hu (.of_forall fun j ↦ mem_range_self j)
  ext μ
  rw [mem_pointwiseClosure_iff, hcl, mem_insert_iff, mem_insert_iff, mem_range, mem_range]
  have hM {ν ν' : Measure 𝓧} : (fun x ↦ ν {x}) = (fun x ↦ ν' {x}) ↔ ν = ν' :=
    ⟨fun h ↦ Measure.ext_of_singleton fun x ↦ congrFun h x, fun h ↦ h ▸ rfl⟩
  simp only [M, Function.comp_apply, hM, eq_comm (a := μ)]

end ProbabilityTheory
