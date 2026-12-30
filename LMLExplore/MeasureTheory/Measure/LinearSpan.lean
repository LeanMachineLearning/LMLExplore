/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The linear span of a set of measures

Mathlib's measures form a module over `ℝ≥0`, so that `Submodule.span ℝ≥0 T` is the set of the
combinations of members of `T` with nonnegative coefficients. This file defines the submodule of the
measures that are combinations with real coefficients: `R` is in the linear span of `T` if
`R + A = B` for two combinations `A` and `B` with nonnegative coefficients. It is stable
under differences: it contains `R` whenever it contains `A` and `R + A`.

For finite measures, the linear span is the set of the measures under which some functions have
integral zero: all the bounded functions with integral zero under every member of `T` if `T` is
finite, and finitely many functions if the space is finite.

The probability measures of the linear span of `T` are the signed hull of `T`. It contains the
convex hull of `T` if the members of `T` are probability measures.

## Main definitions

* `MeasureTheory.Measure.linearSpan T`: the linear span of `T`, a submodule over `ℝ≥0` of the
  measures.
* `MeasureTheory.Measure.signedHull T`: the probability measures of the linear span of `T`.

## Main statements

* `MeasureTheory.Measure.mem_linearSpan_of_add_mem`: if `A` and `R + A` are in the linear span, then
  so is `R`.
* `MeasureTheory.Measure.linearSpan_le_linearSpan_iff`: the linear span of `T` is contained in the
  one of `T'` if and only if every member of `T` is in the linear span of `T'`.
* `MeasureTheory.Measure.mem_linearSpan_iff_measureReal_mem_span`: a finite measure is in the linear
  span of a set `T` of finite measures if and only if its values on the measurable sets are a linear
  combination of the ones of members of `T`.
* `MeasureTheory.Measure.exists_finset_subset_mem_linearSpan`: a measure of the linear span of `T`
  is in the linear span of a finite subset of `T`.
* `MeasureTheory.Measure.convex_signedHull`: the signed hull is convex over `ℝ≥0∞`.
* `MeasureTheory.Measure.convexHull_subset_signedHull`: the signed hull of a set of probability
  measures contains its convex hull.
* `MeasureTheory.lintegral_eq_mul_of_mem_linearSpan`: if `∫⁻ x, f x ∂P = c * P univ` for the members
  `P` of `T`, for a finite `c`, then the same holds for the measures of the linear span.
* `MeasureTheory.integral_eq_zero_of_mem_linearSpan`: a function with integral zero under the
  members of `T` has integral zero under the measures of the linear span.
* `MeasureTheory.Measure.mem_linearSpan_iff_forall_integral_eq_zero`: the converse, for a finite
  set `T` of finite measures.
* `MeasureTheory.Measure.exists_finset_forall_mem_linearSpan_iff`: on a finite space, the linear
  span is defined by finitely many equalities.

## Implementation notes

The signed hull is adapted from `EValuesResearch/Results/Atlas/ThreeHulls.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values
  atlas and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026;
  written and refereed by AI agents. Adapted from
  `EValuesResearch/ForLMLExplore/MeasureTheory/Measure/SignedSpan.lean`.
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {T T' : Set (Measure 𝓧)} {R : Measure 𝓧}

namespace Measure

/-- The **linear span** of a set `T` of measures: the measures `R` with `R + A = B` for two
combinations `A` and `B` of members of `T` with coefficients in `ℝ≥0`. -/
def linearSpan (T : Set (Measure 𝓧)) : Submodule ℝ≥0 (Measure 𝓧) where
  carrier := {R | ∃ A ∈ Submodule.span ℝ≥0 T, ∃ B ∈ Submodule.span ℝ≥0 T, R + A = B}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, add_zero 0⟩
  add_mem' := by
    rintro R R' ⟨A, hA, B, hB, rfl⟩ ⟨A', hA', B', hB', rfl⟩
    exact ⟨A + A', add_mem hA hA', _, add_mem hB hB', add_add_add_comm R R' A A'⟩
  smul_mem' := by
    rintro c R ⟨A, hA, B, hB, rfl⟩
    exact ⟨c • A, Submodule.smul_mem _ c hA, _, Submodule.smul_mem _ c hB, (smul_add c R A).symm⟩

lemma mem_linearSpan_iff :
    R ∈ linearSpan T ↔ ∃ A ∈ Submodule.span ℝ≥0 T, ∃ B ∈ Submodule.span ℝ≥0 T, R + A = B := Iff.rfl

/-- The combinations with nonnegative coefficients are in the linear span. -/
lemma span_le_linearSpan : Submodule.span ℝ≥0 T ≤ linearSpan T :=
  fun R hR ↦ mem_linearSpan_iff.2 ⟨0, zero_mem _, R, hR, add_zero R⟩

lemma subset_linearSpan : T ⊆ linearSpan T :=
  Submodule.subset_span.trans span_le_linearSpan

/-- The linear span is stable under differences: if `A` and `R + A` are in the linear span, then so
is `R`. -/
lemma mem_linearSpan_of_add_mem {A : Measure 𝓧} (hA : A ∈ linearSpan T)
    (h : R + A ∈ linearSpan T) : R ∈ linearSpan T := by
  obtain ⟨C, hC, D, hD, hCD⟩ := mem_linearSpan_iff.1 hA
  obtain ⟨E, hE, F, hF, hEF⟩ := mem_linearSpan_iff.1 h
  refine mem_linearSpan_iff.2 ⟨D + E, add_mem hD hE, F + C, add_mem hF hC, ?_⟩
  rw [← hCD, ← hEF]
  abel

/-- The linear span of `T` is contained in the one of `T'` if and only if every member of `T` is in
the linear span of `T'`. -/
lemma linearSpan_le_linearSpan_iff : linearSpan T ≤ linearSpan T' ↔ T ⊆ linearSpan T' := by
  refine ⟨fun h ↦ subset_linearSpan.trans h, fun h R hR ↦ ?_⟩
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_linearSpan_iff.1 hR
  exact mem_linearSpan_of_add_mem (Submodule.span_le.2 h hA) (Submodule.span_le.2 h hB)

@[gcongr]
lemma linearSpan_mono (h : T ⊆ T') : linearSpan T ≤ linearSpan T' :=
  linearSpan_le_linearSpan_iff.2 (h.trans subset_linearSpan)

@[simp]
lemma linearSpan_linearSpan : linearSpan (linearSpan T : Set (Measure 𝓧)) = linearSpan T :=
  le_antisymm (linearSpan_le_linearSpan_iff.2 subset_rfl) subset_linearSpan

/-- The measures of the linear span of a set of finite measures are finite. -/
lemma isFiniteMeasure_of_mem_linearSpan (hT : ∀ P ∈ T, IsFiniteMeasure P)
    (hR : R ∈ linearSpan T) : IsFiniteMeasure R := by
  obtain ⟨A, -, B, hB, rfl⟩ := mem_linearSpan_iff.1 hR
  have := isFiniteMeasure_of_mem_span hT hB
  exact isFiniteMeasure_of_le (R + A) (Measure.le_add_right le_rfl)

/-- A measure of the linear span of `T` is in the linear span of a finite subset of `T`. -/
lemma exists_finset_subset_mem_linearSpan (hR : R ∈ linearSpan T) :
    ∃ T' : Finset (Measure 𝓧), (T' : Set (Measure 𝓧)) ⊆ T ∧
      R ∈ linearSpan (T' : Set (Measure 𝓧)) := by
  classical
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_linearSpan_iff.1 hR
  obtain ⟨s, hs, hAs⟩ := Submodule.mem_span_finite_of_mem_span hA
  obtain ⟨t, ht, hBt⟩ := Submodule.mem_span_finite_of_mem_span hB
  refine ⟨s ∪ t, by simp [hs, ht], mem_linearSpan_iff.2 ⟨A, ?_, B, ?_, hAB⟩⟩
  · exact Submodule.span_mono (by simp) hAs
  · exact Submodule.span_mono (by simp) hBt

/-! ### The values on a family of sets -/

/-- The values on a family of sets of a combination with nonnegative coefficients are a linear
combination of the values of the members of `T`. -/
private lemma measureReal_mem_span {ι : Type*} (s : ι → Set 𝓧) (hT : ∀ P ∈ T, IsFiniteMeasure P)
    {A : Measure 𝓧} (hA : A ∈ Submodule.span ℝ≥0 T) :
    (fun i ↦ A.real (s i)) ∈ Submodule.span ℝ ((fun (P : Measure 𝓧) i ↦ P.real (s i)) '' T) := by
  induction hA using Submodule.span_induction with
  | mem P hP => exact Submodule.subset_span (mem_image_of_mem _ hP)
  | zero =>
    have h0 : (fun i ↦ (0 : Measure 𝓧).real (s i)) = 0 := by
      ext i
      simp
    rw [h0]
    exact zero_mem _
  | add A B hA hB hA' hB' =>
    have := isFiniteMeasure_of_mem_span hT hA
    have := isFiniteMeasure_of_mem_span hT hB
    convert add_mem hA' hB' using 1
    ext i
    rw [measureReal_add_apply, Pi.add_apply]
  | smul c A _ hA =>
    convert Submodule.smul_mem _ (c : ℝ) hA using 1
    ext i
    rw [measureReal_nnreal_smul_apply, Pi.smul_apply, smul_eq_mul]

/-- The linear combinations of the values of the members of `T` on a family of sets are differences
of the values of two combinations with nonnegative coefficients. -/
private lemma exists_add_measureReal_eq {ι : Type*} (s : ι → Set 𝓧)
    (hT : ∀ P ∈ T, IsFiniteMeasure P) {v : ι → ℝ}
    (hv : v ∈ Submodule.span ℝ ((fun (P : Measure 𝓧) i ↦ P.real (s i)) '' T)) :
    ∃ A ∈ Submodule.span ℝ≥0 T, ∃ B ∈ Submodule.span ℝ≥0 T,
      ∀ i, v i + A.real (s i) = B.real (s i) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨P, hP, rfl⟩ := hv
    exact ⟨0, zero_mem _, P, Submodule.subset_span hP, fun i ↦ by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, fun i ↦ by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨A, hA, B, hB, h⟩ := hv
    obtain ⟨A', hA', B', hB', h'⟩ := hw
    have := isFiniteMeasure_of_mem_span hT hA
    have := isFiniteMeasure_of_mem_span hT hB
    have := isFiniteMeasure_of_mem_span hT hA'
    have := isFiniteMeasure_of_mem_span hT hB'
    refine ⟨A + A', add_mem hA hA', B + B', add_mem hB hB', fun i ↦ ?_⟩
    rw [measureReal_add_apply, measureReal_add_apply, ← h i, ← h' i, Pi.add_apply]
    ring
  | smul c v _ hv =>
    obtain ⟨A, hA, B, hB, h⟩ := hv
    rcases le_total 0 c with hc | hc
    · lift c to ℝ≥0 using hc
      refine ⟨c • A, Submodule.smul_mem _ c hA, c • B, Submodule.smul_mem _ c hB, fun i ↦ ?_⟩
      rw [measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, ← h i, Pi.smul_apply,
        smul_eq_mul]
      ring
    · obtain ⟨d, rfl⟩ : ∃ d : ℝ≥0, c = -d :=
        ⟨(-c).toNNReal, by rw [Real.coe_toNNReal _ (neg_nonneg.2 hc), neg_neg]⟩
      refine ⟨d • B, Submodule.smul_mem _ d hB, d • A, Submodule.smul_mem _ d hA, fun i ↦ ?_⟩
      rw [measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply, ← h i, Pi.smul_apply,
        smul_eq_mul]
      ring

/-- **The linear span is the one of the vector space of signed measures.** A finite measure is in
the linear span of a set `T` of finite measures if and only if the function of its values on the
measurable sets is a linear combination of the ones of members of `T`. -/
theorem mem_linearSpan_iff_measureReal_mem_span (hT : ∀ P ∈ T, IsFiniteMeasure P)
    [IsFiniteMeasure R] :
    R ∈ linearSpan T ↔ (fun s : {s : Set 𝓧 // MeasurableSet s} ↦ R.real s) ∈
      Submodule.span ℝ
        ((fun (P : Measure 𝓧) (s : {s : Set 𝓧 // MeasurableSet s}) ↦ P.real s) '' T) := by
  rw [mem_linearSpan_iff]
  refine ⟨fun ⟨A, hA, B, hB, hAB⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := isFiniteMeasure_of_mem_span hT hA
    convert sub_mem (measureReal_mem_span _ hT hB) (measureReal_mem_span _ hT hA) using 1
    ext s
    rw [Pi.sub_apply, ← hAB, measureReal_add_apply, add_sub_cancel_right]
  · obtain ⟨A, hA, B, hB, hAB⟩ := exists_add_measureReal_eq _ hT h
    have := isFiniteMeasure_of_mem_span hT hA
    have := isFiniteMeasure_of_mem_span hT hB
    refine ⟨A, hA, B, hB, Measure.ext fun s hs ↦ (measureReal_eq_measureReal_iff).1 ?_⟩
    rw [measureReal_add_apply]
    exact hAB ⟨s, hs⟩

/-! ### The probability measures of the linear span -/

/-- The **signed hull** of a set `T` of measures: the probability measures of the linear span of
`T`. -/
def signedHull (T : Set (Measure 𝓧)) : Set (Measure 𝓧) :=
  {R | R ∈ linearSpan T ∧ IsProbabilityMeasure R}

@[simp]
lemma mem_signedHull_iff : R ∈ signedHull T ↔ R ∈ linearSpan T ∧ IsProbabilityMeasure R := Iff.rfl

lemma isProbabilityMeasure_of_mem_signedHull (hR : R ∈ signedHull T) : IsProbabilityMeasure R :=
  hR.2

lemma subset_signedHull (hT : ∀ P ∈ T, IsProbabilityMeasure P) : T ⊆ signedHull T :=
  fun P hP ↦ ⟨subset_linearSpan hP, hT P hP⟩

@[gcongr]
lemma signedHull_mono (h : T ⊆ T') : signedHull T ⊆ signedHull T' :=
  fun _ hR ↦ ⟨linearSpan_mono h hR.1, hR.2⟩

@[simp]
lemma signedHull_empty : signedHull (∅ : Set (Measure 𝓧)) = ∅ := by
  refine eq_empty_of_forall_notMem fun R hR ↦ ?_
  obtain ⟨A, -, B, hB, h⟩ := mem_linearSpan_iff.1 hR.1
  have := hR.2
  rw [Submodule.span_empty, Submodule.mem_bot] at hB
  simpa [hB] using congrArg (fun μ : Measure 𝓧 ↦ μ univ) h

/-- A set whose signed hull has a member is nonempty. -/
lemma nonempty_of_mem_signedHull (hR : R ∈ signedHull T) : T.Nonempty := by
  refine ne_empty_iff_nonempty.1 ?_
  rintro rfl
  simp at hR

/-- The signed hull of a set of measures is convex over `ℝ≥0∞`. -/
lemma convex_signedHull : Convex ℝ≥0∞ (signedHull T) := by
  refine fun μ₁ h₁ μ₂ h₂ a b ha hb hab ↦
    ⟨?_, convex_setOfPred_isProbabilityMeasure h₁.2 h₂.2 ha hb hab⟩
  lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  rw [coe_nnreal_smul, coe_nnreal_smul]
  exact add_mem (Submodule.smul_mem _ a h₁.1) (Submodule.smul_mem _ b h₂.1)

/-- The signed hull of a set of probability measures contains its convex hull. -/
lemma convexHull_subset_signedHull (hT : ∀ P ∈ T, IsProbabilityMeasure P) :
    convexHull ℝ≥0∞ T ⊆ signedHull T :=
  convexHull_min (subset_signedHull hT) convex_signedHull

end Measure

/-! ### Integrals under the measures of the linear span -/

open Measure

/-- If the integral of `f` under every member of a set `T` of finite measures is the finite constant
`c` times the mass, then the same holds under the measures of the linear span of `T`. -/
lemma lintegral_eq_mul_of_mem_linearSpan {f : 𝓧 → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hT : ∀ P ∈ T, IsFiniteMeasure P) (h : ∀ P ∈ T, ∫⁻ x, f x ∂P = c * P univ)
    (hR : R ∈ linearSpan T) : ∫⁻ x, f x ∂R = c * R univ := by
  have hspan (A : Measure 𝓧) (hA : A ∈ Submodule.span ℝ≥0 T) : ∫⁻ x, f x ∂A = c * A univ := by
    induction hA using Submodule.span_induction with
    | mem P hP => exact h P hP
    | zero => simp
    | add A B _ _ hA hB => rw [lintegral_add_measure, hA, hB, add_apply, mul_add]
    | smul r A _ hA =>
      rw [lintegral_smul_measure, hA, smul_apply, mul_smul_comm]
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_linearSpan_iff.1 hR
  have := isFiniteMeasure_of_mem_span hT hA
  have h1 := hspan _ hB
  rw [lintegral_add_measure, hspan A hA, add_apply, mul_add] at h1
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top hc (measure_ne_top _ _))).1 h1

/-- A function that is integrable under every member of `T` is integrable under the measures of the
linear span of `T`. -/
lemma integrable_of_mem_linearSpan {E : Type*} [NormedAddCommGroup E] {g : 𝓧 → E}
    (hg : ∀ P ∈ T, Integrable g P) (hR : R ∈ linearSpan T) : Integrable g R := by
  obtain ⟨A, -, B, hB, rfl⟩ := mem_linearSpan_iff.1 hR
  exact (integrable_of_mem_span hg hB).mono_measure (Measure.le_add_right le_rfl)

/-- **Integrals under the measures of the linear span.** A function that is integrable with integral
zero under every member of `T` has integral zero under the measures of the linear span of `T`. -/
theorem integral_eq_zero_of_mem_linearSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : 𝓧 → E} (hg : ∀ P ∈ T, Integrable g P) (h : ∀ P ∈ T, ∫ x, g x ∂P = 0)
    (hR : R ∈ linearSpan T) : ∫ x, g x ∂R = 0 := by
  have hRg := integrable_of_mem_linearSpan hg hR
  obtain ⟨A, hA, B, hB, rfl⟩ := mem_linearSpan_iff.1 hR
  have h1 := integral_eq_zero_of_mem_span hg h hB
  rwa [integral_add_measure hRg (integrable_of_mem_span hg hA),
    integral_eq_zero_of_mem_span hg h hA, add_zero] at h1

namespace Measure

/-- The function `∑ s, c s * 1_s`, for a combination `c` of measurable sets. -/
private noncomputable def simpleSum (c : {s : Set 𝓧 // MeasurableSet s} →₀ ℝ) (x : 𝓧) : ℝ :=
  ∑ s ∈ c.support, c s * (s : Set 𝓧).indicator 1 x

private lemma measurable_simpleSum (c : {s : Set 𝓧 // MeasurableSet s} →₀ ℝ) :
    Measurable (simpleSum c) :=
  Finset.measurable_fun_sum _ fun s _ ↦ (measurable_one.indicator s.property).const_mul _

private lemma abs_simpleSum_le (c : {s : Set 𝓧 // MeasurableSet s} →₀ ℝ) (x : 𝓧) :
    |simpleSum c x| ≤ ∑ s ∈ c.support, |c s| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  by_cases hx : x ∈ (s : Set 𝓧) <;> simp [hx]

private lemma integral_simpleSum (P : Measure 𝓧) [IsFiniteMeasure P]
    (c : {s : Set 𝓧 // MeasurableSet s} →₀ ℝ) :
    ∫ x, simpleSum c x ∂P =
      Finsupp.linearCombination ℝ (fun s : {s : Set 𝓧 // MeasurableSet s} ↦ P.real s) c := by
  simp only [simpleSum]
  rw [integral_finsetSum _ fun s _ ↦
    ((integrable_const 1).indicator s.property).const_mul _]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, integral_const_mul, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [integral_indicator_one s.property]

/-- **The linear span of finitely many measures is defined by integrals.** A finite measure is in
the linear span of a finite set `T` of finite measures if and only if every bounded measurable
function with integral zero under every member of `T` has integral zero under it. -/
theorem mem_linearSpan_iff_forall_integral_eq_zero (hT : ∀ P ∈ T, IsFiniteMeasure P)
    (hfin : T.Finite) [IsFiniteMeasure R] :
    R ∈ linearSpan T ↔ ∀ g : 𝓧 → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
      (∀ P ∈ T, ∫ x, g x ∂P = 0) → ∫ x, g x ∂R = 0 := by
  refine ⟨fun hR g hg ⟨C, hC⟩ h ↦ integral_eq_zero_of_mem_linearSpan (fun P hP ↦ ?_) h hR,
    fun h ↦ ?_⟩
  · have := hT P hP
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  -- the linear form of a measure on the combinations of measurable sets
  let ℓ : Measure 𝓧 → ({s : Set 𝓧 // MeasurableSet s} →₀ ℝ) →ₗ[ℝ] ℝ := fun P ↦
    Finsupp.linearCombination ℝ fun s ↦ P.real s
  have hker : ⨅ P : T, LinearMap.ker (ℓ P) ≤ LinearMap.ker (ℓ R) := fun c hc ↦ by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall] at hc
    rw [LinearMap.mem_ker, ← integral_simpleSum]
    refine h _ (measurable_simpleSum c) ⟨_, abs_simpleSum_le c⟩ fun P hP ↦ ?_
    have := hT P hP
    rw [integral_simpleSum, hc P hP]
  have := hfin.to_subtype
  -- the values of a linear form on the measurable sets
  let ev := (Finsupp.llift ℝ ℝ ℝ {s : Set 𝓧 // MeasurableSet s}).symm.toLinearMap
  have hev (P : Measure 𝓧) : ev (ℓ P) = fun s : {s : Set 𝓧 // MeasurableSet s} ↦ P.real s := by
    ext s
    simp [ev, ℓ]
  have h2 := Submodule.apply_mem_span_image_of_mem_span ev (mem_span_of_iInf_ker_le_ker hker)
  rw [← range_comp, hev] at h2
  rw [mem_linearSpan_iff_measureReal_mem_span hT]
  convert h2 using 2
  ext v
  simp [hev]

/-- **The linear span on a finite space is defined by finitely many equalities.** On a finite space,
a finite measure is in the linear span of a set of finite measures if and only if finitely many
functions, which do not depend on the measure, have integral zero under it. -/
theorem exists_finset_forall_mem_linearSpan_iff [Finite 𝓧] (hT : ∀ P ∈ T, IsFiniteMeasure P) :
    ∃ s : Finset (𝓧 → ℝ), ∀ R : Measure 𝓧, IsFiniteMeasure R →
      (R ∈ linearSpan T ↔ ∀ g ∈ s, ∫ x, g x ∂R = 0) := by
  classical
  have := Fintype.ofFinite {s : Set 𝓧 // MeasurableSet s}
  -- the vectors of the masses of the measurable sets, their span and its annihilator
  let v : Measure 𝓧 → {s : Set 𝓧 // MeasurableSet s} → ℝ := fun P s ↦ P.real s
  let V : Submodule ℝ ({s : Set 𝓧 // MeasurableSet s} → ℝ) := Submodule.span ℝ (v '' T)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian V.dualAnnihilator
  let G : Module.Dual ℝ ({s : Set 𝓧 // MeasurableSet s} → ℝ) → 𝓧 → ℝ :=
    fun φ x ↦ φ fun s ↦ (s : Set 𝓧).indicator 1 x
  have hG (φ : Module.Dual ℝ ({s : Set 𝓧 // MeasurableSet s} → ℝ)) (P : Measure 𝓧)
      [IsFiniteMeasure P] : ∫ x, G φ x ∂P = φ (v P) := by
    rw [integral_congr_ae (ae_of_all _ fun x ↦ φ.pi_apply_eq_sum_univ _),
      integral_finsetSum _ fun s _ ↦ ((integrable_const 1).indicator s.property).smul_const _,
      φ.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [smul_eq_mul, integral_mul_const, integral_indicator_one s.property, v]
  refine ⟨s.image G, fun R hR ↦ ?_⟩
  -- `v R` and `V` unfold to the vector and the span of the characterization by the masses
  have hmem : R ∈ linearSpan T ↔ v R ∈ V := mem_linearSpan_iff_measureReal_mem_span hT
  rw [hmem, ← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V), ← hs, ← SetLike.mem_coe,
    Submodule.coe_dualCoannihilator_span]
  simp [hG]

end Measure

end MeasureTheory
