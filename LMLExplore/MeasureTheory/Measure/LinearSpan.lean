/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The linear span of a set of measures

Mathlib's measures form a module over `ℝ≥0`, so that `Submodule.span ℝ≥0 T` is the set of the
combinations of members of `T` with nonnegative coefficients. This file defines the set of the
measures that are combinations with real coefficients: `R` is in the linear span of `T` if
`R + A = B` for two combinations `A` and `B` with nonnegative coefficients.

For finite measures, the linear span is the set of the measures under which some functions have
integral zero: all the bounded functions with integral zero under every member of `T` if `T` is
finite, and finitely many functions if the space is finite.

## Main definitions

* `MeasureTheory.Measure.linearSpan T`: the measures in the linear span of `T`.

## Main statements

* `MeasureTheory.Measure.mem_linearSpan_iff_measureReal_mem_span`: a finite measure is in the linear
  span of a set `T` of finite measures if and only if its values on the measurable sets are a linear
  combination of the ones of members of `T`.
* `MeasureTheory.integral_eq_zero_of_mem_linearSpan`: a function with integral zero under the
  members of `T` has integral zero under the measures of the linear span.
* `MeasureTheory.Measure.mem_linearSpan_iff_forall_integral_eq_zero`: the converse, for a finite
  set `T` of finite measures.
* `MeasureTheory.Measure.exists_finset_forall_mem_linearSpan_iff`: on a finite space, the linear
  span is defined by finitely many equalities.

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

/-- The measures in the **linear span** of a set `T` of measures: the measures `R` with `R + A = B`
for two combinations `A` and `B` of members of `T` with coefficients in `ℝ≥0`. -/
def linearSpan (T : Set (Measure 𝓧)) : Set (Measure 𝓧) :=
  {R | ∃ A ∈ Submodule.span ℝ≥0 T, ∃ B ∈ Submodule.span ℝ≥0 T, R + A = B}

lemma mem_linearSpan_iff :
    R ∈ linearSpan T ↔ ∃ A ∈ Submodule.span ℝ≥0 T, ∃ B ∈ Submodule.span ℝ≥0 T, R + A = B := Iff.rfl

/-- The combinations with nonnegative coefficients are in the linear span. -/
lemma span_subset_linearSpan : (Submodule.span ℝ≥0 T : Set (Measure 𝓧)) ⊆ linearSpan T :=
  fun R hR ↦ ⟨0, zero_mem _, R, hR, add_zero R⟩

lemma subset_linearSpan : T ⊆ linearSpan T :=
  Submodule.subset_span.trans span_subset_linearSpan

@[gcongr]
lemma linearSpan_mono (h : T ⊆ T') : linearSpan T ⊆ linearSpan T' :=
  fun _ ⟨A, hA, B, hB, hAB⟩ ↦ ⟨A, Submodule.span_mono h hA, B, Submodule.span_mono h hB, hAB⟩

lemma add_mem_linearSpan {R' : Measure 𝓧} (hR : R ∈ linearSpan T) (hR' : R' ∈ linearSpan T) :
    R + R' ∈ linearSpan T := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hR
  obtain ⟨A', hA', B', hB', rfl⟩ := hR'
  exact ⟨A + A', add_mem hA hA', _, add_mem hB hB', add_add_add_comm R R' A A'⟩

lemma smul_mem_linearSpan (c : ℝ≥0) (hR : R ∈ linearSpan T) : c • R ∈ linearSpan T := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hR
  exact ⟨c • A, Submodule.smul_mem _ c hA, _, Submodule.smul_mem _ c hB, (smul_add c R A).symm⟩

/-- The measures of the linear span of a set of finite measures are finite. -/
lemma isFiniteMeasure_of_mem_linearSpan (hT : ∀ P ∈ T, IsFiniteMeasure P)
    (hR : R ∈ linearSpan T) : IsFiniteMeasure R := by
  obtain ⟨A, -, B, hB, rfl⟩ := hR
  have := isFiniteMeasure_of_mem_span hT hB
  exact isFiniteMeasure_of_le (R + A) (Measure.le_add_right le_rfl)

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

/-- If the values on a family of sets determine the finite measures, then a finite measure is in the
linear span of `T` if and only if its values are a linear combination of the ones of members of
`T`. -/
private lemma mem_linearSpan_iff_of_ext {ι : Type*} (s : ι → Set 𝓧)
    (hs : ∀ μ ν : Measure 𝓧, IsFiniteMeasure μ → IsFiniteMeasure ν →
      (∀ i, μ.real (s i) = ν.real (s i)) → μ = ν)
    (hT : ∀ P ∈ T, IsFiniteMeasure P) [IsFiniteMeasure R] :
    R ∈ linearSpan T ↔
      (fun i ↦ R.real (s i)) ∈ Submodule.span ℝ ((fun (P : Measure 𝓧) i ↦ P.real (s i)) '' T) := by
  refine ⟨fun ⟨A, hA, B, hB, hAB⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := isFiniteMeasure_of_mem_span hT hA
    convert sub_mem (measureReal_mem_span s hT hB) (measureReal_mem_span s hT hA) using 1
    ext i
    rw [Pi.sub_apply, ← hAB, measureReal_add_apply, add_sub_cancel_right]
  · obtain ⟨A, hA, B, hB, hAB⟩ := exists_add_measureReal_eq s hT h
    have := isFiniteMeasure_of_mem_span hT hA
    have := isFiniteMeasure_of_mem_span hT hB
    refine ⟨A, hA, B, hB, hs _ _ inferInstance inferInstance fun i ↦ ?_⟩
    rw [measureReal_add_apply]
    exact hAB i

/-- **The linear span is the one of the vector space of signed measures.** A finite measure is in
the linear span of a set `T` of finite measures if and only if the function of its values on the
measurable sets is a linear combination of the ones of members of `T`. -/
theorem mem_linearSpan_iff_measureReal_mem_span (hT : ∀ P ∈ T, IsFiniteMeasure P)
    [IsFiniteMeasure R] :
    R ∈ linearSpan T ↔ (fun s : {s : Set 𝓧 // MeasurableSet s} ↦ R.real s) ∈
      Submodule.span ℝ
        ((fun (P : Measure 𝓧) (s : {s : Set 𝓧 // MeasurableSet s}) ↦ P.real s) '' T) :=
  mem_linearSpan_iff_of_ext _ (fun _ _ _ _ h ↦ Measure.ext fun s hs ↦
    (measureReal_eq_measureReal_iff).1 (h ⟨s, hs⟩)) hT

end Measure

/-! ### Integrals under the measures of the linear span -/

open Measure

/-- A function that is integrable under every member of `T` is integrable under the measures of the
linear span of `T`. -/
lemma integrable_of_mem_linearSpan {E : Type*} [NormedAddCommGroup E] {g : 𝓧 → E}
    (hg : ∀ P ∈ T, Integrable g P) (hR : R ∈ linearSpan T) : Integrable g R := by
  obtain ⟨A, -, B, hB, rfl⟩ := hR
  exact (integrable_of_mem_span hg hB).mono_measure (Measure.le_add_right le_rfl)

/-- **Integrals under the measures of the linear span.** A function that is integrable with integral
zero under every member of `T` has integral zero under the measures of the linear span of `T`. -/
theorem integral_eq_zero_of_mem_linearSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : 𝓧 → E} (hg : ∀ P ∈ T, Integrable g P) (h : ∀ P ∈ T, ∫ x, g x ∂P = 0)
    (hR : R ∈ linearSpan T) : ∫ x, g x ∂R = 0 := by
  have hRg := integrable_of_mem_linearSpan hg hR
  obtain ⟨A, hA, B, hB, rfl⟩ := hR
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
  let ev : (({s : Set 𝓧 // MeasurableSet s} →₀ ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ]
      ({s : Set 𝓧 // MeasurableSet s} → ℝ) :=
    LinearMap.pi fun s ↦ LinearMap.applyₗ (Finsupp.single s 1)
  have hev (P : Measure 𝓧) : ev (ℓ P) = fun s : {s : Set 𝓧 // MeasurableSet s} ↦ P.real s := by
    ext s
    simp [ev, ℓ]
  have h2 := Submodule.apply_mem_span_image_of_mem_span ev (mem_span_of_iInf_ker_le_ker hker)
  rw [← range_comp, hev] at h2
  rw [mem_linearSpan_iff_measureReal_mem_span hT]
  convert h2 using 2
  ext v
  simp [hev]

/-- **The linear span on a finite space is defined by finitely many equalities.** On a finite space
with measurable singletons, a finite measure is in the linear span of a set of finite measures if
and only if finitely many functions, which do not depend on the measure, have integral zero under
it. -/
theorem exists_finset_forall_mem_linearSpan_iff [Finite 𝓧] [MeasurableSingletonClass 𝓧]
    (hT : ∀ P ∈ T, IsFiniteMeasure P) :
    ∃ s : Finset (𝓧 → ℝ), ∀ R : Measure 𝓧, IsFiniteMeasure R →
      (R ∈ linearSpan T ↔ ∀ g ∈ s, ∫ x, g x ∂R = 0) := by
  classical
  have := Fintype.ofFinite 𝓧
  -- the vectors of the masses of the points, their span and its annihilator
  let v : Measure 𝓧 → 𝓧 → ℝ := fun P x ↦ P.real {x}
  let V : Submodule ℝ (𝓧 → ℝ) := Submodule.span ℝ (v '' T)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian V.dualAnnihilator
  let G : Module.Dual ℝ (𝓧 → ℝ) → 𝓧 → ℝ := fun φ x ↦ φ fun y ↦ if x = y then 1 else 0
  have hG (φ : Module.Dual ℝ (𝓧 → ℝ)) (P : Measure 𝓧) [IsFiniteMeasure P] :
      ∫ x, G φ x ∂P = φ (v P) := by
    rw [integral_fintype .of_finite, LinearMap.pi_apply_eq_sum_univ φ (v P)]
  refine ⟨s.image G, fun R hR ↦ ?_⟩
  rw [mem_linearSpan_iff_of_ext (fun x : 𝓧 ↦ {x}) (fun _ _ _ _ h ↦
    Measure.ext_of_singleton fun x ↦ (measureReal_eq_measureReal_iff).1 (h x)) hT,
    ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hG]
  refine ⟨fun h φ hφ ↦ h φ (hs ▸ Submodule.subset_span hφ), fun h φ hφ ↦ ?_⟩
  -- `V` is the span of the statement
  change φ ∈ V.dualAnnihilator at hφ
  rw [← hs] at hφ
  induction hφ using Submodule.span_induction with
  | mem φ hφ => exact h φ hφ
  | zero => simp
  | add φ ψ _ _ h₁ h₂ => rw [LinearMap.add_apply, h₁, h₂, add_zero]
  | smul c φ _ h₁ => rw [LinearMap.smul_apply, h₁, smul_zero]

end Measure

end MeasureTheory
