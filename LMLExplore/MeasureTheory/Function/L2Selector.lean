/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
import LMLExplore.Analysis.Convex.CommonSupportingPoint

/-!
# A common measurable selector in a bounded interval

If each direction in a convex set admits an endpoint selector with nonpositive pairing,
one measurable selector satisfies every direction. This is the convex selection step in the
composite Neyman–Pearson lemma of Koning, arXiv:2409.05654v10.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

/-- An order interval of nonnegative L² functions is compact for the selection argument. -/
theorem MeasureTheory.exists_mem_Icc_inner_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {lower upper : Lp ℝ 2 μ} {D : Set (Lp ℝ 2 μ)}
    (hLower : 0 ≤ lower) (hLU : lower ≤ upper) (hD : Convex ℝ D)
    (hInd : ∀ d ∈ D, ∃ c ∈ Icc lower upper, inner ℝ c d ≤ 0) :
    ∃ c ∈ Icc lower upper, ∀ d ∈ D, inner ℝ c d ≤ 0 := by
  have hUpper : 0 ≤ upper := hLower.trans hLU
  refine InnerProductSpace.exists_mem_inner_nonpos ⟨lower, le_rfl, hLU⟩ isClosed_Icc ?_ ?_ hD hInd
  · apply (Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ 2 μ)).mpr
    refine ⟨‖upper‖, fun c hc => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hcZero := hLower.trans hc.1
    exact norm_le_norm_of_abs_le_abs
      (by simpa only [abs_of_nonneg hcZero, abs_of_nonneg hUpper] using hc.2)
  · intro x hx y hy a b ha hb hab
    have hl := (Lp.coeFn_le lower x).mpr hx.1
    have hl' := (Lp.coeFn_le lower y).mpr hy.1
    have hu := (Lp.coeFn_le x upper).mpr hx.2
    have hu' := (Lp.coeFn_le y upper).mpr hy.2
    have hmix : a • x + b • y =ᵐ[μ] fun ω => a * x ω + b * y ω := by
      filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y]
        with ω h₁ h₂ h₃
      simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul]
    refine ⟨(Lp.coeFn_le _ _).mp ?_, (Lp.coeFn_le _ _).mp ?_⟩
    · filter_upwards [hl, hl', hmix] with ω hxw hyw hω
      rw [hω]
      calc
        lower ω = (a + b) * lower ω := by rw [hab, one_mul]
        _ = a * lower ω + b * lower ω := add_mul ..
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hxw ha) (mul_le_mul_of_nonneg_left hyw hb)
    · filter_upwards [hu, hu', hmix] with ω hxw hyw hω
      rw [hω]
      calc
        _ ≤ a * upper ω + b * upper ω :=
          add_le_add (mul_le_mul_of_nonneg_left hxw ha) (mul_le_mul_of_nonneg_left hyw hb)
        _ = (a + b) * upper ω := (add_mul ..).symm
        _ = upper ω := by rw [hab, one_mul]

/-- The direction-dependent endpoint choices on a measurable interval can be replaced by
one measurable choice for all directions in a convex subset of `L²`. -/
theorem MeasureTheory.exists_measurable_mem_Icc_integral_mul_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {l : Ω → ℝ} (hl : Measurable l) (hlBounds : ∀ x, l x ∈ Icc (0 : ℝ) 1)
    {D : Set (Lp ℝ 2 μ)} (hD : Convex ℝ D)
    (hInd : ∀ d ∈ D, (∫ x, (if 0 ≤ d x then l x else 1) * d x ∂μ) ≤ 0) :
    ∃ r : Ω → ℝ, Measurable r ∧ (∀ x, r x ∈ Icc (l x) 1) ∧
      ∀ d ∈ D, (∫ x, r x * d x ∂μ) ≤ 0 := by
  have hLp {f : Ω → ℝ} (hfm : Measurable f) (hfb : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
      MemLp f 2 μ := memLp_of_bounded (Filter.Eventually.of_forall hfb) hfm.aestronglyMeasurable _
  let lpₗ := hLp hl hlBounds
  let lp₁ := hLp (f := fun _ => 1) measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩)
  let low := lpₗ.toLp l
  let high := lp₁.toLp (fun _ => 1)
  have hlEq := lpₗ.coeFn_toLp
  have h₁Eq := lp₁.coeFn_toLp
  have hLower : 0 ≤ low := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [hlEq] with x hx
    rw [Pi.zero_apply, hx]
    exact (hlBounds x).1
  have hLU : low ≤ high := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hlEq, h₁Eq] with x hx hx₁
    rw [hx, hx₁]
    exact (hlBounds x).2
  obtain ⟨c, hc, hCommon⟩ := MeasureTheory.exists_mem_Icc_inner_nonpos hLower hLU hD (fun d hd => by
    let pick (x : Ω) : ℝ := if 0 ≤ d x then l x else 1
    have hPickM : Measurable pick := hl.ite
      (measurableSet_le measurable_const (Lp.stronglyMeasurable d).measurable) measurable_const
    have hPickBound (x : Ω) : pick x ∈ Icc (l x) 1 := by
      dsimp [pick]
      split_ifs
      · exact ⟨le_rfl, (hlBounds x).2⟩
      · exact ⟨(hlBounds x).2, le_rfl⟩
    let pLp := hLp hPickM (fun x => ⟨(hlBounds x).1.trans (hPickBound x).1, (hPickBound x).2⟩)
    refine ⟨pLp.toLp pick, ⟨(Lp.coeFn_le _ _).mp ?_, (Lp.coeFn_le _ _).mp ?_⟩, ?_⟩
    · filter_upwards [pLp.coeFn_toLp, hlEq] with x hx hxₗ
      rw [hx, hxₗ]
      exact (hPickBound x).1
    · filter_upwards [pLp.coeFn_toLp, h₁Eq] with x hx hx₁
      rw [hx, hx₁]
      exact (hPickBound x).2
    · simp only [L2.inner_def, Real.inner_apply]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) (hInd d hd)
      filter_upwards [pLp.coeFn_toLp] with x hx
      rw [hx])
  let r (x : Ω) := min (max (c x) (l x)) 1
  have hr (x : Ω) : r x ∈ Icc (l x) 1 :=
    ⟨le_min (le_max_right _ _) (hlBounds x).2, min_le_right _ _⟩
  have hEq : r =ᵐ[μ] c := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hc.1, (Lp.coeFn_le _ _).mpr hc.2, hlEq, h₁Eq]
      with x hₗ h₁ hxl hx₁
    dsimp [r]
    rw [hxl] at hₗ
    rw [hx₁] at h₁
    rw [max_eq_left hₗ, min_eq_left h₁]
  refine ⟨r, ((Lp.stronglyMeasurable c).measurable.max hl).min measurable_const, hr, fun d hd => ?_⟩
  specialize hCommon d hd
  simp only [L2.inner_def, Real.inner_apply] at hCommon
  exact (le_of_eq (integral_congr_ae (hEq.mono fun _ hx => congrArg (· * _) hx))).trans hCommon
