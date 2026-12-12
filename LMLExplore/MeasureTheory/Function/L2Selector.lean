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
# A common measurable selector in an order interval

If each direction in a convex set admits an endpoint selector with nonpositive pairing,
one measurable selector satisfies every direction. This is the convex selection step in the
composite Neyman–Pearson lemma of Koning, arXiv:2409.05654v10.

## Main statements

* `MeasureTheory.exists_mem_Icc_inner_nonpos`: for `lower ≤ upper` in `L²` and a convex `D`, if
  every `d ∈ D` pairs nonpositively with some element of the order interval `[lower, upper]`, then
  one element of the interval pairs nonpositively with every `d ∈ D`.
* `MeasureTheory.exists_measurable_mem_Icc_integral_mul_nonpos`: the same for measurable
  selectors between two measurable square-integrable functions `l ≤ u`, when the endpoint
  selector of each direction pairs nonpositively with it.

## Implementation notes

This module is part of the port of item R8 of the `nickwkoning/lean_utility_optimal` paper
project.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

/-- Let `lower ≤ upper` in `L²` and let `D` be a convex subset of `L²`. If every `d ∈ D` has some
`c` in the order interval `[lower, upper]` with `⟪c, d⟫ ≤ 0`, then a single `c ∈ [lower, upper]`
has `⟪c, d⟫ ≤ 0` for all `d ∈ D`. -/
theorem MeasureTheory.exists_mem_Icc_inner_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {lower upper : Lp ℝ 2 μ} {D : Set (Lp ℝ 2 μ)}
    (hLU : lower ≤ upper) (hD : Convex ℝ D)
    (hInd : ∀ d ∈ D, ∃ c ∈ Icc lower upper, inner ℝ c d ≤ 0) :
    ∃ c ∈ Icc lower upper, ∀ d ∈ D, inner ℝ c d ≤ 0 := by
  refine InnerProductSpace.exists_mem_inner_nonpos ⟨lower, le_rfl, hLU⟩ isClosed_Icc ?_ ?_ hD hInd
  · -- An element `c` of the interval has `|c| ≤ |upper| ⊔ |lower|`.
    refine (Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ 2 μ)).mpr
      ⟨‖upper‖ + ‖lower‖, fun c hc ↦ ?_⟩
    have habs : |c| ≤ |(|upper| ⊔ |lower|)| := by
      rw [abs_of_nonneg (le_sup_of_le_left (abs_nonneg upper)), abs_le']
      exact ⟨hc.2.trans ((le_abs_self upper).trans le_sup_left),
        (neg_le_neg hc.1).trans ((neg_le_abs lower).trans le_sup_right)⟩
    rw [mem_closedBall_zero_iff, ← norm_abs_eq_norm upper, ← norm_abs_eq_norm lower]
    exact (norm_le_norm_of_abs_le_abs habs).trans (norm_sup_le_add _ _)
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

/-- The endpoint selector of `d`, equal to `l` where `d ≥ 0` and to `u` elsewhere, lies in the
`L²` order interval between `l` and `u`, and its pairing with `d` is the integral of its product
with `d`. -/
private lemma exists_mem_Icc_inner_eq_integral_ite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l u : Ω → ℝ} (hl : Measurable l) (hu : Measurable u)
    (hl₂ : MemLp l 2 μ) (hu₂ : MemLp u 2 μ) (hlu : ∀ x, l x ≤ u x) (d : Lp ℝ 2 μ) :
    ∃ c ∈ Icc (hl₂.toLp l) (hu₂.toLp u),
      inner ℝ c d = ∫ x, (if 0 ≤ d x then l x else u x) * d x ∂μ := by
  let pick (x : Ω) : ℝ := if 0 ≤ d x then l x else u x
  have hpick (x : Ω) : pick x ∈ Icc (l x) (u x) := by
    dsimp only [pick]
    split_ifs
    · exact ⟨le_rfl, hlu x⟩
    · exact ⟨hlu x, le_rfl⟩
  have hpickM : Measurable pick :=
    hl.ite (measurableSet_le measurable_const (Lp.stronglyMeasurable d).measurable) hu
  have hpick₂ : MemLp pick 2 μ := (hl₂.norm.add hu₂.norm).mono hpickM.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Pi.add_apply]
      refine le_trans ?_ (Real.le_norm_self _)
      dsimp only [pick]
      split_ifs
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨hpick₂.toLp pick, ⟨(Lp.coeFn_le _ _).mp ?_, (Lp.coeFn_le _ _).mp ?_⟩, ?_⟩
  · filter_upwards [hpick₂.coeFn_toLp, hl₂.coeFn_toLp] with x hx hxl
    rw [hx, hxl]
    exact (hpick x).1
  · filter_upwards [hpick₂.coeFn_toLp, hu₂.coeFn_toLp] with x hx hxu
    rw [hx, hxu]
    exact (hpick x).2
  · simp only [L2.inner_def, Real.inner_apply]
    refine integral_congr_ae ?_
    filter_upwards [hpick₂.coeFn_toLp] with x hx
    rw [hx]

/-- Let `l ≤ u` be measurable square-integrable functions and `D` a convex subset of `L²`. If, for
every `d ∈ D`, the endpoint selector equal to `l` where `d ≥ 0` and to `u` elsewhere has a
nonpositive integral against `d`, then one measurable `r` with `l ≤ r ≤ u` has
`∫ r * d ≤ 0` for every `d ∈ D`. -/
theorem MeasureTheory.exists_measurable_mem_Icc_integral_mul_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l u : Ω → ℝ} (hl : Measurable l) (hu : Measurable u)
    (hl₂ : MemLp l 2 μ) (hu₂ : MemLp u 2 μ) (hlu : ∀ x, l x ≤ u x)
    {D : Set (Lp ℝ 2 μ)} (hD : Convex ℝ D)
    (hInd : ∀ d ∈ D, (∫ x, (if 0 ≤ d x then l x else u x) * d x ∂μ) ≤ 0) :
    ∃ r : Ω → ℝ, Measurable r ∧ (∀ x, r x ∈ Icc (l x) (u x)) ∧
      ∀ d ∈ D, (∫ x, r x * d x ∂μ) ≤ 0 := by
  -- Step 1: One element `c` of the `L²` order interval between `l` and `u` serves every direction.
  have hLU : hl₂.toLp l ≤ hu₂.toLp u := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [hl₂.coeFn_toLp, hu₂.coeFn_toLp] with x hxl hxu
    rw [hxl, hxu]
    exact hlu x
  obtain ⟨c, hc, hCommon⟩ := exists_mem_Icc_inner_nonpos hLU hD fun d hd ↦ by
    obtain ⟨c, hc, hcd⟩ := exists_mem_Icc_inner_eq_integral_ite hl hu hl₂ hu₂ hlu d
    exact ⟨c, hc, hcd.trans_le (hInd d hd)⟩
  -- Step 2: Clipping a representative of `c` to `[l, u]` gives the measurable selector.
  let r (x : Ω) := min (max (c x) (l x)) (u x)
  have hr (x : Ω) : r x ∈ Icc (l x) (u x) :=
    ⟨le_min (le_max_right _ _) (hlu x), min_le_right _ _⟩
  have hEq : r =ᵐ[μ] c := by
    filter_upwards [(Lp.coeFn_le _ _).mpr hc.1, (Lp.coeFn_le _ _).mpr hc.2, hl₂.coeFn_toLp,
      hu₂.coeFn_toLp] with x hₗ hᵤ hxl hxu
    dsimp only [r]
    rw [hxl] at hₗ
    rw [hxu] at hᵤ
    rw [max_eq_left hₗ, min_eq_left hᵤ]
  refine ⟨r, ((Lp.stronglyMeasurable c).measurable.max hl).min hu, hr, fun d hd => ?_⟩
  specialize hCommon d hd
  simp only [L2.inner_def, Real.inner_apply] at hCommon
  exact (le_of_eq (integral_congr_ae (hEq.mono fun _ hx => congrArg (· * _) hx))).trans hCommon
