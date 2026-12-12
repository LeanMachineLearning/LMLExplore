/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
import LMLExplore.Analysis.Convex.CommonSupportingPoint
import TauCeti.MeasureTheory.Function.Lp.Order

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

The proofs are adapted from `Koning2024How/Koning2024/Composite.lean` in the paper project
`nickwkoning/lean_utility_optimal`.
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
  refine InnerProductSpace.exists_mem_inner_nonpos ⟨lower, le_rfl, hLU⟩ isClosed_Icc ?_
    (convex_Icc lower upper) hD hInd
  -- Center the ball at the lower endpoint so both differences are nonnegative.
  apply (Metric.isBounded_iff_subset_closedBall lower).mpr
  refine ⟨‖upper - lower‖, fun c hc ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg (sub_nonneg.mpr hc.1), abs_of_nonneg (sub_nonneg.mpr hLU)]
  exact sub_le_sub hc.2 le_rfl

/-- The endpoint selector of `d`, equal to `l` where `d ≥ 0` and to `u` elsewhere, lies in the
`L²` order interval between `l` and `u`, and its pairing with `d` is the integral of its product
with `d`. -/
private lemma exists_mem_Icc_inner_eq_integral_ite {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {l u : Ω → ℝ}
    (hl₂ : MemLp l 2 μ) (hu₂ : MemLp u 2 μ) (hlu : ∀ x, l x ≤ u x) (d : Lp ℝ 2 μ) :
    ∃ c ∈ Icc (hl₂.toLp l) (hu₂.toLp u),
      inner ℝ c d = ∫ x, (if 0 ≤ d x then l x else u x) * d x ∂μ := by
  let pick := {x | 0 ≤ d x}.piecewise l u
  have hpick (x : Ω) : pick x ∈ Icc (l x) (u x) := by
    simp only [pick, Set.piecewise, Set.mem_ofPred_eq]
    split_ifs
    · exact ⟨le_rfl, hlu x⟩
    · exact ⟨hlu x, le_rfl⟩
  have hs : MeasurableSet {x | 0 ≤ d x} :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable d).measurable
  have hpick₂ : MemLp pick 2 μ :=
    MemLp.piecewise hs.nullMeasurableSet (hl₂.restrict _) (hu₂.restrict _)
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
    simp only [hx, pick, Set.piecewise, Set.mem_ofPred_eq]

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
    obtain ⟨c, hc, hcd⟩ := exists_mem_Icc_inner_eq_integral_ite hl₂ hu₂ hlu d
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
