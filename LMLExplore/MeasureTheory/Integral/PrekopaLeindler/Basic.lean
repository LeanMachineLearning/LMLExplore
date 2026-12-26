/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Analysis.Convex.Prod

/-!
# The Prékopa–Leindler inequality for sets

Tau Ceti's `MeasureTheory.Measure.HasPrekopaLeindler` is the Prékopa–Leindler inequality of a
measure `μ`, for functions. For indicator functions it says that `μ` is log-concave: the measure of
the weighted Minkowski sum of two sets is at least the weighted geometric mean of their measures.
The measure of the sections of a convex set is then a log-concave function of the section.

## Main statements

* `MeasureTheory.Measure.HasPrekopaLeindler.measure_rpow_mul_measure_rpow_le`: for `0 < θ < 1` and
  null-measurable sets `A` and `B`, `μ A ^ (1 - θ) * μ B ^ θ ≤ μ ((1 - θ) • A + θ • B)`.
* `Convex.logConcave_measure_preimage_prodMk₀`: for a convex set `s ⊆ E × F` with null-measurable
  sections, `x ↦ ν {y | (x, y) ∈ s}` is log-concave. Tau Ceti's
  `Convex.logConcave_measure_preimage_prodMk` is the case of a measurable set `s`.
-/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace F] [AddCommMonoid F]
  [Module ℝ F] {ν : Measure F}

/-- **A measure with the Prékopa–Leindler property is log-concave**: for a weight `0 < θ < 1` and
null-measurable sets `A` and `B`, the measure of `(1 - θ) • A + θ • B` is at least
`ν A ^ (1 - θ) * ν B ^ θ`. The weighted Minkowski sum may be nonmeasurable: `ν` is then its outer
measure. -/
theorem MeasureTheory.Measure.HasPrekopaLeindler.measure_rpow_mul_measure_rpow_le {θ : ℝ}
    (hν : ν.HasPrekopaLeindler θ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {A B : Set F}
    (hA : NullMeasurableSet A ν) (hB : NullMeasurableSet B ν) :
    ν A ^ (1 - θ) * ν B ^ θ ≤ ν ((1 - θ) • A + θ • B) := by
  set C := toMeasurable ν ((1 - θ) • A + θ • B)
  have hC : MeasurableSet C := measurableSet_toMeasurable _ _
  have h := hν.lintegral hθ₀.le hθ₁.le (f := A.indicator fun _ ↦ 1) (g := B.indicator fun _ ↦ 1)
    (h := C.indicator fun _ ↦ 1) (measurable_const.indicator hC).aemeasurable fun x y ↦ by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · have hxy : (1 - θ) • x + θ • y ∈ C := subset_toMeasurable _ _
            (add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))
          simp [hx, hy, hxy]
        · simp [hy, ENNReal.zero_rpow_of_pos hθ₀]
      · simp [hx, ENNReal.zero_rpow_of_pos (sub_pos.2 hθ₁)]
  simpa [lintegral_indicator_const₀ hA, lintegral_indicator_const₀ hB, lintegral_indicator_const hC,
    C, measure_toMeasurable] using h

/-- **Brunn's principle, in log-concave form**, for a convex set `s ⊆ E × F` with null-measurable
sections: if the measure `ν` has the Prékopa–Leindler property at every weight, then
`x ↦ ν (Prod.mk x ⁻¹' s)` is log-concave. No measurable structure on `E` is needed. -/
theorem Convex.logConcave_measure_preimage_prodMk₀ {s : Set (E × F)} (hs : Convex ℝ s)
    (hν : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → ν.HasPrekopaLeindler θ)
    (hsm : ∀ x, NullMeasurableSet (Prod.mk x ⁻¹' s) ν) :
    TauCeti.LogConcave fun x ↦ ν (Prod.mk x ⁻¹' s) := by
  refine TauCeti.logConcave_def.2 fun x₁ x₂ a b ha hb hab ↦ ?_
  obtain rfl : a = 1 - b := by linarith
  rcases hb.eq_or_lt with rfl | hb₀
  · simp
  rcases (sub_nonneg.1 ha).eq_or_lt with rfl | hb₁
  · simp
  exact ((hν hb hb₁.le).measure_rpow_mul_measure_rpow_le hb₀ hb₁ (hsm x₁) (hsm x₂)).trans
    (measure_mono (hs.smul_preimage_prodMk_add_smul_preimage_prodMk_subset x₁ x₂ ha hb hab))
