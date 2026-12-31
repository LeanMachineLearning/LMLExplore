/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Basic.ENNReal.Inv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Lebesgue integrals of products, positive functions, functions of an indicator, bounded functions

A function `f : α → ℝ≥0∞` with `∫⁻ f ∂μ = 0` vanishes almost everywhere, so the integral of
`f * g` vanishes for every `g`, with no measurability of `g`. This is the degenerate case of
normalizing a density by its integral, where the normalizing constant is `0`. Conversely, the
integral of a function which is almost everywhere nonzero is not `0`, for a nonzero measure.

A function `f : α → ℝ≥0∞` such that `f` and `f⁻¹` both have mean at most `1` under a probability
measure is almost everywhere equal to `1`, since `f + f⁻¹ ≥ 2` with equality only at `f = 1`.

A function `g` of the indicator `s.indicator (fun _ ↦ c)` of a measurable set takes the values
`g c` on `s` and `g 0` outside `s`, so that its integral is `g c * μ s + g 0 * μ sᶜ`, for example
for the exponential of a multiple of an indicator.

A function `f ≤ b` with `f ≤ a` on a set `s` has integral at most `a * μ s + b * μ sᶜ`. Under a
measure of mass at most `1`, this is at most `a + (1 - c) * b` if `s` has measure at least `c`.

## Main statements

* `MeasureTheory.lintegral_mul_eq_zero_of_lintegral_eq_zero`: if `∫⁻ f ∂μ = 0`, then
  `∫⁻ f * g ∂μ = 0`.
* `MeasureTheory.lintegral_ne_zero_of_ae_ne_zero`: if `f ≠ 0` almost everywhere and `μ ≠ 0`, then
  `∫⁻ f ∂μ ≠ 0`.
* `MeasureTheory.ae_eq_one_of_lintegral_le_one_of_lintegral_inv_le_one`: for a probability measure
  `μ`, if `∫⁻ f ∂μ ≤ 1` and `∫⁻ f⁻¹ ∂μ ≤ 1`, then `f = 1` almost everywhere.
* `MeasureTheory.ae_eq_lintegral_of_lintegral_inv_le_inv_lintegral`: for a probability measure `μ`,
  if `∫⁻ f⁻¹ ∂μ ≤ (∫⁻ f ∂μ)⁻¹`, then `f` is almost everywhere equal to `∫⁻ f ∂μ`. This is the
  equality case of Jensen's inequality for the inverse.
* `MeasureTheory.lintegral_comp_indicator_const`: for a measurable set `s`,
  `∫⁻ g (s.indicator (fun _ ↦ c)) ∂μ = g c * μ s + g 0 * μ sᶜ`.
* `MeasureTheory.lintegral_le_add_one_sub_mul`: for `μ` of mass at most `1` and a measurable set `s`
  with `c ≤ μ s`, if `f ≤ b`, and `f ≤ a` on `s`, then `∫⁻ f ∂μ ≤ a + (1 - c) * b`.

## Implementation notes

`lintegral_mul_eq_zero_of_lintegral_eq_zero` is adapted from
`Grunwald2024Safe/ForLMLExplore/Probability/Kernel/Posterior.lean` in
`RemyDegenne/Grunwald2024Safe` at commit `046a93988376a4016d41d3884eb620bd6a1cb1e5`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ≥0∞}

/-- If an almost everywhere measurable function `f` has integral `0`, then so has `f * g` for
every function `g`. -/
theorem lintegral_mul_eq_zero_of_lintegral_eq_zero (hf : AEMeasurable f μ)
    (hf_zero : ∫⁻ a, f a ∂μ = 0) (g : α → ℝ≥0∞) :
    ∫⁻ a, f a * g a ∂μ = 0 := by
  rw [lintegral_eq_zero_iff' hf] at hf_zero
  rw [lintegral_congr_ae (g := 0) (hf_zero.mono fun a ha ↦ by simp [ha]), lintegral_zero_fun]

/-- The integral of an almost everywhere measurable function which is almost everywhere nonzero is
not `0`, for a nonzero measure. -/
theorem lintegral_ne_zero_of_ae_ne_zero [NeZero μ] (hf : AEMeasurable f μ)
    (h : ∀ᵐ a ∂μ, f a ≠ 0) : ∫⁻ a, f a ∂μ ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff' hf]
  intro h0
  obtain ⟨a, ha, ha0⟩ := (h.and h0).exists
  exact ha ha0

/-- If a function `f` with values in `ℝ≥0∞` and its inverse `f⁻¹` both have integral at most `1`
against a probability measure, then `f = 1` almost everywhere. -/
theorem ae_eq_one_of_lintegral_le_one_of_lintegral_inv_le_one [IsProbabilityMeasure μ]
    (hf : AEMeasurable f μ) (h : ∫⁻ a, f a ∂μ ≤ 1) (h_inv : ∫⁻ a, (f a)⁻¹ ∂μ ≤ 1) :
    f =ᵐ[μ] 1 := by
  -- `f + f⁻¹`, which is at least `2`, has mean at most `2`: it is `2`, and `f = 1`
  have h_two : (fun _ ↦ 2) =ᵐ[μ] fun a ↦ f a + (f a)⁻¹ := by
    refine ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun a ↦ ENNReal.two_le_add_inv _)
      (by simp) (by fun_prop) ?_
    rw [lintegral_add_left' hf, lintegral_const, measure_univ, mul_one, ← one_add_one_eq_two]
    exact add_le_add h h_inv
  filter_upwards [h_two] with a ha using ENNReal.add_inv_eq_two_iff.mp ha.symm

/-- **The equality case of Jensen's inequality for the inverse**: if the integral of `f⁻¹` against a
probability measure is at most the inverse of the integral of `f`, for an almost everywhere
measurable `f` with values in `ℝ≥0∞`, then `f` is almost everywhere equal to its integral, which can
be `0` or `∞`. -/
theorem ae_eq_lintegral_of_lintegral_inv_le_inv_lintegral [IsProbabilityMeasure μ]
    (hf : AEMeasurable f μ) (h : ∫⁻ a, (f a)⁻¹ ∂μ ≤ (∫⁻ a, f a ∂μ)⁻¹) :
    f =ᵐ[μ] fun _ ↦ ∫⁻ a, f a ∂μ := by
  set m := ∫⁻ a, f a ∂μ with hm
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h0]
    exact (lintegral_eq_zero_iff' hf).1 h0
  rcases eq_or_ne m ∞ with htop | htop
  · rw [htop, ENNReal.inv_top, nonpos_iff_eq_zero, lintegral_eq_zero_iff' (by fun_prop)] at h
    filter_upwards [h] with a ha
    rw [htop]
    exact ENNReal.inv_eq_zero.1 ha
  -- the function `f / m` and its inverse have integrals at most `1`
  have h1 : (fun a ↦ m⁻¹ * f a) =ᵐ[μ] 1 := by
    refine ae_eq_one_of_lintegral_le_one_of_lintegral_inv_le_one (hf.const_mul _) ?_ ?_
    · rw [lintegral_const_mul'' _ hf, ← hm, ENNReal.inv_mul_cancel h0 htop]
    · simp_rw [ENNReal.mul_inv (.inl (ENNReal.inv_ne_zero.2 htop))
        (.inl (ENNReal.inv_ne_top.2 h0)), inv_inv]
      rw [lintegral_const_mul'' _ (by fun_prop)]
      exact (mul_le_mul_right h m).trans_eq (ENNReal.mul_inv_cancel h0 htop)
  filter_upwards [h1] with a ha
  rw [Pi.one_apply, mul_comm, ← div_eq_mul_inv] at ha
  exact (ENNReal.div_eq_one_iff h0 htop).1 ha

/-- The integral of a function `g` of the indicator of a measurable set `s` with value `c` is
`g c * μ s + g 0 * μ sᶜ`. -/
theorem lintegral_comp_indicator_const {β : Type*} [Zero β] (g : β → ℝ≥0∞) (c : β) {s : Set α}
    (hs : MeasurableSet s) :
    ∫⁻ a, g (s.indicator (fun _ ↦ c) a) ∂μ = g c * μ s + g 0 * μ sᶜ := by
  rw [← lintegral_add_compl _ hs, ← setLIntegral_const, ← setLIntegral_const]
  rw [setLIntegral_congr_fun hs fun a ha ↦ by rw [Set.indicator_of_mem ha],
    setLIntegral_congr_fun hs.compl fun a ha ↦ by rw [Set.indicator_of_notMem ha]]

/-- Under a measure of mass at most `1`, a function at most `b`, and at most `a` on a measurable set
`s` of measure at least `c`, has integral at most `a + (1 - c) * b`. The function need not be
measurable. -/
theorem lintegral_le_add_one_sub_mul (hμ : μ Set.univ ≤ 1) {s : Set α} (hs : MeasurableSet s)
    {a b c : ℝ≥0∞} (ha : ∀ x ∈ s, f x ≤ a) (hb : ∀ x, f x ≤ b) (hc : c ≤ μ s) :
    ∫⁻ x, f x ∂μ ≤ a + (1 - c) * b := by
  have hs1 : μ s ≤ 1 := (measure_mono (Set.subset_univ s)).trans hμ
  have hsc : μ sᶜ ≤ 1 - c :=
    ENNReal.le_sub_of_add_le_left ((hc.trans hs1).trans_lt ENNReal.one_lt_top).ne
      ((add_le_add_left hc _).trans ((measure_add_measure_compl hs).trans_le hμ))
  calc ∫⁻ x, f x ∂μ
  _ = ∫⁻ x in s, f x ∂μ + ∫⁻ x in sᶜ, f x ∂μ := (lintegral_add_compl f hs).symm
  _ ≤ ∫⁻ _ in s, a ∂μ + ∫⁻ _ in sᶜ, b ∂μ :=
    add_le_add (setLIntegral_mono' hs ha) (lintegral_mono hb)
  _ = a * μ s + μ sᶜ * b := by rw [setLIntegral_const, setLIntegral_const, mul_comm b]
  _ ≤ a * 1 + (1 - c) * b := by gcongr
  _ = a + (1 - c) * b := by rw [mul_one]

end MeasureTheory
