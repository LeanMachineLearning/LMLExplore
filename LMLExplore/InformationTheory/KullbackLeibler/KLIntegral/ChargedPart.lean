/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.Decomposition.ChargedPart
public import Statlib.EValues.RIPr
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The variational formula with the charged part of the reference measure

The relative entropy `klIntegral μ ν` of finite measures is at least
`∫ f dμ - ∫ exp f dν + μ univ` for every function `f` such that both integrals are finite. This
bound loses little if `ν` is replaced by its part `H` charged by `μ` at a small level `c`, that is,
by its restriction to the set on which the density `dμ/dν` is larger than `c`
(`MeasureTheory.Measure.chargedPart`). For a function `f` integrable under `μ` and bounded above by
`b`, with `log c ≤ b`, the new value is at most `klIntegral μ ν + c (b + 1 - log c) ν univ`, and the
error tends to `0` as `c → 0`. If `μ ≪ ν` (otherwise `klIntegral μ ν = ⊤` and there is nothing to
prove), the loss comes from the set `{dμ/dν ≤ c}`, whose measure under `μ` is at most `c ν univ`: on
this set, the variational formula is used at the constant `log c` in place of `f`.

The measure `H` is below `c⁻¹ • μ`. So the bound applies to a family of measures `ν` with no common
dominating measure, and gives a family of measures `H` that has one.

## Main statements

* `ProbabilityTheory.integral_sub_integral_exp_chargedPart_add_sub_le_klIntegral`: the variational
  bound with the charged part.

## Implementation notes

The statement is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Truncation.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the level is `δ ^ 2` with `δ ≤ 1`, the
function `f` is bounded, and the error is `δ (b + 3)`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- **The variational bound with the charged part** [EVR26, Note 58, Section 5]. Let `μ` and `ν` be
finite measures, `c > 0` a level, and `f` a function that is integrable under `μ` and at most
`b ≥ log c`. Let `H` be the part of `ν` on which `dμ/dν` is larger than `c`. Then
`∫ f dμ - ∫ exp f dH + μ univ ≤ klIntegral μ ν + c (b + 1 - log c) ν univ`. For `H = ν`, this is
`ProbabilityTheory.integral_sub_integral_exp_add_le_klIntegral`, without the error term. -/
theorem integral_sub_integral_exp_chargedPart_add_sub_le_klIntegral [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {c b : ℝ} (hc : 0 < c) (hcb : Real.log c ≤ b) {f : Ω → ℝ}
    (hf : Integrable f μ) (hfb : ∀ᵐ x ∂μ, f x ≤ b) :
    ((∫ x, f x ∂μ - ∫ x, Real.exp (f x) ∂ν.chargedPart μ (ENNReal.ofReal c) + μ.real univ -
      c * (b + 1 - Real.log c) * ν.real univ : ℝ) : EReal) ≤ klIntegral μ ν := by
  classical
  by_cases hac : μ ≪ ν
  swap
  · simp [klIntegral_of_not_ac hac]
  set D := {x | ENNReal.ofReal c < μ.rnDeriv ν x}
  have hD : MeasurableSet D := μ.measurableSet_lt_rnDeriv ν _
  -- on `D`, the measure `ν` is below a multiple of `μ`, so that `f` is bounded above there
  have hνμ : ν.restrict D ≪ μ :=
    Measure.chargedPart_def ν μ _ ▸ Measure.chargedPart_absolutelyContinuous ν μ _
  have hfD : ∀ᵐ x ∂ν.restrict D, f x ≤ b := hνμ.ae_le hfb
  have hexp : Integrable (fun x ↦ Real.exp (f x)) (ν.restrict D) :=
    .of_bound (hf.aemeasurable.mono_ac hνμ).exp.aestronglyMeasurable (Real.exp b)
      (hfD.mono fun x hx ↦ by rwa [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp])
  -- the complement of `D` has a small measure under `μ`
  have hDμ : μ.real Dᶜ ≤ c * ν.real Dᶜ := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hc.le, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (by finiteness) ?_
    have hDc : Dᶜ = {x | μ.rnDeriv ν x ≤ ENNReal.ofReal c} := by
      ext x
      simp [D]
    have h := Measure.restrict_setOf_rnDeriv_le_le_smul hac (ENNReal.ofReal c) Dᶜ
    rwa [← hDc, Measure.restrict_apply_self, smul_apply, smul_eq_mul] at h
  -- the variational formula at the function equal to `f` on `D` and to `log c` outside
  have hg : Integrable (D.piecewise f fun _ ↦ Real.log c) μ :=
    .piecewise hD.nullMeasurableSet hf.integrableOn (integrable_const _).integrableOn
  have hgexp : (fun x ↦ Real.exp (D.piecewise f (fun _ ↦ Real.log c) x)) =
      D.piecewise (fun x ↦ Real.exp (f x)) fun _ ↦ c := by
    ext x
    by_cases hx : x ∈ D <;> simp [hx, Real.exp_log hc]
  have hgν : Integrable (fun x ↦ Real.exp (D.piecewise f (fun _ ↦ Real.log c) x)) ν :=
    hgexp ▸ .piecewise hD.nullMeasurableSet hexp (integrable_const _).integrableOn
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (integral_sub_integral_exp_add_le_klIntegral hg hgν)
  rw [hgexp, integral_piecewise hD hf.integrableOn (integrable_const _).integrableOn,
    integral_piecewise hD hexp (integrable_const _).integrableOn, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, ← integral_add_compl hD hf,
    Measure.chargedPart_def]
  -- outside `D`, the integral of `f` is at most `b * μ.real Dᶜ`
  have h1 : ∫ x in Dᶜ, f x ∂μ ≤ b * μ.real Dᶜ := by
    refine (setIntegral_mono_ae hf.integrableOn (integrable_const b).integrableOn hfb).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : (b - Real.log c) * μ.real Dᶜ ≤ (b - Real.log c) * (c * ν.real Dᶜ) := by
    gcongr
  have h3 : c * (b + 1 - Real.log c) * ν.real Dᶜ ≤ c * (b + 1 - Real.log c) * ν.real univ := by
    gcongr
    · exact mul_nonneg hc.le (by linarith)
    · exact measure_ne_top _ _
    · exact subset_univ _
  linarith

end ProbabilityTheory
