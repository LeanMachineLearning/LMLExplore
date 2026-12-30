/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.Decomposition.ChargedPart
public import Statlib.EValues.RIPr
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence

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
dominating measure, and gives a family of measures `H` that has one. This gives a semicontinuity of
the relative entropy in which the reference measures `ν` need not converge, but only their charged
parts at levels that tend to `0`.

## Main statements

* `ProbabilityTheory.integral_sub_integral_exp_chargedPart_add_sub_le_klIntegral`: the variational
  bound with the charged part.
* `ProbabilityTheory.klIntegral_le_liminf_of_tendsto_chargedPart`: the semicontinuity of the
  relative entropy with the limits of the charged parts.

## Implementation notes

The variational bound is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Truncation.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the level is `δ ^ 2` with `δ ≤ 1`, the
function `f` is bounded, and the error is `δ (b + 3)`. The semicontinuity is a step of a proof of
`EValuesResearch/Results/SingleLetterRate/Limit.lean` at the same commit.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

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

/-- **Semicontinuity of the relative entropy with the charged parts** [EVR26, Note 58, Section 5].
Let the finite measures `μs i` tend along a filter to a finite measure `μ` on every measurable set,
and let the measures `νs i` have masses at most `M`. If, for levels `c k > 0` that tend to `0`, the
parts of the `νs i` on which `dμs i/dνs i` is larger than `c k` tend on every measurable set to a
measure `T k` at most a finite measure `ν`, then `klIntegral μ ν` is at most the lower limit of the
`klIntegral (μs i) (νs i)`. The measures `νs i` need not converge. -/
theorem klIntegral_le_liminf_of_tendsto_chargedPart {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs νs : ι → Measure Ω} [∀ i, IsFiniteMeasure (μs i)] [∀ i, IsFiniteMeasure (νs i)]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s)))
    {M : ℝ} (hM : ∀ i, (νs i).real univ ≤ M) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc0 : Tendsto c atTop (𝓝 0)) {T : ℕ → Measure Ω} (hTν : ∀ k, T k ≤ ν)
    (hT : ∀ k s, MeasurableSet s →
      Tendsto (fun i ↦ (νs i).chargedPart (μs i) (ENNReal.ofReal (c k)) s) l (𝓝 (T k s))) :
    klIntegral μ ν ≤ liminf (fun i ↦ klIntegral (μs i) (νs i)) l := by
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hexp : Measurable fun x ↦ Real.exp (f x) := hf.exp
  have hexpC (x : Ω) : ‖Real.exp (f x)‖ ≤ Real.exp C := by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x))
  -- the error of the variational bound at the level `c k`
  set e : ℕ → ℝ := fun k ↦ c k * (C + 1 - Real.log (c k)) * M
  have he : Tendsto e atTop (𝓝 0) := by
    have h := (Real.continuous_mul_log.tendsto 0).comp hc0
    simpa [e, Function.comp_def, mul_sub] using ((hc0.mul_const (C + 1)).sub h).mul_const M
  have hlim := (tendsto_const_nhds (x := ∫ x, f x ∂μ - ∫ x, Real.exp (f x) ∂ν + μ.real univ)).sub he
  rw [sub_zero] at hlim
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp hlim) ?_
  have hlog : ∀ᶠ k in atTop, Real.log (c k) ≤ C := (Real.tendsto_log_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hc0, .of_forall fun k ↦ (hc k).ne'⟩)).eventually_le_atBot C
  filter_upwards [hlog] with k hk
  have : IsFiniteMeasure (T k) := isFiniteMeasure_of_le ν (hTν k)
  -- the variational bounds for the `μs i` and the `νs i` pass to the limit
  have h1 := tendsto_integral_of_tendsto_measure hμ hf
    (.of_forall fun i ↦ .of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))
  have h2 := tendsto_integral_of_tendsto_measure (hT k) hexp
    (.of_forall fun i ↦ .of_forall hexpC)
  have h3 := tendsto_measureReal_of_tendsto_measure (measure_ne_top μ univ) (hμ _ .univ)
  have h4 := (continuous_coe_real_ereal.tendsto _).comp (((h1.sub h2).add h3).sub_const (e k))
  have h5 : ∫ x, Real.exp (f x) ∂T k ≤ ∫ x, Real.exp (f x) ∂ν :=
    integral_mono_measure (hTν k) (.of_forall fun x ↦ (Real.exp_pos _).le)
      (LMLExplore.integrable_exp_of_abs_le hf hC _)
  refine le_trans (EReal.coe_le_coe_iff.2 (by linarith)) (h4.liminf_eq.symm.trans_le
    (liminf_le_liminf (.of_forall fun i ↦ ?_)))
  refine le_trans (EReal.coe_le_coe_iff.2 ?_)
    (integral_sub_integral_exp_chargedPart_add_sub_le_klIntegral (hc k) hk
      (LMLExplore.integrable_of_abs_le hf hC (μs i))
      (.of_forall fun x ↦ (le_abs_self _).trans (hC x)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hM i) (mul_nonneg (hc k).le (by linarith))) _

end ProbabilityTheory
