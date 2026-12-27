/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.UnitInterval
public import LMLExplore.EValues.MixtureEstimate.Basic

/-!
# The wealth of a mixture of bets on a mean is a test martingale

Let `X k` be observations in `[0, 1]`, and let `θ ∈ [0, 1]`. Under the laws for which each
observation has a conditional mean equal to `θ` given the past, the wealth
`∏ k < n, (1 + l * (X k - θ))` of a constant bet `l ∈ [-1, 1]` is a test martingale, a case of the
betting wealths of `ProbabilityTheory.isTestMartingale_prod_sequentialNull`. So is the wealth
`ProbabilityTheory.mixtureBetWealth` of a mixture of these bets over a probability measure `π`
carried by `[-1, 1]`, as a mixture of test martingales. The mixture estimates of
`LMLExplore.EValues.MixtureEstimate.Basic` minimize this wealth over `θ`.

## Main statements

* `ProbabilityTheory.isTestMartingale_ofReal_mixtureBetWealth`: the wealth of the mixture is a test
  martingale for the sequential null of the mean `θ`.

## References

* [WR26] H. Wang and A. Ramdas, *M-estimation with e-statistics*, arXiv:2605.30485.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace ProbabilityTheory

/-- **The wealth of a mixture of bets on a mean is a test martingale** [WR26, Section 4.1; EVR26,
Note 65, Section 3]. Let `π` be a probability measure carried by `[-1, 1]`, `θ ∈ [0, 1]`, and let
the observations `X k` in `[0, 1]` be measurable for `ℱ (k + 1)`. Then the wealth
`∫ ∏ k < n, (1 + l * (X k - θ)) ∂π(l)` is a test martingale for the null of the laws under which
each `X k` has a conditional law of mean `θ` given `ℱ k`. In particular it is an e-process for this
null (`IsTestSupermartingale.isEProcess`). -/
theorem isTestMartingale_ofReal_mixtureBetWealth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → I} {π : Measure ℝ} [IsProbabilityMeasure π] {θ : ℝ}
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hθ : θ ∈ Icc 0 1) (hX : ∀ k, Measurable[ℱ (k + 1)] (X k)) :
    IsTestMartingale (fun n ω ↦ ENNReal.ofReal (mixtureBetWealth π (fun k ↦ X k ω) n θ)) ℱ
      (sequentialNull (fun _ _ ↦ meanEqNull θ) X ℱ) := by
  -- the bets are clamped to `[-1, 1]`, which changes nothing `π`-almost surely
  let b (l : ℝ) : ℝ := projIcc (-1) 1 (by norm_num) l
  have hb : Measurable b := by fun_prop
  have hE (l : ℝ) : IsExactEVar (fun x : I ↦ ENNReal.ofReal (1 + b l * ((x : ℝ) - θ)))
      (meanEqNull θ) := isExactEVar_meanEqNull_of_nonneg fun x ↦
    (one_add_mul_sub_mem_Icc x.property hθ (projIcc _ _ _ l).property).1
  have hM (l : ℝ) := isTestMartingale_prod_sequentialNull (S₁ := fun _ _ ↦ meanEqNull θ)
    (r := fun _ _ x ↦ ENNReal.ofReal (1 + b l * ((x : ℝ) - θ))) hX
    (fun _ ↦ (hE l).measurable.comp measurable_snd) fun _ _ ↦ hE l
  have h := isTestMartingale_lintegral (π := π) (fun P hP ↦
    have := isProbabilityMeasure_of_mem_sequentialNull hP; inferInstance) (fun n ↦ ?_) hM
  · convert h using 3 with n ω
    have hnn : ∀ᵐ l ∂π, 0 ≤ constBetWealth (fun k ↦ (X k ω : ℝ)) n l θ := by
      filter_upwards [hπ] with l hl using constBetWealth_nonneg (fun k _ ↦ (X k ω).property) hθ hl
    rw [mixtureBetWealth_def, ofReal_integral_eq_lintegral_ofReal
      (integrable_constBetWealth hπ _ n θ) hnn]
    refine lintegral_congr_ae ?_
    filter_upwards [hπ] with l hl
    have hbl : b l = l := congrArg Subtype.val (projIcc_of_mem _ hl)
    rw [constBetWealth_def, ENNReal.ofReal_prod_of_nonneg fun k _ ↦
      (one_add_mul_sub_mem_Icc (X k ω).property hθ hl).1, hbl]
  · refine Finset.measurable_fun_prod _ fun k hk ↦ ?_
    have hXk : Measurable[ℱ n] (X k) := (hX k).mono (ℱ.mono (Finset.mem_range.1 hk)) le_rfl
    exact (((hb.comp measurable_fst).mul ((measurable_subtypeVal.comp
      (hXk.comp measurable_snd)).sub_const θ)).const_add 1).ennreal_ofReal

end ProbabilityTheory
