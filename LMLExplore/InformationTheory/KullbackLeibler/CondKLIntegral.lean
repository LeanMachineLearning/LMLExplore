/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import Statlib.Divergence.KullbackLeibler.CondKL

/-!
# The conditional relative entropy `klIntegral`

For a finite measure `μ` and finite kernels `κ` and `η`, the divergence
`klIntegral (μ ⊗ₘ κ) (μ ⊗ₘ η)` is the conditional relative entropy of `κ` with respect to `η` given
`μ`, the integral `∫ᵉ x, klIntegral (κ x) (η x) ∂μ` in `EReal`. It is the counterpart of Statlib's
`ProbabilityTheory.condKL`, which is defined with Mathlib's `klDiv`. The two differ by the
masses of the kernels: `klIntegral` compares the laws `κ x` with kernels `η` of mass less than one
with no correction for the missing mass.

If `ρ` is the joint law of two variables `X` and `Y`, a *bet* on `Y` given `X` is a bounded
measurable function `g` such that `exp (g (x, ·))` has integral at most `1` under `η x` for every
`x`. The largest mean of a bet under `ρ` is the conditional relative entropy
`klIntegral ρ (ρ.fst ⊗ₘ η)` of the conditional law of `Y` given `X` with respect to `η`.

## Main statements

* `ProbabilityTheory.klIntegral_compProd_eq_eintegral`: for a finite measure `μ` on `α` and finite
  kernels `κ` and `η` from `α` to `β`, with `α` countable or `β` countably generated,
  `klIntegral (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫ᵉ x, klIntegral (κ x) (η x) ∂μ`.
* `ProbabilityTheory.integral_le_klIntegral_fst_compProd`: for a finite measure `ρ` on a product
  and a finite kernel `η`, if `g` is measurable and `ρ`-integrable, and `exp (g (x, ·))` has
  integral at most `1` under `η x` for almost every `x`, then
  `∫ g ∂ρ ≤ klIntegral ρ (ρ.fst ⊗ₘ η)`.
* `ProbabilityTheory.klIntegral_fst_compProd_eq_iSup_integral`: for a finite measure `ρ` on a
  product and a finite kernel `η`, `klIntegral ρ (ρ.fst ⊗ₘ η)` is the supremum of the integrals of
  the bets.

## Implementation notes

The two statements on bets are adapted from
`EValuesResearch/Results/DependentNulls/CountableBasic.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the spaces are countable and `ρ` is the law of the first letters of a
sequence.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-! ### Composition-products with the same first factor -/

section CompProd

variable {μ : Measure α} {κ η : Kernel α β} [IsFiniteKernel κ] [IsFiniteKernel η]

/-- For finite kernels `κ` and `η` from `α` to `β`, with `α` countable or `β` countably generated,
the relative entropy `klIntegral (κ x) (η x)` is a measurable function of `x`. -/
lemma measurable_klIntegral [MeasurableSpace.CountableOrCountablyGenerated α β] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] : Measurable fun x ↦ klIntegral (κ x) (η x) := by
  simp_rw [klIntegral_eq_klDiv_add_sub]
  have h (ξ : Kernel α β) : Measurable fun x ↦ (((ξ x).real univ : ℝ) : EReal) :=
    (ξ.measurable_coe .univ).ennreal_toReal.coe_real_ereal
  exact ((measurable_klDiv κ η).coe_ereal_ennreal.add (h κ)).sub (h η)

/-- **The conditional relative entropy as an integral.** For a finite measure `μ` on `α` and finite
kernels `κ` and `η` from `α` to `β`, with `α` countable or `β` countably generated,
`klIntegral (μ ⊗ₘ κ) (μ ⊗ₘ η)` is the extended integral of `klIntegral (κ x) (η x)`. -/
theorem klIntegral_compProd_eq_eintegral [IsFiniteMeasure μ]
    [MeasurableSpace.CountableOrCountablyGenerated α β] :
    klIntegral (μ ⊗ₘ κ) (μ ⊗ₘ η) = ∫ᵉ x, klIntegral (κ x) (η x) ∂μ := by
  -- the masses of the kernels are integrable, and `condKL` is the integral of `klDiv`
  have hint (ξ : Kernel α β) [IsFiniteKernel ξ] : Integrable (fun x ↦ (ξ x).real univ) μ := by
    simpa using (integrable_const (μ := μ ⊗ₘ ξ) (1 : ℝ)).integral_compProd'
  have hreal (ξ : Kernel α β) [IsFiniteKernel ξ] :
      (μ ⊗ₘ ξ).real univ = ∫ x, (ξ x).real univ ∂μ := by
    simpa using Measure.integral_compProd (integrable_const (μ := μ ⊗ₘ ξ) (1 : ℝ))
  have hsub : Integrable (fun x ↦ (κ x).real univ - (η x).real univ) μ := (hint κ).sub (hint η)
  simp_rw [klIntegral_eq_klDiv_add_sub, hreal, add_sub_assoc, ← EReal.coe_sub]
  rw [← condKL, condKL_eq_lintegral, ← integral_sub (hint κ) (hint η),
    ← eintegral_eq_integral hsub, ← eintegral_coe_ennreal, eintegral_add'
      (measurable_klDiv κ η).coe_ereal_ennreal.aemeasurable hsub.aemeasurable.coe_real_ereal]
  · rw [eintegral_eq_integral hsub]
    exact EReal.coe_ne_top _
  · rw [eintegral_eq_integral hsub]
    exact EReal.coe_ne_bot _

end CompProd

/-! ### Bets on the second variable given the first -/

section Bets

variable {ρ : Measure (α × β)} [IsFiniteMeasure ρ] {η : Kernel α β}

/-- **A bet is not better than the conditional relative entropy.** Let `ρ` be a finite measure on
`α × β` and `η` a finite kernel from `α` to `β`. If `g` is measurable and integrable for `ρ`, and
`exp (g (x, ·))` has integral at most `1` under `η x` for almost every `x`, then the integral of `g`
is at most `klIntegral ρ (ρ.fst ⊗ₘ η)`. -/
theorem integral_le_klIntegral_fst_compProd [IsFiniteKernel η] {g : α × β → ℝ} (hg : Measurable g)
    (hgi : Integrable g ρ)
    (hbet : ∀ᵐ x ∂ρ.fst, ∫⁻ y, ENNReal.ofReal (Real.exp (g (x, y))) ∂η x ≤ 1) :
    ((∫ p, g p ∂ρ : ℝ) : EReal) ≤ klIntegral ρ (ρ.fst ⊗ₘ η) := by
  have h_le : ∫⁻ p, ENNReal.ofReal (Real.exp (g p)) ∂(ρ.fst ⊗ₘ η) ≤ ρ univ := by
    rw [Measure.lintegral_compProd hg.exp.ennreal_ofReal]
    refine (lintegral_mono_ae hbet).trans_eq ?_
    rw [lintegral_one, Measure.fst_univ]
  have hexp : Integrable (fun p ↦ Real.exp (g p)) (ρ.fst ⊗ₘ η) :=
    ⟨hg.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun p ↦ (Real.exp_pos _).le)).2 (h_le.trans_lt (measure_lt_top ρ _))⟩
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (integral_sub_integral_exp_add_le_klIntegral hgi hexp)
  have := ENNReal.toReal_mono (measure_ne_top ρ _) h_le
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun p ↦ (Real.exp_pos _).le)
    hexp.aestronglyMeasurable, ← measureReal_def] at this
  linarith

/-- Dividing `exp ∘ f` by its mean under each `η x`, plus a small constant, makes a bet of a bounded
function `f`. The integral of the bet is larger than any number below the value of `f` in the
variational formula of the relative entropy. -/
private lemma exists_bet_of_lt [IsFiniteKernel η] {f : α × β → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ p, |f p| ≤ C) {t : ℝ}
    (ht : t < ∫ p, f p ∂ρ - ∫ p, Real.exp (f p) ∂(ρ.fst ⊗ₘ η) + ρ.real univ) :
    ∃ g : α × β → ℝ, Measurable g ∧ (∃ B, ∀ p, |g p| ≤ B) ∧
      (∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (g (x, y))) ∂η x ≤ 1) ∧ t < ∫ p, g p ∂ρ := by
  -- the mean `Z x` of `exp ∘ f` under `η x` is measurable and bounded
  have hexp (x : α) : Integrable (fun y ↦ Real.exp (f (x, y))) (η x) :=
    LMLExplore.integrable_exp_of_abs_le (hf.comp measurable_prodMk_left) (fun y ↦ hC _) _
  set Z : α → ℝ := fun x ↦ ∫ y, Real.exp (f (x, y)) ∂η x with hZ
  have hZm : Measurable Z :=
    (hf.exp.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable
  have hZ0 (x : α) : 0 ≤ Z x := integral_nonneg fun y ↦ (Real.exp_pos _).le
  have hZB (x : α) : Z x ≤ Real.exp C * η.bound.toReal := by
    calc Z x ≤ ∫ _, Real.exp C ∂η x := integral_mono (hexp x) (integrable_const _) fun y ↦
          Real.exp_le_exp.2 (le_of_abs_le (hC _))
      _ = Real.exp C * (η x).real univ := by simp [mul_comm]
      _ ≤ _ := by
          gcongr
          exact ENNReal.toReal_mono η.bound_ne_top (η.measure_le_bound x _)
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℝ, 0 < ε ∧ ρ.real univ * ε <
      ∫ p, f p ∂ρ - ∫ p, Real.exp (f p) ∂(ρ.fst ⊗ₘ η) + ρ.real univ - t :=
    exists_pos_mul_lt (sub_pos.2 ht) _
  have hZε (x : α) : 0 < Z x + ε := add_pos_of_nonneg_of_pos (hZ0 x) hε
  have hlog (x : α) : |Real.log (Z x + ε)| ≤
      max |Real.log ε| |Real.log (Real.exp C * η.bound.toReal + ε)| :=
    abs_le_max_abs_abs (Real.log_le_log hε (by linarith [hZ0 x]))
      (Real.log_le_log (hZε x) (by linarith [hZB x]))
  have hlogm : Measurable fun p : α × β ↦ Real.log (Z p.1 + ε) := by fun_prop
  have hlogi := LMLExplore.integrable_of_abs_le hlogm (fun p ↦ hlog p.1) ρ
  refine ⟨fun p ↦ f p - Real.log (Z p.1 + ε), hf.sub hlogm, ⟨C + _, fun p ↦
    (abs_sub _ _).trans (add_le_add (hC p) (hlog p.1))⟩, fun x ↦ ?_, ?_⟩
  · simp_rw [Real.exp_sub, Real.exp_log (hZε _)]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hexp x).div_const _)
      (.of_forall fun y ↦ div_nonneg (Real.exp_pos _).le (hZε x).le), integral_div,
      ENNReal.ofReal_le_one]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right hε.le) (hZε x).le
  · -- `log z ≤ z - 1`, and the integral of `Z` is that of `exp ∘ f`
    have hZi : Integrable (fun p : α × β ↦ Z p.1) ρ :=
      LMLExplore.integrable_of_abs_le (hZm.comp measurable_fst)
        (fun p ↦ (abs_of_nonneg (hZ0 _)).trans_le (hZB _)) ρ
    have hZint : ∫ p, Real.exp (f p) ∂(ρ.fst ⊗ₘ η) = ∫ p, Z p.1 ∂ρ := by
      rw [Measure.integral_compProd (LMLExplore.integrable_exp_of_abs_le hf hC _), Measure.fst,
        integral_map measurable_fst.aemeasurable hZm.aestronglyMeasurable]
    have h : ∫ p, Real.log (Z p.1 + ε) ∂ρ ≤ ∫ p, (Z p.1 + (ε - 1)) ∂ρ :=
      integral_mono hlogi (hZi.add (integrable_const _)) fun p ↦
        (Real.log_le_sub_one_of_pos (hZε p.1)).trans_eq (add_sub_assoc _ _ _)
    rw [integral_add hZi (integrable_const _), integral_const, smul_eq_mul, ← hZint] at h
    rw [integral_sub (LMLExplore.integrable_of_abs_le hf hC ρ) hlogi]
    linarith

/-- **The conditional relative entropy as the best bet.** For a finite measure `ρ` on `α × β` and a
finite kernel `η` from `α` to `β`, `klIntegral ρ (ρ.fst ⊗ₘ η)` is the supremum of the integrals
`∫ g ∂ρ` of the bounded measurable functions `g` such that `exp (g (x, ·))` has integral at most `1`
under `η x` for every `x`. -/
theorem klIntegral_fst_compProd_eq_iSup_integral (ρ : Measure (α × β)) [IsFiniteMeasure ρ]
    (η : Kernel α β) [IsFiniteKernel η] :
    klIntegral ρ (ρ.fst ⊗ₘ η) = ⨆ (g : α × β → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ p, |g p| ≤ C)
      (_ : ∀ x, ∫⁻ y, ENNReal.ofReal (Real.exp (g (x, y))) ∂η x ≤ 1),
      ((∫ p, g p ∂ρ : ℝ) : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun g hg ↦ iSup₂_le fun ⟨C, hC⟩ hbet ↦
    integral_le_klIntegral_fst_compProd hg (LMLExplore.integrable_of_abs_le hg hC ρ)
      (.of_forall hbet))
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
  induction t using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd ht not_top_lt
  | coe t =>
  obtain ⟨g, hg, hgB, hbet, ht⟩ := exists_bet_of_lt hf hC (EReal.coe_lt_coe_iff.1 ht)
  exact (EReal.coe_le_coe_iff.2 ht.le).trans
    (le_iSup₂_of_le g hg (le_iSup₂_of_le hgB hbet le_rfl))

end Bets

end ProbabilityTheory
