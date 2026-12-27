/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ErrorExponent.Sequential
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.InformationTheory.KullbackLeibler.DataProcessing
import Statlib.ForMathlib.Probability.Distributions.Bernoulli
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Two coins: the largest exponent of adaptive bets is below a bound by essential suprema

For two observations `(x, y)`, let the null be `μ₀ ⊗ₘ κ₀` and the alternative `μ₁ ⊗ₘ κ₁`: the laws
of `x` are `μ₀` and `μ₁`, and the conditional laws of `y` given `x` are `κ₀ x` and `κ₁ x`. By the
theorem of `LMLExplore.EValues.ErrorExponent.Sequential` and the chain rule of the relative entropy,
the largest `2`-step exponent of the bets on `x` and then on `y` is

  `(KL(μ₀ ‖ μ₁) + ∫ KL(κ₀ x ‖ κ₁ x) dμ₀) / 2`.

A bound of [For26] on the `t`-step exponent has essential suprema under the alternative in place of
the means of the conditional relative entropies: for two observations, it is
`(KL(μ₀ ‖ μ₁) + ess sup_{x ∼ μ₁} KL(κ₀ x ‖ κ₁ x)) / 2`. This file gives two coins for which it is
strictly larger than the largest exponent [EVR26, Note 65, Section 4]. Under both hypotheses the
first coin is fair. Under the null the second coin is fair too; under the alternative it is fair if
the first one shows `true`, and has bias `q` if the first one shows `false`. With
`D = KL(Ber(1/2) ‖ Ber(q))`, the largest `2`-step exponent is `D / 4`, and the bound is `D / 2`.

## Main definitions

* `ProbabilityTheory.twoStepFiltration 𝓧 𝓨`: the filtration of two observations on `𝓧 × 𝓨`.

## Main statements

* `ProbabilityTheory.iSup_chernoffSteinExponent_prod_twoStepFiltration`: the largest `2`-step
  exponent for two observations, for probability measures `μ₀`, `μ₁` and Markov kernels `κ₀`, `κ₁`
  to a countably generated space.
* `ProbabilityTheory.iSup_chernoffSteinExponent_prod_twoCoins`: it is `D / 4` for the two coins.
* `ProbabilityTheory.klDiv_add_essSup_klDiv_twoCoins`: the bound by essential suprema is `D / 2`.
* `ProbabilityTheory.iSup_chernoffSteinExponent_prod_lt_twoCoins`: the first value is less than the
  second one when `q ∉ {0, 1/2, 1}`.

## Implementation notes

A fair coin is written `Ber(true, false, r)` with a parameter `r` of the unit interval and the
hypothesis `(r : ℝ) = 1 / 2`. The proofs are adapted from
`EValuesResearch/Results/ErrorExponent.lean` in `RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [For26] P. Forré, *The type-II error of test supermartingales: e-power versus the Chernoff–Stein
  exponent*, arXiv:2609.27765.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65.
-/

public section

open MeasureTheory InformationTheory LMLExplore Finset
open scoped ENNReal unitInterval

namespace ProbabilityTheory

/-! ### Two observations -/

section TwoObservations

variable (𝓧 𝓨 : Type*) [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- The filtration of two observations `(x, y) : 𝓧 × 𝓨`: nothing is known at time `0`, `x` is known
at time `1`, and both observations are known from time `2` on. -/
def twoStepFiltration : Filtration ℕ (Prod.instMeasurableSpace (α := 𝓧) (β := 𝓨)) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst inferInstance
    | _ => inferInstance
  mono' := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl
  le'
    | 0 => bot_le
    | 1 => measurable_fst.comap_le
    | _ + 2 => le_rfl

/-- Nothing is known at time `0`. -/
@[simp]
lemma twoStepFiltration_zero : twoStepFiltration 𝓧 𝓨 0 = ⊥ := (rfl)

/-- The first observation is known at time `1`. -/
@[simp]
lemma twoStepFiltration_one :
    twoStepFiltration 𝓧 𝓨 1 = MeasurableSpace.comap Prod.fst inferInstance := (rfl)

/-- Both observations are known from time `2` on. -/
lemma twoStepFiltration_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    twoStepFiltration 𝓧 𝓨 n = Prod.instMeasurableSpace :=
  match n, hn with
  | _ + 2, _ => (rfl)

/-- Both observations are known at time `2`. -/
@[simp]
lemma twoStepFiltration_two :
    twoStepFiltration 𝓧 𝓨 2 = Prod.instMeasurableSpace :=
  twoStepFiltration_of_two_le 𝓧 𝓨 le_rfl

variable {𝓧 𝓨}

/-- **The largest `2`-step exponent for two observations** is the average of the relative entropy
of the first observation and of the mean under the null of the conditional relative entropy of the
second one, for laws `μ₀` and `μ₁` of the first observation and conditional laws `κ₀` and `κ₁` of
the second one, in a countably generated space. -/
theorem iSup_chernoffSteinExponent_prod_twoStepFiltration
    [MeasurableSpace.CountablyGenerated 𝓨] (μ₀ μ₁ : Measure 𝓧) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] (κ₀ κ₁ : Kernel 𝓧 𝓨) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁] :
    ⨆ (E : ℕ → 𝓧 × 𝓨 → ℝ≥0∞) (_ : ∀ k, Measurable[twoStepFiltration 𝓧 𝓨 (k + 1)] (E k))
        (_ : ∀ k, IsCondEVar (E k) (twoStepFiltration 𝓧 𝓨 k) {μ₀ ⊗ₘ κ₀}),
      chernoffSteinExponent (fun z ↦ ∏ k ∈ range 2, E k z) (μ₁ ⊗ₘ κ₁) / (2 : ℕ) =
        (klDiv μ₀ μ₁ + ∫⁻ x, klDiv (κ₀ x) (κ₁ x) ∂μ₀) / 2 := by
  have h0 (s : Set (𝓧 × 𝓨)) (hs : MeasurableSet[twoStepFiltration 𝓧 𝓨 0] s) :
      (μ₀ ⊗ₘ κ₀) s = 0 ∨ (μ₀ ⊗ₘ κ₀) s = 1 := by
    rw [twoStepFiltration_zero, MeasurableSpace.measurableSet_bot_iff] at hs
    rcases hs with rfl | rfl <;> simp
  rw [iSup_chernoffSteinExponent_prod_div_eq_klDiv_trim_div h0 two_ne_zero,
    klDiv_trim_of_eq _ _ (twoStepFiltration_two 𝓧 𝓨), TauCeti.klDiv_compProd_eq_add_lintegral]
  norm_cast

end TwoObservations

/-! ### Two coins -/

section TwoCoins

variable {r q : I}

/-- **The largest `2`-step exponent for two coins** is `D / 4`, with `D = KL(Ber(1/2) ‖ Ber(q))`.
The first coin is fair. The second coin is fair under the null; under the alternative, it is fair if
the first coin shows `true`, and has bias `q` otherwise. -/
theorem iSup_chernoffSteinExponent_prod_twoCoins (hr : (r : ℝ) = 1 / 2) :
    ⨆ (E : ℕ → Bool × Bool → ℝ≥0∞) (_ : ∀ k, Measurable[twoStepFiltration Bool Bool (k + 1)] (E k))
        (_ : ∀ k, IsCondEVar (E k) (twoStepFiltration Bool Bool k)
          {Ber(true, false, r) ⊗ₘ Kernel.const Bool Ber(true, false, r)}),
      chernoffSteinExponent (fun z ↦ ∏ k ∈ range 2, E k z)
        (Ber(true, false, r) ⊗ₘ Kernel.boolKernel Ber(true, false, q) Ber(true, false, r)) /
          (2 : ℕ) =
        klBer (1 / 2) q / 4 := by
  rw [iSup_chernoffSteinExponent_prod_twoStepFiltration, lintegral_bernoulliMeasure]
  simp only [klDiv_self, Kernel.const_apply, Kernel.boolKernel_true, Kernel.boolKernel_false,
    mul_zero, zero_add, klDiv_bernoulliMeasure (by simp : true ≠ false), hr]
  have h1 : ENNReal.ofReal (1 - 1 / 2) = 2⁻¹ := by
    rw [sub_half, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h2 : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  generalize klBer (1 / 2) (q : ℝ) = D
  rw [h1, div_eq_mul_inv, div_eq_mul_inv, h2]
  ring

/-- **The bound by essential suprema for two coins** is `D / 2`, with `D = KL(Ber(1/2) ‖ Ber(q))`,
for the null and the alternative of `iSup_chernoffSteinExponent_prod_twoCoins`: the first coin shows
`false` with positive probability, and the conditional relative entropy of the second coin is then
`D`. -/
theorem klDiv_add_essSup_klDiv_twoCoins (hr : (r : ℝ) = 1 / 2) :
    (klDiv Ber(true, false, r) Ber(true, false, r) +
      essSup (fun x ↦ klDiv (Kernel.const Bool Ber(true, false, r) x)
        (Kernel.boolKernel Ber(true, false, q) Ber(true, false, r) x)) Ber(true, false, r)) / 2 =
      klBer (1 / 2) q / 2 := by
  rw [essSup_eq_iSup]
  · simp [hr, iSup_bool_eq]
  · have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr
    have hr1 : r ≠ 1 := fun h ↦ by norm_num [h] at hr
    rintro (_ | _)
    · rw [bernoulliMeasure_apply_of_notMem_of_mem r (measurableSet_singleton _) (by simp)
        (by simp)]
      simpa using hr1
    · rw [bernoulliMeasure_apply_of_mem_of_notMem r (measurableSet_singleton _) (by simp)
        (by simp)]
      simpa using hr0

/-- **The bound by essential suprema can be strict.** For the two coins of
`iSup_chernoffSteinExponent_prod_twoCoins`, whose second one has bias `q ∉ {0, 1/2, 1}` under the
alternative when the first one shows `false`, the largest `2`-step exponent is less than the average
of the essential suprema under the alternative of the conditional relative entropies. -/
theorem iSup_chernoffSteinExponent_prod_lt_twoCoins (hr : (r : ℝ) = 1 / 2) (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (hqr : q ≠ r) :
    ⨆ (E : ℕ → Bool × Bool → ℝ≥0∞) (_ : ∀ k, Measurable[twoStepFiltration Bool Bool (k + 1)] (E k))
        (_ : ∀ k, IsCondEVar (E k) (twoStepFiltration Bool Bool k)
          {Ber(true, false, r) ⊗ₘ Kernel.const Bool Ber(true, false, r)}),
      chernoffSteinExponent (fun z ↦ ∏ k ∈ range 2, E k z)
        (Ber(true, false, r) ⊗ₘ Kernel.boolKernel Ber(true, false, q) Ber(true, false, r)) /
          (2 : ℕ) <
        (klDiv Ber(true, false, r) Ber(true, false, r) +
          essSup (fun x ↦ klDiv (Kernel.const Bool Ber(true, false, r) x)
            (Kernel.boolKernel Ber(true, false, q) Ber(true, false, r) x))
            Ber(true, false, r)) / 2 := by
  rw [iSup_chernoffSteinExponent_prod_twoCoins hr, klDiv_add_essSup_klDiv_twoCoins hr]
  have hq : (q : ℝ) ∈ Set.Ioo 0 1 := ⟨unitInterval.pos_iff_ne_zero.2 hq0,
    unitInterval.lt_one_iff_ne_one.2 hq1⟩
  have htop : klBer (1 / 2) q ≠ ∞ := klBer_ne_top hq
  have h0 : klBer (1 / 2) q ≠ 0 := by
    rw [ne_eq, klBer_eq_zero_iff (by norm_num) (Set.Ioo_subset_Icc_self hq), ← hr]
    exact fun h ↦ hqr (Subtype.ext h.symm)
  generalize klBer (1 / 2) (q : ℝ) = D at h0 htop
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_lt_mul_iff_right h0 htop, ENNReal.inv_lt_inv]
  norm_num

end TwoCoins

end ProbabilityTheory
