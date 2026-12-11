/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MultipleTesting.PRDS
import LMLExplore.Basic.ENNReal.Inv
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import LMLExplore.Probability.Independence.Basic

/-!
# The Benjamini–Hochberg procedure under independence

The Benjamini–Hochberg procedure (BH) at level `α` on p-values `p : ι → Ω → ℝ≥0∞` is e-BH applied
to the e-values `p⁻¹`. When each p-variable `p i` of a true null `i ∈ N` is independent of the other
p-values `(p j)_{j ≠ i}`, the p-values are PRDS on `N`
(`ProbabilityTheory.isPRDS_of_indepFun`), so BH has false discovery rate at most `α * #N / K`,
with `K` the number of hypotheses [BH95, Theorem 1; WR22, Theorem 1].

The bound is attained: if moreover the p-variables of the true nulls are exact (uniform on
`[0, 1]`), then for `α ≤ 1` the false discovery rate of BH is exactly `α * #N / K` [BY01]. By the
leave-one-out identity of e-BH (`ProbabilityTheory.eBH_update_top`), BH rejects `i` exactly when
`K * p i ≤ α * c i`, with `c i` the number of rejections of BH run with the p-value of `i` set to
`0`, and then rejects `c i` hypotheses. The count `c i` is a function of the other p-values, hence
independent of `p i`, so that the expected contribution `𝟙{K * p i ≤ α * c i} / c i` of `i` to the
false discovery proportion is `(α * c i / K) / c i = α / K`.

Independence of the p-variables of the true nulls among themselves does not suffice for the
identity, nor for the bound: with one true null, whose p-variable `U` is exact, and one false null
whose p-value `𝟙{U ≤ α / 2}` depends on it, BH at a level `0 < α < 1` has false discovery rate
`3 * α / 4`, above `α * #N / K = α / 2`.

## Main statements

* `ProbabilityTheory.lintegral_fdp_eBH_inv_le_of_indepFun`: BH applied to p-values, each true-null
  p-variable independent of the other p-values, has false discovery rate at most `α * #N / K`
  [BH95, Theorem 1].
* `ProbabilityTheory.lintegral_fdp_eBH_inv_eq_of_indepFun`: if the true-null p-variables are
  moreover exact, the false discovery rate of BH at a level `α ≤ 1` is `α * #N / K` [BY01].
* `ProbabilityTheory.IsExactPVar.lintegral_fdp_eBH_inv_eq_three_mul_div_four`: for a true null
  whose p-variable `U` is exact and a false null whose p-value is `𝟙{U ≤ α / 2}`, the false
  discovery rate of BH at a level `0 < α < 1` is `3 * α / 4`.

## References

* [BH95] Y. Benjamini and Y. Hochberg, *Controlling the false discovery rate: a practical and
  powerful approach to multiple testing*, J. R. Stat. Soc. Ser. B 57 (1995): Theorem 1.
* [BY01] Y. Benjamini and D. Yekutieli, *The control of the false discovery rate in multiple
  testing under dependency*, Ann. Statist. 29 (2001) (the false discovery rate of BH for
  independent continuous test statistics is `α * #N / K`).
* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc.
  Ser. B 84 (2022), arXiv:2009.02824v5: Theorem 1.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] {P : Measure Ω}
  {p : ι → Ω → ℝ≥0∞} {N : Finset ι} {α : ℝ≥0∞}

/-- **BH under independence** [BH95, Theorem 1; WR22, Theorem 1]: if each p-variable `p i` of a
hypothesis `i ∈ N` is independent of the other p-values `(p j)_{j ≠ i}` under a finite measure `P`,
then the false discovery rate of BH at level `α`, e-BH applied to `p⁻¹`, is at most `α * #N / K`,
with `K` the number of hypotheses. -/
theorem lintegral_fdp_eBH_inv_le_of_indepFun [IsFiniteMeasure P] (hp : ∀ j, Measurable (p j))
    (hpN : ∀ i ∈ N, IsPVar (p i) {P})
    (h : ∀ i ∈ N, IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P) (α : ℝ≥0∞) :
    ∫⁻ ω, fdp N (eBH (fun i ↦ (p i ω)⁻¹) α) ∂P ≤ α * #N / Fintype.card ι :=
  (isPRDS_of_indepFun hp h).lintegral_fdp_eBH_inv_le hpN hp α

/-- The rejection condition `K ≤ α * c * u⁻¹` of BH, for a level `α ∉ {0, ∞}` and a count
`c ∉ {0, ∞}`, reads `u ≤ α * c / K`. -/
private lemma le_mul_mul_inv_iff {K c u : ℝ≥0∞} (hα₀ : α ≠ 0) (hα : α ≠ ∞) (hc₀ : c ≠ 0)
    (hc : c ≠ ∞) : K ≤ α * c * u⁻¹ ↔ u ≤ α * c / K := by
  rw [← div_eq_mul_inv, ENNReal.le_div_comm (mul_ne_zero hα₀ hc₀) (ENNReal.mul_ne_top hα hc)]

/-- For an exact p-variable `U` under a probability measure, a level `0 < α ≤ 1` and constants
`0 < c ≤ K < ∞`, the variable `𝟙{K ≤ α * c * U⁻¹} / c`, that is `𝟙{U ≤ α * c / K} / c`, has
expectation `(α * c / K) / c = α / K`. -/
private lemma lintegral_ite_le_mul_inv_eq [IsProbabilityMeasure P] {U : Ω → ℝ≥0∞}
    (hU : IsExactPVar U {P}) {c K : ℝ≥0∞} (hc₀ : c ≠ 0) (hcK : c ≤ K) (hK : K ≠ ∞) (hα₀ : α ≠ 0)
    (hα : α ≤ 1) :
    ∫⁻ ω, (if K ≤ α * c * (U ω)⁻¹ then c⁻¹ else 0) ∂P = α / K := by
  have hc : c ≠ ∞ := ne_top_of_le_ne_top hK hcK
  have hset : {ω | K ≤ α * c * (U ω)⁻¹} = {ω | U ω ≤ α * c / K} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      le_mul_mul_inv_iff hα₀ (ne_top_of_le_ne_top ENNReal.one_ne_top hα) hc₀ hc]
  have hle : α * c / K ≤ 1 :=
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (mul_le_of_le_one_left' hα).trans hcK)
  calc ∫⁻ ω, (if K ≤ α * c * (U ω)⁻¹ then c⁻¹ else 0) ∂P
      = ∫⁻ ω, {ω | U ω ≤ α * c / K}.indicator (fun _ ↦ c⁻¹) ω ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        simp only [Set.indicator_apply, ← hset, Set.mem_ofPred_eq]
    _ = c⁻¹ * (α * c / K) := by
        rw [lintegral_indicator_const (measurableSet_le hU.measurable measurable_const),
          hU.measure_le_eq_min (Set.mem_singleton P), min_eq_left hle]
    _ = α * (c⁻¹ * c) / K := by simp only [div_eq_mul_inv]; ring
    _ = α / K := by rw [ENNReal.inv_mul_cancel hc₀ hc, mul_one]

/-- The expected contribution of a hypothesis `i` to the false discovery proportion of BH at a
level `0 < α ≤ 1` is `α / K` when its p-variable is exact and independent of the other p-values. -/
private lemma lintegral_ite_mem_eBH_inv_eq [IsProbabilityMeasure P] {i : ι}
    (hp : ∀ j, Measurable (p j)) (hpi : IsExactPVar (p i) {P})
    (h : IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P) (hα₀ : α ≠ 0) (hα : α ≤ 1) :
    ∫⁻ ω, (if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹
      else 0) ∂P = α / Fintype.card ι := by
  -- Step 1: the number of rejections of BH with the p-value of `i` set to `0` is a measurable
  -- function `c` of the other p-values, which is at least `1` and at most `K`.
  set c : ({j // j ≠ i} → ℝ≥0∞) → ℝ≥0∞ :=
    fun y ↦ #(eBH ((Equiv.funSplitAt i ℝ≥0∞).symm (∞, fun j ↦ (y j)⁻¹)) α)
  have hc : Measurable c :=
    (measurable_card_eBH α).comp ((measurable_funSplitAt_symm i).comp (by fun_prop))
  have hc₀ (y) : c y ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_eBH_of_eq_top hα₀ (i := i) (by simp)))
  have hcK (y) : c y ≤ Fintype.card ι := Nat.cast_le.2 (card_le_univ _)
  -- Step 2: by the leave-one-out identity, the contribution of `i` is
  -- `f (p i, (p j)_{j ≠ i})` with `f (x, y) = 𝟙{K ≤ α * c y * x⁻¹} / c y`.
  set f : ℝ≥0∞ × ({j // j ≠ i} → ℝ≥0∞) → ℝ≥0∞ :=
    fun z ↦ if (Fintype.card ι : ℝ≥0∞) ≤ α * c z.2 * z.1⁻¹ then (c z.2)⁻¹ else 0
  have hf : Measurable f := Measurable.ite
    (measurableSet_le measurable_const
      ((measurable_const.mul (hc.comp measurable_snd)).mul measurable_fst.inv))
    (hc.comp measurable_snd).inv measurable_const
  have hupdate (ω : Ω) : Function.update (fun j ↦ (p j ω)⁻¹) i ∞ =
      (Equiv.funSplitAt i ℝ≥0∞).symm (∞, fun j ↦ (p j ω)⁻¹) := by
    funext j
    simp [Function.update_apply, Equiv.funSplitAt_symm_apply]
  have hterm (ω : Ω) : (if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then
      (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹ else 0) = f (p i ω, fun j ↦ p j ω) := by
    rw [ite_mem_eBH_inv_card_eq_update_top, hupdate]
  -- Step 3: freezing the other p-values `y`, the contribution has expectation `α / K`.
  simp_rw [hterm]
  rw [h.lintegral_comp_prodMk_eq_lintegral (hp i).aemeasurable
    (measurable_pi_iff.2 fun j : {j // j ≠ i} ↦ hp j).aemeasurable hf]
  simp [f, lintegral_ite_le_mul_inv_eq hpi (hc₀ _) (hcK _) (ENNReal.natCast_ne_top _) hα₀ hα]

/-- **The false discovery rate of BH under independence** [BY01]: if each p-variable `p i` of a
hypothesis `i ∈ N` is exact (uniform on `[0, 1]`) and independent of the other p-values
`(p j)_{j ≠ i}` under a probability measure `P`, then for a level `α ≤ 1` the false discovery rate
of BH, e-BH applied to `p⁻¹`, is exactly `α * #N / K`, with `K` the number of hypotheses. -/
theorem lintegral_fdp_eBH_inv_eq_of_indepFun [IsProbabilityMeasure P]
    (hp : ∀ j, Measurable (p j)) (hpN : ∀ i ∈ N, IsExactPVar (p i) {P})
    (h : ∀ i ∈ N, IndepFun (p i) (fun ω (j : {j // j ≠ i}) ↦ p j ω) P) (hα : α ≤ 1) :
    ∫⁻ ω, fdp N (eBH (fun i ↦ (p i ω)⁻¹) α) ∂P = α * #N / Fintype.card ι := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp
  -- The false discovery proportion is the sum over `i ∈ N` of the contributions
  -- `𝟙{i ∈ R} / #R`, each of expectation `α / K`.
  have hmeas (i : ι) : Measurable fun ω ↦ if i ∈ eBH (fun j ↦ (p j ω)⁻¹) α then
      (#(eBH (fun j ↦ (p j ω)⁻¹) α) : ℝ≥0∞)⁻¹ else 0 :=
    (measurable_of_finite fun R : Finset ι ↦ if i ∈ R then (#R : ℝ≥0∞)⁻¹ else 0).comp
      (measurable_eBH (fun j ↦ (hp j).inv) α)
  simp_rw [fdp_eq_sum_ite]
  rw [lintegral_finsetSum _ fun i _ ↦ hmeas i,
    sum_congr rfl fun i hi ↦ lintegral_ite_mem_eBH_inv_eq hp (hpN i hi) (h i hi) hα₀ hα,
    sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

/-- The false discovery proportion of BH at a level `0 < α < 1` on two hypotheses with p-values `u`
and `𝟙{u ≤ α / 2}`, for the true nulls `{0}`, is `𝟙{u ≤ α} / 2 + 𝟙{u ≤ α / 2} / 2`. -/
private lemma fdp_eBH_inv_eq_indicator_add_indicator (hα₀ : α ≠ 0) (hα : α < 1) (u : ℝ≥0∞) :
    fdp {0} (eBH (fun i ↦ (![u, if u ≤ α / 2 then 1 else 0] i)⁻¹) α) =
      (Set.Iic α).indicator (fun _ ↦ 2⁻¹) u + (Set.Iic (α / 2)).indicator (fun _ ↦ 2⁻¹) u := by
  -- Step 1: e-BH rejects every infinite e-value, and not an e-value `1` at a level `α < 1`.
  have h1 : eBH ![∞, 1] α = {0} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_eBH_of_eq_top hα₀ rfl, fun j hj ↦ ?_⟩
    by_contra hj₀
    obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj₀
    have hle := mem_eBH_iff_le_mul_card.1 hj
    have hR : (#(eBH ![∞, (1 : ℝ≥0∞)] α) : ℝ≥0∞) ≤ 2 := by
      exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin 2)
    have hlt : 2 * α < 2 := by
      simpa using ENNReal.mul_lt_mul_right two_ne_zero ENNReal.ofNat_ne_top hα
    simp only [Fintype.card_fin, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one] at hle
    exact absurd (hle.trans ((mul_le_mul_right hR α).trans_eq (mul_comm α 2))) (not_le.2 hlt)
  have h2 : eBH ![∞, ∞] α = univ :=
    eq_univ_of_forall fun j ↦ mem_eBH_of_eq_top hα₀ (by fin_cases j <;> rfl)
  -- Step 2: by the leave-one-out identity, the false discovery proportion is `𝟙{u ≤ α / 2}`
  -- when the e-value of the false null is `1`, and `𝟙{u ≤ α} / 2` when it is `∞`.
  have hupd : Function.update (fun i ↦ (![u, if u ≤ α / 2 then 1 else 0] i)⁻¹) 0 ∞ =
      ![∞, (if u ≤ α / 2 then 1 else 0)⁻¹] := by
    funext j
    fin_cases j <;> simp
  rw [fdp_eq_sum_ite, sum_singleton, ite_mem_eBH_inv_card_eq_update_top, hupd]
  simp only [Fintype.card_fin, Matrix.cons_val_zero, Set.indicator_apply, Set.mem_Iic]
  by_cases hu : u ≤ α / 2
  · have hc := le_mul_mul_inv_iff (K := 2) (u := u) hα₀ hα.ne_top one_ne_zero ENNReal.one_ne_top
    rw [mul_one] at hc
    simp [hu, h1, hc, hu.trans ENNReal.half_le_self, ENNReal.inv_two_add_inv_two]
  · have hc := le_mul_mul_inv_iff (K := 2) (u := u) hα₀ hα.ne_top two_ne_zero
      ENNReal.ofNat_ne_top
    rw [ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top] at hc
    simp [hu, h2, hc]

/-- **Independence among the true nulls does not suffice** for the false discovery rate of BH:
for an exact p-variable `U` under a probability measure `P` and a level `α < 1`, BH on two
hypotheses with p-values `U` and `𝟙{U ≤ α / 2}`, the first a true null and the second a false null
whose p-value depends on `U`, has false discovery rate `3 * α / 4` for the true nulls `{0}`. For
`α ≠ 0` this is above `α * #N / K = α / 2`, although the p-variables of the true nulls, a single
one, are independent among themselves. -/
theorem IsExactPVar.lintegral_fdp_eBH_inv_eq_three_mul_div_four [IsProbabilityMeasure P]
    {U : Ω → ℝ≥0∞} (hU : IsExactPVar U {P}) (hα : α < 1) :
    ∫⁻ ω, fdp {0} (eBH (fun i ↦ (![U ω, if U ω ≤ α / 2 then 1 else 0] i)⁻¹) α) ∂P =
      3 * α / 4 := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · simp
  -- `U` is below `α` and `α / 2` with probabilities `α` and `α / 2` (`U ⁻¹' Iic a` is the event
  -- `{ω | U ω ≤ a}`).
  have hP (a : ℝ≥0∞) (ha : a ≤ 1) : P (U ⁻¹' Set.Iic a) = a :=
    (hU.measure_le_eq_min (Set.mem_singleton P) a).trans (min_eq_left ha)
  have h34 : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ * 2⁻¹ = 4⁻¹ * 3 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, show (3 : ℝ≥0∞) = 2 + 1 by norm_num,
      ENNReal.mul_inv (by simp) (by simp)]
    rw [mul_add, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    ring
  simp_rw [fdp_eBH_inv_eq_indicator_add_indicator hα₀ hα]
  rw [lintegral_add_left (f := fun ω ↦ (Set.Iic α).indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹) (U ω))
      ((measurable_const.indicator measurableSet_Iic).comp hU.measurable),
    lintegral_indicator_const_comp hU.measurable measurableSet_Iic,
    lintegral_indicator_const_comp hU.measurable measurableSet_Iic]
  rw [hP α hα.le, hP _ (ENNReal.half_le_self.trans hα.le), ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, ← mul_assoc (4 : ℝ≥0∞)⁻¹, ← h34]
  ring

end ProbabilityTheory
