/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Sub-Gaussianity of bounded variables

By Hoeffding's lemma `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`, a random variable with
values in `[a, b]` is `((b - a) / 2) ^ 2`-sub-Gaussian around its mean. We record the case
`[0, 1]`, with the constant `1 / 4`, which is the form used by the bandit algorithms for rewards
in `[0, 1]`.

Hoeffding's inequality for sums of independent sub-Gaussian variables
(`ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`), applied to the variables
and to their negatives, gives its two-sided form: for independent `c i`-sub-Gaussian variables
`X i`, `i ∈ s`, and `t ≥ 0`, `P(t ≤ |∑ i ∈ s, X i|) ≤ 2 exp (-t² / (2 ∑ i ∈ s, c i))`. With
Hoeffding's lemma, it gives the two-sided Hoeffding inequality for bounded variables: for
independent variables `X i ∈ [l i, u i]`, `i ∈ s`, and `t ≥ 0`,
`P(t ≤ |∑ i ∈ s, (X i - E[X i])|) ≤ 2 exp (-2 t² / ∑ i ∈ s, (u i - l i)²)`. At a confidence level
`c > 0`, for variables in a common interval `[l, u]`, the mean of the centered variables exceeds
`(u - l) √(log (2 / c) / (2 #s))` in absolute value with probability at most `c`. For variables
`f (Y i)` with the `Y i` of a common law `ν` and `s` nonempty, it bounds the deviation of the
empirical mean `(∑ i ∈ s, f (Y i)) / #s` from `∫ f dν`.

## Main statements

* `LMLExplore.hasSubgaussianMGF_of_mem_Icc_zero_one`: a random variable with values in `[0, 1]`
  is `1 / 4`-sub-Gaussian around its mean.
* `LMLExplore.lintegral_ofReal_exp_neg_mul_sub_le_one`: for `X` in `[-L, L]` with nonnegative
  mean and `s ≥ 0`, `exp (-s X - s ^ 2 L ^ 2 / 2)` has mean at most `1`.
* `LMLExplore.measureReal_le_abs_sum_le_of_iIndepFun`: the two-sided Hoeffding inequality for
  independent sub-Gaussian variables.
* `LMLExplore.measureReal_le_abs_sum_sub_integral_le`: the two-sided Hoeffding inequality for
  independent bounded variables.
* `ProbabilityTheory.iIndepFun.measureReal_lt_abs_sum_sub_integral_div_le`: the two-sided
  Hoeffding inequality for independent variables in `[l, u]`, at a confidence level.
* `ProbabilityTheory.iIndepFun.measureReal_lt_abs_sum_div_sub_integral_le`: the same inequality
  for the empirical mean of a bounded function of independent, identically distributed samples.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open Real (exp)
open scoped NNReal

namespace LMLExplore

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- **Hoeffding's lemma on `[0, 1]`**: a random variable with values in `[0, 1]` is
`1 / 4`-sub-Gaussian around its mean. -/
lemma hasSubgaussianMGF_of_mem_Icc_zero_one (hm : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) (1 / 4) μ := by
  have hσ : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = 1 / 4 := by
    ext
    norm_num
  exact hσ ▸ hasSubgaussianMGF_of_mem_Icc hm hb

/-- **An exponential e-variable for a bounded variable of nonnegative mean**: if `X` takes its
values in `[-L, L]` and has a nonnegative mean, then for `s ≥ 0`,
`exp (-s X - s ^ 2 L ^ 2 / 2)` has mean at most `1`, by Hoeffding's lemma. -/
lemma lintegral_ofReal_exp_neg_mul_sub_le_one {L s : ℝ} (hm : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-L) L) (hmean : 0 ≤ μ[X]) (hs : 0 ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (exp (-s * X ω - s ^ 2 * L ^ 2 / 2)) ∂μ ≤ 1 := by
  have h := hasSubgaussianMGF_of_mem_Icc hm hb
  have hc : (((‖L - -L‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = L ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have hmgf := h.mgf_le (-s)
  rw [hc] at hmgf
  have heq : (fun ω ↦ exp (-s * X ω - s ^ 2 * L ^ 2 / 2)) =
      fun ω ↦ exp (-s * μ[X] - s ^ 2 * L ^ 2 / 2) * exp (-s * (X ω - μ[X])) := by
    ext ω
    rw [← Real.exp_add]
    ring_nf
  rw [← ofReal_integral_eq_lintegral_ofReal
      (by rw [heq]; exact (h.integrable_exp_mul _).const_mul _)
      (.of_forall fun _ ↦ (Real.exp_pos _).le), ENNReal.ofReal_le_one, heq, integral_const_mul]
  calc exp (-s * μ[X] - s ^ 2 * L ^ 2 / 2) * ∫ ω, exp (-s * (X ω - μ[X])) ∂μ
      ≤ exp (-s * μ[X] - s ^ 2 * L ^ 2 / 2) * exp (L ^ 2 * (-s) ^ 2 / 2) := by
        gcongr
        exact hmgf
    _ = exp (-s * μ[X]) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)

/-- **Hoeffding's inequality** for sub-Gaussian variables, two-sided: if the `X i`, `i ∈ s`, are
independent and `c i`-sub-Gaussian, then for `t ≥ 0`,
`P(t ≤ |∑ i ∈ s, X i|) ≤ 2 exp (-t² / (2 ∑ i ∈ s, c i))`. -/
theorem measureReal_le_abs_sum_le_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {c : ι → ℝ≥0} {s : Finset ι}
    (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-t ^ 2 / (2 * ∑ i ∈ s, c i)) := by
  -- the upper tail of the `X i` and the upper tail of their negatives
  have h_upper := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep h_subG ht
  have h_lower := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (h_indep.comp (g := fun _ (y : ℝ) ↦ -y) fun _ ↦ measurable_neg)
    (fun i hi ↦ (h_subG i hi).neg) ht
  -- a union bound over the two tails
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h_upper h_lower).trans_eq (two_mul _).symm))
  intro ω (hω : t ≤ _)
  rcases le_abs.1 hω with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [Function.comp_def, sum_neg_distrib] using h)

/-- **Hoeffding's inequality**, two-sided: if the `X i`, `i ∈ s`, are independent with values in
`[l i, u i]`, then for `t ≥ 0` their centered sum satisfies
`P(t ≤ |∑ i ∈ s, (X i - E[X i])|) ≤ 2 exp (-2 t² / ∑ i ∈ s, (u i - l i)²)`. -/
theorem measureReal_le_abs_sum_sub_integral_le {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hXm : ∀ i ∈ s, AEMeasurable (X i) μ)
    {l u : ι → ℝ} (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (l i) (u i)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ≤
      2 * exp (-(2 * t ^ 2 / ∑ i ∈ s, (u i - l i) ^ 2)) := by
  -- the centered variables are independent and `((u i - l i) / 2) ^ 2`-sub-Gaussian, by
  -- Hoeffding's lemma
  have h := measureReal_le_abs_sum_le_of_iIndepFun
    (h_indep.comp (g := fun i (y : ℝ) ↦ y - ∫ ω, X i ω ∂μ) fun _ ↦ measurable_sub_const _)
    (fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (hXm i hi) (hX i hi)) ht
  refine h.trans_eq ?_
  congr 2
  push_cast
  simp only [Real.norm_eq_abs, div_pow, sq_abs, ← sum_div]
  ring

end LMLExplore

namespace ProbabilityTheory.iIndepFun

open Real (log sqrt)

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
  {l u c : ℝ}

/-- **Hoeffding's inequality at a confidence level**: if the `X i` are independent, the `X i`,
`i ∈ s`, have values in `[l, u]`, then for `c > 0` the mean
`(∑ i ∈ s, (X i - E[X i])) / #s` of their centered values exceeds
`(u - l) √(log (2 / c) / (2 #s))` in absolute value with probability at most `c`. -/
theorem measureReal_lt_abs_sum_sub_integral_div_le (h_indep : iIndepFun X μ)
    (hXm : ∀ i ∈ s, AEMeasurable (X i) μ) (hX : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc l u)
    (hc : 0 < c) :
    μ.real {ω | (u - l) * √(log (2 / c) / (2 * #s)) <
      |(∑ i ∈ s, (X i ω - μ[X i])) / #s|} ≤ c := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases le_or_gt 1 c with hc1 | hc1
  · exact measureReal_le_one.trans hc1
  -- for `s = ∅`, the event is `0 < 0`
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp [hc.le]
  have hn : (0 : ℝ) < #s := by exact_mod_cast card_pos.2 ⟨j, hj⟩
  have hlu : l ≤ u := by
    obtain ⟨ω, hω⟩ := (hX j hj).exists
    exact hω.1.trans hω.2
  rcases hlu.lt_or_eq with hlu | rfl
  · -- Hoeffding's inequality for the sum at the radius `#s r`, where
    -- `2 (#s r)² / (#s (u - l)²) = log (2 / c)`
    set r := (u - l) * √(log (2 / c) / (2 * #s))
    have hlog : 0 ≤ log (2 / c) / (2 * #s) := by
      refine div_nonneg (Real.log_nonneg ?_) (by positivity)
      rw [le_div_iff₀ hc]
      linarith
    have hr : 2 * (#s * r) ^ 2 / ∑ i ∈ s, (u - l) ^ 2 = log (2 / c) := by
      rw [sum_const, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt hlog]
      field_simp [(sub_pos.2 hlu).ne']
    refine le_trans (measureReal_mono fun ω hω ↦ ?_)
      ((LMLExplore.measureReal_le_abs_sum_sub_integral_le h_indep hXm (l := fun _ ↦ l)
        (u := fun _ ↦ u) hX (t := #s * r) (by positivity)).trans_eq ?_)
    · rw [Set.mem_ofPred_eq, abs_div, abs_of_pos hn, lt_div_iff₀ hn] at hω
      rw [Set.mem_ofPred_eq]
      linarith
    · rw [hr, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
  · -- for `l = u`, each `X i` is almost surely equal to its mean `l`
    have h_ae : ∀ᵐ ω ∂μ, ∀ i ∈ s, X i ω = l := by
      refine (Filter.eventually_all_finset s).2 fun i hi ↦ ?_
      filter_upwards [hX i hi] with ω hω
      exact le_antisymm hω.2 hω.1
    have h_mean (i : ι) (hi : i ∈ s) : μ[X i] = l := by
      have h_const : X i =ᵐ[μ] fun _ ↦ l := by
        filter_upwards [h_ae] with ω hω
        exact hω i hi
      rw [integral_congr_ae h_const, integral_const, probReal_univ, one_smul]
    have h_null : μ {ω | (l - l) * √(log (2 / c) / (2 * #s)) <
        |(∑ i ∈ s, (X i ω - μ[X i])) / #s|} = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [h_ae] with ω hω
      have h_sum : ∑ i ∈ s, (X i ω - μ[X i]) = 0 :=
        sum_eq_zero fun i hi ↦ by rw [hω i hi, h_mean i hi, sub_self]
      simp [h_sum]
    rw [measureReal_def, h_null, ENNReal.toReal_zero]
    exact hc.le

/-- **Hoeffding's inequality at a confidence level, for identically distributed samples**: if the
`Y i` are independent, the `Y i`, `i ∈ s`, have law `ν`, `s` is nonempty and `f` is a measurable
function with values in `[l, u]` `ν`-almost everywhere, then for `c > 0` the empirical mean
`(∑ i ∈ s, f (Y i)) / #s` deviates from `∫ f dν` by more than `(u - l) √(log (2 / c) / (2 #s))`
with probability at most `c`. -/
theorem measureReal_lt_abs_sum_div_sub_integral_le {β : Type*} {mβ : MeasurableSpace β}
    {ν : Measure β} {Y : ι → Ω → β} (h_indep : iIndepFun Y μ) (hY : ∀ i ∈ s, HasLaw (Y i) ν μ)
    {f : β → ℝ} (hf : Measurable f) (hfb : ∀ᵐ y ∂ν, f y ∈ Set.Icc l u) (hs : s.Nonempty)
    (hc : 0 < c) :
    μ.real {ω | (u - l) * √(log (2 / c) / (2 * #s)) <
      |(∑ i ∈ s, f (Y i ω)) / #s - ∫ y, f y ∂ν|} ≤ c := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hn : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have h := (h_indep.comp (fun _ ↦ f) fun _ ↦ hf).measureReal_lt_abs_sum_sub_integral_div_le
    (fun i hi ↦ hf.comp_aemeasurable (hY i hi).aemeasurable)
    (fun i hi ↦ ae_of_ae_map (hY i hi).aemeasurable (by rwa [(hY i hi).map_eq])) hc
  refine (measureReal_mono fun ω hω ↦ ?_).trans h
  -- the mean of the centered samples is the deviation of the empirical mean
  have h_sum : (∑ i ∈ s, ((f ∘ Y i) ω - μ[f ∘ Y i])) / #s =
      (∑ i ∈ s, f (Y i ω)) / #s - ∫ y, f y ∂ν := by
    rw [sum_congr rfl fun i hi ↦ by rw [(hY i hi).integral_comp hf.aestronglyMeasurable]]
    simp only [Function.comp_apply, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [Set.mem_ofPred_eq] at hω ⊢
  rwa [h_sum]

end ProbabilityTheory.iIndepFun
