/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Semicontinuity.Basic
import LMLExplore.Topology.Semicontinuity.ENNReal

/-!
# Lebesgue integrals of sums, weighted truncations and mixtures, and lower semicontinuity

## Main statements

* `MeasureTheory.lintegral_finsetSum_indicator_one`: the Lebesgue integral of a finite sum of
  indicators of measurable sets is the sum of their measures, and
  `MeasureTheory.lintegral_finsetSum_indicator_one₀`, its version for null measurable sets.
* `MeasureTheory.sum_range_lintegral_indicator_setOf_eq`: the integrals of a function on the level
  sets `{T = t}`, `t ≤ N`, of a function `T` with values in `ℕ` sum to its integral on `{T ≤ N}`.
* `MeasureTheory.lintegral_div_const`: the Lebesgue integral of a function divided by a nonzero
  constant is its integral divided by the constant, with no measurability assumption.
* `MeasureTheory.lintegral_finsetSum_div`: the Lebesgue integral of a finite sum of almost
  everywhere measurable functions divided by a constant is the sum of their integrals divided by
  the constant.
* `MeasureTheory.sum_lintegral_le_lintegral_sum`, `MeasureTheory.tsum_lintegral_le_lintegral_tsum`:
  the lower Lebesgue integral is superadditive on the families of functions of any index type, with
  no measurability assumption.
* `MeasureTheory.lintegral_tsum_const_mul`: the Lebesgue integral of a countable weighted sum
  `∑' i, w i * f i` of almost everywhere measurable functions is the weighted sum of their
  integrals.
* `MeasureTheory.lintegral_tsum_mul_le`: the Lebesgue integral of a countable weighted sum
  `∑' i, w i * f i`, with `∑' i, w i ≤ 1`, is at most every common bound of the integrals of the
  `f i`.
* `MeasureTheory.lintegral_mul_eq_iSup_lintegral_mul_min_natCast`: for an almost everywhere
  measurable weight `g`, the integral of `g * f` is the supremum of the integrals of
  `g * min f n` over `n : ℕ`, with no measurability assumption on `f`.
* `MeasureTheory.lintegral_eq_iSup_lintegral_min_natCast`: the lower integral of any `f` is the
  supremum of the lower integrals of its truncations `min f n` over `n : ℕ`.
* `MeasureTheory.lintegral_min_const_le_add`, `MeasureTheory.lintegral_min_const_eq_add_of_ae`: the
  integral of `min f c` is at most the integral of `f` on `s` plus `c * μ sᶜ`, for every set `s`,
  with equality if `s` is null measurable and almost everywhere `f ≤ c` on `s` and `c ≤ f` outside
  of `s`. `MeasureTheory.lintegral_min_const_eq_add` is the case of `s = {f ≤ c}`, for a measurable
  `f`.
* `MeasureTheory.setLIntegral_le_of_lintegral_min_const_le`: in the same case of equality, if
  `c * μ sᶜ` is finite and `∫⁻ min f c ≤ ∫⁻ min g c`, then the integral of `f` on `s` is at most
  that of `g`.
* `MeasureTheory.lintegral_min_const_lt_of_add_eq`: if almost everywhere `g + u = f + v`, and
  `f + v ≤ c` where `v ≠ 0`, with `∫⁻ u < ∫⁻ v` for an almost everywhere measurable `u`, then
  `∫⁻ min f c < ∫⁻ min g c` if the left-hand side is finite.
* `MeasureTheory.lintegral_min_const_div`: for `c ≠ 0`, the integral of `min f c` divided by `c`
  is the integral of `min (f / c) 1`, with no measurability assumption.
* `MeasureTheory.lintegral_min_div_zero`, `MeasureTheory.lowerSemicontinuous_lintegral_min_div`: for
  an almost everywhere measurable `f`, the integral of `min (f / c) 1` is lower semicontinuous in
  `c : ℝ≥0∞`, and is the measure of `{f ≠ 0}` at `c = 0`.
* `MeasureTheory.continuous_lintegral_min_const`: for a finite measure and an almost everywhere
  measurable `f`, the integral of `min f c` is continuous in `c : ℝ≥0∞`.
* `MeasureTheory.lintegral_ofReal_smul_add_smul_ne_top` and
  `MeasureTheory.toReal_lintegral_ofReal_smul_add_smul`: against the mixture
  `ofReal a • μ + ofReal b • ν` of two measures, a function with finite integrals against `μ` and
  `ν` has finite integral, and for `a, b ≥ 0` its real value is
  `a * (∫⁻ g ∂μ).toReal + b * (∫⁻ g ∂ν).toReal`.
* `MeasureTheory.lintegral_eq_top_of_le_add`: against a finite measure, if `f ≤ g + C` almost
  everywhere with `C` finite and `∫⁻ f = ∞`, then `∫⁻ g = ∞`.
* `MeasureTheory.lintegral_le_of_tendsto_of_eventually_le`: **Fatou's lemma** as a bound: the
  integral of an almost everywhere limit of functions is at most every eventual bound of their
  integrals.
* `MeasureTheory.lowerSemicontinuous_lintegral`: **Fatou's lemma** as lower semicontinuity: the
  integral of a family of functions that is lower semicontinuous in a parameter of a
  first-countable space is lower semicontinuous in the parameter.
* `MeasureTheory.SimpleFunc.tendsto_lintegral_of_tendsto_measure`: the integral of a simple function
  with finite values is continuous for the setwise convergence of measures.
-/

public section

open Filter

open scoped ENNReal Topology

namespace MeasureTheory

variable {α ι : Type*} {mα : MeasurableSpace α} {μ : Measure α} {s : Finset ι} {S : ι → Set α}

/-- The Lebesgue integral of a finite sum of indicators of null measurable sets is the sum of their
measures. -/
lemma lintegral_finsetSum_indicator_one₀ (hS : ∀ i ∈ s, NullMeasurableSet (S i) μ) :
    ∫⁻ a, ∑ i ∈ s, (S i).indicator 1 a ∂μ = ∑ i ∈ s, μ (S i) := by
  rw [lintegral_finsetSum' (f := fun i ↦ (S i).indicator 1) _
    fun i hi ↦ measurable_one.aemeasurable.indicator₀ (hS i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ lintegral_indicator_one₀ (hS i hi)

/-- The Lebesgue integral of a finite sum of indicators of measurable sets is the sum of their
measures. -/
lemma lintegral_finsetSum_indicator_one (hS : ∀ i ∈ s, MeasurableSet (S i)) :
    ∫⁻ a, ∑ i ∈ s, (S i).indicator 1 a ∂μ = ∑ i ∈ s, μ (S i) :=
  lintegral_finsetSum_indicator_one₀ fun i hi ↦ (hS i hi).nullMeasurableSet

/-- For an almost everywhere measurable function `T` with values in `ℕ`, the integrals of an almost
everywhere measurable `f` on the sets `{T = t}`, `t ≤ N`, sum to its integral on `{T ≤ N}`. -/
lemma sum_range_lintegral_indicator_setOf_eq {T : α → ℕ} (hT : AEMeasurable T μ) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), ∫⁻ a, {a | T a = t}.indicator f a ∂μ =
      ∫⁻ a, {a | T a ≤ N}.indicator f a ∂μ := by
  rw [← lintegral_finsetSum' (f := fun t ↦ {a | T a = t}.indicator f) _ fun t _ ↦
    hf.indicator₀ (hT.nullMeasurableSet_preimage (measurableSet_singleton t))]
  simp [Set.indicator_apply]

/-- The Lebesgue integral of a function divided by a nonzero constant is its integral divided by the
constant. The function need not be measurable. -/
lemma lintegral_div_const (f : α → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) :
    ∫⁻ a, f a / c ∂μ = (∫⁻ a, f a ∂μ) / c := by
  simp only [div_eq_mul_inv]
  exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc)

/-- The Lebesgue integral of a finite sum of almost everywhere measurable functions divided by a
constant is the sum of their integrals divided by the constant. -/
lemma lintegral_finsetSum_div {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ)
    (c : ℝ≥0∞) : ∫⁻ a, ∑ i ∈ s, f i a / c ∂μ = (∑ i ∈ s, ∫⁻ a, f i a ∂μ) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [lintegral_mul_const'' _ (Finset.aemeasurable_fun_sum s hf), lintegral_finsetSum' s hf]

/-- **Superadditivity of the lower Lebesgue integral**: the sum of the integrals of finitely many
functions, not assumed to be measurable, is at most the integral of their sum. -/
lemma sum_lintegral_le_lintegral_sum (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- **Superadditivity of the lower Lebesgue integral**, for a family of functions of any index type,
not assumed to be measurable. -/
lemma tsum_lintegral_le_lintegral_tsum (μ : Measure α) (f : ι → α → ℝ≥0∞) :
    ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (sum_lintegral_le_lintegral_sum μ s f).trans
    (lintegral_mono fun x ↦ sum_le_tsum s)

/-- The Lebesgue integral of a countable weighted sum `∑' i, w i * f i` of almost everywhere
measurable functions is the weighted sum `∑' i, w i * ∫⁻ a, f i a ∂μ` of their integrals. -/
lemma lintegral_tsum_const_mul [Countable ι] (w : ι → ℝ≥0∞) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ a, ∑' i, w i * f i a ∂μ = ∑' i, w i * ∫⁻ a, f i a ∂μ := by
  rw [lintegral_tsum fun i ↦ (hf i).const_mul (w i)]
  exact tsum_congr fun i ↦ lintegral_const_mul'' _ (hf i)

/-- The Lebesgue integral of a countable weighted sum `∑' i, w i * f i` of almost everywhere
measurable functions, with weights of sum at most `1`, is at most every common bound `c` of the
integrals of the `f i`. -/
lemma lintegral_tsum_mul_le [Countable ι] {f : ι → α → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    {c : ℝ≥0∞} (hfc : ∀ i, ∫⁻ a, f i a ∂μ ≤ c) {w : ι → ℝ≥0∞} (hw : ∑' i, w i ≤ 1) :
    ∫⁻ a, ∑' i, w i * f i a ∂μ ≤ c := by
  rw [lintegral_tsum_const_mul w hf]
  calc ∑' i, w i * ∫⁻ a, f i a ∂μ
  _ ≤ ∑' i, w i * c := by gcongr with i; exact hfc i
  _ = (∑' i, w i) * c := ENNReal.tsum_mul_right
  _ ≤ c := mul_le_of_le_one_left' hw

/-- For an almost everywhere measurable weight `g`, the integral of `g * f` is the supremum of
the integrals of `g * min f n` over `n : ℕ`. The function `f` need not be measurable. -/
lemma lintegral_mul_eq_iSup_lintegral_mul_min_natCast {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (f : α → ℝ≥0∞) :
    ∫⁻ x, g x * f x ∂μ = ⨆ n : ℕ, ∫⁻ x, g x * min (f x) n ∂μ := by
  refine le_antisymm ?_ (iSup_le fun n ↦ lintegral_mono fun x ↦
    mul_le_mul_right (min_le_left _ _) _)
  -- Truncate a measurable minorant of the product at the levels `g x * n`.
  obtain ⟨h, hm, hle, heq⟩ := exists_measurable_le_lintegral_eq μ (fun x ↦ g x * f x)
  calc ∫⁻ x, g x * f x ∂μ = ∫⁻ x, ⨆ n : ℕ, min (h x) (g x * n) ∂μ := by
        rw [heq]
        congr with x
        rw [← inf_iSup_eq, ← ENNReal.mul_iSup, ENNReal.iSup_natCast,
          inf_eq_left.mpr ((hle x).trans (mul_le_mul_right le_top _))]
    _ = ⨆ n : ℕ, ∫⁻ x, min (h x) (g x * n) ∂μ :=
        lintegral_iSup' (fun n ↦ hm.aemeasurable.min (hg.fun_mul aemeasurable_const))
          (ae_of_all _ fun x m n hmn ↦ by dsimp only; gcongr)
    _ ≤ _ := iSup_mono fun n ↦ lintegral_mono fun x ↦ by
      rw [mul_min]
      exact min_le_min_right _ (hle x)

/-- The lower integral of `f` is the supremum of the lower integrals of its truncations at
natural numbers. No measurability assumption on `f` is needed. -/
lemma lintegral_eq_iSup_lintegral_min_natCast (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ⨆ n : ℕ, ∫⁻ x, min (f x) n ∂μ := by
  simpa only [one_mul] using lintegral_mul_eq_iSup_lintegral_mul_min_natCast
    (μ := μ) (g := fun _ ↦ 1) aemeasurable_const f

/-- For every set `s`, the integral of the truncation `min f c` is at most the integral of `f` on
`s`, plus `c` times the measure of the complement of `s`. No measurability assumption is needed. -/
lemma lintegral_min_const_le_add (f : α → ℝ≥0∞) (c : ℝ≥0∞) (s : Set α) :
    ∫⁻ x, min (f x) c ∂μ ≤ ∫⁻ x in s, f x ∂μ + c * μ sᶜ := by
  rw [← setLIntegral_univ, ← Set.union_compl_self s, ← setLIntegral_const]
  exact (lintegral_union_le _ _ _).trans (add_le_add (lintegral_mono fun x ↦ min_le_left _ _)
    (lintegral_mono fun x ↦ min_le_right _ _))

/-- If almost everywhere `f ≤ c` on a null measurable set `s` and `c ≤ f` outside of `s`, then the
integral of the truncation `min f c` is the integral of `f` on `s`, plus `c` times the measure of
the complement of `s`. The function `f` need not be measurable. -/
lemma lintegral_min_const_eq_add_of_ae {f : α → ℝ≥0∞} {c : ℝ≥0∞} {s : Set α}
    (hs : NullMeasurableSet s μ) (hfc : ∀ᵐ x ∂μ, x ∈ s → f x ≤ c)
    (hcf : ∀ᵐ x ∂μ, x ∉ s → c ≤ f x) :
    ∫⁻ x, min (f x) c ∂μ = ∫⁻ x in s, f x ∂μ + c * μ sᶜ := by
  rw [← lintegral_add_compl₀ _ hs, ← setLIntegral_const]
  congr 1
  · exact setLIntegral_congr_fun_ae₀ hs (hfc.mono fun x hx hxs ↦ min_eq_left (hx hxs))
  · exact setLIntegral_congr_fun_ae₀ hs.compl (hcf.mono fun x hx hxs ↦ min_eq_right (hx hxs))

/-- Suppose that almost everywhere `f ≤ c` on a null measurable set `s` and `c ≤ f` outside of `s`,
where `c * μ sᶜ` is finite. If the integral of `min f c` is at most that of `min g c`, then the
integral of `f` on `s` is at most that of `g`. The functions need not be measurable. -/
lemma setLIntegral_le_of_lintegral_min_const_le {f g : α → ℝ≥0∞} {c : ℝ≥0∞} {s : Set α}
    (hs : NullMeasurableSet s μ) (hfc : ∀ᵐ x ∂μ, x ∈ s → f x ≤ c)
    (hcf : ∀ᵐ x ∂μ, x ∉ s → c ≤ f x) (hc : c * μ sᶜ ≠ ∞)
    (h : ∫⁻ x, min (f x) c ∂μ ≤ ∫⁻ x, min (g x) c ∂μ) :
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in s, g x ∂μ := by
  rw [lintegral_min_const_eq_add_of_ae hs hfc hcf] at h
  exact (ENNReal.add_le_add_iff_right hc).1 (h.trans (lintegral_min_const_le_add g c s))

/-- The integral of the truncation `min f c` of a measurable `f` is the integral of `f` on
`{f ≤ c}`, plus `c` times the measure of `{c < f}`. -/
lemma lintegral_min_const_eq_add {f : α → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    ∫⁻ x, min (f x) c ∂μ = ∫⁻ x in {x | f x ≤ c}, f x ∂μ + c * μ {x | c < f x} := by
  have hc : {x | f x ≤ c}ᶜ = {x | c < f x} := by
    ext x
    simp
  rw [← hc]
  exact lintegral_min_const_eq_add_of_ae (measurableSet_le hf measurable_const).nullMeasurableSet
    (ae_of_all _ fun x hx ↦ hx) (ae_of_all _ fun x hx ↦ (not_le.1 hx).le)

/-- Let `g + u = f + v` almost everywhere, where `u` is almost everywhere measurable and the
integral of `v` is larger than that of `u`. If the level `c` is almost everywhere at least `f + v`
where `v ≠ 0`, and the integral of `min f c` is finite, then it is smaller than the integral of
`min g c`. -/
lemma lintegral_min_const_lt_of_add_eq {f g u v : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hfg : ∀ᵐ x ∂μ, g x + u x = f x + v x) {c : ℝ≥0∞}
    (hf : ∫⁻ x, min (f x) c ∂μ ≠ ∞) (hc : ∀ᵐ x ∂μ, v x ≠ 0 → f x + v x ≤ c)
    (huv : ∫⁻ x, u x ∂μ < ∫⁻ x, v x ∂μ) :
    ∫⁻ x, min (f x) c ∂μ < ∫⁻ x, min (g x) c ∂μ := by
  have h1 : ∀ᵐ x ∂μ, min (f x) c + v x ≤ min (g x) c + u x := by
    filter_upwards [hfg, hc] with x hfgx hcx
    rw [min_add, min_add, hfgx]
    refine le_min (min_le_left _ _) ?_
    rcases eq_or_ne (v x) 0 with h0 | h0
    · rw [h0, add_zero, add_zero]
      exact (min_le_right _ _).trans le_self_add
    · exact (min_le_left _ _).trans ((hcx h0).trans le_self_add)
  have h2 := (le_lintegral_add _ _).trans (lintegral_mono_ae h1)
  rw [lintegral_add_right' _ hu] at h2
  by_contra! h3
  exact huv.not_ge ((ENNReal.add_le_add_iff_left hf).1 (h2.trans (add_le_add_left h3 _)))

section Mixture

variable {ν : Measure α} {a b : ℝ} {g : α → ℝ≥0∞}

/-- Against the mixture `ofReal a • μ + ofReal b • ν` of two measures, a function with finite
integrals against `μ` and `ν` has finite integral. -/
lemma lintegral_ofReal_smul_add_smul_ne_top (hμ : ∫⁻ x, g x ∂μ ≠ ∞) (hν : ∫⁻ x, g x ∂ν ≠ ∞) :
    ∫⁻ x, g x ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) ≠ ∞ := by
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν⟩

/-- Against the mixture `ofReal a • μ + ofReal b • ν` of two measures, for `a, b ≥ 0`, the real
value of the integral of a function with finite integrals against `μ` and `ν` is the mixture
`a * (∫⁻ g ∂μ).toReal + b * (∫⁻ g ∂ν).toReal`. -/
lemma toReal_lintegral_ofReal_smul_add_smul (ha : 0 ≤ a) (hb : 0 ≤ b) (hμ : ∫⁻ x, g x ∂μ ≠ ∞)
    (hν : ∫⁻ x, g x ∂ν ≠ ∞) :
    (∫⁻ x, g x ∂(ENNReal.ofReal a • μ + ENNReal.ofReal b • ν)).toReal =
      a * (∫⁻ x, g x ∂μ).toReal + b * (∫⁻ x, g x ∂ν).toReal := by
  simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end Mixture

/-- If `f ≤ g + C` almost everywhere with `C` finite and `f` has an infinite integral against a
finite measure, so does `g`. -/
lemma lintegral_eq_top_of_le_add [IsFiniteMeasure μ] {f g : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hfg : ∀ᵐ x ∂μ, f x ≤ g x + C) (hf : ∫⁻ x, f x ∂μ = ∞) :
    ∫⁻ x, g x ∂μ = ∞ := by
  have h := (lintegral_mono_ae hfg).trans_eq (lintegral_add_right g measurable_const)
  rw [hf, lintegral_const, top_le_iff, ENNReal.add_eq_top] at h
  exact h.resolve_right (ENNReal.mul_ne_top hC (measure_ne_top _ _))

/-- **Fatou's lemma**, as a bound. If the functions `f i` converge almost everywhere to `g` along a
countably generated filter and their integrals are eventually at most `c`, then the integral of
`g` is at most `c`. -/
theorem lintegral_le_of_tendsto_of_eventually_le {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {f : ι → α → ℝ≥0∞} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ)
    (hfg : ∀ᵐ a ∂μ, Tendsto (fun i ↦ f i a) l (𝓝 (g a)))
    (hc : ∀ᶠ i in l, ∫⁻ a, f i a ∂μ ≤ c) : ∫⁻ a, g a ∂μ ≤ c :=
  calc ∫⁻ a, g a ∂μ = ∫⁻ a, liminf (fun i ↦ f i a) l ∂μ :=
        lintegral_congr_ae (hfg.mono fun _ h ↦ h.liminf_eq.symm)
    _ ≤ liminf (fun i ↦ ∫⁻ a, f i a ∂μ) l := lintegral_liminf_le' hf
    _ ≤ c := liminf_le_of_frequently_le' hc.frequently

/-- **Fatou's lemma** as lower semicontinuity: on a first-countable space of parameters, if every
`f p` is almost everywhere measurable and `p ↦ f p a` is lower semicontinuous for every `a`, then
`p ↦ ∫⁻ a, f p a ∂μ` is lower semicontinuous. -/
theorem lowerSemicontinuous_lintegral {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {f : P → α → ℝ≥0∞} (hf : ∀ p, AEMeasurable (f p) μ)
    (hfa : ∀ a, LowerSemicontinuous fun p ↦ f p a) :
    LowerSemicontinuous fun p ↦ ∫⁻ a, f p a ∂μ := by
  refine lowerSemicontinuous_iff_le_liminf.2 fun p ↦ ?_
  calc ∫⁻ a, f p a ∂μ ≤ ∫⁻ a, liminf (fun q ↦ f q a) (𝓝 p) ∂μ :=
        lintegral_mono fun a ↦ lowerSemicontinuous_iff_le_liminf.1 (hfa a) p
    _ ≤ liminf (fun q ↦ ∫⁻ a, f q a ∂μ) (𝓝 p) := lintegral_liminf_le' hf

section Setwise

variable {ι : Type*} {l : Filter ι} {μs : ι → Measure α}

/-- The integral of a simple function with finite values is continuous for the setwise convergence
of measures. -/
theorem SimpleFunc.tendsto_lintegral_of_tendsto_measure (f : SimpleFunc α ℝ≥0∞)
    (hf : ∀ y ∈ f.range, y ≠ ∞)
    (h : ∀ s, MeasurableSet s → Tendsto (fun i ↦ μs i s) l (𝓝 (μ s))) :
    Tendsto (fun i ↦ f.lintegral (μs i)) l (𝓝 (f.lintegral μ)) := by
  unfold SimpleFunc.lintegral
  exact tendsto_finsetSum _ fun y hy ↦
    ENNReal.Tendsto.const_mul (h _ (f.measurableSet_preimage _)) (.inr (hf y hy))

end Setwise

/-! ### The integrals of `min (f / c) 1` and `min f c` as functions of the level `c` -/

section MinDiv

variable {f : α → ℝ≥0∞}

/-- For a level `c ≠ 0`, finite or not, the integral of `min f c` divided by `c` is that of
`min (f / c) 1`. -/
theorem lintegral_min_const_div (f : α → ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    (∫⁻ x, min (f x) c ∂μ) / c = ∫⁻ x, min (f x / c) 1 ∂μ := by
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  rw [← lintegral_div_const _ hc0]
  have hmono : Monotone fun a : ℝ≥0∞ ↦ a / c := fun _ _ h ↦ ENNReal.div_le_div_right h c
  exact lintegral_congr fun x ↦ by rw [hmono.map_min, ENNReal.div_self hc0 hc]

/-- For an almost everywhere measurable `f`, the integral of `min (f / c) 1` at the level `c = 0` is
the measure of the set where `f` is not `0`. -/
theorem lintegral_min_div_zero (hf : AEMeasurable f μ) :
    ∫⁻ x, min (f x / 0) 1 ∂μ = μ {x | f x ≠ 0} := by
  have h (x : α) : min (f x / 0) 1 = {x | f x ≠ 0}.indicator 1 x := by
    by_cases hx : f x = 0 <;> simp [hx, ENNReal.div_zero]
  simp_rw [h]
  exact lintegral_indicator_one₀ (hf.nullMeasurableSet_preimage (measurableSet_singleton 0).compl)

/-- For an almost everywhere measurable `f`, the integral of `min (f / c) 1` is a lower
semicontinuous function of the level `c`. -/
theorem lowerSemicontinuous_lintegral_min_div (hf : AEMeasurable f μ) :
    LowerSemicontinuous fun c ↦ ∫⁻ x, min (f x / c) 1 ∂μ :=
  lowerSemicontinuous_lintegral (fun c ↦ (hf.div_const c).min aemeasurable_const)
    fun x ↦ (ENNReal.lowerSemicontinuous_const_div (f x)).inf lowerSemicontinuous_const

/-- For a finite measure and an almost everywhere measurable `f`, the integral of `min f c` is a
continuous function of the level `c ∈ [0, ∞]`. -/
theorem continuous_lintegral_min_const [IsFiniteMeasure μ] (hf : AEMeasurable f μ) :
    Continuous fun c ↦ ∫⁻ x, min (f x) c ∂μ := by
  refine continuous_iff_continuousAt.2 fun c ↦ ?_
  rcases eq_or_ne c ∞ with rfl | hc
  · have hlsc : LowerSemicontinuous fun c ↦ ∫⁻ x, min (f x) c ∂μ :=
      lowerSemicontinuous_lintegral (fun c ↦ hf.min aemeasurable_const)
        fun x ↦ (continuous_const.min continuous_id).lowerSemicontinuous
    exact tendsto_of_le_liminf_of_limsup_le (lowerSemicontinuous_iff_le_liminf.1 hlsc ∞)
      (limsup_le_of_le (by isBoundedDefault)
        (.of_forall fun c ↦ lintegral_mono fun x ↦ min_le_min_left _ le_top))
  · refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ c + 1)
      (.of_forall fun _ ↦ hf.min aemeasurable_const) ?_ ?_
      (ae_of_all _ fun x ↦ tendsto_const_nhds.min tendsto_id)
    · filter_upwards [eventually_le_nhds (ENNReal.lt_add_right hc one_ne_zero)] with d hd
      exact ae_of_all _ fun x ↦ (min_le_right _ _).trans hd
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)

end MinDiv

end MeasureTheory
