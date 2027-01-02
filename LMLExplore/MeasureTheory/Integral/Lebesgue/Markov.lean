/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Markov's inequality for counts, negative powers, changing measures and nonincreasing functions

Markov's inequality for the set `{ω | c < f ω}` holds for every level `c`, `0` and `∞` included.
If each event of a finite family has probability at most `η`, then by Markov's inequality for the
number of events that occur (`MeasureTheory.measure_lt_card_filter_le` of Tau Ceti), at least `m` of
them occur with probability at most `#S * η / m`. In the same way, a count `U` whose integral,
scaled by `d > 0`, is at most `C` reaches `K` with probability at most `C / (d K)`. A function
nonincreasing on `[a, b]` is at least `f u` on `[a, u]`, so `(u - a) f u` is at most its integral
over `[a, b]`. A function with values in `[0, 1]` and a large integral is seldom small. If the mean
of `‖f i‖` tends to `0` along a filter, the functions `f i` converge to `0` in probability, also
when they are defined on different spaces. The same holds on one space when the means only stay
bounded, but under measures whose densities tend to `∞` in measure. A function whose negative power
`f ^ p`, `p < 0`, has a finite integral is almost everywhere finite in that power, hence almost
everywhere nonzero.

Markov's inequality for a negative power of `f` bounds the measure of the set where `f` is small.
If `f ≥ 1` almost everywhere under a finite measure, the infimum over `s ≥ 0` of the integrals of
`f ^ (-s)` is the measure of `{f = 1}`.

## Main statements

* `MeasureTheory.meas_gt_le_lintegral_div`: Markov's inequality `P {ω | c < f ω} ≤ (∫⁻ f ∂P) / c`
  for every `c` in `[0, ∞]`.
* `MeasureTheory.measure_le_card_filter_le`: if each of the events `E b`, `b ∈ S`, has probability
  at most `η` and `#S ≤ m c` with `m ≠ 0`, then at least `m` of these events occur with probability
  at most `c η`.
* `MeasureTheory.measure_natCast_le_le_of_mul_lintegral_le`: if `d ∫⁻ U ≤ C` and `C ≤ d K ε`
  with `0 < d`, then `U` is at least `K` with probability at most `ε`.
* `MeasureTheory.lintegral_add_meas_le_le_of_le_one`: if `f ≤ 1` almost everywhere, then
  `∫⁻ f ∂P + P {ω | f ω ≤ t} ≤ (1 + t) * P univ`.
* `MeasureTheory.tendsto_measure_le_norm_of_tendsto_lintegral_enorm`: convergence in mean to `0`
  implies convergence in probability to `0`, for functions on spaces that change along a filter.
* `MeasureTheory.tendsto_measure_le_of_tendsto_measure_rnDeriv_le`: if the densities of measures
  `m i` tend to `∞` in `μ`-measure and the integrals `∫⁻ D i ∂m i` stay bounded, then `D i` tends
  to `0` in `μ`-measure.
* `MeasureTheory.ae_ne_zero_of_lintegral_rpow_ne_top`: for `p < 0`, a function `f` with
  `∫⁻ f ^ p < ∞` is almost everywhere nonzero.
* `MeasureTheory.measure_le_le_rpow_mul_lintegral_rpow_neg`: for `0 < b < ∞` and `s ≥ 0`, the
  measure of `{f ≤ b}` is at most `b ^ s * ∫⁻ f ^ (-s)`.
* `MeasureTheory.iInf_lintegral_rpow_neg_eq_measure_eq_one`: under a finite measure, if `f ≥ 1`
  almost everywhere, the infimum over `s ≥ 0` of the integrals of `f ^ (-s)` is the measure of
  `{f = 1}`.
* `AntitoneOn.ofReal_sub_mul_le_setLIntegral_Icc`: a function nonincreasing on `[a, b]` satisfies
  `(u - a) f u ≤ ∫⁻_{[a, b]} f` for `u ∈ [a, b]`, so that `f u` is at most `∫⁻_{[0, 1]} f / u` on
  `[0, 1]`.
-/

public section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Markov's inequality for a strict superlevel set**: `P {ω | c < f ω} ≤ (∫⁻ f ∂P) / c` for an
almost everywhere measurable `f` and every level `c`, `0` and `∞` included. Mathlib's
`MeasureTheory.meas_ge_le_lintegral_div` is for the larger set `{ω | c ≤ f ω}` and for
`c ∉ {0, ∞}`. -/
lemma meas_gt_le_lintegral_div {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (c : ℝ≥0∞) :
    P {ω | c < f ω} ≤ (∫⁻ ω, f ω ∂P) / c := by
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  rcases eq_or_ne c 0 with rfl | hc0
  · rcases eq_or_ne (∫⁻ ω, f ω ∂P) 0 with h | h
    · -- `f` is almost everywhere `0`
      have h0 := (lintegral_eq_zero_iff' hf).1 h
      simpa [h, pos_iff_ne_zero] using ae_iff.1 h0
    · simp [ENNReal.div_zero h]
  · exact (measure_mono fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).le).trans
      (meas_ge_le_lintegral_div hf hc0 hc)

/-- **Markov's inequality for a number of events.** If each of the events `E b`, `b ∈ S`, has
probability at most `η` and `#S ≤ m c` with `m ≠ 0`, then at least `m` of these events occur with
probability at most `c η`. This is Tau Ceti's `measure_lt_card_filter_le` with threshold `m - 1`
and a common bound on the measures of the events. -/
lemma measure_le_card_filter_le {E : ι → Set Ω} [∀ b, DecidablePred (· ∈ E b)] {S : Finset ι}
    {η : ℝ≥0∞} (h : ∀ b ∈ S, P (E b) ≤ η) {m c : ℕ} (hm : m ≠ 0) (hc : #S ≤ m * c) :
    P {ω | m ≤ #{b ∈ S | ω ∈ E b}} ≤ c * η := by
  have h_sub : {ω | m ≤ #{b ∈ S | ω ∈ E b}} ⊆ {ω | m - 1 < #{b ∈ S | ω ∈ E b}} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    omega
  refine (measure_mono h_sub).trans
    ((measure_lt_card_filter_le S E _).trans (ENNReal.div_le_of_le_mul' ?_))
  calc ∑ b ∈ S, P (E b) ≤ #S • η := sum_le_card_nsmul _ _ _ h
  _ = #S * η := nsmul_eq_mul _ _
  _ ≤ (↑(m - 1) + 1) * c * η := by
    gcongr
    rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
    exact_mod_cast hc
  _ = _ := mul_assoc _ _ _

/-- **Markov's inequality for a count.** If `d ∫⁻ U ≤ C` and `C ≤ d K ε`, with `0 < d` and
`K ≠ 0`, then `U` is at least `K` with probability at most `ε`. -/
lemma measure_natCast_le_le_of_mul_lintegral_le {U : Ω → ℝ≥0∞} (hU : AEMeasurable U P) {d : ℝ}
    (hd : 0 < d) {K : ℕ} (hK : K ≠ 0) {C ε : ℝ≥0}
    (hUC : ENNReal.ofReal d * ∫⁻ ω, U ω ∂P ≤ C) (hC : (C : ℝ) ≤ d * K * ε) :
    P {ω | (K : ℝ≥0∞) ≤ U ω} ≤ ε := by
  set x := ENNReal.ofReal d * K
  have hx0 : x ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 hd).ne' (Nat.cast_ne_zero.2 hK)
  have hxtop : x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  rw [← ENNReal.mul_le_mul_iff_right hx0 hxtop]
  calc x * P {ω | (K : ℝ≥0∞) ≤ U ω}
      = ENNReal.ofReal d * (K * P {ω | (K : ℝ≥0∞) ≤ U ω}) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal d * ∫⁻ ω, U ω ∂P := by
        gcongr
        exact mul_meas_ge_le_lintegral₀ hU _
    _ ≤ C := hUC
    _ = ENNReal.ofReal C := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (d * K * ε) := ENNReal.ofReal_le_ofReal hC
    _ = x * ε := by
        rw [ENNReal.ofReal_mul (mul_nonneg hd.le (Nat.cast_nonneg _)),
          ENNReal.ofReal_mul hd.le, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]

/-- **Markov's inequality for `1 - f`.** If `f ≤ 1` almost everywhere, then
`∫⁻ f ∂P + P {ω | f ω ≤ t} ≤ (1 + t) * P univ` for every level `t`: a function with values in
`[0, 1]` and a large integral is seldom at most `t`. -/
lemma lintegral_add_meas_le_le_of_le_one {f : Ω → ℝ≥0∞} (hf : ∀ᵐ ω ∂P, f ω ≤ 1) (t : ℝ≥0∞) :
    ∫⁻ ω, f ω ∂P + P {ω | f ω ≤ t} ≤ (1 + t) * P Set.univ := by
  have h := lintegral_add_mul_meas_add_le_le_lintegral
    (hf.mono fun ω hω ↦ hω.trans (le_self_add (b := t))) aemeasurable_const 1
  simpa only [one_mul, lintegral_const, add_comm 1 t,
    ENNReal.add_le_add_iff_right ENNReal.one_ne_top] using h

/-- **Convergence in mean implies convergence in probability**, for functions `f i` defined on
spaces that may depend on `i`, such as a triangular array: if `∫⁻ ‖f i‖ₑ` tends to `0`, the measure
of `{δ ≤ ‖f i‖}` tends to `0` for every `δ > 0`. On a single space, this is Mathlib's
`MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm` for the limit `0` and the exponent `1`. -/
lemma tendsto_measure_le_norm_of_tendsto_lintegral_enorm {E : Type*} {l : Filter ι}
    {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)}
    [SeminormedAddCommGroup E]
    {f : ∀ i, α i → E} (hf : ∀ i, AEStronglyMeasurable (f i) (μ i))
    (h : Tendsto (fun i ↦ ∫⁻ x, ‖f i x‖ₑ ∂(μ i)) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ μ i {x | δ ≤ ‖f i x‖}) l (𝓝 0) := by
  have hδ' : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ).ne'
  have h0 := ENNReal.Tendsto.div_const h (.inr hδ')
  rw [ENNReal.zero_div] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun i ↦ ?_
  simpa only [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using
    meas_ge_le_lintegral_div (hf i).eNorm hδ' ENNReal.ofReal_ne_top

/-- **Markov's inequality for measures whose densities tend to `∞`.** Let `m i` be measures whose
densities with respect to `μ` tend to `∞` in `μ`-measure along a filter: the measure of
`{dm i/dμ ≤ M}` tends to `0` for every finite `M`. If the integrals `∫⁻ D i ∂m i` are eventually at
most a finite `C`, then `D i` tends to `0` in `μ`-measure: the measure of `{ε ≤ D i}` tends to `0`
for every `ε ≠ 0`. -/
lemma tendsto_measure_le_of_tendsto_measure_rnDeriv_le {l : Filter ι} {μ : Measure Ω}
    {m : ι → Measure Ω}
    (hm : ∀ M : ℝ≥0, Tendsto (fun i ↦ μ {ω | (m i).rnDeriv μ ω ≤ M}) l (𝓝 0))
    {D : ι → Ω → ℝ≥0∞} (hD : ∀ i, AEMeasurable (D i) μ) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hDC : ∀ᶠ i in l, ∫⁻ ω, D i ω ∂(m i) ≤ C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Tendsto (fun i ↦ μ {ω | ε ≤ D i ω}) l (𝓝 0) := by
  -- it is enough to treat a finite `ε`
  wlog hε_top : ε ≠ ∞ generalizing ε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (this one_ne_zero ENNReal.one_ne_top) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
    simp only [not_not.1 hε_top, top_le_iff, Set.mem_ofPred_eq] at hω
    simp [hω]
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη.ne').ne'
  -- the level `M` of the density at which Markov's inequality gives at most `η / 2`
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ≥0, (M : ℝ≥0∞) ≠ 0 ∧ C ≤ M * (ε * (η / 2)) := by
    refine ⟨(C / (ε * (η / 2))).toNNReal + 1, by simp, ?_⟩
    refine (ENNReal.div_le_iff_le_mul (.inl (mul_ne_zero hε hη2)) (.inr (by simp))).1 ?_
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (ENNReal.div_ne_top hC (mul_ne_zero hε hη2))]
    exact le_self_add
  filter_upwards [hDC, ENNReal.tendsto_nhds_zero.1 (hm M) (η / 2) (pos_iff_ne_zero.2 hη2)]
    with i hi hiM
  have hρ := Measure.measurable_rnDeriv (m i) μ
  have h_markov : μ {ω | M * ε ≤ (m i).rnDeriv μ ω * D i ω} ≤ η / 2 := by
    refine (meas_ge_le_lintegral_div (hρ.aemeasurable.mul (hD i)) (mul_ne_zero hM0 hε)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hε_top)).trans (ENNReal.div_le_of_le_mul' ?_)
    calc ∫⁻ ω, (m i).rnDeriv μ ω * D i ω ∂μ
        = ∫⁻ ω, D i ω ∂(μ.withDensity ((m i).rnDeriv μ)) :=
          (lintegral_withDensity_eq_lintegral_mul₀ hρ.aemeasurable (hD i)).symm
      _ ≤ ∫⁻ ω, D i ω ∂(m i) := lintegral_mono' (Measure.withDensity_rnDeriv_le _ _) le_rfl
      _ ≤ M * ε * (η / 2) := (hi.trans hM).trans_eq (mul_assoc _ _ _).symm
  calc μ {ω | ε ≤ D i ω}
      ≤ μ ({ω | (m i).rnDeriv μ ω ≤ M} ∪ {ω | M * ε ≤ (m i).rnDeriv μ ω * D i ω}) :=
        measure_mono fun ω hω ↦
          (le_total ((m i).rnDeriv μ ω) M).imp_right fun h ↦ mul_le_mul' h hω
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add hiM h_markov)
    _ = η := ENNReal.add_halves η

/-- For `p < 0`, a function `f` whose power `f ^ p` has a finite integral is almost everywhere
nonzero. -/
lemma ae_ne_zero_of_lintegral_rpow_ne_top {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ}
    (hp : p < 0) (h : ∫⁻ ω, f ω ^ p ∂P ≠ ∞) : ∀ᵐ ω ∂P, f ω ≠ 0 := by
  filter_upwards [ae_lt_top' (hf.pow_const p) h] with ω hω hf0
  simp [hf0, ENNReal.zero_rpow_of_neg hp] at hω

/-- **Markov's inequality for a negative power.** For `0 < b < ∞` and `s ≥ 0`, the measure of the
set where `f` is at most `b` is at most `b ^ s * ∫⁻ f ^ (-s)`. -/
lemma measure_le_le_rpow_mul_lintegral_rpow_neg {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {b : ℝ≥0∞}
    (hb0 : b ≠ 0) (hb : b ≠ ∞) {s : ℝ} (hs : 0 ≤ s) :
    P {ω | f ω ≤ b} ≤ b ^ s * ∫⁻ ω, f ω ^ (-s) ∂P := by
  have h0 : b ^ s ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hb0, hb]
  have h := mul_meas_ge_le_lintegral₀ (hf.pow_const (-s)) (b ^ (-s))
  rw [ENNReal.rpow_neg, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff h0 (ENNReal.rpow_ne_top_of_nonneg hs hb), mul_comm] at h
  refine (measure_mono fun ω hω ↦ ?_).trans h
  simp only [Set.mem_ofPred_eq, ENNReal.rpow_neg] at hω ⊢
  gcongr

/-- If `f ≥ 1` almost everywhere under a finite measure `P`, the infimum over `s ≥ 0` of the
integrals of `f ^ (-s)` is `P {f = 1}`. -/
lemma iInf_lintegral_rpow_neg_eq_measure_eq_one [IsFiniteMeasure P] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f P) (h : ∀ᵐ ω ∂P, 1 ≤ f ω) :
    ⨅ s : ℝ≥0, ∫⁻ ω, f ω ^ (-(s : ℝ)) ∂P = P {ω | f ω = 1} := by
  refine le_antisymm ?_ (le_iInf fun s ↦ ?_)
  · -- the integrals along `s = n` tend to `P {f = 1}`, by dominated convergence
    have hpow (n : ℕ) (ω : Ω) : f ω ^ (-((n : ℝ≥0) : ℝ)) = (f ω)⁻¹ ^ n := by
      rw [ENNReal.rpow_neg, NNReal.coe_natCast, ENNReal.rpow_natCast, ENNReal.inv_pow]
    have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, f ω ^ (-((n : ℝ≥0) : ℝ)) ∂P) atTop
        (𝓝 (∫⁻ ω, (f ⁻¹' {1}).indicator 1 ω ∂P)) := by
      simp_rw [hpow]
      refine tendsto_lintegral_of_dominated_convergence' 1 (fun n ↦ hf.inv.pow_const n)
        (fun n ↦ ?_) (by simp) ?_
      · filter_upwards [h] with ω hω using pow_le_one (ENNReal.inv_le_one.2 hω) n
      · filter_upwards [h] with ω hω
        rcases hω.eq_or_lt with h1 | h1
        · simp [← h1]
        · rw [Set.indicator_of_notMem (by simpa using h1.ne')]
          exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 h1)
    rw [lintegral_indicator_one₀ (hf.nullMeasurable (measurableSet_singleton 1))] at hlim
    exact ge_of_tendsto' hlim fun n ↦ iInf_le _ (n : ℝ≥0)
  · calc P {ω | f ω = 1} ≤ P {ω | f ω ≤ 1} := measure_mono fun _ hω ↦ le_of_eq hω
      _ ≤ ∫⁻ ω, f ω ^ (-(s : ℝ)) ∂P := by
        simpa using measure_le_le_rpow_mul_lintegral_rpow_neg hf one_ne_zero ENNReal.one_ne_top
          s.coe_nonneg

end MeasureTheory

namespace AntitoneOn

open MeasureTheory

/-- **Markov's inequality for a nonincreasing function**: a function `f` nonincreasing on `[a, b]`
is at least `f u` on `[a, u]`, so `(u - a) f u ≤ ∫⁻_{[a, b]} f` for `u ∈ [a, b]`. -/
theorem ofReal_sub_mul_le_setLIntegral_Icc {f : ℝ → ℝ≥0∞} {a b u : ℝ}
    (hf : AntitoneOn f (Set.Icc a b)) (hu : u ∈ Set.Icc a b) :
    ENNReal.ofReal (u - a) * f u ≤ ∫⁻ v in Set.Icc a b, f v :=
  calc ENNReal.ofReal (u - a) * f u = ∫⁻ _ in Set.Icc a u, f u := by
        rw [setLIntegral_const, Real.volume_Icc, mul_comm]
    _ ≤ ∫⁻ v in Set.Icc a u, f v :=
        setLIntegral_mono' measurableSet_Icc fun v hv ↦ hf ⟨hv.1, hv.2.trans hu.2⟩ hu hv.2
    _ ≤ ∫⁻ v in Set.Icc a b, f v := lintegral_mono_set (Set.Icc_subset_Icc le_rfl hu.2)

end AntitoneOn
