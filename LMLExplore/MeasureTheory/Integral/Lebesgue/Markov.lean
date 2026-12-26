/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Markov's inequality, convergence in probability, negative powers and nonincreasing functions

If each event of a finite family has probability at most `η`, then by Markov's inequality for the
number of events that occur (`MeasureTheory.measure_lt_card_filter_le` of Tau Ceti), at least `m`
of them occur with probability at most `#S * η / m`. In the same way, a count `U` whose integral,
scaled by `d > 0`, is at most `C` reaches `K` with probability at most `C / (d K)`. A function
nonincreasing on `[a, b]` is at least `f u` on `[a, u]`, so `(u - a) f u` is at most its integral
over `[a, b]`. If the mean of `‖f i‖` tends to `0` along a filter, the functions `f i` converge to
`0` in probability, also when they are defined on different spaces. This convergence in probability
to a constant, on spaces that change along the filter, holds for a vector when it holds for each of
its coordinates, and it is preserved by maps that converge at the constant. A function whose
negative power `f ^ p`, `p < 0`, has a finite integral is almost everywhere finite in that power,
hence almost everywhere nonzero.

## Main statements

* `MeasureTheory.measure_le_card_filter_le`: if each of the events `E b`, `b ∈ S`, has probability
  at most `η` and `#S ≤ m c` with `m ≠ 0`, then at least `m` of these events occur with probability
  at most `c η`.
* `MeasureTheory.measure_natCast_le_le_of_mul_lintegral_le`: if `d ∫⁻ U ≤ C` and `C ≤ d K ε`
  with `0 < d`, then `U` is at least `K` with probability at most `ε`.
* `MeasureTheory.tendsto_measure_le_norm_of_tendsto_lintegral_enorm`: convergence in mean to `0`
  implies convergence in probability to `0`, for functions on spaces that change along a filter.
* `MeasureTheory.tendsto_measure_le_dist_pi`: on such spaces, vectors with finitely many coordinates
  converge in probability to a constant if each coordinate does.
* `MeasureTheory.tendsto_measure_le_dist_comp`: on such spaces, if `X i` converges in probability to
  a constant `x` and `g i z → y` as `i` tends to the filter and `z → x`, then `g i (X i)` converges
  in probability to `y`.
* `MeasureTheory.ae_ne_zero_of_lintegral_rpow_ne_top`: for `p < 0`, a function `f` with
  `∫⁻ f ^ p < ∞` is almost everywhere nonzero.
* `AntitoneOn.ofReal_sub_mul_le_setLIntegral_Icc`: a function nonincreasing on `[a, b]` satisfies
  `(u - a) f u ≤ ∫⁻_{[a, b]} f` for `u ∈ [a, b]`, so that `f u` is at most `∫⁻_{[0, 1]} f / u` on
  `[0, 1]`.
-/

public section

open Filter Finset
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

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

/-- **Convergence in probability to a constant, coordinate by coordinate**, for vectors `X i` with
finitely many coordinates, defined on spaces that may depend on `i`: if the measure of
`{δ ≤ dist (X i ω k) (x k)}` tends to `0` for every coordinate `k` and every `δ > 0`, the measure of
`{δ ≤ dist (X i ω) x}` tends to `0` for every `δ > 0`. -/
lemma tendsto_measure_le_dist_pi {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ k, PseudoMetricSpace (E k)] {l : Filter ι} {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)}
    {μ : ∀ i, Measure (α i)} {X : ∀ i, α i → ∀ k, E k} {x : ∀ k, E k}
    (hX : ∀ k, ∀ δ > 0, Tendsto (fun i ↦ μ i {ω | δ ≤ dist (X i ω k) (x k)}) l (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun i ↦ μ i {ω | δ ≤ dist (X i ω) x}) l (𝓝 0) := by
  have hsum : Tendsto (fun i ↦ ∑ k, μ i {ω | δ ≤ dist (X i ω k) (x k)}) l (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun k _ ↦ hX k δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le univ _)
  by_contra hcon
  simp only [mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
    not_le] at hcon
  exact absurd ((dist_pi_lt_iff hδ).2 hcon) (not_lt.2 hω)

/-- **The continuous mapping theorem for convergence in probability to a constant**, for `X i`
defined on spaces that may depend on `i`, and maps `g i` that may depend on `i` too: if the measure
of `{δ ≤ dist (X i ω) x}` tends to `0` for every `δ > 0`, and `g i z` tends to `y` as `i` tends to
the filter and `z` tends to `x`, the measure of `{δ ≤ dist (g i (X i ω)) y}` tends to `0` for every
`δ > 0`. For one map `g`, continuous at `x`, the limit is `y = g x`. -/
lemma tendsto_measure_le_dist_comp {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {l : Filter ι} {α : ι → Type*} {mα : ∀ i, MeasurableSpace (α i)} {μ : ∀ i, Measure (α i)}
    {X : ∀ i, α i → E} {x : E}
    (hX : ∀ δ > 0, Tendsto (fun i ↦ μ i {ω | δ ≤ dist (X i ω) x}) l (𝓝 0)) {g : ι → E → F} {y : F}
    (hg : Tendsto (fun p : ι × E ↦ g p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 y)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ μ i {ω | δ ≤ dist (g i (X i ω)) y}) l (𝓝 0) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 hg δ hδ)
  obtain ⟨η, hη, hηq⟩ := Metric.eventually_nhds_iff.1 hq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hX η hη)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hp] with i hi
  refine measure_mono fun ω hω ↦ ?_
  by_contra hcon
  exact absurd (hpq hi (hηq (not_le.1 hcon))) (not_lt.2 hω)

/-- For `p < 0`, a function `f` whose power `f ^ p` has a finite integral is almost everywhere
nonzero. -/
lemma ae_ne_zero_of_lintegral_rpow_ne_top {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {p : ℝ}
    (hp : p < 0) (h : ∫⁻ ω, f ω ^ p ∂P ≠ ∞) : ∀ᵐ ω ∂P, f ω ≠ 0 := by
  filter_upwards [ae_lt_top' (hf.pow_const p) h] with ω hω hf0
  simp [hf0, ENNReal.zero_rpow_of_neg hp] at hω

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
