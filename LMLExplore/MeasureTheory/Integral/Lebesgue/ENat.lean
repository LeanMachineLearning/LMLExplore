/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Analysis.SpecificLimits.Normed

/-!
# Lebesgue integral of an `ℕ∞`-valued function

The expectation of a random variable `f` with values in `ℕ∞`, such as a random time, is the sum of
its tail probabilities: `∫⁻ f ∂μ = ∑ n, μ {n < f}` (the discrete layer cake formula). Tau Ceti
proves it for measurable `f` (`MeasureTheory.lintegral_enat_eq_tsum`); here it is extended to
a.e.-measurable `f`. As a consequence, a random time that is at most `T` on an event `E T` for
every `T ≥ T₀` has expectation at most `T₀ + ∑_{T ≥ T₀} μ (E T)ᶜ` under a probability measure.
This is the form in which upper bounds on the expected stopping time of sequential algorithms are
proved: the events `E T` are good events of the first `T` rounds on which the algorithm must have
stopped.

The generating function `∫_{f < ∞} r ^ f ∂μ` of `f`, for `r < 1`, is the sum
`∑ t, (1 - r) r ^ t μ {f ≤ t}` (summation by parts). A random time with `μ {f ≤ t} ≤ t / γ` for
every `t`, such as an alarm time with false-alarm bounds at the scale `γ`, therefore has
`∫_{f < ∞} r ^ f ∂μ ≤ r / ((1 - r) γ)` [Ram26, proof of Proposition 4.7].

## Main statements

* `MeasureTheory.lintegral_toENNReal_eq_tsum_measure_lt`: `∫⁻ f ∂μ = ∑' n, μ {n < f}` for
  a.e.-measurable `f`.
* `MeasureTheory.lintegral_toENNReal_le_add_tsum_measure_compl`: if `f ≤ T` on `E T` for every
  `T ≥ T₀`, then `∫⁻ f ∂μ ≤ T₀ + ∑' T, μ (E (T + T₀))ᶜ`.
* `MeasureTheory.measure_natCast_lt_le_lintegral_toENNReal_div`: Markov's inequality
  `μ {k < f} ≤ (∫⁻ f ∂μ) / (k + 1)`.
* `MeasureTheory.lintegral_toENNReal_eq_top_of_measure_ne_zero`: a function with values in `ℕ∞`
  that is infinite on a set of positive measure has infinite integral.
* `MeasureTheory.mul_measure_univ_le_lintegral_toENNReal`: a lower bound `c * μ {f ≠ ⊤}` on the
  integral of a function with values in `ℕ∞` gives the lower bound `c * μ univ`, and so does a lower
  bound `c * μ {f ≤ f, f < ⊤}`
  (`MeasureTheory.mul_measure_univ_le_lintegral_toENNReal_of_le_self`).
* `MeasureTheory.setLIntegral_pow_toNat_eq_tsum`:
  `∫_{f < ∞} r ^ f ∂μ = ∑ t, (1 - r) r ^ t μ {f ≤ t}` for `r < 1`.
* `MeasureTheory.setLIntegral_pow_toNat_le_div`: if `μ {f ≤ t} ≤ t / γ` for every `t`, then
  `∫_{f < ∞} r ^ f ∂μ ≤ r / ((1 - r) γ)` for `r < 1`.

## Implementation notes

`MeasureTheory.setLIntegral_pow_toNat_eq_tsum` and `MeasureTheory.setLIntegral_pow_toNat_le_div`
are adapted from `Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : Ω → ℕ∞}

/-- **Tail-sum formula** (discrete layer cake formula): the integral of an a.e.-measurable
function with values in `ℕ∞` is the sum of the measures of the sets where it exceeds each natural
number. This extends Tau Ceti's `lintegral_enat_eq_tsum`, which asks for measurable superlevel
sets. -/
lemma lintegral_toENNReal_eq_tsum_measure_lt (hf : AEMeasurable f μ) :
    ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ = ∑' n : ℕ, μ {ω | (n : ℕ∞) < f ω} := by
  rw [lintegral_congr_ae (hf.ae_eq_mk.mono fun ω hω ↦ by rw [hω]),
    lintegral_enat_eq_tsum μ fun n ↦ hf.measurable_mk (.of_discrete (s := Set.Ioi (n : ℕ∞)))]
  exact tsum_congr fun n ↦ measure_congr (hf.ae_eq_mk.preimage (Set.Ioi (n : ℕ∞))).symm

/-- If a function with values in `ℕ∞` is at most `T` on a set `E T` for every `T ≥ T₀`, then its
integral under a probability measure is at most `T₀ + ∑_{T ≥ T₀} μ (E T)ᶜ`. For a random time,
`E T` is an event on which it is at most `T`. -/
lemma lintegral_toENNReal_le_add_tsum_measure_compl [IsZeroOrProbabilityMeasure μ]
    (hf : AEMeasurable f μ) {E : ℕ → Set Ω} {T₀ : ℕ} (hE : ∀ T ≥ T₀, ∀ ω ∈ E T, f ω ≤ T) :
    ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ ≤ T₀ + ∑' T, μ (E (T + T₀))ᶜ := by
  rw [lintegral_toENNReal_eq_tsum_measure_lt hf,
    ← Summable.sum_add_tsum_nat_add' (k := T₀) CompleteLattice.summable]
  gcongr with T
  · -- The first `T₀` tail probabilities are at most `1`.
    calc ∑ n ∈ Finset.range T₀, μ {ω | (n : ℕ∞) < f ω}
    _ ≤ ∑ n ∈ Finset.range T₀, 1 := Finset.sum_le_sum fun _ _ ↦ prob_le_one
    _ = T₀ := by simp
  · -- From `T₀` on, `f` exceeds `T` only outside `E T`.
    exact fun ω hω hωE ↦ (hE (T + T₀) (Nat.le_add_left _ _) ω hωE).not_gt hω

/-- **Markov's inequality for a function with values in `ℕ∞`**: for an a.e.-measurable `f` and a
natural number `k`, `μ {k < f} ≤ (∫⁻ f ∂μ) / (k + 1)`. -/
lemma measure_natCast_lt_le_lintegral_toENNReal_div (hf : AEMeasurable f μ) (k : ℕ) :
    μ {ω | (k : ℕ∞) < f ω} ≤ (∫⁻ ω, (f ω : ℝ≥0∞) ∂μ) / (k + 1) := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (meas_ge_le_lintegral_div ((measurable_of_countable _).comp_aemeasurable hf) (by positivity)
      (by simp))
  rw [Set.mem_ofPred_eq] at hω ⊢
  -- `k < f ω` gives `k + 1 ≤ f ω` in `ℕ∞`
  calc (k : ℝ≥0∞) + 1 = ((k + 1 : ℕ∞) : ℝ≥0∞) := by simp
  _ ≤ f ω := ENat.toENNReal_le.2 (Order.add_one_le_of_lt hω)

/-- An a.e.-measurable function with values in `ℕ∞` that is infinite on a set of positive measure,
such as a random time that is infinite with positive probability, has infinite integral. -/
lemma lintegral_toENNReal_eq_top_of_measure_ne_zero (hf : AEMeasurable f μ)
    (h : μ {ω | f ω = ⊤} ≠ 0) : ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ = ∞ :=
  lintegral_eq_top_of_measure_eq_top_ne_zero ((measurable_of_countable _).comp_aemeasurable hf)
    (by simpa using h)

/-- If `c` times the measure of the set where an a.e.-measurable function with values in `ℕ∞` is
finite is at most its integral, then `c` times the total mass is at most its integral. -/
lemma mul_measure_univ_le_lintegral_toENNReal {c : ℝ≥0∞} (hf : AEMeasurable f μ)
    (h : c * μ {ω | f ω ≠ ⊤} ≤ ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ) : c * μ Set.univ ≤ ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ := by
  by_cases htop : μ {ω | f ω = ⊤} = 0
  · -- `f` is finite almost everywhere, so the set where it is finite has full measure
    have hfull : μ {ω | f ω ≠ ⊤} = μ Set.univ :=
      measure_congr (ae_eq_univ.2 (by simpa [Set.compl_ofPred] using htop))
    rwa [← hfull]
  · -- `f` is infinite on a set of positive measure, so its integral is infinite
    rw [lintegral_toENNReal_eq_top_of_measure_ne_zero hf htop]
    exact le_top

/-- If `c` times the measure of the event `{f ≤ f, f < ⊤}` is at most the integral of an
a.e.-measurable function `f` with values in `ℕ∞`, then `c` times the total mass is at most its
integral. This is the form of a bound `c * μ {f ≤ σ, f < ⊤} ≤ ∫⁻ σ` on a random time `f` at the
horizon `σ = f`. -/
lemma mul_measure_univ_le_lintegral_toENNReal_of_le_self {c : ℝ≥0∞} (hf : AEMeasurable f μ)
    (h : c * μ {ω | f ω ≤ f ω ∧ f ω < ⊤} ≤ ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ) :
    c * μ Set.univ ≤ ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ :=
  mul_measure_univ_le_lintegral_toENNReal hf (by simpa [lt_top_iff_ne_top] using h)

/-- An a.e.-measurable function with values in `ℕ∞` with finite integral, such as a random time
with finite mean, is almost everywhere finite. -/
lemma ae_ne_top_of_lintegral_toENNReal_ne_top (hf : AEMeasurable f μ)
    (h : ∫⁻ ω, (f ω : ℝ≥0∞) ∂μ ≠ ∞) : ∀ᵐ ω ∂μ, f ω ≠ ⊤ := by
  filter_upwards [ae_lt_top' ((measurable_of_countable _).comp_aemeasurable hf) h] with ω hω
  exact ENat.toENNReal_ne_top.1 hω.ne

/-- **Summation by parts** for the generating function of a function `f` with values in `ℕ∞`: for
`r < 1`, `∫_{f < ∞} r ^ f ∂μ = ∑ t, (1 - r) r ^ t μ {f ≤ t}`. -/
lemma setLIntegral_pow_toNat_eq_tsum (hf : AEMeasurable f μ) {r : ℝ≥0∞} (hr : r < 1) :
    ∫⁻ ω in {ω | f ω ≠ ⊤}, r ^ (f ω).toNat ∂μ = ∑' t : ℕ, (1 - r) * r ^ t * μ {ω | f ω ≤ t} := by
  have hs : NullMeasurableSet {ω | f ω ≠ ⊤} μ :=
    hf.nullMeasurableSet_preimage (.of_discrete (s := {t : ℕ∞ | t ≠ ⊤}))
  have hle (t : ℕ) : NullMeasurableSet {ω | f ω ≤ t} μ :=
    hf.nullMeasurableSet_preimage (.of_discrete (s := Set.Iic (t : ℕ∞)))
  -- `r ^ s = ∑_{t ≥ s} (1 - r) r ^ t` for every finite value `s` of `f`
  have hpt (ω : Ω) : {ω | f ω ≠ ⊤}.indicator (fun ω ↦ r ^ (f ω).toNat) ω =
      ∑' t : ℕ, {ω | f ω ≤ t}.indicator (fun _ ↦ (1 - r) * r ^ t) ω := by
    cases h : f ω using ENat.recTopCoe with
    | top => simp [h]
    | coe s =>
      rw [Set.indicator_of_mem (by simp [h]), h, ENat.toNat_natCast,
        ← ENNReal.tsum_indicator_Ici_one_sub_mul_pow hr s]
      congr 1 with t
      by_cases hst : s ≤ t <;> simp [h, hst]
  rw [← lintegral_indicator₀ hs]
  simp_rw [hpt]
  rw [lintegral_tsum fun t ↦ aemeasurable_const.indicator₀ (hle t)]
  exact tsum_congr fun t ↦ lintegral_indicator_const₀ (hle t) _

/-- **The generating function of an alarm time** [Ram26, proof of Proposition 4.7]: if
`μ {f ≤ t} ≤ t / γ` for every `t`, then `∫_{f < ∞} r ^ f ∂μ ≤ r / ((1 - r) γ)` for `r < 1`. -/
lemma setLIntegral_pow_toNat_le_div (hf : AEMeasurable f μ) {r : ℝ≥0∞} (hr : r < 1) {γ : ℝ≥0∞}
    (hfγ : ∀ t : ℕ, μ {ω | f ω ≤ t} ≤ t / γ) :
    ∫⁻ ω in {ω | f ω ≠ ⊤}, r ^ (f ω).toNat ∂μ ≤ r / ((1 - r) * γ) := by
  have h0 : 1 - r ≠ 0 := (tsub_pos_of_lt hr).ne'
  have htop : 1 - r ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  rw [setLIntegral_pow_toNat_eq_tsum hf hr]
  calc ∑' t : ℕ, (1 - r) * r ^ t * μ {ω | f ω ≤ t}
  _ ≤ ∑' t : ℕ, (1 - r) * r ^ t * (t / γ) := tsum_le_tsum fun t ↦ by gcongr; exact hfγ t
  _ = (1 - r) * γ⁻¹ * ∑' t : ℕ, (t : ℝ≥0∞) * r ^ t := by
    rw [← ENNReal.tsum_mul_left]
    congr 1 with t
    rw [div_eq_mul_inv]
    ring
  _ = r / ((1 - r) * γ) := by
    rw [ENNReal.tsum_coe_mul_geometric, div_eq_mul_inv, div_eq_mul_inv, ENNReal.inv_pow,
      ENNReal.mul_inv (.inl h0) (.inl htop)]
    calc (1 - r) * γ⁻¹ * (r * ((1 - r)⁻¹ ^ 2))
    _ = ((1 - r) * (1 - r)⁻¹) * (r * ((1 - r)⁻¹ * γ⁻¹)) := by ring
    _ = r * ((1 - r)⁻¹ * γ⁻¹) := by rw [ENNReal.mul_inv_cancel h0 htop, one_mul]

end MeasureTheory
