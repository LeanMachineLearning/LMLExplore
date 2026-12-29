/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.NoiseLag
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Probability.Martingale.Basic
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Analysis.SpecialFunctions.Pow.Asymptotics
import LMLExplore.Probability.Martingale.Drift.Basic
import LMLExplore.Probability.Process.Visits

/-!
# Expected passage time with a lag

Let `M` be a process with values in a seminormed group whose increments have Bernstein tails given
the past (`LMLExplore.HasBernsteinIncrements`), let `X` be a real submartingale whose increments are
at most a multiple of those of `M`, for instance a linear form of a martingale `M`, and let `D > 0`.
The expected number of times at which `D t + X t` is below a level `y ≥ 0` is at most `y / D` plus a
constant (`LMLExplore.HasBernsteinIncrements.tsum_measure_lt_le`). This file proves that this
remains true, with another constant, when the level is perturbed by random terms that depend on the
time:

* the lag of `M`, `max_{u ≤ t} (C ‖M t - M u‖ - s (t - u))` (`LMLExplore.noiseLag`), of the size of
  the last large jumps of `M`;
* an adapted process whose maximum has a finite mean;
* the terms `‖M t - M 0‖ ^ 2 / t` and `log⁺ (t / y)`, whose maximum over all times is infinite in
  general, but whose maximum over the times of the order of `y / D` has a bounded mean.

The constants are uniform over the processes and the measures, for `D` in a given interval
`[d₁, d₂]` with `d₁ > 0`: they do not depend on the level.

In the analysis of an algorithm that stops when a statistic reaches `y = log (1 / δ)`, the statistic
is a process `D t + X t` up to error terms of the forms above: the lag bounds the difference between
the numbers of samples of the arms and their targets, the square is the second-order term of an
expansion in the means of the observations, and the logarithm is the excess of the threshold of the
test over `log (1 / δ)`. The expected stopping time is then at most `log (1 / δ) / D` plus a
constant.

**Method.** At a time `t` at which `D t + X t < y + lag t + Q t`, the process is below `y`, or above
`y` by less than `2 lag t`, or above `y` by less than `2 Q t`. The first times are those of
`LMLExplore.HasBernsteinIncrements.tsum_measure_lt_le`. In the two other cases, `D t + X t` is in an
interval above `y`, and the expected number of visits of the process to each interval is bounded:
see `LMLExplore.HasBernsteinIncrements.tsum_measure_le_and_lt_add_noiseLag_le` and
`MeasureTheory.Adapted.tsum_measure_le_and_lt_add_mul_le`. For the terms `‖M t - M 0‖ ^ 2 / t` and
`log⁺ (t / y)`, the times that are not of the order of `y / D` are treated apart.

## Main statements

* `LMLExplore.exists_tsum_measure_lt_add_noiseLag_add_le`: the expected number of times `t` at which
  `D t + X t` is below `y` plus the lag plus `Q t`, for an adapted process `Q`, is at most
  `E[(y - X 0)⁺] / D + K (μ univ + ∑' k, μ {∃ t, k < Q t})`.
* `LMLExplore.exists_tsum_measure_le_of_drift`: for `X 0 = 0` and `y ≥ 1`, if an event `T t` implies
  an event `B t`, or `2 D t < y`, or that `D t + X t` is below `y` plus a multiple of
  `1 + lag + ‖M t - M 0‖ ^ 2 / t + log⁺ (t / y)`, then
  `∑' t, μ (T t) ≤ ∑' t, μ (B t) + (y / D + K) μ univ`. With `T t` the event that a stopping time is
  larger than `t`, this bounds its mean.

## Implementation notes

The constants are not explicit. They are chosen before the filtration, the measure and the
processes, which is how the statements express their uniformity.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PassageExcess.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, `X` is a martingale, the measure is a
probability measure, and the events `B t` have probabilities at most `C exp (-c √t)`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*, Section 5, Lemma 5 and the proof of Theorem 6.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace LMLExplore

variable {Ω V : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup V]

/-- The time below a level `y` perturbed by a lag and by a process `Q` is at most the sum of the
time below `y`, the time above `y` by less than twice the lag, and the time above `y` by less than
twice `Q`. -/
private lemma tsum_measure_lt_add_noiseLag_add_le (μ : Measure Ω) (C s : ℝ) (M : ℕ → Ω → V)
    (S Q : ℕ → Ω → ℝ) (y : ℝ) :
    ∑' t : ℕ, μ {ω | S t ω < y + noiseLag C s M t ω + Q t ω} ≤ ∑' t : ℕ, μ {ω | S t ω < y} +
      ∑' t : ℕ, μ {ω | y ≤ S t ω ∧ S t ω < y + noiseLag (2 * |C|) (2 * s) M t ω} +
      ∑' t : ℕ, μ {ω | y ≤ S t ω ∧ S t ω < y + 2 * Q t ω} := by
  rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun t ↦ le_trans (measure_mono fun ω hω ↦ ?_)
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  have hle : 2 * noiseLag C s M t ω ≤ noiseLag (2 * |C|) (2 * s) M t ω := by
    rw [mul_noiseLag zero_le_two]
    gcongr
    exact le_abs_self C
  rw [mem_ofPred_eq] at hω
  by_cases h1 : S t ω < y
  · exact .inl (.inl h1)
  by_cases h2 : S t ω < y + 2 * Q t ω
  · exact .inr ⟨not_lt.1 h1, h2⟩
  · exact .inl (.inr ⟨not_lt.1 h1, by linarith⟩)

/-- **Expected time below a level perturbed by a lag.** Let `d₁, s, c > 0`. There is a constant `K`
with the following property, for all filtrations, finite measures `μ`, processes, levels `y` and
drifts `D ∈ [d₁, d₂]`. Let `M` be a process with values in a seminormed group, whose increments have
Bernstein tails given the past, with the constants `A` and `c`, and almost everywhere measurable
norms. Let `X` be a real submartingale with `|X t - X u| ≤ Θ ‖M t - M u‖` and `Q` an adapted real
process. Then the expected number of times `t` at which `D t + X t` is below `y` plus the lag of
`M`, for the constants `C` and `s`, plus `Q t`, is at most
`E[(y - X 0)⁺] / D + K (μ univ + ∑' k, μ {∃ t, k < Q t})`, with `E` the integral for `μ`. The last
sum is of the order of the mean of the positive part of the supremum of `Q`. -/
theorem exists_tsum_measure_lt_add_noiseLag_add_le (A Θ C d₂ : ℝ) {c s d₁ : ℝ} (hc : 0 < c)
    (hs : 0 < s) (hd₁ : 0 < d₁) :
    ∃ K : ℝ≥0, ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℕ → Ω → V}
      {X Q : ℕ → Ω → ℝ} {D : ℝ}, HasBernsteinIncrements ℱ M A c μ →
      (∀ u t, AEMeasurable (fun ω ↦ ‖M t ω - M u ω‖) μ) → Submartingale X ℱ μ →
      (∀ u t ω, ‖X t ω - X u ω‖ ≤ Θ * ‖M t ω - M u ω‖) → Adapted ℱ Q → d₁ ≤ D → D ≤ d₂ → ∀ y : ℝ,
      ∑' t : ℕ, μ {ω | D * t + X t ω < y + noiseLag C s M t ω + Q t ω} ≤
        ∫⁻ ω, ENNReal.ofReal ((y - X 0 ω) / D) ∂μ +
          K * (μ univ + ∑' k : ℕ, μ {ω | ∃ t, k < Q t ω}) := by
  set Θ' := |Θ| + 1
  have hΘ' : 0 < Θ' := by positivity
  set c' := c * min Θ'⁻¹ (Θ'⁻¹ ^ 2)
  have hc' : 0 < c' := by positivity
  set η := (Θ' + 2 * |C| * (1 + (|d₂| + 1) / (2 * s)))⁻¹
  have hη : 0 < η := by positivity
  -- the bound of the expected numbers of visits to the intervals of length `L`
  set N : ℝ → ℝ≥0∞ := fun L ↦
    ⌈2 * L / d₁⌉₊ + ENNReal.ofReal A * ENNReal.ofReal (1 + (c' * min d₁ (d₁ ^ 2))⁻¹)
  set K₁ := ENNReal.ofReal (18 * A ^ 2 * (1 + (c' * min d₁ (d₁ ^ 2))⁻¹) ^ 3)
  set K₂ := ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min η (η ^ 2))⁻¹) ^ 2
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ≥0∞) = K₁ + 2 * N 1 * K₂ + N 2 :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨K, fun {ℱ μ} _ {M X Q D} h hM hX hXM hQ hD₁ hD₂ y ↦ ?_⟩
  have hD : 0 < D := hd₁.trans_le hD₁
  have hXa : Adapted ℱ X := hX.stronglyAdapted.adapted
  have hXM' (u t : ℕ) (ω : Ω) : ‖X t ω - X u ω‖ ≤ Θ' * ‖M t ω - M u ω‖ :=
    (hXM u t ω).trans (by gcongr; exact (le_abs_self Θ).trans (le_add_of_nonneg_right zero_le_one))
  have hXB : HasBernsteinIncrements ℱ X A c' μ := h.of_norm_sub_le hc.le hΘ' hXM'
  have hvisit (L z : ℝ) (E : ℕ → Set Ω) (hE : ∀ t, MeasurableSet[ℱ t] (E t)) (hL : 0 ≤ L) :
      ∑' t : ℕ, μ ({ω | D * t + X t ω ∈ Ico z (z + L)} ∩ E t) ≤ N L * μ (⋃ t, E t) := by
    refine (hXB.tsum_measure_mem_Ico_inter_le hXa hc' hD z L hE).trans ?_
    simp only [N]
    gcongr
  have hbelow : ∑' t : ℕ, μ {ω | D * t + X t ω < y} ≤ ∫⁻ ω, ENNReal.ofReal ((y - X 0 ω) / D) ∂μ +
      K₁ * μ univ := by
    refine (hXB.tsum_measure_lt_le hX hc' hD y).trans ?_
    simp only [K₁]
    gcongr
  have hlag := h.tsum_measure_le_and_lt_add_noiseLag_le (S := fun t ω ↦ D * t + X t ω)
    (N := N 1 * μ univ) (C := 2 * |C|) (s := 2 * s) (a := |d₂|) (Θ := Θ') hc hM
    (fun t ↦ (hXa t).const_add _)
    (fun z ↦ by simpa [iUnion_const] using hvisit 1 z _ (fun _ ↦ MeasurableSet.univ) zero_le_one)
    (abs_nonneg d₂) (fun u n ω ↦ ?_) (by positivity) hη (inv_mul_cancel₀ (by positivity)).le y
  · have hpert := hQ.tsum_measure_le_and_lt_add_mul_le two_pos
      (fun z E hE ↦ hvisit 2 z E hE zero_le_two) y
    generalize ∑' k : ℕ, μ {ω | ∃ t, k < Q t ω} = R at hpert ⊢
    generalize ∫⁻ ω, ENNReal.ofReal ((y - X 0 ω) / D) ∂μ = I at hbelow ⊢
    calc ∑' t : ℕ, μ {ω | D * t + X t ω < y + noiseLag C s M t ω + Q t ω}
    _ ≤ I + K₁ * μ univ + 2 * (N 1 * μ univ) * K₂ + N 2 * R :=
      (tsum_measure_lt_add_noiseLag_add_le μ C s M (fun t ω ↦ D * t + X t ω) Q y).trans
        (add_le_add (add_le_add hbelow hlag) hpert)
    _ ≤ I + K₁ * (μ univ + R) + 2 * (N 1 * (μ univ + R)) * K₂ + N 2 * (μ univ + R) := by
      gcongr
      exacts [le_self_add, le_self_add, le_add_self]
    _ = _ := by rw [hK]; ring
  · rw [show D * (u + n : ℕ) + X (u + n) ω - (D * u + X u ω) = D * n + (X (u + n) ω - X u ω) by
      push_cast; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hXM' u (u + n) ω))
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact hD₂.trans (le_abs_self d₂)

/-! ### Perturbations by the normalized square of the noise and by a logarithm -/

open Real in
/-- For `δ, κ > 0`, the expected number of times `t` with
`δ t ≤ κ (1 + ‖M t - M 0‖ ^ 2 / t + log⁺ (t / y))` is bounded, uniformly in `y ≥ 1`. -/
private lemma exists_tsum_measure_mul_le_mul_one_add_le (A : ℝ) {c δ κ : ℝ} (hc : 0 < c)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ K : ℝ≥0, ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {M : ℕ → Ω → V},
      HasBernsteinIncrements ℱ M A c μ → ∀ y ≥ (1 : ℝ),
      ∑' t : ℕ, μ {ω | δ * t ≤ κ * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y))} ≤ K * μ univ := by
  set η := √(δ / (2 * κ))
  have hη : 0 < η := by positivity
  -- after a time `t₀`, the logarithm is negligible
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℕ, ∀ t ≥ t₀, κ * (1 + log t) ≤ δ / 2 * t := by
    have h := ((isLittleO_const_natCast 1).add (isLittleO_log_natCast_sqrt_natCast.trans
      isLittleO_sqrt_natCast_natCast)).const_mul_left κ
    refine eventually_atTop.1 ((h.bound (half_pos hδ)).mono fun t ht ↦ ?_)
    rw [norm_natCast] at ht
    exact (le_abs_self _).trans ht
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ≥0∞) =
      t₀ + ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min η (η ^ 2))⁻¹) :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨K, fun {ℱ μ M} h y hy ↦ ?_⟩
  have hle (t : ℕ) : μ {ω | δ * t ≤ κ * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y))} ≤
      (if t ∈ Finset.range t₀ then μ univ else 0) + μ {ω | η * t ≤ ‖M t ω - M 0 ω‖} := by
    split_ifs with ht
    · exact (measure_mono (subset_univ _)).trans le_self_add
    rw [zero_add]
    refine measure_mono fun ω hω ↦ ?_
    rw [mem_ofPred_eq] at hω ⊢
    rcases t.eq_zero_or_pos with rfl | ht0
    · simp
    have ht0' : (0 : ℝ) < t := Nat.cast_pos.2 ht0
    have hlog : log⁺ (t / y) ≤ log t := by
      rw [← log_of_nat_eq_posLog]
      gcongr
      · exact neg_one_lt_zero.le.trans (by positivity)
      · exact div_le_self ht0'.le hy
    have h1 := ht₀ t (by simpa using ht)
    have h2 : κ * log⁺ (t / y) ≤ κ * log t := by gcongr
    have h3 : δ / 2 * t ≤ κ * ‖M t ω - M 0 ω‖ ^ 2 / t := by
      rw [mul_div_assoc]
      linarith
    rw [le_div_iff₀ ht0'] at h3
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  refine (tsum_le_tsum hle).trans ?_
  rw [tsum_add, hK, add_mul]
  gcongr
  · rw [tsum_eq_sum (s := Finset.range t₀) (by simp +contextual)]
    simp +contextual
  · simpa using h.tsum_measure_inter_mul_le_norm_sub_le hc (u := 0) MeasurableSet.univ hη

open Real in
/-- At a time `t` of the order of the level `y`, if `κ (1 + v ^ 2 / t + log⁺ (t / y))` is larger
than `k` plus a constant, then `v` is at least a multiple of `√(k N)`, for `N` of the order of
`y`. -/
private lemma inv_sqrt_mul_sqrt_le {κ d₁ d₂ D y v k N t : ℝ} (hκ : 0 < κ) (hd₁ : 0 < d₁)
    (hD₁ : d₁ ≤ D) (hD₂ : D ≤ d₂) (hy : 0 < y) (hv : 0 ≤ v) (hk : 0 ≤ k) (ht₁ : y ≤ 2 * (D * t))
    (ht₂ : t ≤ 4 * y / d₁) (hN : N ≤ (4 / d₁ + 1) * y)
    (h : k + κ * (1 + log⁺ (4 / d₁)) < κ * (1 + v ^ 2 / t + log⁺ (t / y))) :
    (√(κ * (2 * d₂ * (4 / d₁ + 1))))⁻¹ * √(k * N) ≤ v := by
  have hD : 0 < D := hd₁.trans_le hD₁
  have hd₂ : 0 < d₂ := hD.trans_le hD₂
  have ht : 0 < t := pos_of_mul_pos_right (by linarith : 0 < D * t) hD.le
  have hlog : log⁺ (t / y) ≤ log⁺ (4 / d₁) := by
    refine posLog_le_posLog (neg_one_lt_zero.le.trans (div_nonneg ht.le hy.le)) ?_
    rwa [div_le_iff₀ hy, div_mul_eq_mul_div]
  have h1 : k * t ≤ κ * v ^ 2 := by
    rw [← le_div_iff₀ ht, mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left hlog hκ.le]
  rw [inv_mul_le_iff₀ (by positivity), ← sqrt_sq hv, ← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  calc k * N
  _ ≤ k * ((4 / d₁ + 1) * (2 * (d₂ * t))) := by
    gcongr
    refine hN.trans ?_
    gcongr
    exact ht₁.trans (by gcongr)
  _ = 2 * d₂ * (4 / d₁ + 1) * (k * t) := by ring
  _ ≤ 2 * d₂ * (4 / d₁ + 1) * (κ * v ^ 2) := by gcongr
  _ = _ := by ring

open Real in
/-- For `κ > 0`, the perturbation `κ (1 + ‖M t - M 0‖ ^ 2 / t + log⁺ (t / y))` is bounded in mean
over the times `t` of the order of `y / D`, uniformly in the level `y ≥ 1`. -/
private lemma exists_tsum_measure_exists_lt_ite_le (A : ℝ) {c d₁ d₂ κ : ℝ} (hc : 0 < c)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hκ : 0 < κ) :
    ∃ K : ℝ≥0, ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} {M : ℕ → Ω → V} {D : ℝ},
      HasBernsteinIncrements ℱ M A c μ → d₁ ≤ D → D ≤ d₂ → ∀ y ≥ (1 : ℝ),
      ∑' k : ℕ, μ {ω | ∃ t : ℕ, (k : ℝ) < if y ≤ 2 * (D * t) ∧ D * t ≤ 4 * y then
        κ * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y)) else 0} ≤ K * μ univ := by
  set k₀ := ⌈κ * (1 + log⁺ (4 / d₁))⌉₊
  set L := κ * (2 * d₂ * (4 / d₁ + 1))
  have hL : 0 < L := by positivity
  set η := (√L)⁻¹
  have hη : 0 < η := by positivity
  have hsum : ∑' k : ℕ, ENNReal.ofReal (exp (-(c * min η (η ^ 2) * √k))) ≠ ∞ := by
    simp_rw [sqrt_eq_rpow]
    exact (summable_exp_neg_mul_rpow (by positivity) one_half_pos).tsum_ofReal_ne_top
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ≥0∞) =
      k₀ + ENNReal.ofReal A * ∑' k : ℕ, ENNReal.ofReal (exp (-(c * min η (η ^ 2) * √k))) :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨K, fun {ℱ μ M D} h hD₁ hD₂ y hy ↦ ?_⟩
  have hD : 0 < D := hd₁.trans_le hD₁
  have hy0 : 0 < y := one_pos.trans_le hy
  set N := ⌈4 * y / d₁⌉₊
  have hN : N ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  have hNy : (N : ℝ) ≤ (4 / d₁ + 1) * y := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * y / d₁)).le
    calc (N : ℝ) ≤ 4 * y / d₁ + 1 := this
      _ ≤ 4 * y / d₁ + y := by gcongr
      _ = _ := by ring
  rw [← Summable.sum_add_tsum_nat_add' (k := k₀) CompleteLattice.summable, hK, add_mul]
  gcongr
  · refine (Finset.sum_le_sum fun k _ ↦ measure_mono (subset_univ _)).trans_eq ?_
    simp
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun k ↦ ?_
  refine (measure_mono fun ω hω ↦ ?_).trans
    (h.measure_inter_exists_mul_sqrt_le_norm_sub_le hc.le (u := 0) hN MeasurableSet.univ hη.le k)
  obtain ⟨t, ht⟩ := hω
  split_ifs at ht with hw
  swap
  · exact absurd ht (Nat.cast_nonneg _).not_gt
  have ht₂ : (t : ℝ) ≤ 4 * y / d₁ := by
    rw [le_div_iff₀' hd₁]
    exact (by gcongr : d₁ * t ≤ D * t).trans hw.2
  refine ⟨mem_univ ω, t, Nat.cast_le.1 (ht₂.trans (Nat.le_ceil _)), ?_⟩
  rw [zero_add]
  refine inv_sqrt_mul_sqrt_le hκ hd₁ hD₁ hD₂ hy0 (norm_nonneg _) k.cast_nonneg hw.1 ht₂ hNy
    (lt_of_le_of_lt ?_ ht)
  rw [Nat.cast_add]
  gcongr
  exact Nat.le_ceil _

open Real in
/-- The cases of the proof of `exists_tsum_measure_le_of_drift`, at a time `t`: `x` is the position
of the noise, `v` the norm of the vector noise, `l` the lag, `q` the rest of the perturbation. -/
private lemma early_or_late_or_lt {D d₁ Θ y t x v l q : ℝ} (hD : d₁ ≤ D) (hΘ : 0 < Θ) (ht : 0 ≤ t)
    (hl : 0 ≤ l) (hx : |x| ≤ Θ * v)
    (h : 2 * (D * t) < y ∨ D * t + x < y + (l + q)) :
    d₁ / Θ * t ≤ v ∨ d₁ / 4 * t ≤ q ∨ D / 2 * t + x < l ∨
      D * t + x < y + l + if y ≤ 2 * (D * t) ∧ D * t ≤ 4 * y then q else 0 := by
  have hDt : d₁ * t ≤ D * t := by gcongr
  rcases lt_or_ge (2 * (D * t)) y with h1 | h1
  · rcases lt_or_ge (D * t + x) y with h2 | h2
    · refine .inr (.inr (.inr ?_))
      split_ifs <;> linarith
    · refine .inl ?_
      rw [div_mul_eq_mul_div, div_le_iff₀' hΘ]
      linarith [le_abs_self x]
  have h2 := h.resolve_left h1.not_gt
  rcases le_or_gt (D * t) (4 * y) with h3 | h3
  · refine .inr (.inr (.inr ?_))
    rw [ite_eq_left ⟨h1, h3⟩]
    linarith
  rcases le_or_gt (d₁ / 4 * t) q with h4 | h4
  · exact .inr (.inl h4)
  · exact .inr (.inr (.inl (by linarith)))

open Real in
/-- The cases of the proof of `exists_tsum_measure_le_of_drift`, along one path. -/
private lemma early_or_late_or_lt_noiseLag {Ω : Type*} {M : ℕ → Ω → V} {X : ℕ → Ω → ℝ}
    {Θ C κ s D d₁ y : ℝ} {t : ℕ} {ω : Ω} (hD : d₁ ≤ D)
    (hXM : ‖X t ω - X 0 ω‖ ≤ Θ * ‖M t ω - M 0 ω‖) (hX0 : X 0 ω = 0)
    (h : 2 * (D * t) < y ∨ D * t + X t ω <
      y + κ * (1 + noiseLag C s M t ω + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y))) :
    d₁ / (|Θ| + 1) * t ≤ ‖M t ω - M 0 ω‖ ∨
      d₁ / 4 * t ≤ (|κ| + 1) * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y)) ∨
      D / 2 * t + X t ω < noiseLag ((|κ| + 1) * C) ((|κ| + 1) * s) M t ω ∨
      D * t + X t ω < y + noiseLag ((|κ| + 1) * C) ((|κ| + 1) * s) M t ω +
        if y ≤ 2 * (D * t) ∧ D * t ≤ 4 * y then
          (|κ| + 1) * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y)) else 0 := by
  have hle (x : ℝ) : x ≤ |x| + 1 := (le_abs_self x).trans (le_add_of_nonneg_right zero_le_one)
  have hl : 0 ≤ noiseLag C s M t ω := noiseLag_nonneg _ _ _ _ _
  have hlog : 0 ≤ log⁺ (t / y) := posLog_nonneg
  refine early_or_late_or_lt hD (by positivity) t.cast_nonneg (noiseLag_nonneg _ _ _ _ _) ?_
    (h.imp_right fun h ↦ h.trans_le ?_)
  · rw [hX0, sub_zero, norm_eq_abs] at hXM
    exact hXM.trans (by gcongr; exact hle Θ)
  · rw [← mul_noiseLag (by positivity), ← mul_add]
    gcongr y + ?_
    calc κ * (1 + noiseLag C s M t ω + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y))
    _ ≤ (|κ| + 1) * (1 + noiseLag C s M t ω + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y)) :=
      mul_le_mul_of_nonneg_right (hle κ) (by positivity)
    _ = _ := by ring

open Real in
/-- The perturbation `κ (1 + ‖M t - M 0‖ ^ 2 / t + log⁺ (t / y))`, restricted to a set of times, is
adapted if `M` is. -/
private lemma adapted_ite_mul_one_add {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → V}
    (hM : StronglyAdapted ℱ M) (κ y : ℝ) (p : ℕ → Prop) [DecidablePred p] :
    Adapted ℱ fun t ω ↦
      if p t then κ * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y)) else 0 := fun t ↦ by
  have hMt := ((hM t).sub ((hM 0).mono (ℱ.mono t.zero_le))).norm.measurable
  simp only
  split_ifs
  · exact (((hMt.pow_const 2).div_const _).const_add 1 |>.add_const _).const_mul κ
  · exact measurable_const

open Real in
/-- The cover of the proof of `exists_tsum_measure_le_of_drift`, at a time `t`. -/
private lemma measure_le_add_add_add_add {μ : Measure Ω} {M : ℕ → Ω → V} {X : ℕ → Ω → ℝ}
    {Θ C κ s D d₁ y : ℝ} {t : ℕ} {T B : Set Ω} (hD : d₁ ≤ D)
    (hXM : ∀ ω, ‖X t ω - X 0 ω‖ ≤ Θ * ‖M t ω - M 0 ω‖) (hX0 : X 0 =ᵐ[μ] 0)
    (hT : ∀ᵐ ω ∂μ, ω ∈ T → ω ∈ B ∨ 2 * (D * t) < y ∨ D * t + X t ω <
      y + κ * (1 + noiseLag C s M t ω + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y))) :
    μ T ≤ μ B + μ {ω | d₁ / (|Θ| + 1) * t ≤ ‖M t ω - M 0 ω‖} +
      μ {ω | d₁ / 4 * t ≤ (|κ| + 1) * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y))} +
      μ {ω | D / 2 * t + X t ω < noiseLag ((|κ| + 1) * C) ((|κ| + 1) * s) M t ω} +
      μ {ω | D * t + X t ω < y + noiseLag ((|κ| + 1) * C) ((|κ| + 1) * s) M t ω +
        if y ≤ 2 * (D * t) ∧ D * t ≤ 4 * y then
          (|κ| + 1) * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y)) else 0} := by
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add_left
    ((measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _)) _)) _))
  filter_upwards [hT, hX0] with ω hω hω0 hωT
  rcases hω hωT with hB | hω
  · exact .inl (.inl (.inl (.inl hB)))
  rcases early_or_late_or_lt_noiseLag hD (hXM ω) hω0 hω with h | h | h | h
  exacts [.inl (.inl (.inl (.inr h))), .inl (.inl (.inr h)), .inl (.inr h), .inr h]

open Real in
/-- **Expected passage time with a lag** [EVR26, Note 67, proof of Theorem 6]. Let `d₁, s, c > 0`.
There is a constant `K` with the following property, for all filtrations, finite measures `μ`,
processes, levels `y ≥ 1` and drifts `D ∈ [d₁, d₂]`. Let `M` be a strongly adapted process with
values in a seminormed group, whose increments have Bernstein tails given the past, with the
constants `A` and `c`. Let `X` be a real submartingale with `|X t - X u| ≤ Θ ‖M t - M u‖` and
`X 0 = 0` almost everywhere. Let `T t` and `B t` be sets such that, almost everywhere, a point of
`T t` is in `B t`, or `2 D t < y`, or `D t + X t` is less than
`y + κ (1 + lag t + ‖M t - M 0‖ ^ 2 / t + log⁺ (t / y))`, with `lag` the lag of `M` for the
constants `C` and `s`. Then `∑' t, μ (T t) ≤ ∑' t, μ (B t) + (y / D + K) μ univ`.

If `T t` is the event that an algorithm has not stopped after `t` steps, this bounds its expected
stopping time; the sets `B t` are the failures of the description of the algorithm by the drift and
the noise. -/
theorem exists_tsum_measure_le_of_drift (A Θ C d₂ κ : ℝ) {c s d₁ : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hd₁ : 0 < d₁) :
    ∃ K : ℝ≥0, ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℕ → Ω → V}
      {X : ℕ → Ω → ℝ} {D : ℝ}, HasBernsteinIncrements ℱ M A c μ → StronglyAdapted ℱ M →
      Submartingale X ℱ μ → (∀ u t ω, ‖X t ω - X u ω‖ ≤ Θ * ‖M t ω - M u ω‖) → X 0 =ᵐ[μ] 0 →
      d₁ ≤ D → D ≤ d₂ → ∀ y ≥ (1 : ℝ), ∀ T B : ℕ → Set Ω,
      (∀ᵐ ω ∂μ, ∀ t : ℕ, ω ∈ T t → ω ∈ B t ∨ 2 * (D * t) < y ∨ D * t + X t ω <
        y + κ * (1 + noiseLag C s M t ω + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y))) →
      ∑' t, μ (T t) ≤ ∑' t, μ (B t) + (ENNReal.ofReal (y / D) + K) * μ univ := by
  set κ' := |κ| + 1
  have hκ' : 0 < κ' := by positivity
  set η := d₁ / (|Θ| + 1)
  have hη : 0 < η := by positivity
  obtain ⟨K₁, h₁⟩ := exists_tsum_measure_lt_add_noiseLag_add_le (mΩ := mΩ) (V := V) A Θ (κ' * C) d₂
    hc (mul_pos hκ' hs) hd₁
  obtain ⟨K₂, h₂⟩ := exists_tsum_measure_lt_add_noiseLag_add_le (mΩ := mΩ) (V := V) A Θ (κ' * C)
    (d₂ / 2) hc (mul_pos hκ' hs) (half_pos hd₁)
  obtain ⟨K₃, h₃⟩ := exists_tsum_measure_mul_le_mul_one_add_le (mΩ := mΩ) (V := V) A hc
    (by positivity : 0 < d₁ / 4) hκ'
  obtain ⟨K₄, h₄⟩ := exists_tsum_measure_exists_lt_ite_le (mΩ := mΩ) (V := V) A hc hd₁
    (lt_max_of_lt_right one_pos : 0 < max d₂ 1) hκ'
  set K₀ := ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min η (η ^ 2))⁻¹)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, (K : ℝ≥0∞) = K₀ + K₃ + K₂ + K₁ * (1 + K₄) :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨K, fun {ℱ μ} _ {M X D} h hM hX hXM hX0 hD₁ hD₂ y hy T B hT ↦ ?_⟩
  -- the perturbation in the window of the times of the order of the level
  set Q : ℕ → Ω → ℝ := fun t ω ↦ if y ≤ 2 * (D * t) ∧ D * t ≤ 4 * y then
    κ' * (1 + ‖M t ω - M 0 ω‖ ^ 2 / t + log⁺ (t / y)) else 0
  have hQ : Adapted ℱ Q :=
    adapted_ite_mul_one_add hM κ' y fun t ↦ y ≤ 2 * (D * t) ∧ D * t ≤ 4 * y
  have hint (y' D' : ℝ) : ∫⁻ ω, ENNReal.ofReal ((y' - X 0 ω) / D') ∂μ =
      ENNReal.ofReal (y' / D') * μ univ := by
    rw [← lintegral_const]
    exact lintegral_congr_ae (hX0.mono fun ω hω ↦ by simp [hω])
  have hMm (u t : ℕ) : AEMeasurable (fun ω ↦ ‖M t ω - M u ω‖) μ :=
    (((hM t).mono (ℱ.le t)).sub ((hM u).mono (ℱ.le u))).norm.measurable.aemeasurable
  -- the sums of the five terms
  have h₀' := h.tsum_measure_inter_mul_le_norm_sub_le hc (u := 0) MeasurableSet.univ hη
  have h₂' := h₂ h hMm hX hXM (Q := 0) (fun _ ↦ measurable_const)
    (div_le_div_of_nonneg_right hD₁ zero_le_two) (div_le_div_of_nonneg_right hD₂ zero_le_two) 0
  simp only [univ_inter, zero_add] at h₀'
  simp only [hint, Pi.zero_apply, zero_div, ENNReal.ofReal_zero, zero_mul, zero_add,
    (Nat.cast_nonneg _).not_gt, exists_false, ofPred_false, measure_empty, tsum_zero, add_zero]
    at h₂'
  calc ∑' t, μ (T t)
  _ ≤ ∑' t, μ (B t) + K₀ * μ univ + K₃ * μ univ + K₂ * μ univ +
      (ENNReal.ofReal (y / D) * μ univ + K₁ * (μ univ + K₄ * μ univ)) := by
    refine (tsum_le_tsum fun t ↦ measure_le_add_add_add_add hD₁ (hXM 0 t) hX0
      (hT.mono fun ω hω ↦ hω t)).trans ?_
    simp only [tsum_add]
    gcongr
    · exact h₃ h y hy
    · refine (h₁ h hMm hX hXM hQ hD₁ hD₂ y).trans ?_
      rw [hint]
      gcongr
      exact h₄ h hD₁ (hD₂.trans (le_max_left _ _)) y hy
  _ = _ := by rw [hK]; ring

end LMLExplore
