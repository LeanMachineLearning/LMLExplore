/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.BernsteinIncrements
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.HittingTime
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.Process.Visits

/-!
# Expected time below a level of a process with a positive drift

Let `X` be a real submartingale, for instance a martingale, whose increments have Bernstein tails
given the past, with constants `A` and `c > 0` (`LMLExplore.HasBernsteinIncrements`), and let
`D > 0`. The process `D t + X t` grows at least at the rate `D`. This file bounds the expected
number of times `t` at which it is below a level `y`, under a finite measure `μ`:
`∑' t, μ {D t + X t < y} ≤ E[(y - X 0)⁺] / D + 18 A ² (1 + 1 / (c min D (D ²))) ³ μ univ`.
For a probability measure and `X 0 = 0`, this is `y / D` for `y ≥ 0`, up to a constant that depends
only on `A`, `c` and `D`: not on the level, nor on the law of the process. The mean of the first
time at which `D t + X t` reaches the level has the same bound. For a random walk, such bounds
follow from Wald's identity and from a bound of the overshoot over the level (Lorden's inequality);
the increments here need not be independent.

The bound is uniform, which is what the second-order analysis of sequential tests and of
identification algorithms needs: with `y = log (1 / δ)`, it bounds the mean number of observations
before a log-likelihood ratio with drift `D` reaches the threshold by `log (1 / δ) / D + C`.

**Method.** For any process `S`, the sum of the steps `S (t + 1) - S t` that start below the level
is at most `(y - S 0)⁺` plus the sum over all the times of the excess of `|S (t + 1) - S t|` over
the distance `|S t - y|` to the level: `t ↦ (y - S t)⁺` telescopes, and the excess bounds the error
of the steps that cross the level. In mean, the left-hand side is at least `D` times the expected
number of times below the level. On the right-hand side, a step from a point at distance about `k`
of the level counts only if it is longer than `k`. If the process visits each interval of length one
a bounded expected number of times, the mean of the sum of the excesses is bounded by a series over
the distances `k`, uniformly in the level. No stopping time is used, and the time below the level is
not assumed to have a finite mean.

## Main statements

* `MeasureTheory.Adapted.tsum_lintegral_le_two_mul_mul_tsum`: let `S` be an adapted real process
  that visits each interval `[z, z + 1)` at most `V` times in mean. If the quantities `f t ≥ 0` have
  integrals at most `g k * μ F` on the events `F` of the past of `t` on which `|S t - y| ≥ k`, then
  the sum over all times of their integrals is at most `2 V ∑' k, g k`.
* `MeasureTheory.Submartingale.ofReal_mul_tsum_measure_lt_le`: if `S t - D t` is a submartingale
  under a finite measure, if `S` visits each interval `[z, z + 1)` at most `V` times in mean, and if
  the mean excess of `|S (t + 1) - S t|` over `k` is at most `g k` given the past, then
  `D ∑' t, μ {S t < y} ≤ E[(y - S 0)⁺] + 2 V ∑' k, g k`.
* `LMLExplore.HasBernsteinIncrements.tsum_measure_mem_Ico_inter_le`: for an adapted `X` whose
  increments have Bernstein tails given the past, with `c > 0`, and `D > 0`, the expected number of
  visits of `D t + X t` to an interval of length `L`, counted when adapted events `E t` occur, is at
  most `⌈2 L / D⌉₊ + A (1 + 1 / (c min D (D ²)))` times the measure of `⋃ t, E t`.
* `LMLExplore.HasBernsteinIncrements.tsum_measure_lt_le`: the bound on the expected time below a
  level, for a submartingale `X` and a finite measure.
* `LMLExplore.HasBernsteinIncrements.lintegral_hittingAfter_le`: the same bound for the mean of the
  first time at which `D t + X t ≥ y`, which generalizes the first bound of
  [EVR26, Note 67, Lemma 5].

## Implementation notes

The constant `18` is not optimized.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PassageExcess.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the bound is stated for a martingale
controlled by a vector noise, with a constant that is not explicit and that depends on an upper
bound of the drift.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*, Section 5.
-/

public section

open Set
open scoped ENNReal

/-! ### Processes with bounded expected numbers of visits to the intervals of length one -/

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {S : ℕ → Ω → ℝ} {D : ℝ} {V : ℝ≥0∞} {g : ℕ → ℝ≥0∞}

/-- The intervals of length one that start at `y + k` and at `y - k - 1`, for `k : ℕ`, cover the
real line. -/
private lemma exists_mem_Ico_or_mem_Ico (y s : ℝ) :
    ∃ k : ℕ, s ∈ Ico (y + k) (y + k + 1) ∨ s ∈ Ico (y - k - 1) (y - k - 1 + 1) := by
  rcases le_or_gt y s with hs | hs
  · have h1 := Nat.floor_le (sub_nonneg.2 hs)
    have h2 := Nat.lt_floor_add_one (s - y)
    exact ⟨⌊s - y⌋₊, .inl ⟨by linarith, by linarith⟩⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ceil_pos.2 (sub_pos.2 hs)).ne'
    have h1 := Nat.le_ceil (y - s)
    have h2 := Nat.ceil_lt_add_one (sub_pos.2 hs).le
    rw [hk, Nat.cast_add_one] at h1 h2
    exact ⟨k, .inr ⟨by linarith, by linarith⟩⟩

/-- **Sums of quantities that are small far from a level.** Let `S` be an adapted real process whose
expected number of visits to each interval `[z, z + 1)` is at most `V`. Let `f t ≥ 0` be at most
`h t k` whenever `S t` is at distance at least `k` from a level `y`, for `k : ℕ`, and suppose that
`∫⁻ ω in F, h t k ω ∂μ ≤ g k * μ F` for every event `F` of the past of `t`. Then the sum over all
the times `t` of the integrals of `f t` is at most `2 * V * ∑' k, g k`, uniformly in the level. -/
theorem Adapted.tsum_lintegral_le_two_mul_mul_tsum (hS : Adapted ℱ S)
    (hV : ∀ z, ∑' t, μ {ω | S t ω ∈ Ico z (z + 1)} ≤ V) {y : ℝ} {f : ℕ → Ω → ℝ≥0∞}
    {h : ℕ → ℕ → Ω → ℝ≥0∞} (hf : ∀ t (k : ℕ) ω, k ≤ |S t ω - y| → f t ω ≤ h t k ω)
    (hg : ∀ t k F, MeasurableSet[ℱ t] F → ∫⁻ ω in F, h t k ω ∂μ ≤ g k * μ F) :
    ∑' t, ∫⁻ ω, f t ω ∂μ ≤ 2 * V * ∑' k, g k := by
  -- the two intervals of length one at distance `k` from the level
  set B : ℕ → ℕ → Set Ω := fun k t ↦ {ω | S t ω ∈ Ico (y + k) (y + k + 1)}
  set B' : ℕ → ℕ → Set Ω := fun k t ↦ {ω | S t ω ∈ Ico (y - k - 1) (y - k - 1 + 1)}
  have hB (k t : ℕ) : MeasurableSet[ℱ t] (B k t ∪ B' k t) :=
    (hS t measurableSet_Ico).union (hS t measurableSet_Ico)
  have hcover (t : ℕ) : ⋃ k, (B k t ∪ B' k t) = univ :=
    eq_univ_of_forall fun ω ↦ mem_iUnion.2 (exists_mem_Ico_or_mem_Ico y (S t ω))
  have hdist {k t : ℕ} {ω : Ω} (hω : ω ∈ B k t ∪ B' k t) : (k : ℝ) ≤ |S t ω - y| := by
    rcases hω with hω | hω
    · exact (by linarith [hω.1] : (k : ℝ) ≤ S t ω - y).trans (le_abs_self _)
    · exact (by linarith [hω.2] : (k : ℝ) ≤ -(S t ω - y)).trans (neg_le_abs _)
  have hstep (t : ℕ) : ∫⁻ ω, f t ω ∂μ ≤ ∑' k, g k * (μ (B k t) + μ (B' k t)) := by
    rw [← setLIntegral_univ, ← hcover t]
    refine (lintegral_iUnion_le _ _).trans (tsum_le_tsum fun k ↦ ?_)
    calc ∫⁻ ω in B k t ∪ B' k t, f t ω ∂μ
    _ ≤ ∫⁻ ω in B k t ∪ B' k t, h t k ω ∂μ :=
      setLIntegral_mono' (ℱ.le t _ (hB k t)) fun ω hω ↦ hf t k ω (hdist hω)
    _ ≤ g k * μ (B k t ∪ B' k t) := hg t k _ (hB k t)
    _ ≤ g k * (μ (B k t) + μ (B' k t)) := by gcongr; exact measure_union_le _ _
  calc ∑' t, ∫⁻ ω, f t ω ∂μ
  _ ≤ ∑' t, ∑' k, g k * (μ (B k t) + μ (B' k t)) := tsum_le_tsum hstep
  _ = ∑' k, g k * (∑' t, μ (B k t) + ∑' t, μ (B' k t)) := by
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, tsum_add]
  _ ≤ ∑' k, g k * (V + V) := tsum_le_tsum fun k ↦ by gcongr <;> exact hV _
  _ = 2 * V * ∑' k, g k := by rw [ENNReal.tsum_mul_right, ← two_mul, mul_comm]

/-- One step of a process, before and after which its position below a level `y` is compared: the
step counts only if it starts below `y`, and the error is the amount by which the length of the
step exceeds the distance to the level. -/
private lemma ite_sub_add_max_le (s s' y : ℝ) :
    (if s < y then s' - s else 0) + max (y - s') 0 ≤
      max (y - s) 0 + max (|s' - s| - |s - y|) 0 := by
  have h1 := le_max_left (|s' - s| - |s - y|) 0
  have h2 := le_max_right (|s' - s| - |s - y|) 0
  split_ifs with hs
  · rw [abs_of_neg (sub_neg.2 hs)] at h1 h2 ⊢
    rw [max_eq_left (sub_pos.2 hs).le]
    rcases max_cases (y - s') 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith
    · linarith [le_abs_self (s' - s)]
  · rw [not_lt] at hs
    rw [abs_of_nonneg (sub_nonneg.2 hs)] at h1 h2 ⊢
    rw [max_eq_right (sub_nonpos.2 hs)]
    rcases max_cases (y - s') 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith [neg_le_abs (s' - s)]
    · linarith

/-- One step of the proof of `Submartingale.ofReal_mul_tsum_measure_lt_le`. -/
private lemma ofReal_mul_measure_lt_add_lintegral_le [IsFiniteMeasure μ] (hD : 0 ≤ D)
    (hS : Submartingale (fun t ω ↦ S t ω - D * t) ℱ μ) (hSa : Adapted ℱ S)
    (hSi : ∀ t, Integrable (S t) μ) (y : ℝ) (t : ℕ) :
    ENNReal.ofReal D * μ {ω | S t ω < y} + ∫⁻ ω, ENNReal.ofReal (y - S (t + 1) ω) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (y - S t ω) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (|S (t + 1) ω - S t ω| - |S t ω - y|) ∂μ := by
  have hm (t : ℕ) : Measurable (S t) := (hSa t).mono (ℱ.le t) le_rfl
  have hA : MeasurableSet[ℱ t] {ω | S t ω < y} := hSa t measurableSet_Iio
  have hstep : Integrable (fun ω ↦ S (t + 1) ω - S t ω) μ := (hSi _).sub (hSi t)
  have hpos (t : ℕ) : Integrable (fun ω ↦ max (y - S t ω) 0) μ :=
    ((integrable_const y).sub (hSi t)).pos_part
  have hover : Integrable (fun ω ↦ max (|S (t + 1) ω - S t ω| - |S t ω - y|) 0) μ :=
    (hstep.abs.sub ((hSi t).sub (integrable_const y)).abs).pos_part
  -- the drift, on the event that the process is below the level
  have hdrift : D * μ.real {ω | S t ω < y} ≤ ∫ ω in {ω | S t ω < y}, (S (t + 1) ω - S t ω) ∂μ := by
    have h1 := hS.setIntegral_le t.le_succ hA
    rw [integral_sub (hSi _).integrableOn (integrable_const _).integrableOn,
      integral_sub (hSi _).integrableOn (integrable_const _).integrableOn] at h1
    rw [integral_sub (hSi _).integrableOn (hSi _).integrableOn]
    simp only [setIntegral_const, smul_eq_mul, Nat.succ_eq_add_one, Nat.cast_add_one] at h1
    linarith
  have hreal : D * μ.real {ω | S t ω < y} + ∫ ω, max (y - S (t + 1) ω) 0 ∂μ ≤
      ∫ ω, max (y - S t ω) 0 ∂μ + ∫ ω, max (|S (t + 1) ω - S t ω| - |S t ω - y|) 0 ∂μ := by
    refine (add_le_add_left hdrift _).trans ?_
    rw [← integral_indicator (ℱ.le t _ hA), ← integral_add (hstep.indicator (ℱ.le t _ hA)) (hpos _),
      ← integral_add (hpos t) hover]
    refine integral_mono ((hstep.indicator (ℱ.le t _ hA)).add (hpos _)) ((hpos t).add hover)
      fun ω ↦ ?_
    simpa only [indicator_apply, mem_ofPred_eq] using ite_sub_add_max_le (S t ω) (S (t + 1) ω) y
  -- the integrals of the positive parts are the lower integrals
  have hconv {f : Ω → ℝ} (hf : Integrable (fun ω ↦ max (f ω) 0) μ) :
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ = ENNReal.ofReal (∫ ω, max (f ω) 0 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun _ ↦ le_max_right _ _)]
    simp [ENNReal.ofReal_max]
  have h0 (f : Ω → ℝ) : 0 ≤ ∫ ω, max (f ω) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
  rw [hconv (hpos _), hconv (hpos t), hconv hover, ← ofReal_measureReal, ← ENNReal.ofReal_mul hD,
    ← ENNReal.ofReal_add (by positivity) (h0 _), ← ENNReal.ofReal_add (h0 _) (h0 _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Expected time below a level.** Let `S` be a real process with a drift at least `D` with
respect to `ℱ`: `S t - D t` is a submartingale. Suppose that the expected number of visits of `S` to
each interval `[z, z + 1)` is at most `V`, and that the mean excess of `|S (t + 1) - S t|` over
`k : ℕ` is at most `g k`, given the past of `t`. Then `D` times the expected number of times `t`
with `S t < y` is at most the mean of `(y - S 0)⁺` plus `2 V ∑' k, g k`, which does not depend on
the level `y`. -/
theorem Submartingale.ofReal_mul_tsum_measure_lt_le [IsFiniteMeasure μ]
    (hS : Submartingale (fun t ω ↦ S t ω - D * t) ℱ μ)
    (hV : ∀ z, ∑' t, μ {ω | S t ω ∈ Ico z (z + 1)} ≤ V)
    (hg : ∀ t (k : ℕ) F, MeasurableSet[ℱ t] F →
      ∫⁻ ω in F, ENNReal.ofReal (|S (t + 1) ω - S t ω| - k) ∂μ ≤ g k * μ F) (y : ℝ) :
    ENNReal.ofReal D * ∑' t, μ {ω | S t ω < y} ≤
      ∫⁻ ω, ENNReal.ofReal (y - S 0 ω) ∂μ + 2 * V * ∑' k, g k := by
  rcases lt_or_ge D 0 with hD | hD
  · simp [ENNReal.ofReal_of_nonpos hD.le]
  have hSa : Adapted ℱ S := fun t ↦ by
    simpa using (hS.stronglyAdapted t).measurable.add_const (D * t)
  have hSi (t : ℕ) : Integrable (S t) μ := by
    simpa [Pi.add_def] using (hS.integrable t).add (integrable_const (D * t))
  -- the excess of the steps over the distance to the level has a bounded sum
  have hover := hSa.tsum_lintegral_le_two_mul_mul_tsum hV (y := y)
    (f := fun t ω ↦ ENNReal.ofReal (|S (t + 1) ω - S t ω| - |S t ω - y|))
    (fun t k ω hk ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left hk _)) hg
  -- the sum of the inequalities of the steps
  have hsum (n : ℕ) : ENNReal.ofReal D * ∑ t ∈ Finset.range n, μ {ω | S t ω < y} +
      ∫⁻ ω, ENNReal.ofReal (y - S n ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (y - S 0 ω) ∂μ +
        ∑ t ∈ Finset.range n,
          ∫⁻ ω, ENNReal.ofReal (|S (t + 1) ω - S t ω| - |S t ω - y|) ∂μ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ofReal_mul_measure_lt_add_lintegral_le hD hS hSa hSi y n
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, add_assoc]
      refine (add_le_add_right h1 _).trans ?_
      rw [← add_assoc, ← add_assoc]
      exact add_le_add_left ih _
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  rw [← Finset.mul_sum]
  exact le_self_add.trans ((hsum n).trans (by gcongr; exact (sum_le_tsum _).trans hover))

end MeasureTheory

/-! ### Processes whose increments have Bernstein tails given the past -/

namespace LMLExplore.HasBernsteinIncrements

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → ℝ} {A c D : ℝ}

/-- If `D u + X u ≥ y` on an event `F` of `ℱ u`, and `D n₀ ≥ 2 L`, then the probability given `F`
that `D t + X t < y + L` at the time `t = u + n₀ + j` decreases exponentially with `j`. -/
private lemma measure_inter_lt_le (h : HasBernsteinIncrements ℱ X A c μ) (hc : 0 ≤ c) (hD : 0 ≤ D)
    {L y : ℝ} {u n₀ : ℕ} (hn₀ : 2 * L ≤ D * n₀) {F : Set Ω} (hF : MeasurableSet[ℱ u] F)
    (hFy : ∀ ω ∈ F, y ≤ D * u + X u ω) (j : ℕ) :
    μ (F ∩ {ω | D * (u + (n₀ + j) : ℕ) + X (u + (n₀ + j)) ω < y + L}) ≤
      ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c * min D (D ^ 2) * j))) * μ F := by
  have hn₀' : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
  rw [mul_assoc c]
  -- the noise makes up for the drift: its increment is at least `D (j + n₀ / 2)`
  refine (measure_mono ?_).trans (h.measure_inter_le hc hF (v := D * (j + n₀ / 2)) (n := n₀ + j)
    (by positivity) ?_ ?_)
  · rintro ω ⟨hωF, hω⟩
    refine ⟨hωF, ?_⟩
    have h1 := hFy ω hωF
    rw [mem_ofPred_eq] at hω ⊢
    rw [Real.norm_eq_abs, le_abs]
    push_cast at hω
    right
    linarith
  · rcases (n₀ + j).eq_zero_or_pos with h0 | h0
    · rw [(Nat.add_eq_zero_iff.1 h0).2, Nat.cast_zero, mul_zero]
      positivity
    · rw [le_div_iff₀ (by exact_mod_cast h0)]
      calc min D (D ^ 2) * j * (n₀ + j : ℕ)
      _ ≤ D ^ 2 * j * (n₀ + j : ℕ) := by gcongr; exact min_le_right _ _
      _ ≤ (D * (j + n₀ / 2)) ^ 2 := by push_cast; nlinarith [sq_nonneg (D * n₀)]
  · calc min D (D ^ 2) * j
    _ ≤ D * j := by gcongr; exact min_le_left _ _
    _ ≤ D * (j + n₀ / 2) := by gcongr; linarith

/-- **Visits to an interval of a process with a positive drift.** Let the increments of an adapted
real process `X` have Bernstein tails given the past, with constants `A` and `c > 0`, and let
`D > 0`. For events `E t` adapted to the filtration, the expected number of times `t` such that
`D t + X t` lies in the interval `[y, y + L)` and `E t` occurs is at most
`⌈2 L / D⌉₊ + A (1 + 1 / (c min D (D ^ 2)))` times the measure of the event that some `E t`
occurs. -/
theorem tsum_measure_mem_Ico_inter_le (h : HasBernsteinIncrements ℱ X A c μ) (hX : Adapted ℱ X)
    (hc : 0 < c) (hD : 0 < D) (y L : ℝ) {E : ℕ → Set Ω} (hE : ∀ t, MeasurableSet[ℱ t] (E t)) :
    ∑' t : ℕ, μ ({ω | D * t + X t ω ∈ Ico y (y + L)} ∩ E t) ≤
      (⌈2 * L / D⌉₊ + ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min D (D ^ 2))⁻¹)) *
        μ (⋃ t, E t) := by
  set n₀ := ⌈2 * L / D⌉₊
  have hn₀ : 2 * L ≤ D * n₀ := (div_le_iff₀' hD).1 (Nat.le_ceil _)
  -- the bound of the probability of a visit `m` steps after another one
  set a : ℕ → ℝ≥0∞ := fun m ↦ if m < n₀ then 1 else
    ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(c * min D (D ^ 2) * ((m - n₀ : ℕ) : ℝ))))
  have hsum : ∑' m, a m ≤
      n₀ + ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min D (D ^ 2))⁻¹) := by
    rw [← Summable.sum_add_tsum_nat_add' (k := n₀) CompleteLattice.summable,
      Finset.sum_congr rfl fun m hm ↦ ite_eq_left (Finset.mem_range.1 hm)]
    simp only [a, Nat.add_sub_cancel, (Nat.le_add_left n₀ _).not_gt, ite_false,
      ENNReal.tsum_mul_left]
    gcongr
    · simp
    · exact ENNReal.tsum_ofReal_exp_neg_mul_natCast_le (by positivity)
  refine (tsum_measure_le_tsum_mul_measure_iUnion (ℱ := ℱ) (a := a) (fun t ↦ ?_)
    fun u m F hF hFu ↦ ?_).trans ?_
  · exact ((hX t).const_add (D * t) measurableSet_Ico).inter (hE t)
  · rcases lt_or_ge m n₀ with hm | hm
    · simpa [a, hm] using measure_mono inter_subset_left
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    simp only [a, hm.not_gt, ite_false, Nat.add_sub_cancel_left]
    refine (measure_mono (inter_subset_inter_right F ?_)).trans
      (h.measure_inter_lt_le hc.le hD.le hn₀ hF (fun ω hω ↦ (hFu hω).1.1) j)
    exact fun ω hω ↦ hω.1.2
  · gcongr
    exact inter_subset_right

/-- The mean excess over `k : ℕ` of the steps of the process `t + X t` with drift `1`. -/
private lemma setLIntegral_ofReal_abs_one_add_sub_le (h : HasBernsteinIncrements ℱ X A c μ)
    (hX : Adapted ℱ X) (hc : 0 < c) (t k : ℕ) {F : Set Ω} (hF : MeasurableSet[ℱ t] F) :
    ∫⁻ ω in F, ENNReal.ofReal (|((t + 1 : ℕ) + X (t + 1) ω) - (t + X t ω)| - k) ∂μ ≤
      ((if k = 0 then 1 else 0) + ENNReal.ofReal A * ENNReal.ofReal (1 + c⁻¹) *
        ENNReal.ofReal (Real.exp (-(c * (k - 1 : ℕ))))) * μ F := by
  have hXm (t : ℕ) : Measurable (X t) := (hX t).mono (ℱ.le t) le_rfl
  have hpt (ω : Ω) : ENNReal.ofReal (|((t + 1 : ℕ) + X (t + 1) ω) - (t + X t ω)| - k) ≤
      (if k = 0 then 1 else 0) + ENNReal.ofReal (‖X (t + 1) ω - X t ω‖ - (k - 1 : ℕ)) := by
    have h1 : |((t + 1 : ℕ) + X (t + 1) ω) - (t + X t ω)| ≤ 1 + ‖X (t + 1) ω - X t ω‖ := by
      rw [show ((t + 1 : ℕ) + X (t + 1) ω) - (t + X t ω) = 1 + (X (t + 1) ω - X t ω) by
        push_cast; ring]
      simpa using abs_add_le 1 (X (t + 1) ω - X t ω)
    rcases k with _ | k
    · rw [ite_eq_left rfl, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by simp)]
      exact ENNReal.ofReal_le_ofReal (by simpa using h1)
    · rw [ite_eq_right k.succ_ne_zero, zero_add, Nat.add_sub_cancel]
      exact ENNReal.ofReal_le_ofReal (by rw [Nat.cast_add_one k]; linarith)
  calc ∫⁻ ω in F, ENNReal.ofReal (|((t + 1 : ℕ) + X (t + 1) ω) - (t + X t ω)| - k) ∂μ
  _ ≤ ∫⁻ ω in F, ((if k = 0 then 1 else 0) +
      ENNReal.ofReal (‖X (t + 1) ω - X t ω‖ - (k - 1 : ℕ))) ∂μ := lintegral_mono hpt
  _ ≤ _ := by
    rw [lintegral_add_left measurable_const, setLIntegral_const, add_mul]
    gcongr
    exact h.setLIntegral_ofReal_norm_sub_sub_le hc
      ((hXm (t + 1)).sub (hXm t)).norm.aemeasurable hF (k - 1)

/-- `tsum_measure_lt_le` for a drift equal to `1`. -/
private lemma tsum_measure_natCast_add_lt_le [IsFiniteMeasure μ]
    (h : HasBernsteinIncrements ℱ X A c μ) (hX : Submartingale X ℱ μ) (hc : 0 < c) (y : ℝ) :
    ∑' t : ℕ, μ {ω | t + X t ω < y} ≤ ∫⁻ ω, ENNReal.ofReal (y - X 0 ω) ∂μ +
      ENNReal.ofReal (18 * A ^ 2 * (1 + c⁻¹) ^ 3) * μ univ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have hXa : Adapted ℱ X := fun t ↦ (hX.stronglyAdapted t).measurable
  set a := ENNReal.ofReal A
  set κ := ENNReal.ofReal (1 + c⁻¹)
  have ha : 1 ≤ a := ENNReal.one_le_ofReal.2 h.one_le
  have hκ : 1 ≤ κ := ENNReal.one_le_ofReal.2 (by simpa using hc.le)
  have hV (z : ℝ) : ∑' t : ℕ, μ {ω | t + X t ω ∈ Ico z (z + 1)} ≤ (2 + a * κ) * μ univ := by
    simpa [iUnion_const] using h.tsum_measure_mem_Ico_inter_le hXa hc one_pos z 1
      (fun _ ↦ MeasurableSet.univ)
  have hdrift : Submartingale (fun t ω ↦ (t + X t ω) - 1 * t) ℱ μ := by simpa using hX
  have hmain := hdrift.ofReal_mul_tsum_measure_lt_le (S := fun t ω ↦ t + X t ω) hV
    (fun t k F hF ↦ h.setLIntegral_ofReal_abs_one_add_sub_le hXa hc t k hF) y
  have hsum : ∑' k : ℕ, ((if k = 0 then 1 else 0) +
      a * κ * ENNReal.ofReal (Real.exp (-(c * (k - 1 : ℕ))))) ≤ 1 + a * κ * (1 + κ) := by
    rw [tsum_add, tsum_ite_eq, ENNReal.tsum_mul_left, tsum_eq_zero_add' CompleteLattice.summable]
    gcongr
    · simp
    · simpa using ENNReal.tsum_ofReal_exp_neg_mul_natCast_le hc
  have haκ : 1 ≤ a * κ := one_le_mul ha hκ
  have hconst : ENNReal.ofReal (18 * A ^ 2 * (1 + c⁻¹) ^ 3) = 18 * a ^ 2 * κ ^ 3 := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by simp),
      ENNReal.ofReal_pow (zero_le_one.trans h.one_le), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat]
  calc ∑' t : ℕ, μ {ω | t + X t ω < y}
  _ ≤ ∫⁻ ω, ENNReal.ofReal (y - X 0 ω) ∂μ +
      2 * ((2 + a * κ) * μ univ) * (1 + a * κ * (1 + κ)) := by
    refine (by simpa using hmain : _ ≤ _).trans ?_
    gcongr
  _ ≤ ∫⁻ ω, ENNReal.ofReal (y - X 0 ω) ∂μ +
      2 * ((2 * (a * κ) + a * κ) * μ univ) * (a * κ * κ + a * κ * (κ + κ)) := by
    gcongr
    · exact le_mul_of_one_le_right zero_le haκ
    · exact one_le_mul haκ hκ
  _ = _ := by rw [hconst]; ring

/-- **Expected time below a level of a process with a positive drift.** Let `X` be a real
submartingale under a finite measure `μ`, whose increments have Bernstein tails given the past with
the constants `A` and `c > 0`, and let `D > 0`. Then the expected number of times `t` with
`D t + X t < y` is at most the mean of `((y - X 0) / D)⁺` plus
`18 A ^ 2 (1 + 1 / (c min D (D ^ 2))) ^ 3 μ univ`, which does not depend on the level `y`. For a
probability measure, `X 0 = 0` and `y ≥ 0`, the first term is `y / D`. -/
theorem tsum_measure_lt_le [IsFiniteMeasure μ] (h : HasBernsteinIncrements ℱ X A c μ)
    (hX : Submartingale X ℱ μ) (hc : 0 < c) (hD : 0 < D) (y : ℝ) :
    ∑' t : ℕ, μ {ω | D * t + X t ω < y} ≤ ∫⁻ ω, ENNReal.ofReal ((y - X 0 ω) / D) ∂μ +
      ENNReal.ofReal (18 * A ^ 2 * (1 + (c * min D (D ^ 2))⁻¹) ^ 3) * μ univ := by
  have hnorm : ∀ u t ω, ‖(D⁻¹ • X) t ω - (D⁻¹ • X) u ω‖ ≤ D⁻¹ * ‖X t ω - X u ω‖ := by
    intro u t ω
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hD).le]
    exact le_rfl
  have h1 := (h.of_norm_sub_le hc.le (inv_pos.2 hD) hnorm).tsum_measure_natCast_add_lt_le
    (hX.smul_nonneg (inv_pos.2 hD).le) (by positivity) (y / D)
  simp only [inv_inv, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, ← sub_div] at h1
  have hset (t : ℕ) : {ω | t + X t ω / D < y / D} = {ω | D * t + X t ω < y} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, lt_div_iff₀ hD, add_mul, div_mul_cancel₀ _ hD.ne', mul_comm D]
  simpa only [hset] using h1

/-- **Expected passage time of a process with a positive drift.** Let `X` be a real submartingale
under a finite measure `μ`, whose increments have Bernstein tails given the past with the constants
`A` and `c > 0`, and let `D > 0`. Then the mean of the first time `t` with `y ≤ D t + X t` is at
most the mean of `((y - X 0) / D)⁺` plus `18 A ^ 2 (1 + 1 / (c min D (D ^ 2))) ^ 3 μ univ`, which
does not depend on the level `y`. This generalizes the first bound of [EVR26, Note 67, Lemma 5],
where `X` is a sum of noises of a Gaussian bandit run. -/
theorem lintegral_hittingAfter_le [IsFiniteMeasure μ] (h : HasBernsteinIncrements ℱ X A c μ)
    (hX : Submartingale X ℱ μ) (hc : 0 < c) (hD : 0 < D) (y : ℝ) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (fun t ω ↦ D * t + X t ω) (Ici y) 0 ω) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal ((y - X 0 ω) / D) ∂μ +
        ENNReal.ofReal (18 * A ^ 2 * (1 + (c * min D (D ^ 2))⁻¹) ^ 3) * μ univ := by
  have hm (t : ℕ) : Measurable fun ω ↦ D * t + X t ω :=
    ((hX.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl).const_add _
  rw [lintegral_toENNReal_eq_tsum_measure_lt
    (measurable_hittingAfter hm measurableSet_Ici).aemeasurable]
  refine (tsum_le_tsum fun t ↦ measure_mono fun ω hω ↦ ?_).trans (h.tsum_measure_lt_le hX hc hD y)
  exact not_le.1 (notMem_of_lt_hittingAfter hω t.zero_le)

end LMLExplore.HasBernsteinIncrements
