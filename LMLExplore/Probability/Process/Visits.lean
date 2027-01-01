/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Combinatorics.Enumerative.SuccessorArray
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import Mathlib.Algebra.Order.ToIntervalMod
import TauCeti.Probability.Process.SuccessorArray

/-!
# Expected numbers of visits of an adapted process

Let `B 0, B 1, …` be events adapted to a filtration `ℱ`, for instance the visits `{X t ∈ s}` of an
adapted process to a set. The expected number of them that occur is `∑ t, μ (B t)`. Suppose that,
given the past of a time `u` at which `B u` occurs, the event `B (u + m)` occurs with probability at
most `a m`. Then the expected number of the events that occur is at most `∑ m, a m` times the
probability that one of them occurs: the events are counted from the first of them that occurs.

The bound given the past is stated on the events `F` of the past, `F ∈ ℱ u` with `F ⊆ B u`, as
`μ (F ∩ B (u + m)) ≤ a m * μ F`. It thus needs no conditional probability, and holds for any
measure.

The expected numbers of visits of a real process `S` to the intervals `[z, z + 1)` also bound sums
over all times. If these numbers are at most `V`, and if the mean of `f t`, given the past of `t`,
is at most `g k` when `S t` is at distance at least `k` from a level `y`, then the sum over `t` of
the means of `f t` is at most `2 V ∑ k, g k`: at each time, `S t` is in one of the two intervals of
length one at distance `k` from `y`, for some `k`.

Similarly, let `Q` be an adapted process. If the expected number of visits of `S` to an interval of
length `L`, counted at the times at which adapted events `E t` occur, is at most `N` times the
measure of `⋃ t, E t`, then the expected time that `S` spends above a level `y` by less than `L Q t`
is at most `N ∑ k, μ {∃ t, k < Q t}`: when `S t` is between `y + L k` and `y + L (k + 1)`, the event
`E t = {k < Q t}` occurs.

## Main statements

* `MeasureTheory.tsum_measure_le_tsum_mul_measure_iUnion`: the bound
  `∑' t, μ (B t) ≤ (∑' m, a m) * μ (⋃ t, B t)`.
* `MeasureTheory.Adapted.tsum_lintegral_le_two_mul_mul_tsum`: let `S` be an adapted real process
  that visits each interval `[z, z + 1)` at most `V` times in mean. If the quantities `f t ≥ 0` have
  integrals at most `g k * μ F` on the events `F` of the past of `t` on which `|S t - y| ≥ k`, then
  the sum over all times of their integrals is at most `2 V ∑' k, g k`.
* `MeasureTheory.Adapted.tsum_measure_le_and_lt_add_mul_le`: the bound
  `∑' t, μ {y ≤ S t < y + L * Q t} ≤ N * ∑' k, μ {∃ t, k < Q t}` of the time spent just above a
  level.
* `MeasureTheory.integrable_visitCount`: the number of visits of a process to a point among its
  first `n` values (`TauCeti.visitCount`) is integrable, under a finite measure.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PassageExcess.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- **Expected number of visits.** Let the events `B t` be adapted to a filtration `ℱ`, and suppose
that `μ (F ∩ B (u + m)) ≤ a m * μ F` for all times `u`, `m` and every event `F ⊆ B u` of `ℱ u`:
given the past and `B u`, the event `B (u + m)` has probability at most `a m`. Then
`∑' t, μ (B t) ≤ (∑' m, a m) * μ (⋃ t, B t)`. -/
theorem tsum_measure_le_tsum_mul_measure_iUnion {B : ℕ → Set Ω}
    (hB : ∀ t, MeasurableSet[ℱ t] (B t)) {a : ℕ → ℝ≥0∞}
    (h : ∀ u m F, MeasurableSet[ℱ u] F → F ⊆ B u → μ (F ∩ B (u + m)) ≤ a m * μ F) :
    ∑' t, μ (B t) ≤ (∑' m, a m) * μ (⋃ t, B t) := by
  -- `G u` is the event that `B u` is the first of the events that occurs
  obtain ⟨G, hGdef⟩ : ∃ G, G = disjointed B := ⟨_, rfl⟩
  have hG_eq (u : ℕ) : G u = B u \ ⋃ v ∈ Finset.Iio u, B v := by
    rw [hGdef, disjointed_apply, Finset.sup_set_eq_biUnion]
  have hG (u : ℕ) : MeasurableSet[ℱ u] (G u) := by
    rw [hG_eq]
    exact (hB u).diff (Finset.measurableSet_biUnion _ fun v hv ↦
      ℱ.mono (Finset.mem_Iio.1 hv).le _ (hB v))
  have hG_iUnion : ⋃ u, G u = ⋃ t, B t := by rw [hGdef, iUnion_disjointed]
  -- the events that occur are counted from the first one
  have hcount (u : ℕ) : ∑' t, μ (G u ∩ B t) ≤ (∑' m, a m) * μ (G u) := by
    have h0 (t : ℕ) (ht : t ∈ Finset.range u) : μ (G u ∩ B t) = 0 := by
      have hdisj : Disjoint (G u) (B t) := hG_eq u ▸ disjoint_sdiff_left.mono_right
        (subset_biUnion_of_mem (u := B) (Finset.mem_Iio.2 (Finset.mem_range.1 ht)))
      rw [hdisj.inter_eq, measure_empty]
    rw [← Summable.sum_add_tsum_nat_add' (k := u) CompleteLattice.summable,
      Finset.sum_eq_zero h0, zero_add, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun m ↦ by
      simpa only [add_comm m u] using h u m (G u) (hG u) (hG_eq u ▸ sdiff_subset)
  calc ∑' t, μ (B t)
  _ ≤ ∑' t, ∑' u, μ (G u ∩ B t) := by
    refine tsum_le_tsum fun t ↦ (measure_mono ?_).trans (measure_iUnion_le _)
    rw [← iUnion_inter, hG_iUnion]
    exact subset_inter (subset_iUnion B t) subset_rfl
  _ = ∑' u, ∑' t, μ (G u ∩ B t) := tsum_comm
  _ ≤ ∑' u, (∑' m, a m) * μ (G u) := tsum_le_tsum hcount
  _ = (∑' m, a m) * μ (⋃ t, B t) := by
    rw [ENNReal.tsum_mul_left, ← hG_iUnion,
      measure_iUnion (hGdef ▸ disjoint_disjointed B) fun u ↦ ℱ.le u _ (hG u)]

/-- **Sums of quantities that are small far from a level.** Let `S` be an adapted real process whose
expected number of visits to each interval `[z, z + 1)` is at most `V`. Let `f t ≥ 0` be at most
`h t k` whenever `S t` is at distance at least `k` from a level `y`, for `k : ℕ`, and suppose that
`∫⁻ ω in F, h t k ω ∂μ ≤ g k * μ F` for every event `F` of the past of `t`. Then the sum over all
the times `t` of the integrals of `f t` is at most `2 * V * ∑' k, g k`, uniformly in the level. -/
theorem Adapted.tsum_lintegral_le_two_mul_mul_tsum {S : ℕ → Ω → ℝ} {V : ℝ≥0∞} {g : ℕ → ℝ≥0∞}
    (hS : Adapted ℱ S) (hV : ∀ z, ∑' t, μ {ω | S t ω ∈ Ico z (z + 1)} ≤ V)
    {y : ℝ} {f : ℕ → Ω → ℝ≥0∞} {h : ℕ → ℕ → Ω → ℝ≥0∞}
    (hf : ∀ t (k : ℕ) ω, k ≤ |S t ω - y| → f t ω ≤ h t k ω)
    (hg : ∀ t k F, MeasurableSet[ℱ t] F → ∫⁻ ω in F, h t k ω ∂μ ≤ g k * μ F) :
    ∑' t, ∫⁻ ω, f t ω ∂μ ≤ 2 * V * ∑' k, g k := by
  -- the two intervals of length one at distance `k` from the level
  set B : ℕ → ℕ → Set Ω := fun k t ↦ {ω | S t ω ∈ Ico (y + k) (y + k + 1)}
  set B' : ℕ → ℕ → Set Ω := fun k t ↦ {ω | S t ω ∈ Ico (y - k - 1) (y - k - 1 + 1)}
  have hB (k t : ℕ) : MeasurableSet[ℱ t] (B k t ∪ B' k t) :=
    (hS t measurableSet_Ico).union (hS t measurableSet_Ico)
  have hcover (t : ℕ) : ⋃ k, (B k t ∪ B' k t) = univ :=
    eq_univ_of_forall fun ω ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_Ico_add_intCast y).ge (mem_univ (S t ω)))
      rcases n with k | k
      · rw [Int.ofNat_eq_natCast, Int.cast_natCast] at hn
        exact mem_iUnion.2 ⟨k, .inl hn⟩
      · rw [Int.cast_negSucc, Nat.cast_add_one] at hn
        exact mem_iUnion.2 ⟨k, .inr ⟨by linarith [hn.1], by linarith [hn.2]⟩⟩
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

/-- **Time spent just above a level.** Let `S` be a real process such that, for every interval
`[z, z + L)` of a given length `L > 0` and all events `E t` adapted to `ℱ`, the expected number of
times `t` at which `S t` lies in the interval and `E t` occurs is at most `N` times the measure of
`⋃ t, E t`. Let `Q` be an adapted real process. Then the expected number of times `t` with
`y ≤ S t < y + L * Q t` is at most `N * ∑' k : ℕ, μ {∃ t, k < Q t}`, uniformly in the level `y`. -/
theorem Adapted.tsum_measure_le_and_lt_add_mul_le {S Q : ℕ → Ω → ℝ} {L : ℝ} {N : ℝ≥0∞}
    (hQ : Adapted ℱ Q) (hL : 0 < L)
    (hN : ∀ z (E : ℕ → Set Ω), (∀ t, MeasurableSet[ℱ t] (E t)) →
      ∑' t, μ ({ω | S t ω ∈ Ico z (z + L)} ∩ E t) ≤ N * μ (⋃ t, E t)) (y : ℝ) :
    ∑' t, μ {ω | y ≤ S t ω ∧ S t ω < y + L * Q t ω} ≤
      N * ∑' k : ℕ, μ {ω | ∃ t, k < Q t ω} := by
  set B : ℕ → ℕ → Set Ω := fun k t ↦
    {ω | S t ω ∈ Ico (y + L * k) (y + L * k + L)} ∩ {ω | k < Q t ω}
  have hsub (t : ℕ) : {ω | y ≤ S t ω ∧ S t ω < y + L * Q t ω} ⊆ ⋃ k, B k t := by
    rintro ω ⟨h1, h2⟩
    have h3 : 0 ≤ (S t ω - y) / L := div_nonneg (sub_nonneg.2 h1) hL.le
    have h4 := (le_div_iff₀' hL).1 (Nat.floor_le h3)
    have h5 := (div_lt_iff₀' hL).1 (Nat.lt_floor_add_one ((S t ω - y) / L))
    refine mem_iUnion.2 ⟨⌊(S t ω - y) / L⌋₊, ⟨by linarith, by linarith⟩, ?_⟩
    exact (Nat.floor_le h3).trans_lt ((div_lt_iff₀' hL).2 (by linarith))
  calc ∑' t, μ {ω | y ≤ S t ω ∧ S t ω < y + L * Q t ω}
  _ ≤ ∑' t, ∑' k, μ (B k t) :=
    tsum_le_tsum fun t ↦ (measure_mono (hsub t)).trans (measure_iUnion_le _)
  _ = ∑' k, ∑' t, μ (B k t) := tsum_comm
  _ ≤ ∑' k : ℕ, N * μ {ω | ∃ t, k < Q t ω} := by
    refine tsum_le_tsum fun k ↦ (hN _ _ fun t ↦ hQ t measurableSet_Ioi).trans_eq ?_
    congr 2
    ext ω
    simp
  _ = N * ∑' k : ℕ, μ {ω | ∃ t, k < Q t ω} := ENNReal.tsum_mul_left

/-- **The number of visits to a point is integrable**: for a finite measure, a point `a` with a
measurable singleton and a process `X` with measurable values `X k`, `k < n`, the number of the
`k < n` with `X k = a`. -/
theorem integrable_visitCount {α : Type*} [MeasurableSpace α] [IsFiniteMeasure μ]
    {X : ℕ → Ω → α} {a : α} {n : ℕ} (ha : MeasurableSet {a}) (hX : ∀ k < n, Measurable (X k)) :
    Integrable (fun ω ↦ (TauCeti.visitCount (fun k ↦ X k ω) a n : ℝ)) μ := by
  have hm : Measurable fun ω ↦ (TauCeti.visitCount (fun k ↦ X k ω) a n : ℝ) :=
    measurable_from_top.comp (TauCeti.Probability.measurable_visitCount_comp a n ha hX)
  refine LMLExplore.integrable_of_abs_le hm (B := n) (fun ω ↦ ?_) μ
  rw [Nat.abs_cast]
  exact Nat.cast_le.2 (TauCeti.visitCount_le _ _ _)

end MeasureTheory
