/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
public import LMLExplore.Probability.Process.StoppedValue
import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Hitting times of a sequence of events

The first time after `n` at which a sequence of events `E i` occurs is the hitting time of `{1}` by
the indicators of the events. It is finite exactly when some event `E i` with `n ≤ i` occurs.

More generally, the hitting time after `n` at `ω` of a set `s` by a process `u` depends only on the
sequence of events `u i ω ∈ s`, `i ≥ n`: it is finite exactly when one of these events occurs, and
it is `t` when they occur exactly at the times `i ≥ t`. Every random time `τ` is thus the first
time at which the events `{τ ≤ i}` occur.

Stopping at the first of the events `A 0, …, A N` that occurs shows that the probability that
some event of an adapted sequence occurs is the supremum, over the stopping times `τ`, of the
probability of the event `A τ` read at `τ` [RRLK, Lemma 2]. A bound on the probability of the
event read at every stopping time is therefore a bound uniform in time. Since that probability
does not depend on the filtration, a bound on the events of a sequence adapted to a filtration `𝒢`,
read at the stopping times of `𝒢`, holds at the stopping times of every finer filtration: the
lifting lemma of [CR26, Lemma 1]. With stopping times that may be infinite, and the event that
infinitely many of the events occur read where the time is infinite
(`MeasureTheory.stoppedEvent`), the supremum is attained, by the first time that one of the events
occurs.

## Main statements

* `MeasureTheory.hittingAfter_lt_top_iff`: a hitting time is finite exactly when the process
  lies in the set at some time after the starting time.
* `MeasureTheory.stoppedValue_hittingAfter_zero_mem_iff`: a process lies in a set at its hitting
  time after `0` of that set exactly when the hitting time is finite.
* `MeasureTheory.hittingAfter_indicator_lt_top_iff`: the hitting time of the indicators of a
  sequence of events is finite exactly on the union of the events after the starting time.
* `MeasureTheory.hittingAfter_apply_eq_of_forall_mem_iff`: a process that lies in the set exactly
  from a time `t` on hits it at `t`.
* `MeasureTheory.hittingAfter_indicator_setOf_le_apply`: a random time `τ` is the first time at
  which the indicators of the events `{τ ≤ i}` equal `1`.
* `MeasureTheory.hittingAfter_mul_indicator_setOf_le_apply`: a random time `τ` is the first time
  at which `c * 𝟙{τ ≤ i}` reaches a level `c ≠ 0`.
* `MeasureTheory.hittingAfter_apply_congr`: the hitting times of two processes, at a point of the
  space of each, agree when the processes lie in their sets at the same times.
* `MeasureTheory.hittingAfter_apply_le_of_forall_mem`: a process that lies in its set whenever
  another one does hits it no later.
* `MeasureTheory.hittingAfter_add_apply`: the hitting time after `n + m` by a sequence is `m` plus
  the hitting time after `n` by the sequence shifted by `m`.
* `MeasureTheory.hittingAfter_apply_of_mem`,
  `MeasureTheory.hittingAfter_add_one_apply_of_notMem`: the hitting time after `n` is `n` if the
  process lies in the set at time `n`, and for a sequence it is otherwise the hitting time after
  `n + 1`.
* `MeasureTheory.measurable_hittingBtwn`: the hitting time between two times of a measurable set by
  a sequence of measurable functions is measurable.
* `MeasureTheory.measurable_hittingAfter`: the hitting time of a measurable set by a sequence of
  measurable functions is measurable, and `MeasureTheory.aemeasurable_hittingAfter` is the same with
  almost everywhere measurable functions.
* `MeasureTheory.toENNReal_le_mul_toENNReal_hittingAfter`: a time that is at most `k m` whenever
  a process lies in its set at a time `k ≥ n` is at most `m` times the hitting time of that set
  after `n`.
* `MeasureTheory.measure_iUnion_eq_iSup_isStoppingTime`: the measure of the union of an adapted
  sequence of events is the supremum of the measures of the events read at the bounded stopping
  times [RRLK, Lemma 2].
* `MeasureTheory.mul_measure_hittingAfter_le_of_forall_isStoppingTime`: if the integral of an
  adapted process with values in `ℝ≥0∞` is at most `K` at every bounded stopping time `τ ≤ σ`, then
  the first time `T` at which it reaches a level `c` satisfies `c * μ {T ≤ σ, T < ⊤} ≤ K`.
* `MeasureTheory.forall_isStoppingTime_measure_le_iff_of_le`: the lifting lemma [CR26, Lemma 1].
* `MeasureTheory.stoppedEvent_hittingAfter_indicator`,
  `MeasureTheory.exists_isStoppingTime_stoppedEvent_eq_iUnion`: read at the first time that one of
  the events occurs, a sequence of events gives their union, and for an adapted sequence that time
  is a stopping time [RRLK, Lemma 2].
* `MeasureTheory.exists_isStoppingTime_eq_comp_of_forall_mem_iff`: if the events `{τ ≤ n}` of a
  random time `τ` with values in `WithTop ℕ` are the inverse images by a map of events `t n` of
  `ℱ n`, then `τ` is the composition with the map of a stopping time of `ℱ`.
* `MeasureTheory.IsStoppingTime.exists_isStoppingTime_eq_comp`: if a filtration indexed by `ℕ` is
  the inverse image of another one by a map, then its stopping times and the variables known at
  these times, with values in a nonempty standard Borel space, are compositions with the map of
  stopping times of the other filtration and of variables known at them.

## References

* [CR26] Y. J. Choe and A. Ramdas, *Combining evidence across filtrations*, arXiv:2402.09698v5,
  Lemma 1.

* [RRLK] A. Ramdas, J. Ruf, M. Larsson and W. M. Koolen, *Admissible anytime-valid sequential
  inference must rely on nonnegative martingales*, arXiv:2009.03167v3, Lemma 2.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω ι : Type*} [ConditionallyCompleteLinearOrder ι]

/-- The hitting time after `n` of a set `s` by a process `u` is finite exactly when the process
lies in `s` at some time `i ≥ n`. -/
theorem hittingAfter_lt_top_iff {β : Type*} {u : ι → Ω → β} {s : Set β} {n : ι} {ω : Ω} :
    hittingAfter u s n ω < ⊤ ↔ ∃ i, n ≤ i ∧ u i ω ∈ s := by
  simp [lt_top_iff_ne_top, hittingAfter_eq_top_iff]

/-- The value of a process at its hitting time after `0` of a set `s` lies in `s` exactly when
the hitting time is finite. -/
theorem stoppedValue_hittingAfter_zero_mem_iff {β : Type*} {u : ℕ → Ω → β} {s : Set β}
    {ω : Ω} : stoppedValue u (hittingAfter u s 0) ω ∈ s ↔ hittingAfter u s 0 ω ≠ ⊤ :=
  ⟨fun h htop ↦ hittingAfter_eq_top_iff.1 htop _ (Nat.zero_le _) h,
    hittingAfter_mem_set_of_ne_top⟩

/-- The hitting time after `n` of `{1}` by the indicators of a sequence of events `E i` is finite
exactly when some event `E i` with `n ≤ i` occurs. -/
theorem hittingAfter_indicator_lt_top_iff (E : ι → Set Ω) (n : ι) (ω : Ω) :
    hittingAfter (fun i ↦ (E i).indicator fun _ ↦ (1 : ℝ)) {1} n ω < ⊤ ↔
      ∃ i, n ≤ i ∧ ω ∈ E i := by
  rw [hittingAfter_lt_top_iff]
  refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
  by_cases h : ω ∈ E i <;> simp [h]

/-- If, from time `n` on, a process lies in `s` at `ω` exactly at the times `i ≥ t`, for some
`t ≥ n` in `WithTop ι`, then its hitting time of `s` after `n` at `ω` is `t`. With `t = ⊤`, the
process never lies in `s` after `n`. -/
theorem hittingAfter_apply_eq_of_forall_mem_iff [WellFoundedLT ι] {β : Type*} {u : ι → Ω → β}
    {s : Set β} {n : ι} {ω : Ω} {t : WithTop ι} (hnt : (n : WithTop ι) ≤ t)
    (h : ∀ i, n ≤ i → (u i ω ∈ s ↔ t ≤ i)) :
    hittingAfter u s n ω = t := by
  -- both sides are determined by the times `k` they are at most
  refine eq_of_forall_ge_iff fun k ↦ ?_
  induction k using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [hittingAfter_le_iff]
    refine ⟨fun ⟨j, hj, hjs⟩ ↦ ((h j hj.1).1 hjs).trans (mod_cast hj.2), fun htk ↦ ?_⟩
    have hnk : n ≤ k := WithTop.coe_le_coe.1 (hnt.trans htk)
    exact ⟨k, ⟨hnk, le_rfl⟩, (h k hnk).2 htk⟩

/-- The hitting time after `n` at `ω` depends only on the times `i ≥ n` at which the process lies
in the set: if `u i ω ∈ s ↔ u' i ω' ∈ s'` for all `i ≥ n`, the hitting times at `ω` and `ω'` are
equal. The two processes may be defined on different spaces. -/
theorem hittingAfter_apply_congr [WellFoundedLT ι] {Ω' β β' : Type*} {u : ι → Ω → β}
    {u' : ι → Ω' → β'} {s : Set β} {s' : Set β'} {n : ι} {ω : Ω} {ω' : Ω'}
    (h : ∀ i, n ≤ i → (u i ω ∈ s ↔ u' i ω' ∈ s')) :
    hittingAfter u s n ω = hittingAfter u' s' n ω' := by
  -- a hitting time is determined by the times `k` it is at most, through `hittingAfter_le_iff`
  refine eq_of_forall_ge_iff fun k ↦ ?_
  induction k using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    rw [hittingAfter_le_iff, hittingAfter_le_iff]
    exact exists_congr fun i ↦ and_congr_right fun hi ↦ h i hi.1

/-- If, at every time `i ≥ n`, the process `u'` lies in `s'` whenever the process `u` lies in `s`,
then `u'` hits `s'` after `n` no later than `u` hits `s`. For instance a walk hits `[b, ∞)` no later
than a walk below it. -/
theorem hittingAfter_apply_le_of_forall_mem [WellFoundedLT ι] {β β' : Type*} {u : ι → Ω → β}
    {u' : ι → Ω → β'} {s : Set β} {s' : Set β'} {n : ι} {ω : Ω}
    (h : ∀ i, n ≤ i → u i ω ∈ s → u' i ω ∈ s') :
    hittingAfter u' s' n ω ≤ hittingAfter u s n ω := by
  induction hu : hittingAfter u s n ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe k =>
    obtain ⟨i, hi, his⟩ := hittingAfter_le_iff.1 hu.le
    exact (hittingAfter_le_of_mem hi.1 (h i hi.1 his)).trans (mod_cast hi.2)

/-- **Hitting times of a shifted sequence.** The hitting time after `n + m` of a set `s` by a
sequence `u` is `m` plus the hitting time after `n` of `s` by the sequence `k ↦ u (k + m)`. -/
theorem hittingAfter_add_apply {β : Type*} (u : ℕ → Ω → β) (s : Set β) (n m : ℕ) (ω : Ω) :
    hittingAfter u s (n + m) ω = hittingAfter (fun k ↦ u (k + m)) s n ω + m := by
  refine le_antisymm ?_ ?_
  · induction h : hittingAfter (fun k ↦ u (k + m)) s n ω using WithTop.recTopCoe with
    | top => simp
    | coe t =>
      obtain ⟨i, hi, his⟩ := hittingAfter_le_iff.1 h.le
      have hit : i + m ≤ t + m := by grind
      exact (hittingAfter_le_of_mem (by grind) his).trans (WithTop.coe_le_coe.2 hit)
  · induction h : hittingAfter u s (n + m) ω using WithTop.recTopCoe with
    | top => exact le_top
    | coe t =>
      obtain ⟨i, hi, his⟩ := hittingAfter_le_iff.1 h.le
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hi.1)
      have hj : hittingAfter (fun k ↦ u (k + m)) s n ω ≤ j :=
        hittingAfter_le_of_mem (by grind) his
      exact (add_le_add_left hj _).trans (WithTop.coe_le_coe.2 hi.2)

/-- A process that is in the set `s` at time `n` has hitting time `n` of `s` after `n`. -/
theorem hittingAfter_apply_of_mem {β : Type*} {u : ι → Ω → β} {s : Set β} {n : ι} {ω : Ω}
    (h : u n ω ∈ s) : hittingAfter u s n ω = n :=
  le_antisymm (hittingAfter_le_of_mem le_rfl h) (le_hittingAfter ω)

/-- A sequence that is not in the set `s` at time `n` has the same hitting time of `s` after `n + 1`
as after `n`. -/
theorem hittingAfter_add_one_apply_of_notMem {β : Type*} {u : ℕ → Ω → β} {s : Set β} {n : ℕ}
    {ω : Ω} (h : u n ω ∉ s) : hittingAfter u s (n + 1) ω = hittingAfter u s n ω := by
  refine le_antisymm ?_ (hittingAfter_apply_mono u s ω n.le_succ)
  induction hu : hittingAfter u s n ω using WithTop.recTopCoe with
  | top => exact le_top
  | coe t =>
    obtain ⟨i, hi, his⟩ := hittingAfter_le_iff.1 hu.le
    have hne : n ≠ i := fun hni ↦ h (hni ▸ his)
    exact (hittingAfter_le_of_mem (by grind) his).trans (mod_cast hi.2)

/-- The hitting time between `n` and `m` of a measurable set by a sequence of measurable functions
is measurable. -/
theorem measurable_hittingBtwn {mΩ : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β]
    {u : ℕ → Ω → β} (hu : ∀ i, Measurable (u i)) {s : Set β} (hs : MeasurableSet s) {n m : ℕ} :
    Measurable (hittingBtwn u s n m) := by
  let 𝒢 : Filtration ℕ mΩ := Filtration.const ℕ mΩ le_rfl
  refine measurable_of_Iic fun i ↦ ?_
  simpa only [WithTop.coe_le_coe, Set.preimage, Set.mem_Iic] using
    𝒢.le i _ (Adapted.isStoppingTime_hittingBtwn (f := 𝒢) hu hs i)

/-- The hitting time after `n` of a measurable set by a sequence of measurable functions is
measurable. -/
theorem measurable_hittingAfter {mΩ : MeasurableSpace Ω} {β : Type*} [MeasurableSpace β]
    {u : ℕ → Ω → β} (hu : ∀ i, Measurable (u i)) {s : Set β} (hs : MeasurableSet s) {n : ℕ} :
    Measurable (hittingAfter u s n) :=
  (Adapted.isStoppingTime_hittingAfter (f := Filtration.const ℕ mΩ le_rfl) hu hs).measurable'

/-- The hitting time after `n` of a measurable set by a sequence of almost everywhere measurable
functions is almost everywhere measurable. -/
theorem aemeasurable_hittingAfter {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {β : Type*}
    [MeasurableSpace β] {u : ℕ → Ω → β} (hu : ∀ i, AEMeasurable (u i) μ) {s : Set β}
    (hs : MeasurableSet s) {n : ℕ} : AEMeasurable (hittingAfter u s n) μ := by
  refine ⟨_, measurable_hittingAfter (fun i ↦ (hu i).measurable_mk) hs (n := n), ?_⟩
  filter_upwards [ae_all_iff.2 fun i ↦ (hu i).ae_eq_mk] with ω hω
  exact hittingAfter_apply_congr fun i _ ↦ by rw [hω i]

/-- **Comparison with a hitting time on a coarser clock.** Let `m ≠ 0`. If a time `t` is at most
`k m` whenever the process `S` lies in `s` at a time `k ≥ n`, then `t` is at most `m` times the
hitting time of `s` by `S` after `n`, as extended nonnegative reals. -/
theorem toENNReal_le_mul_toENNReal_hittingAfter {β : Type*} {S : ℕ → Ω → β} {s : Set β}
    {t : WithTop ℕ} {m n : ℕ} {ω : Ω} (hm : m ≠ 0)
    (h : ∀ k, n ≤ k → S k ω ∈ s → t ≤ (k * m : ℕ)) :
    ENat.toENNReal t ≤ m * ENat.toENNReal (hittingAfter S s n ω) := by
  rcases eq_or_ne (hittingAfter S s n ω) ⊤ with hSt | hSt
  · rw [ENat.toENNReal_eq_top.2 hSt, ENNReal.mul_top (mod_cast hm)]
    exact le_top
  obtain ⟨k, hk⟩ := WithTop.exists_eq_natCast_of_ne_top hSt
  obtain ⟨i, hi, his⟩ := hittingAfter_le_iff.1 hk.le
  calc ENat.toENNReal t
  _ ≤ ENat.toENNReal ((i * m : ℕ) : WithTop ℕ) := ENat.toENNReal_le.2 (h i hi.1 his)
  _ ≤ m * ENat.toENNReal (hittingAfter S s n ω) := by
    rw [hk, ENat.toENNReal_withTop_natCast, ENat.toENNReal_withTop_natCast, mul_comm]
    exact_mod_cast Nat.mul_le_mul_left m hi.2

/-- **A random time is the first time it has passed.** For `τ : Ω → WithTop ι` with `n ≤ τ ω`, the
first time after `n` at which the indicator of the event `{τ ≤ i}` equals `1` is `τ ω`. -/
theorem hittingAfter_indicator_setOf_le_apply [WellFoundedLT ι] {β : Type*} [Zero β] [One β]
    [NeZero (1 : β)] {τ : Ω → WithTop ι} {n : ι} {ω : Ω} (hτ : (n : WithTop ι) ≤ τ ω) :
    hittingAfter (fun i : ι ↦ {ω | τ ω ≤ i}.indicator (1 : Ω → β)) {1} n ω = τ ω := by
  refine hittingAfter_apply_eq_of_forall_mem_iff hτ fun i _ ↦ ?_
  by_cases h : τ ω ≤ i <;> simp [h]

/-- **A random time is the first time `c * 𝟙{τ ≤ i}` reaches `c`.** For `τ : Ω → WithTop ι` with
`n ≤ τ ω` and a level `c ≠ 0`, the first time after `n` at which `c * 𝟙{τ ≤ i}` is at least `c` is
`τ ω`. -/
theorem hittingAfter_mul_indicator_setOf_le_apply [WellFoundedLT ι] {τ : Ω → WithTop ι}
    {c : ℝ≥0∞} (hc : c ≠ 0) {n : ι} {ω : Ω} (hτ : (n : WithTop ι) ≤ τ ω) :
    hittingAfter (fun (i : ι) ω ↦ c * {ω | τ ω ≤ i}.indicator 1 ω) (Set.Ici c) n ω = τ ω := by
  refine hittingAfter_apply_eq_of_forall_mem_iff hτ fun i _ ↦ ?_
  by_cases h : τ ω ≤ i <;> simp [h, hc]

/-- **The events of an adapted sequence read at stopping times**, the form of [RRLK, Lemma 2] for
one measure and the bounded stopping times. For a sequence of events `A n` adapted to a filtration
indexed by `ℕ`, the measure of the event that some `A n` occurs is the supremum, over the bounded
stopping times `τ`, of the measure of the events read at `τ`. The measure need not be finite and
the events need not be nested. -/
theorem measure_iUnion_eq_iSup_isStoppingTime {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ n] (A n)) :
    μ (⋃ n, A n) = ⨆ (τ : Ω → WithTop ℕ) (_ : IsStoppingTime ℱ τ) (N : ℕ) (_ : ∀ ω, τ ω ≤ N),
      μ (stoppedEvent A τ) := by
  refine le_antisymm ?_
    (iSup₂_le fun τ _ ↦ iSup₂_le fun _ _ ↦ measure_mono stoppedEvent_subset_iUnion)
  -- by continuity from below, it suffices to bound the probability that one of `A 0, …, A N`
  -- occurs, and the first of them that occurs, or `N`, is a stopping time
  rw [measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun N ↦ ?_
  set u : ℕ → Ω → ℝ := fun n ↦ (A n).indicator fun _ ↦ 1
  have hu : Adapted ℱ u := fun n ↦ measurable_const.indicator (hA n)
  refine le_iSup₂_of_le _ (hu.isStoppingTime_hittingBtwn (measurableSet_singleton 1) (n := 0)
    (n' := N)) (le_iSup₂_of_le N
      (fun ω ↦ by rw [Nat.cast_withTop]; exact WithTop.coe_le_coe.2 (hittingBtwn_le ω))
      (measure_mono fun ω hω ↦ ?_))
  obtain ⟨k, hk, hωk⟩ := Set.mem_accumulate.1 hω
  have h := hittingBtwn_mem_set (u := u) (s := {1}) (n := 0) (m := N) (ω := ω)
    ⟨k, ⟨zero_le, hk⟩, by simp [u, hωk]⟩
  rw [mem_stoppedEvent_of_eq_natCast (τ := fun ω ↦ WithTop.some (hittingBtwn u {1} 0 N ω))
    (ω := ω) (n := hittingBtwn u {1} 0 N ω) (Nat.cast_withTop _).symm]
  simpa [u] using h

/-- **A maximal inequality from bounded stopping times.** Let `M` be an adapted process with values
in `ℝ≥0∞` and `T` the first time after `n` at which it reaches the level `c`. If the integral of `M`
is at most `K` at every bounded stopping time that is at most the stopping time `σ`, then
`c * μ {T ≤ σ, T < ⊤} ≤ K`. -/
theorem mul_measure_hittingAfter_le_of_forall_isStoppingTime {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ≥0∞} (hM : Adapted ℱ M)
    {σ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) {K : ℝ≥0∞}
    (h : ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → (∃ N : ℕ, ∀ ω, τ ω ≤ N) → τ ≤ σ →
      ∫⁻ ω, stoppedValue M τ ω ∂μ ≤ K) (c : ℝ≥0∞) (n : ℕ) :
    c * μ {ω | hittingAfter M (Set.Ici c) n ω ≤ σ ω ∧ hittingAfter M (Set.Ici c) n ω < ⊤} ≤ K := by
  -- the events that `M` is at least `c` at a time `i ≤ σ`, one of which occurs if `T ≤ σ`
  set A : ℕ → Set Ω := fun i ↦ {ω | (i : WithTop ℕ) ≤ σ ω} ∩ {ω | c ≤ M i ω} with hA_def
  have hA (i : ℕ) : MeasurableSet[ℱ i] (A i) :=
    (hσ.measurableSet_ge i).inter (measurableSet_le measurable_const (hM i))
  have hsub : {ω | hittingAfter M (Set.Ici c) n ω ≤ σ ω ∧ hittingAfter M (Set.Ici c) n ω < ⊤} ⊆
      ⋃ i, A i := fun ω ⟨hTσ, hT⟩ ↦ by
    refine Set.mem_iUnion.2 ⟨(hittingAfter M (Set.Ici c) n ω).untopA, ?_,
      hittingAfter_mem_set_of_ne_top hT.ne⟩
    rwa [Set.mem_ofPred_eq, WithTop.natCast_untopA hT.ne]
  refine (mul_le_mul_right (measure_mono hsub) c).trans ?_
  rw [measure_iUnion_eq_iSup_isStoppingTime hA]
  simp_rw [ENNReal.mul_iSup]
  refine iSup₂_le fun τ hτ ↦ iSup₂_le fun N hτN ↦ ?_
  -- at a bounded stopping time `τ`, the event `A τ` gives `c ≤ M` at the time `min τ σ`
  have hτσ : IsStoppingTime ℱ fun ω ↦ min (τ ω) (σ ω) := hτ.min hσ
  refine (mul_le_mul_right (measure_mono fun ω hω ↦ ?_) c).trans
    ((mul_meas_ge_le_lintegral (measurable_stoppedValue_of_countable (fun _ ↦ hM.measurable)
      hτσ.measurable') c).trans
        (h _ hτσ ⟨N, fun ω ↦ (min_le_left _ _).trans (hτN ω)⟩ fun ω ↦ min_le_right _ _))
  have hτ_top : τ ω ≠ ⊤ := WithTop.ne_top_of_le_natCast (hτN ω)
  rw [mem_stoppedEvent_of_ne_top hτ_top, hA_def] at hω
  obtain ⟨h1, h2⟩ := hω
  rw [Set.mem_ofPred_eq, WithTop.natCast_untopA hτ_top] at h1
  simpa only [Set.mem_ofPred_eq, stoppedValue, min_eq_left h1] using h2

/-- **The lifting lemma** [CR26, Lemma 1]. For filtrations `𝒢 ≤ ℱ` and a sequence of events `A n`
adapted to the coarser filtration `𝒢`, a bound on the measure of the events read at every bounded
stopping time of `𝒢` holds at every bounded stopping time of `ℱ`: both say that the measure of the
union of the events is at most the bound. -/
theorem forall_isStoppingTime_measure_le_iff_of_le {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {𝒢 ℱ : Filtration ℕ mΩ} (h𝒢ℱ : 𝒢 ≤ ℱ) {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[𝒢 n] (A n))
    (c : ℝ≥0∞) :
    (∀ τ : Ω → WithTop ℕ, IsStoppingTime 𝒢 τ → ∀ N : ℕ, (∀ ω, τ ω ≤ N) →
        μ (stoppedEvent A τ) ≤ c) ↔
      ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → ∀ N : ℕ, (∀ ω, τ ω ≤ N) →
        μ (stoppedEvent A τ) ≤ c := by
  -- both say that the measure of the union is at most `c`
  have h𝒢 := measure_iUnion_eq_iSup_isStoppingTime (μ := μ) hA
  have hℱ := measure_iUnion_eq_iSup_isStoppingTime (μ := μ) fun n ↦ h𝒢ℱ n _ (hA n)
  refine ⟨fun h τ _ _ _ ↦ (measure_mono stoppedEvent_subset_iUnion).trans ?_,
    fun h τ _ _ _ ↦ (measure_mono stoppedEvent_subset_iUnion).trans ?_⟩
  · rw [h𝒢]
    exact iSup₂_le fun τ hτ ↦ iSup₂_le fun N hτN ↦ h τ hτ N hτN
  · rw [hℱ]
    exact iSup₂_le fun τ hτ ↦ iSup₂_le fun N hτN ↦ h τ hτ N hτN

/-- **The first occurrence gives the union** [RRLK, Lemma 2]. Read at the first time that one of
the events `A n` occurs, and at `⊤` where none does, a sequence of events gives their union. -/
theorem stoppedEvent_hittingAfter_indicator (A : ℕ → Set Ω) :
    stoppedEvent A (hittingAfter (fun n ↦ (A n).indicator fun _ ↦ (1 : ℝ)) {1} 0) =
      ⋃ n, A n := by
  refine Set.Subset.antisymm stoppedEvent_subset_iUnion fun ω hω ↦ ?_
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
  have h_lt := (hittingAfter_indicator_lt_top_iff A 0 ω).2 ⟨k, zero_le, hk⟩
  have h_mem := hittingAfter_mem_set_of_ne_top h_lt.ne
  rw [mem_stoppedEvent_of_ne_top h_lt.ne]
  by_contra h
  simp [h] at h_mem

/-- **The first occurrence is a stopping time** [RRLK, Lemma 2]. For a sequence of events adapted
to a filtration indexed by `ℕ`, some stopping time with values in `WithTop ℕ`, the first time
that one of the events occurs, reads the events as their union. -/
theorem exists_isStoppingTime_stoppedEvent_eq_iUnion {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ n] (A n)) :
    ∃ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ ∧ stoppedEvent A τ = ⋃ n, A n :=
  ⟨_, Adapted.isStoppingTime_hittingAfter (fun n ↦ measurable_const.indicator (hA n))
    (measurableSet_singleton 1), stoppedEvent_hittingAfter_indicator A⟩

/-- **A random time that reads its events through a map.** Let `ℱ` be a filtration indexed by `ℕ`
and `t n` an event of `ℱ n` for each `n`. If the inverse image of `t n` by `φ` is `{τ ≤ n}` for all
`n`, then the random time `τ` is the composition with `φ` of a stopping time of `ℱ`. -/
theorem exists_isStoppingTime_eq_comp_of_forall_mem_iff {Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {φ : Ω' → Ω} {τ : Ω' → WithTop ℕ} {t : ℕ → Set Ω}
    (ht : ∀ n, MeasurableSet[ℱ n] (t n)) (h : ∀ n ω, φ ω ∈ t n ↔ τ ω ≤ n) :
    ∃ σ : Ω → WithTop ℕ, IsStoppingTime ℱ σ ∧ τ = fun ω ↦ σ (φ ω) := by
  -- `σ` is the first time `n` at which the event `t n` occurs
  refine ⟨hittingAfter (fun n ↦ (t n).indicator fun _ ↦ (1 : ℝ)) {1} 0,
    Adapted.isStoppingTime_hittingAfter (fun n ↦ measurable_const.indicator (ht n))
      (measurableSet_singleton 1), funext fun ω ↦ ?_⟩
  refine (hittingAfter_apply_eq_of_forall_mem_iff zero_le fun n _ ↦ ?_).symm
  by_cases hω : φ ω ∈ t n <;> simp [hω, ← h]

/-- Let the filtration `𝒢` be the inverse image by `φ` of the filtration `ℱ`, both indexed by `ℕ`.
Every stopping time `τ` of `𝒢` is the composition with `φ` of a stopping time `σ` of `ℱ`, and every
variable `Y` known at `τ`, with values in a nonempty standard Borel space, is the composition with
`φ` of a variable known at `σ`. -/
theorem IsStoppingTime.exists_isStoppingTime_eq_comp {Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℕ mΩ} {𝒢 : Filtration ℕ mΩ'} {φ : Ω' → Ω}
    (h𝒢 : ∀ n, 𝒢 n = (ℱ n).comap φ) {τ : Ω' → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) {β : Type*}
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] {Y : Ω' → β}
    (hY : Measurable[hτ.measurableSpace] Y) :
    ∃ (σ : Ω → WithTop ℕ) (hσ : IsStoppingTime ℱ σ) (Z : Ω → β), Measurable[hσ.measurableSpace] Z ∧
      τ = (fun ω ↦ σ (φ ω)) ∧ Y = fun ω ↦ Z (φ ω) := by
  -- the events `{τ ≤ n}` are inverse images of events `t n` of `ℱ n`
  have hn (n : ℕ) : ∃ t, MeasurableSet[ℱ n] t ∧ φ ⁻¹' t = {ω | τ ω ≤ n} := by
    rw [← MeasurableSpace.measurableSet_comap, ← h𝒢 n]
    exact hτ.measurableSet_le_natCast n
  choose t ht htφ using hn
  obtain ⟨σ, hσ, rfl⟩ := exists_isStoppingTime_eq_comp_of_forall_mem_iff ht
    fun n ω ↦ Set.ext_iff.1 (htφ n) ω
  have hY' : Measurable[hσ.measurableSpace.comap φ] Y := by
    rwa [← hσ.measurableSpace_comp_eq_comap h𝒢]
  obtain ⟨Z, hZ, rfl⟩ := Measurable.exists_eq_measurable_comp (mY := hσ.measurableSpace) hY'
  exact ⟨σ, hσ, Z, hZ, rfl, rfl⟩

end MeasureTheory
