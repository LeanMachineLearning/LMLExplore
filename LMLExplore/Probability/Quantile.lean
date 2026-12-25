/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.Quantile

/-!
# Quantiles and the mass of intervals

Let `μ` be a probability measure on the real line, with or without atoms, and `μ.quantile` its
quantile function. The levels whose quantile is in an interval `I` contain an open interval of
length `μ I`: they contain every level strictly between the mass of the points below `I` and this
mass plus `μ I`. This has two consequences, for `k ≠ 0` and `M ≠ 0`.

* *Cuts.* The `k - 1` quantiles of levels `i / k`, `0 < i < k`, cut the line into open intervals of
  mass at most `1 / k`: an interval that contains none of them has mass at most `1 / k`.
* *Nets.* For `β ≥ 0`, the closed intervals `[μ.quantile (i / M), μ.quantile (i / M + β)]` with
  `0 < i` and `i / M + β < 1` have mass at least `β`, there are fewer than `M` of them, and every
  interval of mass larger than `β + 1 / M` contains one of them. This reduces a statement on all the
  intervals of large mass to a union bound over fewer than `M` fixed sets.

An interval is a set `I` with `I.OrdConnected`: it can be open, closed or half-open, bounded or not.

## Main statements

* `MeasureTheory.Measure.quantile_mem_sdiff`: the quantile of a level strictly between the masses of
  two lower sets `s` and `t` is in `t \ s`.
* `Set.OrdConnected.exists_forall_quantile_mem`: the levels whose quantile is in an interval `I`
  contain an open interval of length `μ I`.
* `Set.OrdConnected.exists_Icc_quantile_subset`: an interval of mass larger than `β + 1 / M`
  contains the closed interval between the quantiles of levels `i / M` and `i / M + β`, for some
  `i`.
* `Set.OrdConnected.measureReal_le_one_div_of_forall_quantile_notMem`: an interval that contains
  none of the quantiles of levels `i / k`, `0 < i < k`, has mass at most `1 / k`.
* `MeasureTheory.Measure.exists_finset_Icc_subset_of_lt_measureReal`: for `β ≥ 0` and `M ≠ 0`,
  there are fewer than `M` closed intervals of mass at least `β` such that every interval of mass
  larger than `β + 1 / M` contains one of them.

## Implementation notes

The statement on the net of intervals is adapted from
`EValuesResearch/ForLMLExplore/Probability/IntervalNet.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where there are at most `M` sets and they are not intervals.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace MeasureTheory.Measure

/-- For lower sets `s` and `t` of the line, the quantile of a level strictly between the mass of `s`
and the mass of `t` is in `t` and not in `s`. -/
theorem quantile_mem_sdiff (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] {s t : Set ℝ}
    (hs : IsLowerSet s) (ht : IsLowerSet t) {u : ℝ} (hsu : μ.real s < u) (hut : u < μ.real t) :
    μ.quantile u ∈ t \ s := by
  have hu0 : 0 < u := measureReal_nonneg.trans_lt hsu
  have hu1 : u < 1 := hut.trans_le measureReal_le_one
  have : IsProbabilityMeasure μ := (eq_zero_or_isProbabilityMeasure μ).resolve_left fun h ↦
    hut.not_ge (by simpa [h] using hu0.le)
  refine ⟨by_contra fun hq ↦ hut.not_ge ?_, fun hq ↦ hsu.not_ge ?_⟩
  · refine (measureReal_mono fun x hx ↦ ?_).trans (measureReal_Iio_quantile_le μ hu0)
    exact not_le.1 fun hqx ↦ hq (ht hqx hx)
  · refine (le_cdf_quantile μ hu1).trans ?_
    rw [cdf_eq_real]
    exact measureReal_mono fun x hx ↦ hs hx hq

/-- The closed interval between the quantiles of levels `s > 0` and `u < 1` has mass at least
`u - s`. -/
theorem sub_le_measureReal_Icc_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] {s u : ℝ}
    (hs : 0 < s) (hu : u < 1) : u - s ≤ μ.real (Icc (μ.quantile s) (μ.quantile u)) := by
  have h1 := le_cdf_quantile μ hu
  rw [cdf_eq_real] at h1
  have h2 : Iic (μ.quantile u) ⊆ Iio (μ.quantile s) ∪ Icc (μ.quantile s) (μ.quantile u) :=
    fun x hx ↦ (lt_or_ge x (μ.quantile s)).imp id fun h ↦ ⟨h, hx⟩
  have h3 := (measureReal_mono (μ := μ) h2).trans (measureReal_union_le _ _)
  linarith [measureReal_Iio_quantile_le μ hs]

end MeasureTheory.Measure

/-- The levels whose quantile is in an interval `I` contain an open interval of length `μ I`, which
is a subset of `[0, 1]`. -/
theorem Set.OrdConnected.exists_forall_quantile_mem {I : Set ℝ} (hI : I.OrdConnected)
    (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    ∃ a, 0 ≤ a ∧ a + μ.real I ≤ 1 ∧ ∀ u ∈ Ioo a (a + μ.real I), μ.quantile u ∈ I := by
  -- `t \ I` is the set of the points below `I`, and `a` is its mass
  set t : Set ℝ := ↑(lowerClosure I)
  have ht : IsLowerSet t := (lowerClosure I).lower
  have hIt : I ⊆ t := subset_lowerClosure
  have hs : IsLowerSet (t \ I) := fun x y hyx hx ↦ by
    refine ⟨ht hyx hx.1, fun hy ↦ hx.2 ?_⟩
    obtain ⟨z, hz, hxz⟩ := mem_lowerClosure.1 hx.1
    exact hI.out hy hz ⟨hyx, hxz⟩
  have hadd : μ.real (t \ I) + μ.real I = μ.real t := by
    rw [measureReal_sdiff hIt hI.measurableSet, sub_add_cancel]
  refine ⟨μ.real (t \ I), measureReal_nonneg, hadd.trans_le measureReal_le_one, fun u hu ↦ ?_⟩
  have h := μ.quantile_mem_sdiff hs ht hu.1 (hu.2.trans_eq hadd)
  rwa [sdiff_sdiff_cancel_left hIt] at h

/-- Let `β ≥ 0` and `M ≠ 0`. An interval `I` of mass larger than `β + 1 / M` contains the closed
interval between the quantiles of levels `i / M` and `i / M + β`, for some `i > 0` with
`i / M + β < 1`. -/
theorem Set.OrdConnected.exists_Icc_quantile_subset {I : Set ℝ} (hI : I.OrdConnected)
    {μ : Measure ℝ} [IsZeroOrProbabilityMeasure μ] {M : ℕ} (hM : M ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (h : β + 1 / M < μ.real I) :
    ∃ i : ℕ, 0 < i ∧ (i : ℝ) / M + β < 1 ∧
      Icc (μ.quantile (i / M)) (μ.quantile (i / M + β)) ⊆ I := by
  have hM' : (0 : ℝ) < M := mod_cast hM.bot_lt
  have hM_inv : (0 : ℝ) < 1 / M := by positivity
  obtain ⟨a, ha0, ha1, ha⟩ := hI.exists_forall_quantile_mem μ
  -- a multiple of `1 / M` in an interval of length larger than `1 / M`
  obtain ⟨z, haz, hzb⟩ : ∃ z : ℤ, a < (z : ℝ) / M ∧ (z : ℝ) / M < a + μ.real I - β := by
    refine exists_div_btwn (by linarith) (inv_lt_of_inv_lt₀ hM' ?_)
    rw [← one_div]
    linarith
  have hz : 0 < z := by exact_mod_cast (div_pos_iff_of_pos_right hM').1 (ha0.trans_lt haz)
  lift z to ℕ using hz.le
  rw [Int.cast_natCast] at haz hzb
  exact ⟨z, mod_cast hz, by linarith,
    hI.out (ha _ ⟨haz, by linarith⟩) (ha _ ⟨by linarith, by linarith⟩)⟩

/-- **Cuts of the line at the quantiles.** An interval that contains none of the `k - 1` quantiles
`μ.quantile (i / k)`, `0 < i < k`, has mass at most `1 / k`. This applies to the open intervals
between two consecutive quantiles, and to the two half-lines at the ends. -/
theorem Set.OrdConnected.measureReal_le_one_div_of_forall_quantile_notMem {I : Set ℝ}
    (hI : I.OrdConnected) {μ : Measure ℝ} [IsZeroOrProbabilityMeasure μ] {k : ℕ} (hk : k ≠ 0)
    (h : ∀ i : ℕ, 0 < i → i < k → μ.quantile (i / k) ∉ I) : μ.real I ≤ 1 / k := by
  by_contra! hlt
  obtain ⟨i, hi, hik, hsub⟩ := hI.exists_Icc_quantile_subset hk le_rfl ((zero_add _).trans_lt hlt)
  rw [add_zero] at hik hsub
  have hk' : (0 : ℝ) < k := mod_cast hk.bot_lt
  exact h i hi (mod_cast (div_lt_one hk').1 hik) (hsub (left_mem_Icc.2 le_rfl))

/-- **A finite net of intervals.** For a probability measure `μ` on the real line, `M ≠ 0` and
`β ≥ 0`, there are fewer than `M` closed intervals of mass at least `β` such that every interval of
mass larger than `β + 1 / M` contains one of them. -/
theorem MeasureTheory.Measure.exists_finset_Icc_subset_of_lt_measureReal (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {M : ℕ} (hM : M ≠ 0) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ S : Finset (Set ℝ), S.card < M ∧ (∀ B ∈ S, (∃ a b, B = Icc a b) ∧ β ≤ μ.real B) ∧
      ∀ I : Set ℝ, I.OrdConnected → β + 1 / M < μ.real I → ∃ B ∈ S, B ⊆ I := by
  classical
  have hM' : (0 : ℝ) < M := mod_cast hM.bot_lt
  let B (i : ℕ) : Set ℝ := Icc (μ.quantile (i / M)) (μ.quantile (i / M + β))
  refine ⟨((Finset.Ioo 0 M).filter fun i : ℕ ↦ (i : ℝ) / M + β < 1).image B, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_lt ?_
    rw [Nat.card_Ioo]
    omega
  · intro C hC
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨hi, hi1⟩ := Finset.mem_filter.1 hi
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    have hi0 : (0 : ℝ) < i / M := div_pos (mod_cast (Finset.mem_Ioo.1 hi).1) hM'
    exact (add_sub_cancel_left _ _).ge.trans (μ.sub_le_measureReal_Icc_quantile hi0 hi1)
  · intro I hI hlt
    obtain ⟨i, hi, hi1, hsub⟩ := hI.exists_Icc_quantile_subset hM hβ hlt
    have hiM : i < M := by
      have : (i : ℝ) / M < 1 := by linarith
      exact_mod_cast (div_lt_one hM').1 this
    exact ⟨B i, Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨hi, hiM⟩, hi1⟩), hsub⟩
