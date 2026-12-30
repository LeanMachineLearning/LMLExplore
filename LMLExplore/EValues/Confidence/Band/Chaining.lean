/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Confidence.Band.Basic
public import LMLExplore.Probability.Martingale.QuantileChaining
import LMLExplore.Algebra.BigOperators.Intervals

/-!
# A time-uniform confidence band for distribution functions, by chaining

Real observations arrive one at a time, with an arbitrary dependence on the past. The target of a
confidence band is the average `averageCDF G t` of the conditional distribution functions of the
first `t` observations (`LMLExplore/EValues/Confidence/Band/Basic.lean`). This file constructs bands
`F̂ ± W` around the empirical distribution function that are valid for every filtration and every
adapted sequence, simultaneously at all the points: one for all the times, and one for a given time.

The half-width `W` at the time `t` is `ProbabilityTheory.dyadicChainBound δ x t v / t`, where the
numerator is the bound of the chaining over the dyadic epochs of time and over the quantiles of the
observations before each epoch (`LMLExplore/Probability/Martingale/QuantileChaining.lean`), with the
error probability `δ m` for the epoch `2 ^ m ≤ s < 2 ^ (m + 1)`. It is computed from the first `t`
observations, and it only depends on their order and on the position of the point `v` among them.

## Main definitions

* `ProbabilityTheory.chainBandHalfWidth δ x t v`: the half-width at the time `t` and the point `v`,
  for the sequence `x` of observations and the error probabilities `δ m` of the epochs.

## Main statements

* `ProbabilityTheory.isConfBand_chainBandHalfWidth`,
  `ProbabilityTheory.isConfBand_singleton_chainBandHalfWidth` [EVR26, Note 66, Proposition 4]: for
  positive error probabilities `δ m`, the band `F̂ ± chainBandHalfWidth δ` is valid for all the
  points, at the level `∑' m, δ m` for all the times, and at the level `∑ m < Nat.clog 2 t, δ m` for
  the time `t`.
* `ProbabilityTheory.isConfBand_chainBandHalfWidth_div_mul`: a band that is valid at the level
  `a > 0` for all the times and all the points, with `δ m = a / ((m + 1) (m + 2))`.
* `ProbabilityTheory.isConfBand_singleton_chainBandHalfWidth_div_two_pow`: a band that is valid at
  the level `a > 0` for all the points at a given time `t`, with `δ m = a / 2 ^ (M - m)` for
  `M = Nat.clog 2 t`.
* `ProbabilityTheory.chainBandHalfWidth_comp_strictMono`: the half-width is the same for the images
  of the observations and of the point under a strictly increasing map.

## Implementation notes

* The half-width is defined for a sequence in any linear order, as the bound of the chaining. The
  bands are for real observations.
* At the time `t = 0`, the target, the empirical distribution function and the half-width are `0`.
  So the validity for all the times is the same as for the times of `Set.Ici 1`.
* The definition and the proofs are adapted from
  `EValuesResearch/Results/DistributionBands/Chaining.lean` in `RemyDegenne/evalues_research` at
  commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 66.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

universe u

/-! ### The half-width -/

section HalfWidth

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {x : ℕ → α} {y : ℕ → β} {t : ℕ} {v : α}
  {w : β}

/-- The **half-width of the chaining band** at the time `t` and the point `v`, with the error
probability `δ m` for the epoch `2 ^ m ≤ s < 2 ^ (m + 1)` [EVR26, Note 66, Section 2]: the bound
`dyadicChainBound δ x t v` divided by the number `t` of observations. -/
noncomputable def chainBandHalfWidth (δ : ℕ → ℝ) (x : ℕ → α) (t : ℕ) (v : α) : ℝ :=
  dyadicChainBound δ x t v / t

/-- The value of the half-width `chainBandHalfWidth δ x t v`. -/
lemma chainBandHalfWidth_def (δ : ℕ → ℝ) (x : ℕ → α) (t : ℕ) (v : α) :
    chainBandHalfWidth δ x t v = dyadicChainBound δ x t v / t := (rfl)

/-- The half-width is `0` at the time `0`. -/
@[simp]
lemma chainBandHalfWidth_zero (δ : ℕ → ℝ) (x : ℕ → α) (v : α) : chainBandHalfWidth δ x 0 v = 0 := by
  simp [chainBandHalfWidth_def]

/-- The half-width is at most `1`. -/
lemma chainBandHalfWidth_le_one (δ : ℕ → ℝ) (x : ℕ → α) (t : ℕ) (v : α) :
    chainBandHalfWidth δ x t v ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [chainBandHalfWidth_def]
    exact div_le_one_of_le₀ (dyadicChainBound_le_natCast δ x ht v) t.cast_nonneg

/-- The half-width is the same for two sequences whose first `t` terms are in the same order,
possibly in two different linear orders, and two points that compare in the same way with these
terms. -/
lemma chainBandHalfWidth_congr (hxy : ∀ i < t, ∀ k < t, x i ≤ x k ↔ y i ≤ y k)
    (hv : ∀ i < t, x i ≤ v ↔ y i ≤ w) (δ : ℕ → ℝ) :
    chainBandHalfWidth δ x t v = chainBandHalfWidth δ y t w := by
  rw [chainBandHalfWidth_def, chainBandHalfWidth_def, dyadicChainBound_congr hxy hv]

/-- **Invariance**, a part of [EVR26, Note 66, Theorem 1]: the half-width is the same for the images
of the observations and of the point under a strictly increasing map. -/
theorem chainBandHalfWidth_comp_strictMono {φ : α → β} (hφ : StrictMono φ) (δ : ℕ → ℝ) (x : ℕ → α)
    (t : ℕ) (v : α) : chainBandHalfWidth δ (φ ∘ x) t (φ v) = chainBandHalfWidth δ x t v :=
  chainBandHalfWidth_congr (fun _ _ _ _ ↦ hφ.le_iff_le) (fun _ _ ↦ hφ.le_iff_le) δ

/-- The half-width for `t` measurable observations, at a measurable random point, is measurable. -/
lemma measurable_chainBandHalfWidth [TopologicalSpace α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → α} {Y : Ω → α} (hX : ∀ s < t, Measurable (X s))
    (hY : Measurable Y) (δ : ℕ → ℝ) : Measurable fun ω ↦ chainBandHalfWidth δ (X · ω) t (Y ω) := by
  simp only [chainBandHalfWidth_def]
  exact (measurable_dyadicChainBound hX hY δ).div_const _

end HalfWidth

/-! ### Validity -/

/-- The distance at `v` between the average of `t` distribution functions and an empirical
distribution function is larger than `chainBandHalfWidth δ x t v` only if the distance between the
sum of the probabilities of the half-line and the number of observations in it is larger than
`dyadicChainBound δ x t v`. -/
private lemma dyadicChainBound_lt_of_chainBandHalfWidth_lt {ν : ℕ → Measure ℝ}
    [∀ s, IsProbabilityMeasure (ν s)] {δ : ℕ → ℝ} {x : ℕ → ℝ} {t : ℕ} {v : ℝ}
    (h : chainBandHalfWidth δ x t v < |averageCDF ν t v - empiricalCDF x t v|) :
    dyadicChainBound δ x t v < |∑ s ∈ Finset.range t, (Iic v).indicator 1 (x s) -
      ∑ s ∈ Finset.range t, (ν s).real (Iic v)| := by
  have ht : 0 < (t : ℝ) := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp at h
    · positivity
  have heq : averageCDF ν t v - empiricalCDF x t v = (∑ s ∈ Finset.range t, (ν s).real (Iic v) -
      ∑ s ∈ Finset.range t, (Iic v).indicator 1 (x s)) / t := by
    simp [cdf_eq_real, sub_div, indicator_apply, Finset.sum_boole]
  rwa [chainBandHalfWidth_def, heq, abs_div, abs_sub_comm, Nat.abs_cast,
    div_lt_div_iff_of_pos_right ht] at h

variable {δ : ℕ → ℝ} {a : ℝ}

/-- **Validity of the chaining band** [EVR26, Note 66, Proposition 4]. For positive numbers `δ m`,
the band of half-width `chainBandHalfWidth δ` around the empirical distribution function is valid at
the level `∑' m, δ m` for all the times and all the points, for every filtration and every adapted
sequence. -/
theorem isConfBand_chainBandHalfWidth (hδ : ∀ m, 0 < δ m) :
    IsConfBand.{u} univ univ (fun x t v ↦ empiricalCDF x t v - chainBandHalfWidth δ x t v)
      (fun x t v ↦ empiricalCDF x t v + chainBandHalfWidth δ x t v)
      (∑' m, ENNReal.ofReal (δ m)) := by
  refine isConfBand_sub_add_iff.2 fun Ω mΩ X G ℱ P h ↦
    (measure_mono_ae ?_).trans (h.measure_exists_dyadicChainBound_lt_le hδ)
  filter_upwards [ae_all_iff.2 h.ae_isProbabilityMeasure] with ω hω ⟨t, _, v, _, hlt⟩
  exact ⟨t, v, dyadicChainBound_lt_of_chainBandHalfWidth_lt hlt⟩

/-- **Validity of the chaining band at one time** [EVR26, Note 66, Proposition 4]. At a time `t`,
for numbers `δ m` that are positive for `m < Nat.clog 2 t`, the band of half-width
`chainBandHalfWidth δ` around the empirical distribution function is valid at the level
`∑ m < Nat.clog 2 t, δ m` for all the points, for every filtration and every adapted sequence. -/
theorem isConfBand_singleton_chainBandHalfWidth (t : ℕ) (hδ : ∀ m < Nat.clog 2 t, 0 < δ m) :
    IsConfBand.{u} {t} univ (fun x t v ↦ empiricalCDF x t v - chainBandHalfWidth δ x t v)
      (fun x t v ↦ empiricalCDF x t v + chainBandHalfWidth δ x t v)
      (∑ m ∈ Finset.range (Nat.clog 2 t), ENNReal.ofReal (δ m)) := by
  refine isConfBand_sub_add_iff.2 fun Ω mΩ X G ℱ P h ↦
    (measure_mono_ae ?_).trans (h.measure_exists_dyadicChainBound_lt_le_sum t hδ)
  filter_upwards [ae_all_iff.2 h.ae_isProbabilityMeasure] with ω hω ⟨t', ht', v, _, hlt⟩
  rw [mem_singleton_iff.1 ht'] at hlt
  exact ⟨v, dyadicChainBound_lt_of_chainBandHalfWidth_lt hlt⟩

/-- **A valid time-uniform band**, the validity part of [EVR26, Note 66, Theorem 1]. For `a > 0`,
the band around the empirical distribution function whose half-width is `chainBandHalfWidth δ`, with
the error probabilities `δ m = a / ((m + 1) (m + 2))` of the epochs, is valid at the level `a` for
all the times and all the points, for every filtration and every adapted sequence. The rate of the
half-width, which is the other part of the theorem, is not proved here. -/
theorem isConfBand_chainBandHalfWidth_div_mul (ha : 0 < a) :
    IsConfBand.{u} univ univ
      (fun x t v ↦ empiricalCDF x t v - chainBandHalfWidth (fun m ↦ a / ((m + 1) * (m + 2))) x t v)
      (fun x t v ↦ empiricalCDF x t v + chainBandHalfWidth (fun m ↦ a / ((m + 1) * (m + 2))) x t v)
      (ENNReal.ofReal a) := by
  refine (isConfBand_chainBandHalfWidth fun m ↦ by positivity).mono subset_rfl subset_rfl
    (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) (ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right ha.le
    (LMLExplore.sum_range_inv_add_one_mul_add_two_le_one M))

/-- **A valid band at one time**, the validity part of [EVR26, Note 66, Theorem 2]. For `a > 0` and
a given time `t`, let `M = Nat.clog 2 t`. The band around the empirical distribution function whose
half-width is `chainBandHalfWidth δ`, with the error probabilities `δ m = a / 2 ^ (M - m)` of the
epochs, is valid at the level `a` at the time `t`, for all the points, for every filtration and
every adapted sequence. The bound of the half-width for i.i.d. observations, which is the other part
of the theorem, is not proved here. -/
theorem isConfBand_singleton_chainBandHalfWidth_div_two_pow (ha : 0 < a) (t : ℕ) :
    IsConfBand.{u} {t} univ
      (fun x s v ↦ empiricalCDF x s v -
        chainBandHalfWidth (fun m ↦ a / 2 ^ (Nat.clog 2 t - m)) x s v)
      (fun x s v ↦ empiricalCDF x s v +
        chainBandHalfWidth (fun m ↦ a / 2 ^ (Nat.clog 2 t - m)) x s v)
      (ENNReal.ofReal a) := by
  refine (isConfBand_singleton_chainBandHalfWidth t fun m _ ↦ by positivity).mono
    subset_rfl subset_rfl (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  -- from the last epoch, the error probabilities are `a / 2, a / 4, …`
  calc ∑ m ∈ Finset.range (Nat.clog 2 t), a / 2 ^ (Nat.clog 2 t - m)
      = ∑ m ∈ Finset.range (Nat.clog 2 t), a / 2 / 2 ^ m := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [div_div, ← pow_succ']
        congr 2
        have := Finset.mem_range.1 hm
        lia
    _ ≤ a := ((summable_geometric_two' a).sum_le_tsum _ fun m _ ↦ by positivity).trans_eq
        (tsum_geometric_two' a)

end ProbabilityTheory
