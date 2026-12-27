/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.CDF
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.Probability.CDF
import TauCeti.Probability.Cdf

/-!
# A lower bound of the means of the shifted maxima of a random vector

Let `Y` be a random vector with finitely many real coordinates, and `q` a vector of weights. A
*shift* is a vector `x` with `∑ j, q j * x j = 0`. The distribution function of the shifted maximum
`max_j (Y_j - x_j)` is `u ↦ P(∀ j, Y_j ≤ u + x_j)`. Let `F u` be the supremum over the shifts of
these probabilities: at different levels `u`, it may be approached by different shifts. This file
studies the number `∫ (𝟙{0 < u} - F u) du`, which would be the mean of a variable with distribution
function `F`.

For integrable coordinates and nonnegative weights with a positive sum, this number is at most the
mean of `max_j (Y_j - x_j)` for every shift `x`. If moreover the law of `Y` gives a positive mass to
every nonempty open set and two of the weights are positive, it is larger than the average of the
means of the coordinates with the weights `q`: for centered coordinates, it is positive.

## Main definitions

* `ProbabilityTheory.shiftedMaxCDF Y q P`: the function `F`.
* `ProbabilityTheory.lowerExpectedMax Y q P`: the number `∫ (𝟙{0 < u} - F u) du`.

## Main statements

* `ProbabilityTheory.cdf_map_iSup_sub`: for a probability measure and almost everywhere measurable
  coordinates, at least one, the distribution function of `max_j (Y_j - x_j)` is
  `u ↦ P(∀ j, Y_j ≤ u + x_j)`.
* `ProbabilityTheory.lowerExpectedMax_le_integral_iSup_sub`: for a probability measure, integrable
  coordinates, nonnegative weights with a positive sum and a shift `x`, `lowerExpectedMax Y q P` is
  at most the mean of `max_j (Y_j - x_j)`.
* `ProbabilityTheory.shiftedMaxCDF_lt_measureReal_sum_mul_le`: for a finite measure, almost
  everywhere measurable coordinates and nonnegative weights, two of them positive, if the law of `Y`
  gives a positive mass to every nonempty open set, then
  `F u < P(∑ j, q j * Y_j ≤ (∑ j, q j) * u)` for every `u`.
* `ProbabilityTheory.sum_mul_integral_lt_mul_lowerExpectedMax`: under the same hypotheses, for a
  probability measure and integrable coordinates,
  `∑ j, q j * E[Y_j] < (∑ j, q j) * lowerExpectedMax Y q P`.

## Implementation notes

For a level `u` and a shift `x`, the event `∀ j, Y_j ≤ u + x_j` implies
`∑ j, q j * Y_j ≤ (∑ j, q j) * u`. The strict inequality needs a gap that does not depend on `x`.
There are two balls in the half-space `∑ j, q j * y_j ≤ (∑ j, q j) * u` such that no event
`∀ j, Y_j ≤ u + x_j` meets both: each of these events misses at least the smallest of the
probabilities of the two balls.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/MaxNoise.lean` and
`EValuesResearch/Results/SecondOrderIdentification/Constants.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {Y : ι → Ω → ℝ} {q e x : ι → ℝ}
  {P : Measure Ω}

/-- The supremum of the distribution functions of the shifted maxima `max_j (Y_j - x_j)` of a random
vector `Y`, over the shifts `x` with `∑ j, q j * x j = 0`: at `u`, it is the supremum of the
probabilities `P(∀ j, Y_j ≤ u + x_j)`. -/
noncomputable def shiftedMaxCDF (Y : ι → Ω → ℝ) (q : ι → ℝ) (P : Measure Ω) (u : ℝ) : ℝ :=
  ⨆ x : {x : ι → ℝ // ∑ j, q j * x j = 0}, P.real {ω | ∀ j, Y j ω ≤ u + x.val j}

lemma shiftedMaxCDF_def (Y : ι → Ω → ℝ) (q : ι → ℝ) (P : Measure Ω) (u : ℝ) :
    shiftedMaxCDF Y q P u =
      ⨆ x : {x : ι → ℝ // ∑ j, q j * x j = 0}, P.real {ω | ∀ j, Y j ω ≤ u + x.val j} := (rfl)

/-- The number `∫ (𝟙{0 < u} - F u) du`, where `F = shiftedMaxCDF Y q P` is the supremum of the
distribution functions of the shifted maxima `max_j (Y_j - x_j)`, over the shifts `x` with
`∑ j, q j * x j = 0`. It is a lower bound of the means of these maxima: see
`ProbabilityTheory.lowerExpectedMax_le_integral_iSup_sub`. -/
noncomputable def lowerExpectedMax (Y : ι → Ω → ℝ) (q : ι → ℝ) (P : Measure Ω) : ℝ :=
  ∫ u, ((Ioi 0).indicator 1 u - shiftedMaxCDF Y q P u)

lemma lowerExpectedMax_def (Y : ι → Ω → ℝ) (q : ι → ℝ) (P : Measure Ω) :
    lowerExpectedMax Y q P = ∫ u, ((Ioi 0).indicator 1 u - shiftedMaxCDF Y q P u) := (rfl)

/-! ### The supremum of the distribution functions -/

/-- For a finite measure and a shift `x`, `P(∀ j, Y_j ≤ u + x_j)` is at most
`shiftedMaxCDF Y q P u`. -/
theorem measureReal_le_shiftedMaxCDF [IsFiniteMeasure P] (hx : ∑ j, q j * x j = 0) (u : ℝ) :
    P.real {ω | ∀ j, Y j ω ≤ u + x j} ≤ shiftedMaxCDF Y q P u :=
  le_ciSup (f := fun x : {x : ι → ℝ // ∑ j, q j * x j = 0} ↦ P.real {ω | ∀ j, Y j ω ≤ u + x.val j})
    ⟨P.real univ, by rintro _ ⟨x, rfl⟩; exact measureReal_mono (subset_univ _)⟩ ⟨x, hx⟩

/-- A number that is at least `P(∀ j, Y_j ≤ u + x_j)` for all the shifts `x` is at least
`shiftedMaxCDF Y q P u`. -/
theorem shiftedMaxCDF_le {u c : ℝ}
    (h : ∀ x : ι → ℝ, ∑ j, q j * x j = 0 → P.real {ω | ∀ j, Y j ω ≤ u + x j} ≤ c) :
    shiftedMaxCDF Y q P u ≤ c := by
  have : Nonempty {x : ι → ℝ // ∑ j, q j * x j = 0} := ⟨0, by simp⟩
  exact ciSup_le fun x ↦ h x.val x.property

/-- For a finite measure, `shiftedMaxCDF Y q P` is a nondecreasing function. -/
theorem monotone_shiftedMaxCDF [IsFiniteMeasure P] : Monotone (shiftedMaxCDF Y q P) := by
  refine fun u v huv ↦ shiftedMaxCDF_le fun x hx ↦
    (measureReal_mono ?_).trans (measureReal_le_shiftedMaxCDF hx v)
  exact fun ω hω j ↦ (hω j).trans (by gcongr)

/-- For nonnegative weights `q` and a shift `x`, a vector `y ≤ u + x` has an average with the
weights `q` at most `u`. -/
private lemma sum_mul_le_of_forall_le_add (hq : ∀ j, 0 ≤ q j) (hx : ∑ j, q j * x j = 0) {y : ι → ℝ}
    {u : ℝ} (h : ∀ j, y j ≤ u + x j) : ∑ j, q j * y j ≤ (∑ j, q j) * u :=
  calc ∑ j, q j * y j ≤ ∑ j, q j * (u + x j) := by gcongr with j; exacts [hq j, h j]
    _ = (∑ j, q j) * u := by simp [mul_add, Finset.sum_add_distrib, hx, Finset.sum_mul]

/-- For a finite measure and nonnegative weights, `shiftedMaxCDF Y q P u` is at most
`P(∑ j, q j * Y_j ≤ (∑ j, q j) * u)`. -/
theorem shiftedMaxCDF_le_measureReal_sum_mul_le [IsFiniteMeasure P] (hq : ∀ j, 0 ≤ q j) (u : ℝ) :
    shiftedMaxCDF Y q P u ≤ P.real {ω | ∑ j, q j * Y j ω ≤ (∑ j, q j) * u} :=
  shiftedMaxCDF_le fun _ hx ↦ measureReal_mono fun _ hω ↦ sum_mul_le_of_forall_le_add hq hx hω

/-- If the event `∀ j, Y_j ≤ u + x_j` of a shift `x` does not meet an event `E` on which
`Y ≤ u + e`, for another shift `e`, then its probability is at most
`P(∑ j, q j * Y_j ≤ (∑ j, q j) * u) - P(E)`. -/
private lemma measureReal_add_measureReal_le [IsFiniteMeasure P] (hq : ∀ j, 0 ≤ q j) {u : ℝ}
    (hx : ∑ j, q j * x j = 0) (he : ∑ j, q j * e j = 0) {E : Set Ω} (hEm : NullMeasurableSet E P)
    (hE : ∀ ω ∈ E, ∀ j, Y j ω ≤ u + e j) (h : Disjoint {ω | ∀ j, Y j ω ≤ u + x j} E) :
    P.real {ω | ∀ j, Y j ω ≤ u + x j} + P.real E ≤
      P.real {ω | ∑ j, q j * Y j ω ≤ (∑ j, q j) * u} := by
  rw [← measureReal_union₀ hEm h.aedisjoint]
  exact measureReal_mono (union_subset (fun ω hω ↦ sum_mul_le_of_forall_le_add hq hx hω)
    fun ω hω ↦ sum_mul_le_of_forall_le_add hq he (hE ω hω))

/-- With two positive weights among nonnegative ones, there is a shift `d` such that no shift `x`
satisfies `|d j| - 2 ≤ x j` for all `j`. -/
private lemma exists_shift_forall_exists_lt (hq : ∀ j, 0 ≤ q j) {i j : ι} (hij : i ≠ j)
    (hi : 0 < q i) (hj : 0 < q j) :
    ∃ d : ι → ℝ, ∑ k, q k * d k = 0 ∧
      ∀ x : ι → ℝ, ∑ k, q k * x k = 0 → ∃ k, x k < |d k| - 2 := by
  classical
  have hs : 0 < ∑ k, q k := Finset.sum_pos' (fun k _ ↦ hq k) ⟨i, Finset.mem_univ i, hi⟩
  refine ⟨Pi.single i (3 * (∑ k, q k) / q i) - Pi.single j (3 * (∑ k, q k) / q j), ?_,
    fun x hx ↦ ?_⟩
  · simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_div_cancel₀, hi.ne', hj.ne']
  set d : ι → ℝ := Pi.single i (3 * (∑ k, q k) / q i) - Pi.single j (3 * (∑ k, q k) / q j) with hd
  have hdi : q i * |d i| = 3 * ∑ k, q k := by
    simp [hd, hij, abs_of_pos (div_pos (mul_pos three_pos hs) hi), mul_div_cancel₀, hi.ne']
  by_contra! h
  have h1 : ∑ k, q k * (|d k| - 2) ≤ 0 :=
    hx ▸ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (h k) (hq k)
  have h2 : q i * |d i| ≤ ∑ k, q k * |d k| := Finset.single_le_sum
    (f := fun k ↦ q k * |d k|) (fun k _ ↦ mul_nonneg (hq k) (abs_nonneg _)) (Finset.mem_univ i)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
  linarith

/-- For a finite measure, almost everywhere measurable coordinates `Y_j` and nonnegative weights,
two of them positive, if the law of the random vector `Y` gives a positive mass to every nonempty
open set, then `shiftedMaxCDF Y q P u` is less than `P(∑ j, q j * Y_j ≤ (∑ j, q j) * u)`, for every
`u`. -/
theorem shiftedMaxCDF_lt_measureReal_sum_mul_le [IsFiniteMeasure P]
    [(P.map fun ω j ↦ Y j ω).IsOpenPosMeasure] (hY : ∀ j, AEMeasurable (Y j) P)
    (hq : ∀ j, 0 ≤ q j) {i j : ι} (hij : i ≠ j) (hi : 0 < q i) (hj : 0 < q j) (u : ℝ) :
    shiftedMaxCDF Y q P u < P.real {ω | ∑ j, q j * Y j ω ≤ (∑ j, q j) * u} := by
  obtain ⟨d, hd, hdx⟩ := exists_shift_forall_exists_lt hq hij hi hj
  have hd' : ∑ j, q j * (-d) j = 0 := by simpa using hd
  -- the events that `Y` is in the balls of radius one around `u - 1 + d` and `u - 1 - d`
  let E (e : ι → ℝ) : Set Ω := (fun ω j ↦ Y j ω) ⁻¹' Metric.ball (fun j ↦ u - 1 + e j) 1
  have hE {e : ι → ℝ} {ω : Ω} (hω : ω ∈ E e) (j : ι) : |Y j ω - (u - 1 + e j)| < 1 :=
    (dist_le_pi_dist (Y · ω) _ j).trans_lt hω
  have hEle (e : ι → ℝ) (ω : Ω) (hω : ω ∈ E e) (j : ι) : Y j ω ≤ u + e j := by
    linarith [(abs_lt.1 (hE hω j)).2]
  have hY' : AEMeasurable (fun ω j ↦ Y j ω) P := .of_eval hY
  have hEm (e : ι → ℝ) : NullMeasurableSet (E e) P := hY'.nullMeasurable measurableSet_ball
  have hEpos (e : ι → ℝ) : 0 < P.real (E e) := by
    have h := Metric.isOpen_ball.measure_pos (P.map fun ω j ↦ Y j ω)
      (Metric.nonempty_ball.2 one_pos : (Metric.ball (fun j ↦ u - 1 + e j) 1).Nonempty)
    rw [Measure.map_apply_of_aemeasurable hY' measurableSet_ball] at h
    exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  -- the event of every shift misses one of the two events
  refine (shiftedMaxCDF_le (c := P.real {ω | ∑ j, q j * Y j ω ≤ (∑ j, q j) * u} -
    min (P.real (E d)) (P.real (E (-d)))) fun x hx ↦ ?_).trans_lt
      (sub_lt_self _ (lt_min (hEpos _) (hEpos _)))
  by_cases h1 : Disjoint {ω | ∀ j, Y j ω ≤ u + x j} (E d)
  · linarith [measureReal_add_measureReal_le hq hx hd (hEm d) (hEle d) h1,
      min_le_left (P.real (E d)) (P.real (E (-d)))]
  by_cases h2 : Disjoint {ω | ∀ j, Y j ω ≤ u + x j} (E (-d))
  · linarith [measureReal_add_measureReal_le hq hx hd' (hEm (-d)) (hEle (-d)) h2,
      min_le_right (P.real (E d)) (P.real (E (-d)))]
  obtain ⟨ω, hω, hωd⟩ := not_disjoint_iff.1 h1
  obtain ⟨ω', hω', hωd'⟩ := not_disjoint_iff.1 h2
  obtain ⟨k, hk⟩ := hdx x hx
  have h3 := (abs_lt.1 (hE hωd' k)).1
  rw [Pi.neg_apply] at h3
  rw [mem_ofPred_eq] at hω hω'
  rcases abs_cases (d k) with h | h <;>
    linarith [(abs_lt.1 (hE hωd k)).1, hω k, hω' k]

/-! ### The lower bound of the means of the shifted maxima -/

section Integrable

variable [IsProbabilityMeasure P]

/-- For weights with a positive sum, the distribution function of the average
`(∑ j, q j)⁻¹ * ∑ j, q j * Y_j` is `u ↦ P(∑ j, q j * Y_j ≤ (∑ j, q j) * u)`. -/
private lemma cdf_map_inv_mul_sum (hY : ∀ j, AEMeasurable (Y j) P) (hs : 0 < ∑ j, q j) (u : ℝ) :
    cdf (P.map fun ω ↦ (∑ j, q j)⁻¹ * ∑ j, q j * Y j ω) u =
      P.real {ω | ∑ j, q j * Y j ω ≤ (∑ j, q j) * u} := by
  have hm : AEMeasurable (fun ω ↦ ∑ j, q j * Y j ω) P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hY j).const_mul _
  rw [Measure.cdf_map P _ (hm.const_mul _)]
  congr 1
  ext ω
  simp [inv_mul_le_iff₀ hs]

omit [Fintype ι] in
/-- For a probability measure and almost everywhere measurable coordinates, at least one, the
distribution function of the shifted maximum `max_j (Y_j - x_j)` is `u ↦ P(∀ j, Y_j ≤ u + x_j)`:
the probabilities in the definition of `shiftedMaxCDF` are values of distribution functions. -/
lemma cdf_map_iSup_sub [Finite ι] [Nonempty ι] (hY : ∀ j, AEMeasurable (Y j) P)
    (x : ι → ℝ) (u : ℝ) :
    cdf (P.map fun ω ↦ ⨆ j, (Y j ω - x j)) u = P.real {ω | ∀ j, Y j ω ≤ u + x j} := by
  simpa only [sub_le_iff_le_add] using cdf_map_iSup (fun j ↦ (hY j).sub_const (x j)) u

/-- For a probability measure, integrable coordinates `Y_j` and nonnegative weights with a positive
sum, the function `u ↦ 𝟙{0 < u} - shiftedMaxCDF Y q P u` is integrable. -/
theorem integrable_indicator_sub_shiftedMaxCDF (hY : ∀ j, Integrable (Y j) P)
    (hq : ∀ j, 0 ≤ q j) (hs : 0 < ∑ j, q j) :
    Integrable fun u ↦ (Ioi 0).indicator 1 u - shiftedMaxCDF Y q P u := by
  have : Nonempty ι := by
    by_contra! h
    simp at hs
  have hL : Integrable (fun ω ↦ ∑ j, q j * Y j ω) P :=
    integrable_finsetSum _ fun j _ ↦ (hY j).const_mul _
  have hZ : Integrable (fun ω ↦ ⨆ j, (Y j ω - (0 : ι → ℝ) j)) P := by
    simpa using Integrable.iSup hY
  refine integrable_of_le_of_le ((measurable_one.indicator measurableSet_Ioi).sub
      monotone_shiftedMaxCDF.measurable).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    (ae_of_all _ fun u ↦ ?_) (integrable_indicator_sub_cdf_map (hL.const_mul (∑ j, q j)⁻¹))
    (integrable_indicator_sub_cdf_map hZ)
  · simp only [cdf_map_inv_mul_sum (fun j ↦ (hY j).aemeasurable) hs]
    gcongr
    exact shiftedMaxCDF_le_measureReal_sum_mul_le hq u
  · simp only [cdf_map_iSup_sub fun j ↦ (hY j).aemeasurable]
    gcongr
    exact measureReal_le_shiftedMaxCDF (by simp) u

/-- For a probability measure, integrable coordinates `Y_j`, nonnegative weights `q` with a positive
sum, and a shift `x` with `∑ j, q j * x j = 0`, `lowerExpectedMax Y q P` is at most the mean of the
shifted maximum `max_j (Y_j - x_j)`. -/
theorem lowerExpectedMax_le_integral_iSup_sub (hY : ∀ j, Integrable (Y j) P)
    (hq : ∀ j, 0 ≤ q j) (hs : 0 < ∑ j, q j) (hx : ∑ j, q j * x j = 0) :
    lowerExpectedMax Y q P ≤ ∫ ω, ⨆ j, (Y j ω - x j) ∂P := by
  have : Nonempty ι := by
    by_contra! h
    simp at hs
  have hZ : Integrable (fun ω ↦ ⨆ j, (Y j ω - x j)) P :=
    Integrable.iSup fun j ↦ (hY j).sub (integrable_const _)
  rw [lowerExpectedMax, ← integral_indicator_sub_cdf_map hZ]
  refine integral_mono (integrable_indicator_sub_shiftedMaxCDF hY hq hs)
    (integrable_indicator_sub_cdf_map hZ) fun u ↦ ?_
  simp only [cdf_map_iSup_sub fun j ↦ (hY j).aemeasurable]
  gcongr
  exact measureReal_le_shiftedMaxCDF hx u

/-- For a probability measure, integrable coordinates `Y_j` and nonnegative weights `q`, two of them
positive, if the law of the random vector `Y` gives a positive mass to every nonempty open set, then
`lowerExpectedMax Y q P` is larger than the average of the means of the coordinates with the weights
`q`. -/
theorem sum_mul_integral_lt_mul_lowerExpectedMax [(P.map fun ω j ↦ Y j ω).IsOpenPosMeasure]
    (hY : ∀ j, Integrable (Y j) P) (hq : ∀ j, 0 ≤ q j) {i j : ι} (hij : i ≠ j) (hi : 0 < q i)
    (hj : 0 < q j) :
    ∑ j, q j * ∫ ω, Y j ω ∂P < (∑ j, q j) * lowerExpectedMax Y q P := by
  have hs : 0 < ∑ j, q j := Finset.sum_pos' (fun j _ ↦ hq j) ⟨i, Finset.mem_univ i, hi⟩
  have hL : Integrable (fun ω ↦ ∑ j, q j * Y j ω) P :=
    integrable_finsetSum _ fun j _ ↦ (hY j).const_mul _
  have hm : ∑ j, q j * ∫ ω, Y j ω ∂P = ∫ ω, ∑ j, q j * Y j ω ∂P := by
    rw [integral_finsetSum _ fun j _ ↦ (hY j).const_mul _]
    simp only [integral_const_mul]
  rw [hm, ← inv_mul_lt_iff₀ hs, ← integral_const_mul,
    ← integral_indicator_sub_cdf_map (hL.const_mul _), lowerExpectedMax]
  have h1 := integrable_indicator_sub_shiftedMaxCDF hY hq hs
  have h2 := integrable_indicator_sub_cdf_map (hL.const_mul (∑ j, q j)⁻¹)
  have hlt (u : ℝ) :
      (Ioi 0).indicator 1 u - cdf (P.map fun ω ↦ (∑ j, q j)⁻¹ * ∑ j, q j * Y j ω) u <
        (Ioi 0).indicator 1 u - shiftedMaxCDF Y q P u := by
    rw [cdf_map_inv_mul_sum (fun j ↦ (hY j).aemeasurable) hs]
    exact sub_lt_sub_left (shiftedMaxCDF_lt_measureReal_sum_mul_le
      (fun j ↦ (hY j).aemeasurable) hq hij hi hj u) _
  refine lt_of_le_of_ne (integral_mono h2 h1 fun u ↦ (hlt u).le) fun h ↦ ?_
  obtain ⟨u, hu⟩ := ((integral_eq_iff_of_ae_le h2 h1 (ae_of_all _ fun u ↦ (hlt u).le)).1 h).exists
  exact (hlt u).ne hu

end Integrable

end ProbabilityTheory
