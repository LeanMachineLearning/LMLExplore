/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import LMLExplore.Data.Finset.Card
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Smoothed p-values of a finite family of scores

Let `a : ι → 𝓢` be scores in a linear order, indexed by a finite type with `K` elements. The
**smoothed p-value** of the point `i`, for a randomizer `u ∈ [0, 1]`, is
`(#{j | a i < a j} + u * #{j | a j = a i}) / K`: the proportion of the points with a larger score,
the points tied with `i` (among them `i` itself) being counted with the weight `u`. It is small
when the score of `i` is among the largest.

When the point `i` is drawn uniformly in `ι` and `u` uniformly in `[0, 1]`, the smoothed p-value is
uniform on `[0, 1]`, whatever the scores. For a score `v` attained by `m` points and exceeded by
`r` points, the smoothed p-values of these `m` points are uniform on `(r / K, (r + m) / K]`, and
these intervals tile `(0, 1]` when `v` ranges over the values of the scores. This is a statement
about fixed scores: exchangeability turns it into the validity of the smoothed conformal
p-values, in `LMLExplore.EValues.Conformal.TestMartingale`.

## Main definitions

* `ProbabilityTheory.smoothedPValue a i u`: the smoothed p-value of the point `i` for the scores
  `a` and the randomizer `u`.

## Main statements

* `ProbabilityTheory.sum_lintegral_smoothedPValue`: the average over the points `i` of
  `∫⁻ u in [0, 1], g (smoothedPValue a i u)` is `∫⁻ u in [0, 1], g u`.
* `ProbabilityTheory.smoothedPValue_comp_perm`: permuting the scores permutes the p-values.
* `StrictMono.smoothedPValue_comp`: the p-values depend only on the order of the
  scores.
* `ProbabilityTheory.measurable_smoothedPValue`: the p-value is a measurable function of the scores
  and the randomizer.

## References

* [Vov21] V. Vovk, *Testing randomness online*, Statist. Sci. 36 (2021), arXiv:1906.09256v3:
  Section 3, (5).
-/

public section

open MeasureTheory Set
open scoped ENNReal Finset

namespace ProbabilityTheory

variable {ι 𝓢 𝓣 : Type*} [Fintype ι] [LinearOrder 𝓢] [LinearOrder 𝓣]

/-- The **smoothed p-value** of the point `i` for the scores `a : ι → 𝓢` and the randomizer `u`
[Vov21, (5)]: the number of points with a score larger than that of `i`, plus `u` times the number
of points with the same score as `i`, divided by the number of points. -/
noncomputable def smoothedPValue (a : ι → 𝓢) (i : ι) (u : ℝ≥0∞) : ℝ≥0∞ :=
  (#{j | a i < a j} + u * #{j | a j = a i}) / Fintype.card ι

theorem smoothedPValue_def (a : ι → 𝓢) (i : ι) (u : ℝ≥0∞) :
    smoothedPValue a i u = (#{j | a i < a j} + u * #{j | a j = a i}) / Fintype.card ι :=
  (rfl)

/-- Permuting the scores permutes the smoothed p-values. -/
theorem smoothedPValue_comp_perm (a : ι → 𝓢) (σ : Equiv.Perm ι) (i : ι) (u : ℝ≥0∞) :
    smoothedPValue (fun j ↦ a (σ j)) i u = smoothedPValue a (σ i) u := by
  have h (p : ι → Prop) [DecidablePred p] : #{j | p (σ j)} = #{j | p j} := by
    simp only [Finset.card_filter]
    exact Equiv.sum_comp σ fun j ↦ if p j then 1 else 0
  rw [smoothedPValue_def, smoothedPValue_def, h fun j ↦ a (σ i) < a j, h fun j ↦ a j = a (σ i)]

/-- The smoothed p-values do not change when a strictly monotone function is applied to the
scores. -/
@[simp]
theorem _root_.StrictMono.smoothedPValue_comp {φ : 𝓢 → 𝓣} (hφ : StrictMono φ) (a : ι → 𝓢)
    (i : ι) (u : ℝ≥0∞) : smoothedPValue (fun j ↦ φ (a j)) i u = smoothedPValue a i u := by
  simp [smoothedPValue_def, hφ.lt_iff_lt, hφ.injective.eq_iff]

/-- The smoothed p-value is nondecreasing in the randomizer. -/
@[gcongr]
theorem smoothedPValue_mono (a : ι → 𝓢) (i : ι) : Monotone (smoothedPValue a i) := fun u v huv ↦ by
  rw [smoothedPValue_def, smoothedPValue_def]
  gcongr

/-- For a randomizer at most `1`, the smoothed p-value is at most `1`. -/
theorem smoothedPValue_le_one (a : ι → 𝓢) (i : ι) {u : ℝ≥0∞} (hu : u ≤ 1) :
    smoothedPValue a i u ≤ 1 := by
  refine (smoothedPValue_mono a i hu).trans (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul, one_mul]
  exact_mod_cast (Finset.card_filter_lt_add_card_filter_eq a _ (a i)).trans_le
    (Finset.card_le_univ _)

/-- The smoothed p-value for a real randomizer `u ≥ 0`, as a real number. -/
theorem smoothedPValue_ofReal (a : ι → 𝓢) (i : ι) {u : ℝ} (hu : 0 ≤ u) :
    smoothedPValue a i (ENNReal.ofReal u) =
      ENNReal.ofReal ((#{j | a i < a j} + u * #{j | a j = a i}) / Fintype.card ι) := by
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  rw [smoothedPValue_def, ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_add (by positivity)
    (by positivity), ENNReal.ofReal_mul hu]
  simp

/-- The smoothed p-value is a measurable function of the scores and the randomizer. -/
@[fun_prop]
theorem measurable_smoothedPValue {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace 𝓢]
    [OrderClosedTopology 𝓢] [SecondCountableTopology 𝓢] [MeasurableSpace 𝓢]
    [OpensMeasurableSpace 𝓢] {a : Ω → ι → 𝓢} {u : Ω → ℝ≥0∞} (ha : Measurable a)
    (hu : Measurable u) (i : ι) : Measurable fun ω ↦ smoothedPValue (a ω) i (u ω) := by
  have h (j : ι) : Measurable fun ω ↦ a ω j := by fun_prop
  have hlt : Measurable fun ω ↦ #{j | a ω i < a ω j} :=
    measurable_card_filter fun j ↦ measurableSet_setOfPred.1 (measurableSet_lt (h i) (h j))
  have heq : Measurable fun ω ↦ #{j | a ω j = a ω i} :=
    measurable_card_filter fun j ↦ measurableSet_setOfPred.1 (measurableSet_eq_fun (h j) (h i))
  simp only [smoothedPValue_def]
  fun_prop

/-! ### A uniform point has a uniform smoothed p-value -/

/-- The point `i` has its own score, so that at least one point has this score. -/
private theorem card_filter_eq_pos (a : ι → 𝓢) (i : ι) : 0 < #{j | a j = a i} :=
  Finset.card_pos.2 ⟨i, by simp⟩

/-- The interval `(r / K, (r + m) / K]` of the smoothed p-values of the points with the score `v`,
for `r` the number of points with a larger score, `m` the number of points with the score `v` and
`K` the number of points. -/
private noncomputable def pValueInterval (a : ι → 𝓢) (v : 𝓢) : Set ℝ :=
  Ioc ((#{j | v < a j} : ℝ) / Fintype.card ι) ((#{j | v ≤ a j} : ℝ) / Fintype.card ι)

/-- The intervals of the smoothed p-values of the values of the scores tile `(0, 1]`. -/
private theorem sum_lintegral_pValueInterval [Nonempty ι] (a : ι → 𝓢) (h : ℝ → ℝ≥0∞) :
    ∑ v ∈ Finset.univ.image a, ∫⁻ x in pValueInterval a v, h x = ∫⁻ x in Ioc 0 1, h x := by
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hmeas (v : 𝓢) : MeasurableSet (pValueInterval a v) := measurableSet_Ioc
  -- the points with a score at least `w` have a score larger than `v`, for `v < w`
  have hdisj : Pairwise (Function.onFun Disjoint (pValueInterval a)) := by
    refine (pairwise_disjoint_on _).2 fun v w hvw ↦ Set.disjoint_left.2 fun x hx hx' ↦ ?_
    refine (hx'.2.trans ?_).not_gt hx.1
    gcongr
  have hsub : ⋃ v ∈ Finset.univ.image a, pValueInterval a v ⊆ Ioc 0 1 := by
    refine iUnion₂_subset fun v _ ↦ Ioc_subset_Ioc (by positivity) ((div_le_one hK).2 ?_)
    exact_mod_cast Finset.card_le_univ _
  -- the intervals are disjoint, contained in `(0, 1]` and have total length `1`
  have hvol : volume (⋃ v ∈ Finset.univ.image a, pValueInterval a v) = 1 := by
    have hlen (v : 𝓢) :
        volume (pValueInterval a v) = ENNReal.ofReal (#{j | a j = v} / Fintype.card ι) := by
      rw [pValueInterval, Real.volume_Ioc, ← Finset.card_filter_lt_add_card_filter_eq]
      congr 1
      push_cast
      ring
    -- every point has exactly one score
    have hcard : ∑ v ∈ Finset.univ.image a, (#{j | a j = v} : ℝ) = Fintype.card ι := by
      exact_mod_cast (Finset.card_eq_sum_card_image a Finset.univ).symm
    rw [measure_biUnion_finset (hdisj.set_pairwise _) fun v _ ↦ hmeas v]
    simp_rw [hlen]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_div, hcard]
    simp [hK.ne']
  rw [← lintegral_biUnion_finset (hdisj.set_pairwise _) fun v _ ↦ hmeas v]
  refine setLIntegral_congr (ae_eq_of_subset_of_measure_ge hsub ?_
    (Finset.measurableSet_biUnion _ fun v _ ↦ hmeas v).nullMeasurableSet (by simp))
  rw [hvol, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]

/-- The smoothed p-value of a point `i` is uniform on the interval of its score: `m` times the
integral over the randomizer is `K` times the integral over the interval. -/
private theorem card_mul_lintegral_smoothedPValue (a : ι → 𝓢) (i : ι) (g : ℝ≥0∞ → ℝ≥0∞) :
    #{j | a j = a i} * ∫⁻ u in Icc (0 : ℝ) 1, g (smoothedPValue a i (ENNReal.ofReal u)) =
      Fintype.card ι * ∫⁻ x in pValueInterval a (a i), g (ENNReal.ofReal x) := by
  have : Nonempty ι := ⟨i⟩
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set r : ℕ := #{j | a i < a j} with hr
  set m : ℕ := #{j | a j = a i} with hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (card_filter_eq_pos a i)
  -- the interval is the image of `(0, 1]` by `u ↦ (m / K) * u + r / K`
  have himage : (fun u : ℝ ↦ m / Fintype.card ι * u + r / Fintype.card ι) '' Ioc 0 1 =
      pValueInterval a (a i) := by
    rw [image_affine_Ioc (by positivity), pValueInterval,
      ← Finset.card_filter_lt_add_card_filter_eq, ← hr, ← hm]
    congr 1 <;> push_cast <;> ring
  have hp (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : smoothedPValue a i (ENNReal.ofReal u) =
      ENNReal.ofReal (m / Fintype.card ι * u + r / Fintype.card ι) := by
    rw [smoothedPValue_ofReal a i hu.1.le, ← hr, ← hm]
    congr 1
    ring
  rw [← himage, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (f' := fun _ ↦ m / _)
      measurableSet_Ioc (fun u _ ↦ ?_) (fun u _ v _ huv ↦ by gcongr),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, restrict_Ioc_eq_restrict_Icc.symm]
  · congr 1
    · rw [ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        ENNReal.mul_div_cancel (by simp) (by simp)]
    · exact setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp only [hp u hu]
  · simpa using (((hasDerivAt_id u).const_mul (m / Fintype.card ι : ℝ)).add_const
      (r / Fintype.card ι : ℝ)).hasDerivWithinAt

/-- **The smoothed p-value of a uniform point is uniform.** For any scores `a : ι → 𝓢`, the average
over the points `i` of the integral of `g (smoothedPValue a i u)` over `u ∈ [0, 1]` is the integral
of `g` over `[0, 1]`. -/
theorem sum_lintegral_smoothedPValue (a : ι → 𝓢) (g : ℝ≥0∞ → ℝ≥0∞) :
    ∑ i, ∫⁻ u in Icc (0 : ℝ) 1, g (smoothedPValue a i (ENNReal.ofReal u)) =
      Fintype.card ι * ∫⁻ u in Icc (0 : ℝ) 1, g (ENNReal.ofReal u) := by
  cases isEmpty_or_nonempty ι
  · simp
  -- the integral at the point `i` is `K / m` times that over the interval of its score `a i`
  have h (i : ι) : ∫⁻ u in Icc (0 : ℝ) 1, g (smoothedPValue a i (ENNReal.ofReal u)) =
      (#{j | a j = a i} : ℝ≥0∞)⁻¹ *
        (Fintype.card ι * ∫⁻ x in pValueInterval a (a i), g (ENNReal.ofReal x)) := by
    rw [← card_mul_lintegral_smoothedPValue, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast (card_filter_eq_pos a i).ne') (by simp), one_mul]
  simp_rw [h]
  -- group the points by their scores
  rw [Finset.sum_comp (fun v ↦ (#{j | a j = v} : ℝ≥0∞)⁻¹ *
      (Fintype.card ι * ∫⁻ x in pValueInterval a v, g (ENNReal.ofReal x))) a,
    ← restrict_Ioc_eq_restrict_Icc, ← sum_lintegral_pValueInterval a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  rw [nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast (card_filter_eq_pos a i).ne') (by simp), one_mul]

end ProbabilityTheory
