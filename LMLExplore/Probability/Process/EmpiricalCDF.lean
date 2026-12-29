/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.Stieltjes
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Process.Adapted
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile
import LMLExplore.Probability.CDF
import LMLExplore.Probability.Quantile
import LMLExplore.Topology.Order.Cadlag
import TauCeti.Probability.Distributions.Dirac

/-!
# The empirical distribution function of a real sequence

For a sequence `x` of real numbers, `ProbabilityTheory.empiricalCDF x t` is the distribution
function of the first `t` terms: its value at `v` is the proportion of these terms that are at most
`v`. For probability measures `G 0, G 1, …` on `ℝ`, `ProbabilityTheory.averageCDF G t` is the
average of the distribution functions of the first `t` measures. If `x s` is the value of an
observation `X s` and `G s` is the conditional law of `X s` given the past, then `averageCDF G t` is
the average of the conditional distribution functions, to which the empirical distribution function
is compared. For i.i.d. observations of law `μ`, the conditional laws are all equal to `μ`, this
average is the distribution function of `μ` (`ProbabilityTheory.averageCDF_const`), and the
difference is the usual empirical process, up to its normalization.

Both are Stieltjes functions (Mathlib's `StieltjesFunction ℝ`), as is Mathlib's distribution
function `cdf`. So they are monotone (`StieltjesFunction.mono`), right-continuous with left limits
(`StieltjesFunction.isCadlag`), and `(averageCDF G t).measure` is a measure on the line: the average
of the first `t` measures, and the empirical measure for `empiricalCDF x t`.

## Main definitions

* `ProbabilityTheory.averageCDF G t`: the average of the distribution functions of
  `G 0, …, G (t - 1)`.
* `ProbabilityTheory.empiricalCDF x t`: the empirical distribution function of
  `x 0, …, x (t - 1)`.

## Main statements

* `ProbabilityTheory.averageCDF_apply`, `ProbabilityTheory.empiricalCDF_apply`: the values at a
  point.
* `ProbabilityTheory.measure_averageCDF`, `ProbabilityTheory.measure_empiricalCDF`: the measures of
  these Stieltjes functions are the average of the first `t` probability measures and the empirical
  measure.
* `ProbabilityTheory.mul_empiricalCDF_sub_averageCDF_eq_of_eq_dirac`: the terms that are known in
  advance, for which `G s` is the point mass at `x s`, do not contribute to the difference between
  the two functions, multiplied by `t`.
* `ProbabilityTheory.measurable_averageCDF`, `ProbabilityTheory.measurable_empiricalCDF`:
  measurability of the values at a point, in the measures and in the terms of the sequence. For a
  sequence whose term `X n` is known at time `n + 1`, the empirical distribution function is adapted
  (`ProbabilityTheory.adapted_empiricalCDF`), and for an adapted sequence of random measures, as the
  conditional laws given the past, the average of the first `t + 1` distribution functions is
  measurable at time `t` (`ProbabilityTheory.measurable_averageCDF_add_one`).
* `ProbabilityTheory.ciSup_empiricalCDF_averageCDF_eq_ciSup_ratCast`,
  `ProbabilityTheory.measurable_ciSup_empiricalCDF_averageCDF`: the suprema over `v ∈ ℝ` of the
  differences between the two functions are suprema over the rationals, and they are measurable.
* `ProbabilityTheory.measurableSet_exists_empiricalCDF_averageCDF_mem`: for an arbitrary set `V` of
  points, the event that the difference between the two functions is in an open set at some point of
  `V` is measurable.
* `ProbabilityTheory.exists_measurable_cut_averageCDF`: `k - 1` points, measurable functions of
  `averageCDF G t`, cut the line into open intervals of mass at most `1 / k` under its measure.

## Implementation notes

Both functions are `0` at the time `t = 0`. The average is over Mathlib's `cdf`, which is a function
from `0` at `-∞` to `1` at `+∞` for every measure, but is only meaningful for probability measures.
So the regularity of `averageCDF G t`, its limits and the masses of the cuts need no hypothesis on
`G`: conditional laws that are only almost surely probability measures are allowed.

The definitions are adapted from
`EValuesResearch/ForLMLExplore/Probability/Process/EmpiricalCDF.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where they are real functions. The statements on
the terms that are known in advance and on the events at some point of a set are adapted from
`EValuesResearch/Results/DistributionBands/MaximumOverTime.lean` there.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {G G' : ℕ → Measure ℝ} {t : ℕ}

/-! ### The average of the distribution functions -/

/-- The **average of the distribution functions** of the first `t` measures of a sequence `G` of
probability measures on `ℝ`, as a Stieltjes function. It is `0` for `t = 0`. -/
noncomputable def averageCDF (G : ℕ → Measure ℝ) (t : ℕ) : StieltjesFunction ℝ :=
  (t : ℝ≥0)⁻¹ • ∑ s ∈ range t, cdf (G s)

/-- The average of the first `t` distribution functions, in the module of the Stieltjes
functions. -/
lemma averageCDF_def (G : ℕ → Measure ℝ) (t : ℕ) :
    averageCDF G t = (t : ℝ≥0)⁻¹ • ∑ s ∈ range t, cdf (G s) :=
  (rfl)

/-- The value at `v` of the average of the distribution functions. -/
@[simp]
lemma averageCDF_apply (G : ℕ → Measure ℝ) (t : ℕ) (v : ℝ) :
    averageCDF G t v = (∑ s ∈ range t, cdf (G s) v) / t := by
  simp [averageCDF_def, div_eq_inv_mul]

/-- The average of no distribution function is `0`. -/
@[simp]
lemma averageCDF_zero (G : ℕ → Measure ℝ) : averageCDF G 0 = 0 := by
  simp [averageCDF_def]

/-- `t` times the average of the first `t` distribution functions is their sum. -/
lemma mul_averageCDF (G : ℕ → Measure ℝ) (t : ℕ) (v : ℝ) :
    t * averageCDF G t v = ∑ s ∈ range t, cdf (G s) v := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [averageCDF_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 ht)]

/-- The average of the distribution functions is nonnegative. -/
lemma averageCDF_nonneg (G : ℕ → Measure ℝ) (t : ℕ) (v : ℝ) : 0 ≤ averageCDF G t v := by
  rw [averageCDF_apply]
  exact div_nonneg (sum_nonneg fun _ _ ↦ cdf_nonneg _ _) t.cast_nonneg

/-- The average of the distribution functions is at most `1`. -/
lemma averageCDF_le_one (G : ℕ → Measure ℝ) (t : ℕ) (v : ℝ) : averageCDF G t v ≤ 1 := by
  rw [averageCDF_apply]
  refine div_le_one_of_le₀ ?_ t.cast_nonneg
  exact (sum_le_card_nsmul _ _ 1 fun s _ ↦ cdf_le_one _ _).trans (by simp)

/-- The average of the first `t` distribution functions only depends on the first `t` measures. -/
lemma averageCDF_congr (h : ∀ s < t, G s = G' s) : averageCDF G t = averageCDF G' t := by
  rw [averageCDF_def, averageCDF_def, sum_congr rfl fun s hs ↦ by rw [h s (mem_range.1 hs)]]

/-- For `t ≠ 0`, the average of `t` distribution functions that are all equal to `cdf μ` is `cdf μ`.
This is the case of i.i.d. observations of law `μ`: their conditional laws given the past are all
equal to `μ`. -/
lemma averageCDF_const (μ : Measure ℝ) (ht : t ≠ 0) : averageCDF (fun _ ↦ μ) t = cdf μ := by
  ext v
  simp [ht]

/-- The average of the distribution functions tends to `0` at `-∞`. -/
lemma tendsto_averageCDF_atBot (G : ℕ → Measure ℝ) (t : ℕ) :
    Tendsto (averageCDF G t) atBot (𝓝 0) := by
  rw [funext (averageCDF_apply G t)]
  simpa using (tendsto_finsetSum (range t) fun s _ ↦ tendsto_cdf_atBot (G s)).div_const (t : ℝ)

/-- For `t ≠ 0`, the average of `t` distribution functions tends to `1` at `+∞`. -/
lemma tendsto_averageCDF_atTop (G : ℕ → Measure ℝ) (ht : t ≠ 0) :
    Tendsto (averageCDF G t) atTop (𝓝 1) := by
  rw [funext (averageCDF_apply G t)]
  simpa [ht] using
    (tendsto_finsetSum (range t) fun s _ ↦ tendsto_cdf_atTop (G s)).div_const (t : ℝ)

/-- For `t ≠ 0`, the measure of the average of `t` distribution functions is a probability
measure. -/
lemma isProbabilityMeasure_measure_averageCDF (G : ℕ → Measure ℝ) (ht : t ≠ 0) :
    IsProbabilityMeasure (averageCDF G t).measure :=
  (averageCDF G t).isProbabilityMeasure (tendsto_averageCDF_atBot G t)
    (tendsto_averageCDF_atTop G ht)

/-- The measure of the average of `t` distribution functions is a probability measure, or `0` if
`t = 0`. -/
instance isZeroOrProbabilityMeasure_measure_averageCDF :
    IsZeroOrProbabilityMeasure (averageCDF G t).measure := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [averageCDF_zero, StieltjesFunction.measure_zero]
    infer_instance
  · have := isProbabilityMeasure_measure_averageCDF G ht
    infer_instance

/-- The measure of the average of the distribution functions of `t` probability measures is the
average of these measures. -/
lemma measure_averageCDF (hG : ∀ s < t, IsProbabilityMeasure (G s)) :
    (averageCDF G t).measure = (t : ℝ≥0∞)⁻¹ • ∑ s ∈ range t, G s := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hsum : ∑ s ∈ range t, (cdf (G s)).measure = ∑ s ∈ range t, G s :=
    sum_congr rfl fun s hs ↦ have := hG s (mem_range.1 hs); measure_cdf (G s)
  simp [averageCDF_def, hsum, ENNReal.smul_def, ENNReal.coe_inv, ht]

/-! ### The empirical distribution function -/

/-- The **empirical distribution function** of the first `t` terms of a real sequence `x`: its value
at `v` is the proportion of the indices `s < t` with `x s ≤ v`. It is the average of the
distribution functions of the point masses at these terms, and it is `0` for `t = 0`. -/
noncomputable def empiricalCDF (x : ℕ → ℝ) (t : ℕ) : StieltjesFunction ℝ :=
  averageCDF (fun s ↦ Measure.dirac (x s)) t

/-- The empirical distribution function is the average of the distribution functions of the point
masses at the terms of the sequence. -/
lemma empiricalCDF_def (x : ℕ → ℝ) (t : ℕ) :
    empiricalCDF x t = averageCDF (fun s ↦ Measure.dirac (x s)) t :=
  (rfl)

/-- The value at `v` of the empirical distribution function is the proportion of the first `t` terms
that are at most `v`. -/
@[simp]
lemma empiricalCDF_apply (x : ℕ → ℝ) (t : ℕ) (v : ℝ) :
    empiricalCDF x t v = #{s ∈ range t | x s ≤ v} / t := by
  simp [empiricalCDF_def, sum_boole]

/-- The empirical distribution function of no term is `0`. -/
@[simp]
lemma empiricalCDF_zero (x : ℕ → ℝ) : empiricalCDF x 0 = 0 := by
  rw [empiricalCDF_def, averageCDF_zero]

/-- The empirical distribution function of the first `t` terms only depends on these terms. -/
lemma empiricalCDF_congr {x y : ℕ → ℝ} (h : ∀ s < t, x s = y s) :
    empiricalCDF x t = empiricalCDF y t := by
  rw [empiricalCDF_def, empiricalCDF_def, averageCDF_congr fun s hs ↦ by rw [h s hs]]

/-- **Terms that are known in advance do not contribute to the deviation.** If `r ≤ t` and the
measures `G s`, `r ≤ s < t`, are the point masses at the terms `x s`, then the difference between
the empirical distribution function and the average of the distribution functions of the `G s`,
multiplied by the number of terms, is the same at the times `r` and `t`. -/
lemma mul_empiricalCDF_sub_averageCDF_eq_of_eq_dirac {x : ℕ → ℝ} {r : ℕ} (hr : r ≤ t)
    (h : ∀ s, r ≤ s → s < t → G s = Measure.dirac (x s)) (v : ℝ) :
    t * (empiricalCDF x t v - averageCDF G t v) = r * (empiricalCDF x r v - averageCDF G r v) := by
  simp only [empiricalCDF_def, mul_sub, mul_averageCDF, ← sum_sub_distrib]
  refine (sum_subset (range_mono hr) fun s hs hsr ↦ ?_).symm
  rw [h s (not_lt.1 (mem_range.not.1 hsr)) (mem_range.1 hs), sub_self]

/-- The measure of the empirical distribution function of the first `t` terms is the empirical
measure of these terms. -/
lemma measure_empiricalCDF (x : ℕ → ℝ) (t : ℕ) :
    (empiricalCDF x t).measure =
      (TauCeti.Probability.empiricalFiniteMeasure fun s : Fin t ↦ x s : Measure ℝ) := by
  rw [empiricalCDF_def, measure_averageCDF fun _ _ ↦ inferInstance]
  simp [smul_sum, Finset.sum_range]

section Measurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ} {H : ℕ → Ω → Measure ℝ}

/-- The average at `v` of the distribution functions of `t` random probability measures is
measurable. -/
lemma measurable_averageCDF [∀ s ω, IsProbabilityMeasure (H s ω)]
    (hH : ∀ s < t, Measurable (H s)) (v : ℝ) : Measurable fun ω ↦ averageCDF (H · ω) t v := by
  simp_rw [averageCDF_apply]
  exact (Finset.measurable_fun_sum _ fun s hs ↦ (hH s (mem_range.1 hs)).cdf v).div_const _

/-- The empirical distribution function at `v` of the first `t` terms of a random sequence is
measurable. -/
lemma measurable_empiricalCDF (hX : ∀ s < t, Measurable (X s)) (v : ℝ) :
    Measurable fun ω ↦ empiricalCDF (X · ω) t v := by
  simp_rw [empiricalCDF_def]
  exact measurable_averageCDF (H := fun s ω ↦ Measure.dirac (X s ω))
    (fun s hs ↦ Measure.measurable_dirac.comp (hX s hs)) v

/-- If the terms `X n` of a sequence are `ℱ (n + 1)`-measurable, then the empirical distribution
function of the first `t` terms is `ℱ t`-measurable. -/
lemma adapted_empiricalCDF {ℱ : Filtration ℕ mΩ} (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (v : ℝ) :
    Adapted ℱ fun t ω ↦ empiricalCDF (X · ω) t v := fun _ ↦
  measurable_empiricalCDF (fun s hs ↦ (hX s).mono (ℱ.mono (Nat.succ_le_of_lt hs)) le_rfl) v

/-- If the random probability measures `H n` are `ℱ n`-measurable, for instance the conditional laws
given `ℱ n` of the terms of a sequence, then the average of the first `t + 1` distribution functions
is `ℱ t`-measurable. -/
lemma measurable_averageCDF_add_one [∀ s ω, IsProbabilityMeasure (H s ω)] {ℱ : Filtration ℕ mΩ}
    (hH : Adapted ℱ H) (t : ℕ) (v : ℝ) :
    Measurable[ℱ t] fun ω ↦ averageCDF (H · ω) (t + 1) v :=
  measurable_averageCDF (fun _ hs ↦ hH.measurable_le (Nat.lt_succ_iff.1 hs)) v

/-! ### Suprema and events over the points -/

/-- The suprema over the points `v ∈ ℝ` of the differences between the empirical distribution
function and an average of distribution functions are suprema over the rational numbers. The
difference of the values `a` and `b` is `φ a b`, for a continuous function `φ`: this covers
`|a - b|`, `a - b` and `b - a`. -/
theorem ciSup_empiricalCDF_averageCDF_eq_ciSup_ratCast {φ : ℝ → ℝ → ℝ} (hφ : Continuous φ.uncurry)
    (x : ℕ → ℝ) (G : ℕ → Measure ℝ) (t : ℕ) :
    ⨆ v : ℝ, φ (empiricalCDF x t v) (averageCDF G t v) =
      ⨆ q : ℚ, φ (empiricalCDF x t q) (averageCDF G t q) :=
  (Rat.denseRange_cast.ciSup_comp_of_isRightContinuous
    ((empiricalCDF x t).isCadlag.isRightContinuous.continuous_comp₂
      (averageCDF G t).isCadlag.isRightContinuous hφ)).symm

/-- The suprema over the points `v ∈ ℝ` of the differences between the empirical distribution
function of `t` real random variables and the average of the distribution functions of `t` random
probability measures are measurable. The difference of the values `a` and `b` is `φ a b`, for a
continuous function `φ`: this covers `|a - b|`, `a - b` and `b - a`. -/
theorem measurable_ciSup_empiricalCDF_averageCDF {φ : ℝ → ℝ → ℝ} (hφ : Continuous φ.uncurry)
    [∀ s ω, IsProbabilityMeasure (H s ω)] (hX : ∀ s < t, Measurable (X s))
    (hH : ∀ s < t, Measurable (H s)) :
    Measurable fun ω ↦ ⨆ v, φ (empiricalCDF (X · ω) t v) (averageCDF (H · ω) t v) := by
  simp_rw [ciSup_empiricalCDF_averageCDF_eq_ciSup_ratCast hφ]
  exact .iSup fun q ↦ hφ.measurable.comp
    ((measurable_empiricalCDF hX q).prodMk (measurable_averageCDF hH q))

/-- For every set `V` of points, the event that the difference between the empirical distribution
function of `t` real random variables and the average of the distribution functions of `t` random
probability measures is in an open set `O` at some point of `V` is measurable. The difference of the
values `a` and `b` is `φ a b`, for a continuous function `φ`. The set `V` does not need to be
measurable. -/
theorem measurableSet_exists_empiricalCDF_averageCDF_mem {φ : ℝ → ℝ → ℝ}
    (hφ : Continuous φ.uncurry) [∀ s ω, IsProbabilityMeasure (H s ω)]
    (hX : ∀ s < t, Measurable (X s)) (hH : ∀ s < t, Measurable (H s)) (V : Set ℝ) {O : Set ℝ}
    (hO : IsOpen O) :
    MeasurableSet {ω | ∃ v ∈ V, φ (empiricalCDF (X · ω) t v) (averageCDF (H · ω) t v) ∈ O} := by
  obtain ⟨D, hDV, hDc, hD⟩ := V.exists_countable_subset_image_subset_closure (Y := ℝ)
  -- the points of the countable subset `D` of `V` are enough
  have hset : {ω | ∃ v ∈ V, φ (empiricalCDF (X · ω) t v) (averageCDF (H · ω) t v) ∈ O} =
      ⋃ v ∈ D, {ω | φ (empiricalCDF (X · ω) t v) (averageCDF (H · ω) t v) ∈ O} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨v, hv, h⟩ ↦ ?_, fun ⟨v, hv, h⟩ ↦ ⟨v, hDV hv, h⟩⟩
    have hf := (empiricalCDF (X · ω) t).isCadlag.isRightContinuous.continuous_comp₂
      (averageCDF (H · ω) t).isCadlag.isRightContinuous hφ
    obtain ⟨_, hvO, v', hv', rfl⟩ :=
      mem_closure_iff.1 (hD _ hf (Set.mem_image_of_mem _ hv)) O hO h
    exact ⟨v', hv', hvO⟩
  rw [hset]
  exact .biUnion hDc fun v _ ↦ hφ.measurable.comp
    ((measurable_empiricalCDF hX v).prodMk (measurable_averageCDF hH v)) hO.measurableSet

/-! ### Cuts of the line -/

/-- The quantile of a level `u ∈ (0, 1)` of the average of the distribution functions of `t` random
measures is measurable for every σ-algebra for which this average is measurable at all points. -/
lemma measurable_quantile_measure_averageCDF
    (hH : ∀ v, Measurable fun ω ↦ averageCDF (H · ω) t v) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    Measurable fun ω ↦ (averageCDF (H · ω) t).measure.quantile u := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hprob (ω : Ω) := isProbabilityMeasure_measure_averageCDF (H · ω) ht
  have hmeas : Measurable fun ω ↦ (averageCDF (H · ω) t).measure :=
    StieltjesFunction.measurable_measure hH (fun ω ↦ tendsto_averageCDF_atBot (H · ω) t)
      fun ω ↦ tendsto_averageCDF_atTop (H · ω) ht
  have hpair : Measurable fun ω : Ω ↦ (ω, (⟨u, hu⟩ : Set.Ioo (0 : ℝ) 1)) :=
    measurable_id.prodMk measurable_const
  have hquantile := Measure.measurable_quantile_cdf_family _ hmeas hprob
  simpa only [Function.comp_def] using hquantile.comp hpair

/-- **Cuts of the line.** Let `F` be the average of the distribution functions of `t` random
measures. For `k ≠ 0` there are `k - 1` random points, in nondecreasing order, that cut the line
into open intervals of mass at most `1 / k` under `F`: every interval that contains none of the
points has mass at most `1 / k`. The points are measurable for every σ-algebra for which `F` is
measurable at all points: with the σ-algebra generated by `F`, they are measurable functions
of `F`. -/
theorem exists_measurable_cut_averageCDF (hH : ∀ v, Measurable fun ω ↦ averageCDF (H · ω) t v)
    {k : ℕ} (hk : k ≠ 0) :
    ∃ q : Fin (k - 1) → Ω → ℝ, (∀ i, Measurable (q i)) ∧ ∀ ω, Monotone (q · ω) ∧
      ∀ I : Set ℝ, I.OrdConnected → (∀ i, q i ω ∉ I) →
        (averageCDF (H · ω) t).measure.real I ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := mod_cast hk.bot_lt
  have hlevel (i : Fin (k - 1)) : ((i + 1 : ℕ) : ℝ) / k ∈ Set.Ioo 0 1 := by
    refine ⟨by positivity, (div_lt_one hk').2 ?_⟩
    exact_mod_cast Nat.add_lt_of_lt_sub i.isLt
  refine ⟨fun i ω ↦ (averageCDF (H · ω) t).measure.quantile ((i + 1 : ℕ) / k),
    fun i ↦ measurable_quantile_measure_averageCDF hH (hlevel i), fun ω ↦ ⟨fun i j hij ↦ ?_,
    fun I hI h ↦ hI.measureReal_le_one_div_of_forall_quantile_notMem hk fun i hi hik ↦ ?_⟩⟩
  · refine Measure.monotoneOn_quantile _ (hlevel i) (hlevel j) ?_
    gcongr
    exact Fin.val_fin_le.2 hij
  · simpa [Nat.sub_add_cancel hi] using h ⟨i - 1, by omega⟩

end Measurability

end ProbabilityTheory
