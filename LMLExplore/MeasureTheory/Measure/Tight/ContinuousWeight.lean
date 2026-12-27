/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous weights that make a family of measures tight

A family of measures whose masses are bounded on each compact set, but not on the whole space, need
be neither bounded nor tight. On a locally compact σ-compact space, one positive continuous density
makes all its members measures of mass at most `1`, and the family tight. This reduces the vague
compactness of such a family to Prokhorov's theorem for finite measures.

## Main statements

* `MeasureTheory.exists_continuous_pos_withDensity_univ_le_one_and_isTightMeasureSet`: if the masses
  `μs i K` are bounded in `i` for every compact set `K`, some positive continuous function `w` gives
  measures `(μs i).withDensity w` of mass at most `1` that form a tight family.

## Implementation notes

The weight is a sum `∑ n, u n` of continuous functions with compact supports, where `u n` is
positive on the `n`-th set of a compact covering of the space and has integral at most `ε n` for all
the measures, with `∑ n, ε n < 1`. On the real line, for measures with a common bound on the mass of
the unit intervals, Tau Ceti has the explicit weight `exp (-|x|)`, in
`MeasureTheory.exists_bound_isTightMeasureSet_withDensity_exp_neg_abs`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {X ι : Type*} [TopologicalSpace X] {mX : MeasurableSpace X} [RegularSpace X]
  [LocallyCompactSpace X] [OpensMeasurableSpace X] {μs : ι → Measure X}

/-- For measures `μs i` with bounded masses on each compact set, some continuous function with
compact support is positive on the compact set `K`, is at most `ε`, and has an integral at most `ε`
for every `μs i`. -/
private lemma exists_continuous_pos_lintegral_le (h : ∀ K, IsCompact K → ⨆ i, μs i K < ∞)
    {K : Set X} (hK : IsCompact K) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ u : X → ℝ≥0, Continuous u ∧ HasCompactSupport u ∧ (∀ x ∈ K, 0 < u x) ∧ (∀ x, u x ≤ ε) ∧
      ∀ i, ∫⁻ x, u x ∂μs i ≤ ε := by
  obtain ⟨χ, hχ1, hχc, -, hχ⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  lift (⨆ i, μs i (tsupport χ)) to ℝ≥0 using (h _ hχc).ne with M hM
  have hle (x : X) : ε / (1 + M) * (χ x).toNNReal ≤ ε / (1 + M) :=
    mul_le_of_le_one_right' (Real.toNNReal_le_one.2 (hχ x).2)
  refine ⟨fun x ↦ ε / (1 + M) * (χ x).toNNReal, by fun_prop, ?_, fun x hx ↦ ?_, fun x ↦ ?_,
    fun i ↦ ?_⟩
  · exact (HasCompactSupport.comp_left hχc Real.toNNReal_zero).mul_left
  · simpa [hχ1 hx] using by positivity
  · exact (hle x).trans (div_le_self zero_le le_self_add)
  calc ∫⁻ x, ↑(ε / (1 + M) * (χ x).toNNReal) ∂μs i
  _ ≤ ∫⁻ x, (tsupport χ).indicator (fun _ ↦ ((ε / (1 + M) : ℝ≥0) : ℝ≥0∞)) x ∂μs i := by
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ tsupport χ
    · simpa only [hx, indicator_of_mem] using ENNReal.coe_le_coe.2 (hle x)
    · simp [hx, image_eq_zero_of_notMem_tsupport hx]
  _ ≤ ↑(ε / (1 + M)) * M := by
    rw [lintegral_indicator_const (isClosed_tsupport _).measurableSet, hM]
    gcongr
    exact le_iSup (fun i ↦ μs i (tsupport χ)) i
  _ ≤ ε := by
    norm_cast
    rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by gcongr; exact le_add_self)

/-- **A continuous weight that makes a family tight.** On a locally compact σ-compact space, if the
masses `μs i K` are bounded in `i` for every compact set `K`, then for some positive continuous
function `w` the measures `(μs i).withDensity w` have mass at most `1` and form a tight family. -/
theorem exists_continuous_pos_withDensity_univ_le_one_and_isTightMeasureSet [SigmaCompactSpace X]
    (h : ∀ K, IsCompact K → ⨆ i, μs i K < ∞) :
    ∃ w : X → ℝ≥0, Continuous w ∧ (∀ x, 0 < w x) ∧
      (∀ i, (μs i).withDensity (fun x ↦ w x) univ ≤ 1) ∧
      IsTightMeasureSet (range fun i ↦ (μs i).withDensity fun x ↦ w x) := by
  obtain ⟨ε, hε0, hε⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  have hε' : ∑' n, (ε n : ℝ≥0∞) ≠ ∞ := (hε.trans ENNReal.one_lt_top).ne
  have hεs : Summable ε := ENNReal.tsum_coe_ne_top_iff_summable.1 hε'
  choose u hu huc hu0 huε huμ using fun n ↦
    exists_continuous_pos_lintegral_le h (isCompact_compactCovering X n) (hε0 n)
  have hus (x : X) : Summable (u · x) := NNReal.summable_of_le (huε · x) hεs
  -- The mass of a set for the weighted measure is a series, whose terms are at most `ε n`.
  have hsum (i : ι) {s : Set X} (hs : MeasurableSet s) :
      (μs i).withDensity (fun x ↦ ↑(∑' n, u n x)) s = ∑' n, ∫⁻ x in s, u n x ∂μs i := by
    simp only [withDensity_apply _ hs, ENNReal.coe_tsum (hus _)]
    exact lintegral_tsum fun n ↦ (hu n).measurable.coe_nnreal_ennreal.aemeasurable
  have hterm (i : ι) (n : ℕ) (s : Set X) : ∫⁻ x in s, u n x ∂μs i ≤ ε n :=
    (setLIntegral_le_lintegral s _).trans (huμ n i)
  refine ⟨fun x ↦ ∑' n, u n x, ?_, fun x ↦ ?_, fun i ↦ ?_, ?_⟩
  · refine NNReal.isEmbedding_coe.continuous_iff.2 ?_
    simp only [Function.comp_def, NNReal.coe_tsum]
    exact continuous_tsum (fun n ↦ by fun_prop) (NNReal.summable_coe.2 hεs) fun n x ↦ by
      simpa using huε n x
  · obtain ⟨n, hn⟩ := exists_mem_compactCovering x
    exact NNReal.tsum_pos (hus x) n (hu0 n x hn)
  · rw [hsum i .univ]
    exact (tsum_le_tsum fun n ↦ hterm i n univ).trans hε.le
  -- Outside the supports of finitely many `u n`, only the other terms of the series are left.
  · refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun r hr ↦ ?_
    obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, ∑' n : {n | n ∉ J}, (ε n : ℝ≥0∞) ≤ r :=
      ((ENNReal.tendsto_tsum_compl_atTop_zero hε').eventually_le_const hr).exists
    have hK : IsClosed (⋃ n ∈ J, tsupport (u n)) :=
      J.finite_toSet.isClosed_biUnion fun n _ ↦ isClosed_tsupport _
    refine ⟨⋃ n ∈ J, tsupport (u n), J.isCompact_biUnion fun n _ ↦ huc n, ?_⟩
    rintro - ⟨i, rfl⟩
    rw [tsum_subtype {n | n ∉ J} fun n ↦ (ε n : ℝ≥0∞)] at hJ
    rw [hsum i hK.measurableSet.compl]
    refine (tsum_le_tsum fun n ↦ ?_).trans hJ
    by_cases hn : n ∈ J
    · refine (setLIntegral_eq_zero hK.measurableSet.compl fun x hx ↦ ?_).trans_le zero_le
      simp [image_eq_zero_of_notMem_tsupport fun hxn ↦ hx (mem_biUnion hn hxn)]
    · simpa [hn] using hterm i n _

end MeasureTheory
