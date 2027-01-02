/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Measures of intervals

The mass that a finite measure gives to the open rays `Ioi x` tends to `0` as `x → ∞`, the
counterpart for upper tails of Mathlib's `MeasureTheory.tendsto_measure_Iic_atTop`. The same holds
for the closed rays `Ici x` in an order without a maximal element. For every measure, finite or not,
the upper tail `x ↦ μ (Ioi x)` is right-continuous. On the real line, the mass that a finite measure
gives to the intervals `Ioc a s` is bounded, hence `O(s ^ p)` at infinity for every `p ≥ 0`.

## Main statements

* `MeasureTheory.tendsto_measure_Ioi_atTop`: `μ (Ioi x) → 0` as `x → ∞`, for a finite measure.
* `MeasureTheory.tendsto_measure_Ici_atTop`: `μ (Ici x) → 0` as `x → ∞`, for a finite measure on an
  order without a maximal element.
* `MeasureTheory.tendsto_measure_Ioi_nhdsGT`: `μ (Ioi x) → μ (Ioi a)` as `x → a⁺`, for every
  measure on a linear order with a first-countable order topology.
* `MeasureTheory.isBigO_measureReal_Ioc_rpow`: `μ (a, s] = O(s ^ p)` as `s → ∞`, for a finite
  measure on `ℝ` and `p ≥ 0`.
-/

public section

open Set Filter
open scoped Topology

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} [LinearOrder α] [TopologicalSpace α]
  [ClosedIicTopology α] [OpensMeasurableSpace α]

/-- A finite measure gives to the open rays `Ioi x` a mass that tends to `0` as `x → ∞`. -/
theorem tendsto_measure_Ioi_atTop [(atTop : Filter α).IsCountablyGenerated]
    (μ : Measure α) [IsFiniteMeasure μ] : Tendsto (fun x ↦ μ (Ioi x)) atTop (𝓝 0) := by
  refine .of_neBot_imp fun hne ↦ ?_
  obtain ⟨x₀⟩ := (atTop_neBot_iff.1 hne).1
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun x ↦ measurableSet_Ioi.nullMeasurableSet)
    antitone_Ioi ⟨x₀, measure_ne_top _ _⟩
  rwa [iInter_eq_empty_iff.2 fun x ↦ ⟨x, lt_irrefl x⟩, measure_empty] at h

/-- In an order without a maximal element, a finite measure gives to the closed rays `Ici x` a mass
that tends to `0` as `x → ∞`. -/
theorem tendsto_measure_Ici_atTop [NoMaxOrder α] [(atTop : Filter α).IsCountablyGenerated]
    (μ : Measure α) [IsFiniteMeasure μ] : Tendsto (fun x ↦ μ (Ici x)) atTop (𝓝 0) := by
  refine .of_neBot_imp fun _ ↦ ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨y, hy⟩ := (ENNReal.tendsto_nhds_zero.1 (tendsto_measure_Ioi_atTop μ) ε hε).exists
  filter_upwards [eventually_gt_atTop y] with x hx
  exact (measure_mono (Ici_subset_Ioi.2 hx)).trans hy

/-- The upper tail `x ↦ μ (Ioi x)` of a measure is right-continuous. The measure does not have to be
finite. -/
theorem tendsto_measure_Ioi_nhdsGT {α : Type*} {mα : MeasurableSpace α} [LinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [FirstCountableTopology α] (μ : Measure α) (a : α) :
    Tendsto (fun x ↦ μ (Ioi x)) (𝓝[>] a) (𝓝 (μ (Ioi a))) := by
  by_cases ha : Order.IsPredPrelimit a
  swap
  · obtain ⟨b, hb⟩ := Order.not_isPredPrelimit_iff.1 ha
    rw [hb.nhdsGT]
    exact tendsto_bot
  have : (atBot : Filter (Ioi a)).IsCountablyGenerated := by
    rw [← comap_coe_Ioi_nhdsGT a ha]
    infer_instance
  have hU : ⋃ x : Ioi a, Ioi (x : α) = Ioi a := by
    rw [iUnion_coe_set]
    exact ha.isGLB_Ioi.biUnion_Ioi_eq
  have h := tendsto_measure_iUnion_atBot (μ := μ) (s := fun x : Ioi a ↦ Ioi (x : α))
    fun _ _ hxy ↦ Ioi_subset_Ioi hxy
  rw [hU] at h
  rwa [← map_coe_Ioi_atBot a ha, tendsto_map'_iff]

/-- For a finite measure `μ` on `ℝ`, `μ (a, s] = O(s ^ p)` as `s → ∞`, for every `p ≥ 0`. -/
theorem isBigO_measureReal_Ioc_rpow {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ} (a : ℝ)
    (hp : 0 ≤ p) : (fun s ↦ μ.real (Ioc a s)) =O[atTop] fun s ↦ s ^ p := by
  refine .of_bound (μ.real univ) ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have h1 : 1 ≤ s ^ p := Real.one_le_rpow hs hp
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (zero_le_one.trans h1)]
  exact (measureReal_mono (subset_univ _)).trans (le_mul_of_one_le_right measureReal_nonneg h1)

end MeasureTheory
