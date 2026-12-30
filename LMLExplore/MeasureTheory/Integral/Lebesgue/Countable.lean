/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lebesgue integrals as sums over atoms

In a space with measurable singletons, the lower Lebesgue integral of any function, measurable or
not, against a measure carried by a finite set `s` is the finite sum `∑ x ∈ s, f x * μ {x}`, and
each atom contributes at most the whole integral. The integral of a function of a map to a finite
type is the sum over the values of the value times the mass of its fibre, and the integral of any
function is the sum of its integrals over the fibres of a map with finitely many values.

On a countable space, the integral against `μ` is the sum `∑' x, f x * μ {x}`. On the product of a
countable space and a finite type, it is an iterated sum, and if the points have finite mass, the
integral of the inverse `x ↦ (μ {x})⁻¹` of these masses is the number of points of nonzero mass.
Moreover, Fatou's lemma holds along every filter for measures whose masses converge pointwise: if
`R i {x} → μ {x}` for every `x`, then `∫⁻ f ∂μ ≤ liminf ∫⁻ f ∂R i`, and in particular
`μ s ≤ liminf (R i s)` for every set `s`. Mass can escape, to infinity, but it cannot appear.

## Main statements

* `MeasureTheory.lintegral_eq_sum_of_measure_compl_eq_zero`: the integral against a measure
  carried by a finite set is a finite sum over its atoms.
* `MeasureTheory.mul_measure_singleton_le_lintegral`: `f x * μ {x} ≤ ∫⁻ y, f y ∂μ`.
* `MeasureTheory.lintegral_le_liminf_of_tendsto_measure_singleton`: Fatou's lemma for measures on
  a countable space whose masses converge pointwise, and
  `MeasureTheory.measure_le_liminf_of_tendsto_measure_singleton`, its case of the mass of a set.
* `MeasureTheory.measure_le_of_tendsto_measure_singleton`: for such measures, a bound `R i s ≤ c`
  that holds frequently along the filter gives `μ s ≤ c`.
* `MeasureTheory.lintegral_comp_eq_sum_measure_preimage_singleton`: the integral of `g ∘ φ`, for a
  map `φ` to a finite type, is `∑ i, g i * μ (φ ⁻¹' {i})`.
* `MeasureTheory.sum_setLIntegral_preimage_singleton`: the integrals of `f` over the fibres of `φ`
  above the points of a finite set `s` sum to the integral of `f` over `φ ⁻¹' s`.
* `MeasureTheory.lintegral_prod_eq_tsum_sum`: on the product of a countable space and a finite type,
  the integral is `∑' a, ∑ b, f (a, b) * μ {(a, b)}`.
* `MeasureTheory.lintegral_inv_measure_singleton`: on a countable space whose points have finite
  mass, the integral of `x ↦ (μ {x})⁻¹` is the number of points of nonzero mass.

## Implementation notes

`MeasureTheory.lintegral_le_liminf_of_tendsto_measure_singleton` is adapted from the helper
`lintegral_le_of_tendsto_measure_singleton` of `EValuesResearch/Results/ConvexPieces.lean` (commit
`83205cb`) in the paper project `RemyDegenne/evalues_research`, stated with the `liminf`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

section MeasurableSingletonClass

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure α}

/-- The integral of any function against a measure carried by a finite set `s` is the finite sum
`∑ x ∈ s, f x * μ {x}`. -/
theorem lintegral_eq_sum_of_measure_compl_eq_zero {s : Finset α} (hs : μ (↑s)ᶜ = 0)
    (f : α → ℝ≥0∞) : ∫⁻ x, f x ∂μ = ∑ x ∈ s, f x * μ {x} := by
  rw [← lintegral_finset, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hs)]

/-- The contribution `f x * μ {x}` of an atom is at most the integral of `f`. -/
theorem mul_measure_singleton_le_lintegral (f : α → ℝ≥0∞) (x : α) :
    f x * μ {x} ≤ ∫⁻ y, f y ∂μ :=
  (lintegral_singleton f x).symm.trans_le (setLIntegral_le_lintegral _ _)

/-- **Fatou's lemma for pointwise convergence of the masses.** On a countable space with
measurable singletons, if the masses `R i {x}` tend to `μ {x}` along a filter for every point
`x`, then `∫⁻ f ∂μ ≤ liminf ∫⁻ f ∂R i` for every function `f`. -/
theorem lintegral_le_liminf_of_tendsto_measure_singleton [Countable α] {ι : Type*}
    {l : Filter ι} {R : ι → Measure α} (hR : ∀ x, Tendsto (fun i ↦ R i {x}) l (𝓝 (μ {x})))
    (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ ≤ liminf (fun i ↦ ∫⁻ x, f x ∂R i) l := by
  classical
  rcases l.eq_or_neBot with rfl | hl
  · simp
  rw [lintegral_countable', tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  -- the terms that vanish do not matter, and the others converge
  rw [← Finset.sum_filter_ne_zero]
  have hlim : Tendsto (fun i ↦ ∑ x ∈ s with f x * μ {x} ≠ 0, f x * R i {x}) l
      (𝓝 (∑ x ∈ s with f x * μ {x} ≠ 0, f x * μ {x})) :=
    tendsto_finsetSum _ fun x hx ↦ ENNReal.Tendsto.const_mul (hR x)
      (.inl (right_ne_zero_of_mul (Finset.mem_filter.1 hx).2))
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf (.of_forall fun i ↦ ?_)
  rw [lintegral_countable']
  exact sum_le_tsum _

/-- On a countable space with measurable singletons, if the masses `R i {x}` tend to `μ {x}` along a
filter for every point `x`, then `μ s ≤ liminf (R i s)` for every set `s`. -/
theorem measure_le_liminf_of_tendsto_measure_singleton [Countable α] {ι : Type*}
    {l : Filter ι} {R : ι → Measure α} (hR : ∀ x, Tendsto (fun i ↦ R i {x}) l (𝓝 (μ {x})))
    (s : Set α) : μ s ≤ liminf (fun i ↦ R i s) l := by
  simpa [lintegral_indicator_one s.to_countable.measurableSet] using
    lintegral_le_liminf_of_tendsto_measure_singleton hR (s.indicator 1)

/-- On a countable space with measurable singletons, if the masses `R i {x}` tend to `μ {x}` along a
filter for every point `x`, and `R i s ≤ c` frequently along the filter, then `μ s ≤ c`. -/
theorem measure_le_of_tendsto_measure_singleton [Countable α] {ι : Type*} {l : Filter ι}
    {R : ι → Measure α} (hR : ∀ x, Tendsto (fun i ↦ R i {x}) l (𝓝 (μ {x}))) {s : Set α} {c : ℝ≥0∞}
    (hc : ∃ᶠ i in l, R i s ≤ c) : μ s ≤ c :=
  (measure_le_liminf_of_tendsto_measure_singleton hR s).trans (liminf_le_of_frequently_le' hc)

/-- On a countable space with measurable singletons, if every point has finite mass, the integral
of the inverse of the masses of the points is the number of points of nonzero mass. -/
theorem lintegral_inv_measure_singleton [Countable α] (hμ : ∀ x, μ {x} ≠ ∞) :
    ∫⁻ x, (μ {x})⁻¹ ∂μ = {x | μ {x} ≠ 0}.encard := by
  classical
  rw [lintegral_countable', ← ENNReal.tsum_set_one, tsum_subtype {x | μ {x} ≠ 0} fun _ ↦ 1]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : μ {x} = 0
  · simp [hx]
  · simp [hx, ENNReal.inv_mul_cancel hx (hμ x)]

/-- On the product of a countable space and a finite type, both with measurable singletons, the
integral of any function is the iterated sum over the points. -/
theorem lintegral_prod_eq_tsum_sum [Countable α] {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ : Measure (α × β)) (f : α × β → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑' a, ∑ b, f (a, b) * μ {(a, b)} := by
  simp_rw [lintegral_countable', tsum_prod', tsum_fintype]

end MeasurableSingletonClass

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- The integral of a function of a map `φ` with values in a finite type is the sum, over the
values `i`, of the value at `i` times the mass of the fibre of `i`. -/
lemma lintegral_comp_eq_sum_measure_preimage_singleton {κ : Type*} [Fintype κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] {φ : α → κ} (hφ : AEMeasurable φ μ)
    (g : κ → ℝ≥0∞) :
    ∫⁻ x, g (φ x) ∂μ = ∑ i, g i * μ (φ ⁻¹' {i}) := by
  rw [← lintegral_map' (measurable_of_finite g).aemeasurable hφ, lintegral_fintype]
  simp_rw [Measure.map_apply_of_aemeasurable hφ (measurableSet_singleton _)]

/-- The integrals of `f` over the fibres of `φ` above the points of a finite set `s` sum to the
integral of `f` over the preimage of `s`. The fibres are measurable, and `f` is any function with
values in `ℝ≥0∞`. -/
lemma sum_setLIntegral_preimage_singleton {κ : Type*} {φ : α → κ} (s : Finset κ)
    (hφ : ∀ i ∈ s, MeasurableSet (φ ⁻¹' {i})) (f : α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x in φ ⁻¹' {i}, f x ∂μ = ∫⁻ x in φ ⁻¹' ↑s, f x ∂μ := by
  rw [← lintegral_biUnion_finset (fun i _ j _ hij ↦
    (Set.disjoint_singleton.2 hij).preimage φ) hφ, ← Set.biUnion_preimage_singleton]
  simp only [Finset.mem_coe]

end MeasureTheory
