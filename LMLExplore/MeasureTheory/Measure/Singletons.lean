/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measures through their masses on points

Facts about measures read off their masses on points: a Dirac mass is absolutely continuous with
respect to the measures that charge its point; on a countable space, absolute continuity is read
off the points, the total mass is the sum of the masses of the points, and a finite measure puts
arbitrarily small mass off some finite set; if there are at least two points, a measure that charges
every point charges the complement of each point; on a finite type, the masses of the points under a
finite measure that charges every point have a positive lower bound; on a countable additive monoid
with an antidiagonal (such as `ℕ`), the law of the sum of the coordinates of a measure on pairs
gives a point `s` the total mass of the pairs with sum `s`; and on a finite type, for a finite
measure `ν`, `a ↦ p a / ν{a}` has `ν`-integral at most `∑ a, p a`, and is a density of the vector
`p` with respect to `ν`, of total `ν`-integral `∑ a, p a`, when `ν` charges every point. On a
countable space, the measure of density `x ↦ μ {x} / ν {x}` with respect to `ν` is at most `μ`, and
it is `μ` if `μ ≪ ν` and the points have finite mass under `ν`. On a countable space with measurable
singletons, measures are ordered as their masses on points.

## Main statements

* `MeasureTheory.Measure.dirac_absolutelyContinuous_iff`: `dirac x ≪ μ` exactly when `μ {x} ≠ 0`.
* `MeasureTheory.Measure.absolutelyContinuous_iff_forall_singleton`: on a countable space, `μ ≪ ν`
  exactly when every point of mass `0` under `ν` has mass `0` under `μ`.
* `MeasureTheory.Measure.tsum_measure_singleton`: on a countable space with measurable singletons,
  the masses of the points sum to the total mass.
* `MeasureTheory.measure_compl_singleton_ne_zero`: if there are at least two points, a measure that
  charges every point charges the complement of each point.
* `MeasureTheory.Measure.map_add_singleton_eq_sum_antidiagonal`: the mass of `{s}` under the law of
  `x.1 + x.2` is `∑ x ∈ antidiagonal s, μ {x}`.
* `MeasureTheory.Measure.le_iff_singleton`: on a countable space with measurable singletons, `μ ≤ ν`
  exactly when `μ {x} ≤ ν {x}` for every `x`.
* `MeasureTheory.Measure.withDensity_measure_singleton_div_le`,
  `MeasureTheory.Measure.withDensity_measure_singleton_div_eq`: on a countable space, the measure of
  density `x ↦ μ {x} / ν {x}` with respect to `ν` is at most `μ`, with equality if `μ ≪ ν` and
  `ν {x} ≠ ∞` for every `x`.
* `MeasureTheory.exists_finset_measureReal_compl_lt`: on a countable space, a finite measure puts
  arbitrarily small mass off some finite set.
* `MeasureTheory.exists_pos_forall_le_measureReal_singleton`: on a finite type, the masses of the
  points under a finite measure that charges every point are at least some `q > 0`.
* `MeasureTheory.lintegral_ofReal_div_measureReal_le`,
  `MeasureTheory.lintegral_ofReal_div_measureReal_eq`: for a nonnegative vector `p`,
  `a ↦ p a / ν{a}` has `ν`-integral at most `∑ a, p a`, with equality if `ν` charges every point.
-/

public section

open Set Finset
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The Dirac mass at `x` is absolutely continuous with respect to a measure exactly when this
measure charges `{x}`. The singleton `{x}` need not be measurable. -/
theorem dirac_absolutelyContinuous_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {x : α} :
    dirac x ≪ μ ↔ μ {x} ≠ 0 := by
  refine ⟨fun h hx ↦ ?_, fun hx ↦ .mk fun s hs hs0 ↦ ?_⟩
  · simpa [dirac_apply_of_mem (mem_singleton x)] using h hx
  · rw [dirac_apply' _ hs, indicator_of_notMem]
    exact fun hxs ↦ hx (measure_mono_null (singleton_subset_iff.2 hxs) hs0)

/-- On a countable space, `μ` is absolutely continuous with respect to `ν` exactly when every point
of mass `0` under `ν` has mass `0` under `μ`. The singletons need not be measurable. -/
theorem absolutelyContinuous_iff_forall_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    {μ ν : Measure α} : μ ≪ ν ↔ ∀ x, ν {x} = 0 → μ {x} = 0 :=
  ⟨fun h _ hx ↦ h hx, fun h s hs ↦ (measure_null_iff_singleton s.to_countable).2 fun x hx ↦
    h x ((measure_null_iff_singleton s.to_countable).1 hs x hx)⟩

/-- On a countable space with measurable singletons, the masses of the points sum to the total
mass. -/
@[simp]
theorem tsum_measure_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) : ∑' x, μ {x} = μ univ := by
  simpa using μ.tsum_indicator_apply_singleton univ .univ

/-- On a countable additive monoid with an antidiagonal, the mass of a point `s` under the law of
the sum of the coordinates is the sum of the masses of the pairs with sum `s`. -/
theorem map_add_singleton_eq_sum_antidiagonal {M : Type*} [AddMonoid M] [HasAntidiagonal M]
    [MeasurableSpace M] [Countable M] [MeasurableSingletonClass M] (μ : Measure (M × M)) (s : M) :
    μ.map (fun x ↦ x.1 + x.2) {s} = ∑ x ∈ antidiagonal s, μ {x} := by
  rw [map_apply (measurable_of_countable _) (measurableSet_singleton s), sum_measure_singleton]
  congr 1
  ext x
  simp

section RatioOfMasses

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]

/-- On a countable space with measurable singletons, a measure `μ` is at most `ν` if and only if it
is on singletons. This is the order version of Mathlib's `Measure.ext_iff_singleton`. -/
theorem le_iff_singleton {μ ν : Measure α} : μ ≤ ν ↔ ∀ x, μ {x} ≤ ν {x} := by
  refine ⟨fun h x ↦ h {x}, fun h ↦ Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [← tsum_indicator_apply_singleton μ s hs, ← tsum_indicator_apply_singleton ν s hs]
  exact tsum_le_tsum fun x ↦ indicator_le_indicator (h x)

/-- On a countable space, the measure whose density with respect to `ν` is the ratio
`x ↦ μ {x} / ν {x}` of the masses of the points is at most `μ`, for any measures `μ` and `ν`. -/
theorem withDensity_measure_singleton_div_le (μ ν : Measure α) :
    ν.withDensity (fun x ↦ μ {x} / ν {x}) ≤ μ := by
  refine le_iff_singleton.2 fun x ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  exact ENNReal.mul_le_of_le_div le_rfl

/-- On a countable space, a measure `μ` that is absolutely continuous with respect to `ν` has the
ratio `x ↦ μ {x} / ν {x}` of the masses of the points as density with respect to `ν`, if every point
has finite mass under `ν`. -/
theorem withDensity_measure_singleton_div_eq {μ ν : Measure α} (h : μ ≪ ν)
    (hν : ∀ x, ν {x} ≠ ∞) : ν.withDensity (fun x ↦ μ {x} / ν {x}) = μ := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  exact ENNReal.div_mul_cancel' (fun h0 ↦ h h0) fun htop ↦ absurd htop (hν x)

end RatioOfMasses

end MeasureTheory.Measure

namespace MeasureTheory

/-- On a type with at least two points, a measure that charges every point charges the complement of
each point. -/
theorem measure_compl_singleton_ne_zero {α : Type*} {_ : MeasurableSpace α} [Nontrivial α]
    {μ : Measure α} (hμ : ∀ x, μ {x} ≠ 0) (a : α) : μ {a}ᶜ ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_ne a
  exact fun h ↦ hμ b (measure_mono_null (by simpa using hb.symm) h)

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]

/-- A point charged by the finite measure `ν` carries the mass `ofReal (x / ν{a}) * ν{a} = ofReal x`
of the density `x / ν{a}`. -/
theorem ofReal_div_measureReal_mul {a : α} (ha : ν {a} ≠ 0) (x : ℝ) :
    ENNReal.ofReal (x / ν.real {a}) * ν {a} = ENNReal.ofReal x := by
  have h0 : ν.real {a} ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).2 ha
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul' measureReal_nonneg,
    div_mul_cancel₀ x h0]

/-- On a countable space with measurable singletons, a finite measure `ν` gives the complement of
some finite set a mass less than any `δ > 0`. -/
theorem exists_finset_measureReal_compl_lt [Countable α] [MeasurableSingletonClass α] {δ : ℝ}
    (hδ : 0 < δ) : ∃ s : Finset α, ν.real (s : Set α)ᶜ < δ := by
  -- the masses `ν s` of the finite sets, partial sums of the masses of the points, tend to `ν univ`
  have h := (ENNReal.tendsto_toReal (measure_ne_top ν univ)).comp
    (ν.tsum_measure_singleton ▸ CompleteLattice.summable.hasSum)
  obtain ⟨s, hs⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ hδ))).exists
  simp only [Function.comp_apply, sum_measure_singleton, ← measureReal_def] at hs
  exact ⟨s, by rw [measureReal_compl s.measurableSet]; linarith⟩

/-- On a finite type, the masses of the points under a finite measure that charges every point are
at least some `q > 0`. The singletons need not be measurable. -/
theorem exists_pos_forall_le_measureReal_singleton [Finite α] (hν : ∀ a, ν {a} ≠ 0) :
    ∃ q, 0 < q ∧ ∀ a, q ≤ ν.real {a} := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact ⟨1, one_pos, fun a ↦ hα.elim a⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min fun a ↦ ν.real {a}
  exact ⟨_, ENNReal.toReal_pos (hν a₀) (measure_ne_top _ _), ha₀⟩

variable [Fintype α] [MeasurableSingletonClass α]

/-- For a nonnegative vector `p`, `a ↦ p a / ν{a}` has `ν`-integral at most `∑ a, p a`. -/
theorem lintegral_ofReal_div_measureReal_le {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    ∫⁻ a, ENNReal.ofReal (p a / ν.real {a}) ∂ν ≤ ENNReal.ofReal (∑ a, p a) := by
  rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp a]
  refine sum_le_sum fun a _ ↦ ?_
  rcases eq_or_ne (ν {a}) 0 with ha | ha
  · simp [ha]
  · rw [ofReal_div_measureReal_mul ha]

/-- If `ν` is finite and charges every point, `a ↦ p a / ν{a}` has `ν`-integral
`∑ a, p a`. -/
theorem lintegral_ofReal_div_measureReal_eq (hν : ∀ a, ν {a} ≠ 0) {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) :
    ∫⁻ a, ENNReal.ofReal (p a / ν.real {a}) ∂ν = ENNReal.ofReal (∑ a, p a) := by
  rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hp a]
  exact sum_congr rfl fun a _ ↦ ofReal_div_measureReal_mul (hν a) _

end MeasureTheory
