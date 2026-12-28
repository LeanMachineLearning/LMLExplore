/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Measures and cardinals

This file contains a result on the points of a set that is not null, and bounds on the number of
measures on a countably generated space.

Some constructions of sets that are not measurable go by transfinite induction along a family of
points which is not null, while the points before any given one form a null set. For Lebesgue
measure, the continuum hypothesis gives such a family indexed by the countable ordinals. This file
proves in ZFC that every set that is not null contains such a family, indexed by some well-order.

A countably generated measurable space, for instance a standard Borel space, has at most continuum
many s-finite measures. A finite measure is determined by its values on countably many sets, and an
s-finite measure is the sum of a sequence of finite measures. In particular the finite measures, the
probability measures and the σ-finite measures are at most continuum many. The space itself can have
more points: with the σ-algebra `⊥`, every type is countably generated.

As the finite measures are at most continuum many, they are the values of a function on the real
numbers, which can take each of these values at arbitrarily large real numbers.

## Main statements

* `MeasureTheory.exists_injective_measure_range_ne_zero_forall_measure_image_Iio_eq_zero`: a set
  that is not null contains an injective family of points, indexed by a well-order, whose range is
  not null and whose initial segments are null.
* `MeasureTheory.mk_setOf_isFiniteMeasure_le_continuum`: a countably generated space has at most
  continuum many finite measures.
* `MeasureTheory.exists_forall_isFiniteMeasure_frequently_eq`: on a countably generated space, some
  function from `ℝ` to the finite measures takes every finite measure as a value at arbitrarily
  large real numbers.
* `MeasureTheory.mk_setOf_sfinite_le_continuum`: a countably generated space has at most continuum
  many s-finite measures.

## Implementation notes

The range of the family of points has the least cardinality among the subsets of the given set that
are not null, and the well-order has the least order type for this cardinality, so that each of its
initial segments has a smaller cardinality.

The statement on families of points is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/NullSetFamily.lean`, and the statement on
finite measures from
`EValuesResearch/ForLMLExplore/MeasureTheory/Measure/FiniteMeasureCardinality.lean`, both in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The proof of
`MeasureTheory.exists_forall_isFiniteMeasure_frequently_eq`, with fractional parts as codes, is
adapted from a step of `exists_lordenDelay_eq_one_not_hasSureCertificate` in
`EValuesResearch/Results/DelayCertificates.lean` of the same project at the same commit, where the
measures are probability measures.
-/

public section

open Cardinal Filter Function Set

universe u

namespace MeasureTheory

/-- **A well-ordered family that is not null, with null initial segments.** For a measure `μ` and a
set `s` with `μ s ≠ 0`, measurable or not, there is an injective family `x` of points of `s`,
indexed by a well-order, whose range is not null, while its initial segments `x '' Iio a` are null.

For a nonzero measure, `s` can be the whole space. When `μ s` is finite, so is the measure of the
range. When `μ` has value zero on singletons, the segments `x '' Iic a` are null too
(`MeasureTheory.insert_ae_eq_self`). -/
theorem exists_injective_measure_range_ne_zero_forall_measure_image_Iio_eq_zero {X : Type u}
    {mX : MeasurableSpace X} {μ : Measure X} {s : Set X} (hs : μ s ≠ 0) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (x : A → X), Injective x ∧
      range x ⊆ s ∧ μ (range x) ≠ 0 ∧ ∀ a, μ (x '' Iio a) = 0 := by
  obtain ⟨t, ht⟩ := exists_minimalFor_of_wellFoundedLT (fun t ↦ t ⊆ s ∧ μ t ≠ 0) (fun t ↦ #t)
    ⟨s, subset_rfl, hs⟩
  obtain ⟨_, _, h_ord⟩ := exists_ord_eq_type_lt t
  refine ⟨t, ‹_›, ‹_›, (↑), Subtype.val_injective, by simpa using ht.prop.1,
    by simpa using ht.prop.2, fun a ↦ ?_⟩
  by_contra h
  refine ht.not_prop_of_lt ?_ ⟨(Subtype.coe_image_subset t _).trans ht.prop.1, h⟩
  simpa only [mk_image_eq Subtype.val_injective] using mk_Iio_lt a h_ord

section CountablyGenerated

variable {α : Type*} {mα : MeasurableSpace α} [MeasurableSpace.CountablyGenerated α]

/-- A countably generated measurable space has at most continuum many finite measures. -/
theorem mk_setOf_isFiniteMeasure_le_continuum : #{μ : Measure α | IsFiniteMeasure μ} ≤ 𝔠 := by
  obtain ⟨A, -, hA⟩ := exists_seq_measurableSet_ext (α := α)
  have hinj : Function.Injective
      fun (μ : {μ : Measure α | IsFiniteMeasure μ}) n ↦ (μ : Measure α).real (A n) := by
    intro ⟨μ, (hμ : IsFiniteMeasure μ)⟩ ⟨ν, (hν : IsFiniteMeasure ν)⟩ h
    exact Subtype.ext (hA μ ν fun n ↦ (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (measure_ne_top _ _)).1 (congrFun h n))
  simpa [mk_real] using lift_mk_le_lift_mk_of_injective hinj

/-- **The finite measures along the real numbers.** On a countably generated measurable space, there
is a family `f γ`, `γ : ℝ`, of finite measures such that every finite measure is equal to `f γ` for
arbitrarily large `γ`. -/
theorem exists_forall_isFiniteMeasure_frequently_eq :
    ∃ f : ℝ → Measure α, (∀ γ, IsFiniteMeasure (f γ)) ∧
      ∀ (μ : Measure α) [IsFiniteMeasure μ], ∃ᶠ γ in atTop, f γ = μ := by
  -- a code of the finite measures by the numbers of `[0, 1)`
  obtain ⟨c⟩ : Nonempty ({μ : Measure α | IsFiniteMeasure μ} ↪ Ico (0 : ℝ) 1) := by
    refine lift_mk_le'.1 ?_
    simpa [mk_Ico_real] using mk_setOf_isFiniteMeasure_le_continuum (α := α)
  have hc : Injective fun μ ↦ (c μ : ℝ) := Subtype.val_injective.comp c.injective
  have : Nonempty {μ : Measure α | IsFiniteMeasure μ} := ⟨0, isFiniteMeasureZero⟩
  -- `f γ` is the measure whose code is the fractional part of `γ`
  refine ⟨fun γ ↦ (invFun (fun μ ↦ (c μ : ℝ)) (Int.fract γ)).val, fun γ ↦ Subtype.property _,
    fun μ hμ ↦ frequently_atTop.2 fun a ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge a
  refine ⟨m + c ⟨μ, hμ⟩, hm.trans (le_add_of_nonneg_right (c ⟨μ, hμ⟩).property.1), ?_⟩
  beta_reduce
  rw [Int.fract_natCast_add, Int.fract_eq_self.2 (c ⟨μ, hμ⟩).property,
    leftInverse_invFun hc ⟨μ, hμ⟩]

/-- **The number of s-finite measures.** A countably generated measurable space has at most
continuum many s-finite measures. -/
theorem mk_setOf_sfinite_le_continuum : #{μ : Measure α | SFinite μ} ≤ 𝔠 := by
  -- every s-finite measure is the sum of a sequence of finite measures
  have hsub : {μ : Measure α | SFinite μ} ⊆
      range fun m : ℕ → {μ : Measure α | IsFiniteMeasure μ} ↦ Measure.sum fun n ↦ (m n).val :=
    fun μ (hμ : SFinite μ) ↦ ⟨fun n ↦ ⟨sfiniteSeq μ n, isFiniteMeasure_sfiniteSeq n⟩,
      sum_sfiniteSeq μ⟩
  calc #{μ : Measure α | SFinite μ}
  _ ≤ #(ℕ → {μ : Measure α | IsFiniteMeasure μ}) := (mk_le_mk_of_subset hsub).trans mk_range_le
  _ = #{μ : Measure α | IsFiniteMeasure μ} ^ ℵ₀ := by simp
  _ ≤ 𝔠 ^ ℵ₀ := power_le_power_right mk_setOf_isFiniteMeasure_le_continuum
  _ = 𝔠 := continuum_power_aleph0

end CountablyGenerated

end MeasureTheory
