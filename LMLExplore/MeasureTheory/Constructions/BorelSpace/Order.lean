/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.MeasureTheory.OuterMeasure.Basic

/-!
# Measurability of semicontinuous, monotone and rank functions, and masses of intervals

A function `f` that is upper semicontinuous on a set `s` is measurable along every measurable map
`g` with values in `s`: `f ∘ g` is measurable. This extends `UpperSemicontinuous.measurable` from
the whole space to a set, through the restriction of `f` to `s`.

A function that is monotone, or antitone, on a measurable set, and equal to a measurable function
outside of this set, is measurable. This extends `Monotone.measurable` and `Antitone.measurable`
from the whole space to a set.

A function of finitely many random variables with values in a partial order that only depends on
the order of their values, such as a function of their ranks, is measurable.

The lower tail `x ↦ μ (Iic x)` of a measure on a linear order with an order-closed topology whose
open sets are measurable is monotone, hence measurable. If the topology is also second countable,
then the points `x > a` with `μ (a, x] = 0` form a null set. On a dense linear order with a
second-countable order topology, the upper tails `μ (Ioi x)` at the points `x > a`, if they are
finite, determine the measure on `Ioi a`.

## Main statements

* `UpperSemicontinuousOn.measurable_comp`: if `f` is upper semicontinuous on `s` and `g` is a
  measurable map with values in `s`, then `f ∘ g` is measurable.
* `MonotoneOn.measurable_of_eqOn_compl`, `AntitoneOn.measurable_of_eqOn_compl`: a function that is
  monotone, or antitone, on a measurable set `s`, and equal to a measurable function on `sᶜ`, is
  measurable.
* `MeasureTheory.measurable_of_forall_le_iff`: a function that only depends on the comparisons
  `X i ω ≤ X k ω` between finitely many measurable functions `X i`, with values in a partial order
  with a second-countable order-closed topology whose open sets are measurable, is measurable.
* `MeasureTheory.measurable_measure_Iic`: `x ↦ μ (Iic x)` is measurable, for every measure `μ` on a
  linear order with an order-closed topology whose open sets are measurable.
* `MeasureTheory.ae_restrict_Ioi_measure_Ioc_ne_zero`: `μ (a, x] ≠ 0` for `μ`-almost every `x > a`,
  for every measure `μ` on a linear order with a second-countable order-closed topology whose open
  sets are measurable.
* `MeasureTheory.Measure.restrict_Ioi_eq_of_forall_measure_Ioi_eq`: two measures on a dense linear
  order with a second-countable order topology that give the same finite mass to every ray `Ioi x`,
  `x > a`, are equal on `Ioi a`.

## Implementation notes

The measurability of functions that are monotone on a set is adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Constructions/BorelSpace/Order.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and that of functions of the comparisons from
`EValuesResearch/Results/DistributionBands/Chaining.lean` there, at the same commit.
-/

public section

open scoped ENNReal

variable {α δ γ : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [LinearOrder δ] [TopologicalSpace δ] [OrderTopology δ] [SecondCountableTopology δ]
  [MeasurableSpace δ] [BorelSpace δ] {mγ : MeasurableSpace γ}

/-- A function upper semicontinuous on a set `s` is measurable along every measurable map with
values in `s`. -/
theorem UpperSemicontinuousOn.measurable_comp {f : α → δ} {s : Set α}
    (hf : UpperSemicontinuousOn f s) {g : γ → α} (hg : Measurable g) (hgs : ∀ x, g x ∈ s) :
    Measurable (f ∘ g) :=
  (upperSemicontinuous_restrict_iff.2 hf).measurable.comp (hg.subtype_mk (h := hgs))

section MonotoneOn

variable [LinearOrder α] [OrderClosedTopology α] {f g : α → δ} {s : Set α}

/-- A function that is monotone on a measurable set `s`, and equal to a measurable function outside
of `s`, is measurable. -/
theorem MonotoneOn.measurable_of_eqOn_compl (hf : MonotoneOn f s) (hs : MeasurableSet s)
    (hg : Measurable g) (hfg : Set.EqOn f g sᶜ) : Measurable f := by
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · -- `s.domRestrict f` unfolds to `fun x : s ↦ f x`
    exact (Set.monotoneOn_iff_monotone.1 hf).measurable
  · rw [Set.domRestrict_eq_domRestrict_iff.2 hfg]
    exact hg.comp measurable_subtypeVal

/-- A function that is antitone on a measurable set `s`, and equal to a measurable function outside
of `s`, is measurable. -/
theorem AntitoneOn.measurable_of_eqOn_compl (hf : AntitoneOn f s) (hs : MeasurableSet s)
    (hg : Measurable g) (hfg : Set.EqOn f g sᶜ) : Measurable f :=
  -- `δᵒᵈ` has the measurable sets of `δ`, so this is the statement for `toDual ∘ f`
  MonotoneOn.measurable_of_eqOn_compl (δ := δᵒᵈ) hf.dual_right hs hg hfg

end MonotoneOn

/-- **A function that only depends on the order of finitely many random variables is measurable.**
Let `X i` be finitely many measurable functions with values in a partial order. If `f ω = f ω'` as
soon as all the comparisons `X i ω ≤ X k ω` and `X i ω' ≤ X k ω'` have the same answers, then `f` is
measurable. This applies to the functions of the ranks. -/
theorem MeasureTheory.measurable_of_forall_le_iff {ι Ω β : Type*} [Finite ι]
    {mΩ : MeasurableSpace Ω} [PartialOrder β] [TopologicalSpace β] [OrderClosedTopology β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] {X : ι → Ω → β}
    (hX : ∀ i, Measurable (X i)) {f : Ω → γ}
    (hf : ∀ ω ω', (∀ i k, X i ω ≤ X k ω ↔ X i ω' ≤ X k ω') → f ω = f ω') : Measurable f := by
  rcases isEmpty_or_nonempty Ω with h | ⟨⟨ω₀⟩⟩
  · exact Subsingleton.measurable
  -- `f` is a function of the answers to the comparisons, which have finitely many values
  have hle : Measurable fun ω i k ↦ X i ω ≤ X k ω :=
    .of_eval fun i ↦ .of_eval fun k ↦ measurableSet_setOfPred.1 (measurableSet_le (hX i) (hX k))
  have hfac : f.FactorsThrough fun ω i k ↦ X i ω ≤ X k ω := fun ω ω' h ↦
    hf ω ω' fun i k ↦ iff_of_eq (congrFun₂ h i k)
  rw [← hfac.extend_comp fun _ ↦ f ω₀]
  exact (measurable_of_countable _).comp hle

namespace MeasureTheory

/-- The lower tail `x ↦ μ (Iic x)` is measurable, for every measure `μ` on a linear order with an
order-closed topology whose open sets are measurable. -/
theorem measurable_measure_Iic {β : Type*} [LinearOrder β] [TopologicalSpace β]
    [OrderClosedTopology β] [MeasurableSpace β] [OpensMeasurableSpace β] (μ : Measure β) :
    Measurable fun x ↦ μ (Set.Iic x) :=
  Monotone.measurable fun _ _ h ↦ measure_mono (Set.Iic_subset_Iic.2 h)

/-- For a measure `μ` on a linear order with a second-countable order-closed topology whose open
sets are measurable, `μ`-almost every `x > a` satisfies `μ (a, x] ≠ 0`. -/
lemma ae_restrict_Ioi_measure_Ioc_ne_zero {α : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure α) (a : α) : ∀ᵐ x ∂(μ.restrict (Set.Ioi a)), μ (Set.Ioc a x) ≠ 0 := by
  rw [ae_iff]
  refine measure_null_of_forall_measure_Iic_eq_zero fun x hx ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic]
  simpa using hx

/-- Two measures on a dense linear order with a second-countable order topology are equal on the ray
`Ioi a` if they give the same finite mass to every ray `Ioi x` with `x > a`. The mass of `Ioi a` may
be infinite. -/
theorem Measure.restrict_Ioi_eq_of_forall_measure_Ioi_eq {α : Type*} [TopologicalSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α] [DenselyOrdered α]
    [MeasurableSpace α] [BorelSpace α] {μ ν : Measure α} {a : α}
    (hμ : ∀ x > a, μ (Set.Ioi x) ≠ ∞) (h : ∀ x > a, μ (Set.Ioi x) = ν (Set.Ioi x)) :
    μ.restrict (Set.Ioi a) = ν.restrict (Set.Ioi a) := by
  -- the ray `Ioi a` is the union of countably many rays `Ioi x`, `x > a`, of finite mass
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense α
  have hU : Set.Ioi a = ⋃ x ∈ D ∩ Set.Ioi a, Set.Ioi x := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hxy⟩ ↦ hx.2.trans hxy⟩
    obtain ⟨x, hx, hax, hxy⟩ := hDd.exists_between hy
    exact ⟨x, ⟨hx, hax⟩, hxy⟩
  rw [hU, restrict_biUnion_congr (hD.mono Set.inter_subset_left)]
  intro x hx
  have : IsFiniteMeasure (μ.restrict (Set.Ioi x)) := isFiniteMeasure_restrict.2 (hμ x hx.2)
  refine ext_of_generate_finite (Set.range Set.Ioi)
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi α)) isPiSystem_Ioi ?_
    (by simpa using h x hx.2)
  rintro _ ⟨y, rfl⟩
  rw [restrict_apply measurableSet_Ioi, restrict_apply measurableSet_Ioi, Set.Ioi_inter_Ioi]
  exact h _ (lt_sup_of_lt_right hx.2)

end MeasureTheory
