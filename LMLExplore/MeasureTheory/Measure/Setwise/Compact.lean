/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Compact
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Sets of measures that are compact for setwise convergence

A set of measures `𝒬` is *setwise compact* (`MeasureTheory.IsSetwiseCompact`) when it is compact
for the coarsest topology on the measures for which the mass `Q s` of every measurable set `s` is a
continuous function of `Q`. The measurable space is arbitrary. For a set of finite measures, this
topology can be replaced by the coarsest one for which the integrals of the bounded measurable
functions are continuous, and compactness in total variation is stronger.

## Main definitions

* `MeasureTheory.IsSetwiseCompact 𝒬`: the image of `𝒬` in the functions on the measurable sets, by
  the map that sends a measure to its values, is compact for the product topology.

## Main statements

* `Set.Finite.isSetwiseCompact`, `MeasureTheory.IsSetwiseCompact.union`: a finite set of measures
  and the union of two setwise compact sets are setwise compact.
* `MeasureTheory.IsSetwiseCompact.exists_topologicalSpace`: a setwise compact set is compact for a
  topology on the measures for which the mass `Q s` of every measurable set `s` is a continuous
  function of `Q`.
* `MeasureTheory.IsSetwiseCompact.exists_forall_measure_univ_le`: the masses of a setwise compact
  set of finite measures are bounded by a finite constant.
* `MeasureTheory.isSetwiseCompact_iff_isCompact_image_integral`: a set of finite measures is setwise
  compact if and only if its image in the functions on the bounded measurable functions, by the map
  that sends a measure to its integrals, is compact for the product topology.
* `MeasureTheory.IsTVCompact.isSetwiseCompact`: a set compact in total variation is setwise compact.

## Implementation notes

Mathlib has no topology on the measures of a measurable space, and the definition does not add one:
the topology of the text is induced by the map that sends a measure to its values on the measurable
sets, so that its compact sets are those with a compact image.
-/

public section

open Set Filter Topology
open LMLExplore (boundedMeasurable)
open scoped ENNReal lp

namespace MeasureTheory

variable {X : Type*} {mX : MeasurableSpace X} {𝒬 : Set (Measure X)}

/-- A set of measures is **setwise compact** when it is compact for the coarsest topology for which
the masses of the measurable sets are continuous: its image in the functions on the measurable sets
is compact for the product topology. -/
def IsSetwiseCompact (𝒬 : Set (Measure X)) : Prop :=
  IsCompact ((fun (Q : Measure X) (s : {s : Set X // MeasurableSet s}) ↦ Q s) '' 𝒬)

/-- The definition of setwise compactness. -/
lemma isSetwiseCompact_iff :
    IsSetwiseCompact 𝒬 ↔
      IsCompact ((fun (Q : Measure X) (s : {s : Set X // MeasurableSet s}) ↦ Q s) '' 𝒬) :=
  Iff.rfl

/-- A finite set of measures is setwise compact. The measures need not be finite. -/
lemma _root_.Set.Finite.isSetwiseCompact (h : 𝒬.Finite) : IsSetwiseCompact 𝒬 :=
  isSetwiseCompact_iff.2 (h.image _).isCompact

/-- The empty set is setwise compact. -/
@[simp]
lemma isSetwiseCompact_empty : IsSetwiseCompact (∅ : Set (Measure X)) :=
  finite_empty.isSetwiseCompact

/-- The union of two setwise compact sets is setwise compact. -/
lemma IsSetwiseCompact.union {𝒬' : Set (Measure X)} (h : IsSetwiseCompact 𝒬)
    (h' : IsSetwiseCompact 𝒬') : IsSetwiseCompact (𝒬 ∪ 𝒬') := by
  rw [isSetwiseCompact_iff, image_union]
  exact (isSetwiseCompact_iff.1 h).union (isSetwiseCompact_iff.1 h')

/-- **A setwise compact set is compact for a topology that makes the masses continuous**: on the
measures there is a topology for which `𝒬` is compact and the mass `Q s` of every measurable set `s`
is a continuous function of `Q`. -/
theorem IsSetwiseCompact.exists_topologicalSpace (h : IsSetwiseCompact 𝒬) :
    ∃ _ : TopologicalSpace (Measure X),
      IsCompact 𝒬 ∧ ∀ s, MeasurableSet s → Continuous fun Q : Measure X ↦ Q s := by
  -- the coarsest topology that makes the masses continuous
  set F : Measure X → {s : Set X // MeasurableSet s} → ℝ≥0∞ := fun Q s ↦ Q s
  let : TopologicalSpace (Measure X) := .induced F inferInstance
  exact ⟨this, (IsInducing.isCompact_iff ⟨rfl⟩).2 (isSetwiseCompact_iff.1 h), fun s hs ↦
    (continuous_apply (⟨s, hs⟩ : {s : Set X // MeasurableSet s})).comp
      (continuous_induced_dom (f := F))⟩

/-- The masses of a setwise compact set of finite measures are bounded by a finite constant. -/
theorem IsSetwiseCompact.exists_forall_measure_univ_le (h : IsSetwiseCompact 𝒬)
    (h𝒬 : ∀ Q ∈ 𝒬, IsFiniteMeasure Q) : ∃ C ≠ ∞, ∀ Q ∈ 𝒬, Q univ ≤ C := by
  rcases 𝒬.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, ENNReal.zero_ne_top, by simp⟩
  obtain ⟨_, h𝒬c, hmass⟩ := h.exists_topologicalSpace
  obtain ⟨R, hR, hmax⟩ := h𝒬c.exists_isMaxOn hne (hmass univ .univ).continuousOn
  have := h𝒬 R hR
  exact ⟨R univ, measure_ne_top R univ, fun Q hQ ↦ hmax hQ⟩

/-- **Setwise compactness and integrals.** A set of finite measures is setwise compact if and only
if it is compact for the coarsest topology for which the integrals of the bounded measurable
functions are continuous. -/
theorem isSetwiseCompact_iff_isCompact_image_integral (h𝒬 : ∀ Q ∈ 𝒬, IsFiniteMeasure Q) :
    IsSetwiseCompact 𝒬 ↔
      IsCompact ((fun Q (f : boundedMeasurable X) ↦ ∫ x, (f : ℓ^∞(X, ℝ)) x ∂Q) '' 𝒬) := by
  constructor <;> intro h
  · -- for a topology that makes the masses continuous, the integrals are continuous
    obtain ⟨_, h, hmass⟩ := h.exists_topologicalSpace
    refine h.image_of_continuousOn fun Q hQ ↦ tendsto_pi_nhds.2 fun f ↦ ?_
    have := h𝒬 Q hQ
    exact tendsto_integral_of_tendsto_measure
      (fun s hs ↦ ((hmass s hs).tendsto Q).mono_left nhdsWithin_le_nhds)
      (boundedMeasurable.measurable f)
      (.of_forall fun _ ↦ ae_of_all _ (boundedMeasurable.abs_apply_le_norm f))
  · -- the masses are the integrals of the indicator functions
    rw [isSetwiseCompact_iff]
    let g (s : {s : Set X // MeasurableSet s}) : boundedMeasurable X :=
      boundedMeasurable.mk (s.val.indicator 1) (measurable_one.indicator s.property) ⟨1, by
        rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ s.val <;> simp [hx]⟩
    have hg (s : {s : Set X // MeasurableSet s}) : ⇑(g s : ℓ^∞(X, ℝ)) = s.val.indicator 1 :=
      boundedMeasurable.coeFn_mk _ _ _
    convert h.image (f := fun t s ↦ ENNReal.ofReal (t (g s))) (continuous_pi fun s ↦
      ENNReal.continuous_ofReal.comp (continuous_apply (g s))) using 1
    rw [image_image]
    refine image_congr fun Q hQ ↦ funext fun s ↦ ?_
    have := h𝒬 Q hQ
    simp only [hg, integral_indicator_one s.property]
    exact (ofReal_measureReal (measure_ne_top Q s)).symm

/-- **A set compact in total variation is setwise compact.** -/
theorem IsTVCompact.isSetwiseCompact (h : IsTVCompact 𝒬) : IsSetwiseCompact 𝒬 := by
  obtain ⟨K, _, _, κ, rfl, hκ⟩ := h.exists_compactSpace
  rw [isSetwiseCompact_iff, ← range_comp]
  exact isCompact_range (continuous_pi fun s ↦ continuous_measure_of_etvDist_le_mul_edist
    ENNReal.one_ne_top (fun k k' ↦ by rw [one_mul, hκ]) s.property)

end MeasureTheory
