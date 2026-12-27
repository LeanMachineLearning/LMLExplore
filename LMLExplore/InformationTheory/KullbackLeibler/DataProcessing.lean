/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Statlib.Divergence.FDiv.Trim
import Statlib.Divergence.KullbackLeibler.Basic
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# The relative entropy between images as a function of the generated σ-algebra

The relative entropy between the images of two finite measures under a measurable map `f` only
depends on the σ-algebra pulled back along `f`, and it increases with it. The data-processing
inequality `InformationTheory.klDiv_map_le` compares `f` with the identity. Here two maps to
different spaces are compared, neither of which has to be a function of the other.

## Main statements

* `InformationTheory.klDiv_trim_eq_klDiv_map`: the relative entropy between the restrictions of two
  finite measures to the σ-algebra pulled back along a measurable map is the one between their
  images under this map.
* `InformationTheory.klDiv_map_le_klDiv_map_of_comap_le`: if the σ-algebra pulled back along `f` is
  contained in the one pulled back along `g`, the relative entropy between the images under `f` is
  at most that between the images under `g`.
* `InformationTheory.klDiv_map_eq_klDiv_map_of_comap_eq`: if the two σ-algebras are equal, so are
  the relative entropies.
* `InformationTheory.klDiv_map_prodMk_le_of_comap_le`: conditioning increases the relative entropy
  to a fixed law. The relative entropy of the law of `(f, X)` with respect to the product of the law
  of `f` and of a fixed measure increases with the σ-algebra pulled back along `f`.
* `InformationTheory.klDiv_trim_of_eq`: the restrictions of two measures to a σ-algebra equal to
  the ambient one have the relative entropy of the measures.
-/

public section

open MeasureTheory ProbabilityTheory

namespace InformationTheory

variable {α β γ 𝓨 : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {m𝓨 : MeasurableSpace 𝓨} {f : α → β} {g : α → γ}

/-- The relative entropy between the restrictions of two finite measures `μ` and `ν` to a σ-algebra
`m`, equal to the one pulled back along a measurable map `f`, is the relative entropy between the
images of `μ` and `ν` under `f`. -/
theorem klDiv_trim_eq_klDiv_map {Ω : Type*} {m mΩ : MeasurableSpace Ω} (μ ν : Measure Ω)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Ω → β} (hf : Measurable f) (hm : m = mβ.comap f)
    (h : m ≤ mΩ) :
    klDiv (μ.trim h) (ν.trim h) = klDiv (μ.map f) (ν.map f) := by
  subst hm
  rw [klDiv_eq_fDiv, klDiv_eq_fDiv, fDiv_map_eq_fDiv_trim hf]

/-- **Data processing for two maps.** If the σ-algebra pulled back along the measurable map `f` is
contained in the one pulled back along the measurable map `g`, then the relative entropy between the
images under `f` of two finite measures is at most that between their images under `g`. -/
theorem klDiv_map_le_klDiv_map_of_comap_le (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hf : Measurable f) (hg : Measurable g) (h : mβ.comap f ≤ mγ.comap g) :
    klDiv (μ.map f) (ν.map f) ≤ klDiv (μ.map g) (ν.map g) := by
  rw [← klDiv_trim_eq_klDiv_map μ ν hf rfl hf.comap_le,
    ← klDiv_trim_eq_klDiv_map μ ν hg rfl hg.comap_le]
  exact klDiv_trim_mono μ ν h hg.comap_le

/-- If two measurable maps pull back the same σ-algebra, then the relative entropies between the
images of two finite measures under these maps are equal. -/
theorem klDiv_map_eq_klDiv_map_of_comap_eq (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hf : Measurable f) (hg : Measurable g) (h : mβ.comap f = mγ.comap g) :
    klDiv (μ.map f) (ν.map f) = klDiv (μ.map g) (ν.map g) :=
  le_antisymm (klDiv_map_le_klDiv_map_of_comap_le μ ν hf hg h.le)
    (klDiv_map_le_klDiv_map_of_comap_le μ ν hg hf h.ge)

/-- The relative entropy of the joint law of `f` and `X` with respect to the product of the law of
`f` and of `ν`, as a relative entropy between images of measures on `α × 𝓨` that do not depend on
`f`. -/
private lemma klDiv_map_prodMk_eq (μ : Measure α) (ν : Measure 𝓨)
    [IsFiniteMeasure ν] (hf : Measurable f) {X : α → 𝓨} (hX : Measurable X) :
    klDiv (μ.map fun a ↦ (f a, X a)) ((μ.map f).prod ν) =
      klDiv ((μ.map fun a ↦ (a, X a)).map (Prod.map f id)) ((μ.prod ν).map (Prod.map f id)) := by
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id,
    Measure.map_map (hf.prodMap measurable_id) (by fun_prop)]
  simp only [Function.comp_def, Prod.map_apply, id_eq]

/-- **Conditioning increases the relative entropy to a fixed law.** Let `f`, `g` and `X` be
measurable maps on a space with a finite measure `μ`, and `ν` a finite measure. If the σ-algebra
pulled back along `f` is contained in the one pulled back along `g`, then the relative entropy of
the joint law of `f` and `X` with respect to the product of the law of `f` and of `ν` is at most the
same quantity for `g`. -/
theorem klDiv_map_prodMk_le_of_comap_le (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure 𝓨)
    [IsFiniteMeasure ν] (hf : Measurable f) (hg : Measurable g) (h : mβ.comap f ≤ mγ.comap g)
    {X : α → 𝓨} (hX : Measurable X) :
    klDiv (μ.map fun a ↦ (f a, X a)) ((μ.map f).prod ν) ≤
      klDiv (μ.map fun a ↦ (g a, X a)) ((μ.map g).prod ν) := by
  rw [klDiv_map_prodMk_eq μ ν hf hX, klDiv_map_prodMk_eq μ ν hg hX]
  refine klDiv_map_le_klDiv_map_of_comap_le _ _ (hf.prodMap measurable_id)
    (hg.prodMap measurable_id) ?_
  rw [Prod.instMeasurableSpace, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
    MeasurableSpace.comap_prodMap]
  exact sup_le_sup_right (MeasurableSpace.comap_mono h) _

/-- The relative entropy between the restrictions of two measures to a σ-algebra that is equal to
the ambient one is the relative entropy between the measures. -/
theorem klDiv_trim_of_eq (μ ν : Measure α) {m : MeasurableSpace α} (hm : m = mα) :
    klDiv (μ.trim hm.le) (ν.trim hm.le) = klDiv μ ν := by
  subst hm
  simp

end InformationTheory
