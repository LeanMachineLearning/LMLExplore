/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.InformationTheory.KullbackLeibler.Projection
import LMLExplore.InformationTheory.KullbackLeibler.Continuity
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence
import Mathlib.Dynamics.Ergodic.RadonNikodym

/-!
# Symmetries and limits of the relative-entropy projection onto a prescribed law

Let `π` be a finite measure on `Ω`, `f : Ω → X` a measurable map and `μ` a finite measure on `X`.
Tau Ceti's `π.fitLaw f μ` is the measure `π` reweighted along the fibres of `f` by the density of
`μ` with respect to the law `π.map f` of `f`. If `μ ≪ π.map f`, the law of `f` under `π.fitLaw f μ`
is `μ`, and `π.fitLaw f μ` minimizes the relative entropy with respect to `π` among the finite
measures under which `f` has law `μ` (`TauCeti.klDiv_fitLaw_le`). It is the only minimizer if the
minimum is finite (`TauCeti.eq_fitLaw_of_klDiv_le`): Csiszár's I-projection [Csi75]. If `X` is
finite with measurable singletons, `f` is a finite measurable partition of `Ω`, and `μ` prescribes
the masses of its cells `f ⁻¹' {x}`.

This file adds three properties of the projection.
* **Symmetries.** Let `g : Ω → Ω` preserve `π` and act on the values of `f` through a map `g'`, that
  is, `f ∘ g = g' ∘ f` almost everywhere. If `g'` preserves `μ`, then `g` preserves
  `π.fitLaw f μ`. For a countable measurable partition, `g` maps cells into cells, and the condition
  is that the map `g'` of the cells preserves the prescribed masses. The map `g` need not be
  invertible, and neither `μ ≪ π.map f` nor a finite relative entropy is needed. For maps `f` that
  have no such `g'`, the projection onto the joint law of the `f ∘ t`, for `t` in a set of maps
  stable under the composition with `g`, is invariant under `g`.
* **Divergence to the projection.** If `f` generates the σ-algebra of `Ω` up to `π`-null sets, the
  divergence from a measure `Q ≪ π` to `π.fitLaw f μ` is the divergence from the law of `f` under
  `Q` to `μ`. The measure `μ` need not be dominated by `π.map f`: the part of `μ` that is dominated
  by `π.map f` is the law of `f` under `π.fitLaw f μ`.
* **Limits.** For a finite measurable partition, the relative entropies of the projections with
  respect to the reference measures converge when the masses of the cells and the prescribed masses
  converge, if the limit of the reference measures charges the cells with a prescribed mass that is
  not eventually `0`.

## Main statements

* `MeasureTheory.MeasurePreserving.fitLaw`: the symmetries of the projection, for a measurable map
  to any measurable space.
* `MeasureTheory.MeasurePreserving.fitLaw_of_measure_preimage_singleton`: the symmetries for a
  countable measurable partition.
* `MeasureTheory.MeasurePreserving.fitLaw_of_forall_comp_mem`: the projection onto the joint law,
  under a measure that `g` preserves, of the compositions of `f` with the maps of a set stable under
  the composition with `g`.
* `ProbabilityTheory.klIntegral_fitLaw_right`: for a measurable map `f` that generates the σ-algebra
  up to `π`-null sets, a finite measure `μ` with a Lebesgue decomposition with respect to `π.map f`,
  and an s-finite `Q ≪ π`, `klIntegral Q (π.fitLaw f μ) = klIntegral (Q.map f) μ`.
* `InformationTheory.tendsto_klDiv_fitLaw`: for a finite measurable partition, the relative
  entropies of the projections converge when the masses of the cells and the prescribed masses
  converge and every cell of mass `0` under the limit has eventually the prescribed mass `0`.

## Implementation notes

`MeasureTheory.MeasurePreserving.fitLaw` is adapted from
`MeasureTheory.Measure.map_fitLaw_map_eq_self` in
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/FiniteTilt.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There `μ` is the law of `f` under a measure that
`g` preserves, the relative entropy of `μ` with respect to `π.map f` is finite, and the proof goes
through the uniqueness of the projection. Here the density of `μ` with respect to `π.map f` is
invariant by `g'`, as the density of two finite invariant measures
(`MeasureTheory.MeasurePreserving.rnDeriv_comp_aeEq`), and no relative entropy appears.

`ProbabilityTheory.klIntegral_fitLaw_right` is adapted from
`EValuesResearch/Results/ExplicitEProcesses/Refining.lean` in the same project at commit `d64e10e`,
where `f` is the sequence of the cells of a sequence of finite partitions.

## References

* [Csi75] I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*, Annals of Probability 3 (1975), 146–158.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {Ω X : Type*} {mΩ : MeasurableSpace Ω} {mX : MeasurableSpace X} {f : Ω → X}
  {π : Measure Ω} {μ : Measure X} [IsFiniteMeasure π] [IsFiniteMeasure μ]

namespace MeasureTheory.MeasurePreserving

variable {g : Ω → Ω} {g' : X → X}

/-- **Symmetries of the relative-entropy projection.** Let `π` and `μ` be finite measures and `f` a
measurable map. If `g` preserves `π`, `g'` preserves `μ` and `f ∘ g = g' ∘ f` holds `π`-almost
everywhere, then `g` preserves the measure `π.fitLaw f μ`, which is `π` reweighted along `f` by the
density of `μ` with respect to `π.map f`. The law of `f` under this measure is `μ` if
`μ ≪ π.map f`, but this absolute continuity is not needed here. -/
protected theorem fitLaw (hg : MeasurePreserving g π π) (hg' : MeasurePreserving g' μ μ)
    (hf : Measurable f) (hfg : f ∘ g =ᵐ[π] g' ∘ f) :
    MeasurePreserving g (π.fitLaw f μ) (π.fitLaw f μ) := by
  -- `g'` preserves the law of `f` under `π`, so the density of `μ` with respect to this law is
  -- invariant by `g'`
  have hg'f : MeasurePreserving g' (π.map f) (π.map f) := by
    refine ⟨hg'.measurable, ?_⟩
    rw [Measure.map_map hg'.measurable hf, ← Measure.map_congr hfg,
      ← Measure.map_map hf hg.measurable, hg.map_eq]
  have hinv : (μ.rnDeriv (π.map f) ∘ f) ∘ g =ᵐ[π] μ.rnDeriv (π.map f) ∘ f :=
    (hfg.fun_comp _).trans (ae_eq_comp hf.aemeasurable (hg'.rnDeriv_comp_aeEq hg'f))
  have hmap := Measure.map_withDensity_comp (μ := π) hg.measurable.aemeasurable
    ((Measure.measurable_rnDeriv μ (π.map f)).comp hf).aemeasurable
  rw [hg.map_eq, withDensity_congr_ae hinv] at hmap
  refine ⟨hg.measurable, ?_⟩
  simpa only [Measure.fitLaw_def, Function.comp_def] using hmap

/-- **Symmetries of a measure reweighted on the cells of a partition.** Let `π` and `μ` be finite
measures and `f` a measurable map to a countable space with measurable singletons, whose fibres are
the cells of a measurable partition. If `g` preserves `π` and maps the cell of `x` into the cell of
`g' x`, up to a `π`-null set, and if the cells that `g'` maps to the cell of `x` have together the
prescribed mass `μ {x}`, for every `x`, then `g` preserves `π.fitLaw f μ`. If `g'` is a permutation
of the cells, the last condition is that it preserves the prescribed masses. -/
theorem fitLaw_of_measure_preimage_singleton [Countable X] [MeasurableSingletonClass X]
    (hg : MeasurePreserving g π π) (hg' : ∀ x, μ (g' ⁻¹' {x}) = μ {x}) (hf : Measurable f)
    (hfg : f ∘ g =ᵐ[π] g' ∘ f) : MeasurePreserving g (π.fitLaw f μ) (π.fitLaw f μ) := by
  refine hg.fitLaw ⟨measurable_of_countable g', Measure.ext_of_singleton fun x ↦ ?_⟩ hf hfg
  rw [Measure.map_apply (measurable_of_countable g') (measurableSet_singleton x), hg' x]

/-- **A projection that is invariant under a map.** Let `f` be a measurable map, `G` a set of
measurable maps `Ω → Ω` such that `t ∘ g ∈ G` for every `t ∈ G`, and `F` the map
`ω ↦ (f (t ω))_{t ∈ G}`. If `g` preserves two finite measures `π` and `P`, then it preserves the
projection of `π` onto the law of `F` under `P`. -/
theorem fitLaw_of_forall_comp_mem {P : Measure Ω} [IsFiniteMeasure P] {G : Set (Ω → Ω)}
    (hG : ∀ t ∈ G, Measurable t) (hGg : ∀ t ∈ G, t ∘ g ∈ G) (hπ : MeasurePreserving g π π)
    (hP : MeasurePreserving g P P) (hf : Measurable f) :
    MeasurePreserving g
      (π.fitLaw (fun ω (t : G) ↦ f (t.val ω)) (P.map fun ω (t : G) ↦ f (t.val ω)))
      (π.fitLaw (fun ω (t : G) ↦ f (t.val ω)) (P.map fun ω (t : G) ↦ f (t.val ω))) := by
  set F : Ω → G → X := fun ω t ↦ f (t.val ω)
  have hF : Measurable F := measurable_pi_iff.2 fun t ↦ hf.comp (hG t t.property)
  -- the map `g` permutes the coordinates of `F`
  let g' : (G → X) → G → X := fun w t ↦ w ⟨t.val ∘ g, hGg t t.property⟩
  have hg' : Measurable g' := by fun_prop
  have hFg : F ∘ g = g' ∘ F := rfl
  refine hπ.fitLaw (g' := g') ⟨hg', ?_⟩ hF (.of_forall fun ω ↦ congrFun hFg ω)
  rw [Measure.map_map hg' hF, ← hFg, ← Measure.map_map hF hP.measurable, hP.map_eq]

end MeasureTheory.MeasurePreserving

namespace ProbabilityTheory

/-- **The divergence to the projection.** Let `π` be a measure, `f` a measurable map that generates
the σ-algebra up to `π`-null sets, `μ` a finite measure that has a Lebesgue decomposition with
respect to the law of `f` under `π`, and `Q` an s-finite measure dominated by `π`. The divergence
from `Q` to `π.fitLaw f μ`, which is `π` reweighted along `f` by the density of the part of `μ`
dominated by the law of `f` under `π`, is the divergence from the law of `f` under `Q` to `μ`. -/
theorem klIntegral_fitLaw_right {π Q : Measure Ω} [SFinite Q]
    [μ.HaveLebesgueDecomposition (π.map f)] (hf : Measurable f)
    (hgen : mΩ ≤ eventuallyMeasurableSpace (mX.comap f) (ae π)) (hQ : Q ≪ π) :
    klIntegral Q (π.fitLaw f μ) = klIntegral (Q.map f) μ := by
  have := Measure.isFiniteMeasure_fitLaw (π := π) (μ := μ) hf
  rw [← klIntegral_map_of_le_eventuallyMeasurableSpace hf hgen hQ
    Measure.fitLaw_absolutelyContinuous, Measure.map_fitLaw hf,
    klIntegral_withDensity_rnDeriv (hQ.map hf)]

end ProbabilityTheory

namespace InformationTheory

/-- **Limits of the relative entropies of the projections.** Let `f` be a measurable map to a finite
space with measurable singletons, whose fibres are the cells of a finite measurable partition. Let
the masses of the cells under `πs i` tend to those under a finite measure `π`, and the prescribed
masses `μs i {x}` tend to those of a finite measure `μ`. If every cell of mass `0` under `π` has
eventually the prescribed mass `0`, then the relative entropy of `(πs i).fitLaw f (μs i)` with
respect to `πs i` tends to that of `π.fitLaw f μ` with respect to `π`. -/
theorem tendsto_klDiv_fitLaw [Finite X] [MeasurableSingletonClass X] {ι : Type*} {l : Filter ι}
    {πs : ι → Measure Ω} {μs : ι → Measure X} (hf : Measurable f)
    (hπ : ∀ x, Tendsto (fun i ↦ πs i (f ⁻¹' {x})) l (𝓝 (π (f ⁻¹' {x}))))
    (hμ : ∀ x, Tendsto (fun i ↦ μs i {x}) l (𝓝 (μ {x})))
    (h : ∀ x, π (f ⁻¹' {x}) = 0 → ∀ᶠ i in l, μs i {x} = 0) :
    Tendsto (fun i ↦ klDiv ((πs i).fitLaw f (μs i)) (πs i)) l (𝓝 (klDiv (π.fitLaw f μ) π)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- the masses of the cells are the masses of the points under the laws of `f`
  simp only [← Measure.map_apply hf (measurableSet_singleton _)] at hπ h
  have hπs : ∀ᶠ i in l, IsFiniteMeasure (πs i) := by
    refine eventually_isFiniteMeasure_of_tendsto_measure_univ (μ := π) ?_
    simpa only [Measure.map_apply hf .univ, preimage_univ] using
      tendsto_measure_of_tendsto_measure_singleton hπ univ
  have hμs := eventually_isFiniteMeasure_of_tendsto_measure_univ
    (tendsto_measure_of_tendsto_measure_singleton hμ univ)
  -- the prescribed masses are absolutely continuous, eventually and in the limit
  have hacs := eventually_absolutelyContinuous_of_tendsto_measure_singleton hπ h
  have hac : μ ≪ π.map f := by
    refine eventually_const.1 (eventually_absolutelyContinuous_of_tendsto_measure_singleton (l := l)
      (fun _ ↦ tendsto_const_nhds) fun x hx ↦ .of_forall fun _ ↦ ?_)
    exact measure_eq_zero_of_tendsto_measure (hμ x) (h x hx)
  rw [TauCeti.klDiv_fitLaw hf hac]
  refine (tendsto_klDiv_of_tendsto_measure_singleton hμ hπ fun x _ ↦ h x).congr' ?_
  filter_upwards [hπs, hμs, hacs] with i _ _ hi
  rw [TauCeti.klDiv_fitLaw hf hi]

end InformationTheory
