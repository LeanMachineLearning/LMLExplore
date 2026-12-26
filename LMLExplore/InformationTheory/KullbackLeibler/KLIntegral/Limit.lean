/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import Statlib.Divergence.FDiv.TrimApprox
import Statlib.Divergence.KullbackLeibler.Basic

/-!
# Limits of the relative entropy `klIntegral`

Statlib's divergence `klIntegral μ ν` is the relative entropy with no correction for the masses of
the measures. Along a sequence of measurable maps whose σ-algebras increase and generate the
σ-algebra of the space, the divergences between the images of two finite measures increase to the
divergence between the measures. For instance, the divergence between two laws of sequences is the
supremum of the divergences between the laws of the first letters.

## Main statements

* `ProbabilityTheory.klIntegral_eq_iSup_map`: for finite measures `μ` and `ν` and measurable maps
  `g n` whose σ-algebras increase and generate that of the space,
  `klIntegral μ ν = ⨆ n, klIntegral (μ.map (g n)) (ν.map (g n))`.

## Implementation notes

The convergence is Statlib's `ProbabilityTheory.tendsto_fDiv_map_of_iSup_comap_eq` for
`f`-divergences, transferred to `klIntegral`, which differs from Mathlib's `klDiv` by the difference
of the masses; the images have the masses of `μ` and `ν`.
-/

public section

open MeasureTheory InformationTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-- **The relative entropy along increasing σ-algebras.** For finite measures `μ` and `ν` and
measurable maps `g n` whose σ-algebras increase and generate the σ-algebra of the space,
`klIntegral μ ν` is the supremum of the divergences between the images of `μ` and `ν` by `g n`. -/
theorem klIntegral_eq_iSup_map {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {β : ℕ → Type*} {mβ : ∀ n, MeasurableSpace (β n)}
    {g : ∀ n, Ω → β n} (hg : ∀ n, Measurable (g n))
    (h_mono : Monotone fun n ↦ (mβ n).comap (g n)) (h_sup : ⨆ n, (mβ n).comap (g n) = mΩ) :
    klIntegral μ ν = ⨆ n, klIntegral (μ.map (g n)) (ν.map (g n)) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ klIntegral_map_le (hg n))
  have hreal (ρ : Measure Ω) (n : ℕ) : (ρ.map (g n)).real univ = ρ.real univ := by
    simp [map_measureReal_apply (hg n) .univ]
  have hlim : Tendsto (fun n ↦ klIntegral (μ.map (g n)) (ν.map (g n))) atTop
      (𝓝 (klIntegral μ ν)) := by
    simp_rw [klIntegral_eq_klDiv_add_sub, hreal, add_sub_assoc, ← EReal.coe_sub, klDiv_eq_fDiv]
    have h := (continuous_coe_ennreal_ereal.tendsto _).comp
      (tendsto_fDiv_map_of_iSup_comap_eq (f := klDivFun) (μ := μ) (ν := ν) hg h_mono h_sup)
    exact (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _))).tendsto.comp (h.prodMk_nhds tendsto_const_nhds)
  exact le_of_tendsto' hlim fun n ↦ le_iSup (fun n ↦ klIntegral (μ.map (g n)) (ν.map (g n))) n

end ProbabilityTheory
