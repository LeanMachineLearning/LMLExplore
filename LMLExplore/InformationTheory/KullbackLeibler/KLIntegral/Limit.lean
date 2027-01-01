/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
public import Mathlib.Probability.Process.Filtration
import LMLExplore.Data.EReal.Operations
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.MapSequence

/-!
# Limits of the relative entropy `klIntegral`

Statlib's divergence `klIntegral μ ν` is the relative entropy with no correction for the masses of
the measures. Along a sequence of measurable maps whose σ-algebras increase and generate the
σ-algebra of the space, the divergences between the images of two finite measures increase to the
divergence between the measures. The same holds for the restrictions of the measures to the
σ-algebras of a filtration that generates the σ-algebra of the space. For instance, the divergence
between two laws of sequences is the supremum of the divergences between the laws of the first
letters.

## Main statements

* `ProbabilityTheory.klIntegral_eq_iSup_map`: for finite measures `μ` and `ν` and measurable maps
  `g n` whose σ-algebras increase and generate that of the space,
  `klIntegral μ ν = ⨆ n, klIntegral (μ.map (g n)) (ν.map (g n))`.
* `ProbabilityTheory.klIntegral_eq_iSup_trim`: for finite measures `μ` and `ν` and a filtration `ℱ`
  that generates the σ-algebra of the space,
  `klIntegral μ ν = ⨆ n, klIntegral (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n))`.

## Implementation notes

The first statement is LML's `InformationTheory.klDiv_eq_iSup_map`, transferred from Mathlib's
`klDiv` to `klIntegral`. The two divergences differ by the difference of the masses of the measures,
and the images have the masses of `μ` and `ν`.
-/

public section

open MeasureTheory InformationTheory Set

namespace ProbabilityTheory

/-- **The relative entropy along increasing σ-algebras.** For finite measures `μ` and `ν` and
measurable maps `g n` whose σ-algebras increase and generate the σ-algebra of the space,
`klIntegral μ ν` is the supremum of the divergences between the images of `μ` and `ν` by `g n`. -/
theorem klIntegral_eq_iSup_map {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {β : ℕ → Type*} {mβ : ∀ n, MeasurableSpace (β n)}
    {g : ∀ n, Ω → β n} (hg : ∀ n, Measurable (g n))
    (h_mono : Monotone fun n ↦ (mβ n).comap (g n)) (h_sup : ⨆ n, (mβ n).comap (g n) = mΩ) :
    klIntegral μ ν = ⨆ n, klIntegral (μ.map (g n)) (ν.map (g n)) := by
  have hreal (ρ : Measure Ω) (n : ℕ) : (ρ.map (g n)).real univ = ρ.real univ := by
    simp [map_measureReal_apply (hg n) .univ]
  simp_rw [klIntegral_eq_klDiv_add_coe_sub, hreal]
  rw [klDiv_eq_iSup_map hg h_mono h_sup, EReal.coe_ennreal_iSup, EReal.iSup_add_coe]

/-- **The relative entropy along a filtration.** For finite measures `μ` and `ν` and a filtration
`ℱ` whose σ-algebras generate the σ-algebra of the space, `klIntegral μ ν` is the supremum of the
divergences between the restrictions of `μ` and `ν` to the σ-algebras `ℱ n`. -/
theorem klIntegral_eq_iSup_trim {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ℱ : Filtration ℕ mΩ) (hℱ : ⨆ n, ℱ n = mΩ) :
    klIntegral μ ν = ⨆ n, klIntegral (μ.trim (ℱ.le n)) (ν.trim (ℱ.le n)) := by
  simp_rw [trim_eq_map]
  exact klIntegral_eq_iSup_map (mβ := fun n ↦ ℱ n) (fun n ↦ measurable_id'' (ℱ.le n))
    (fun _ _ h ↦ by simpa only [MeasurableSpace.comap_id] using ℱ.mono h)
    (by simpa only [MeasurableSpace.comap_id] using hℱ)

end ProbabilityTheory
