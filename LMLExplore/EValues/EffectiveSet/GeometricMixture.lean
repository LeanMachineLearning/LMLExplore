/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Statlib.EValues.RIPr
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# The effective null is closed under geometric mixtures

Let `ρ` be a measure and let `s i`, `i ∈ t`, be finitely many densities, almost everywhere
measurable for `ρ`. The *geometric mixture* of the measures `ρ.withDensity (s i)` with weights
`w i ≥ 0` that sum to one is the measure of density `∏ i ∈ t, s i ^ w i`. By Hölder's inequality,
the integral of a nonnegative function with respect to it is at most the geometric mean of its
integrals with respect to the `ρ.withDensity (s i)`. So if these measures are in the effective null
of `S`, that is, if every e-variable for `S` has integral at most one with respect to each of them,
their geometric mixture is in the effective null too.

A product of geometric mixtures with the same weights is the geometric mixture of the products. So
the same holds for product measures, when each factor is replaced by a geometric mixture: this gives
the closure under geometric mixtures of the saturations of a null, which are defined through product
measures (`LMLExplore/EValues/BipolarRate/Saturation.lean` and
`LMLExplore/EValues/BipolarRate/Design/Saturation/Basic.lean`).

## Main statements

* `ProbabilityTheory.withDensity_prod_rpow_mem_effectiveSet`: the effective null is closed under
  geometric mixtures.
* `ProbabilityTheory.pi_withDensity_prod_rpow_mem_effectiveSet`: the version for product measures.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/EValues/BipolarRate/Design/GeometricMixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 43, Proposition 1.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} {t : Finset ι} {w : ι → ℝ}

/-- **The effective null is closed under geometric mixtures.** Let `s i`, `i ∈ t`, be densities that
are almost everywhere measurable for `ρ`. If the measures `ρ.withDensity (s i)` are in the effective
null of `S`, and if the weights `w i ≥ 0` sum to one, then `ρ.withDensity (∏ i ∈ t, s i ^ w i)` is
in the effective null of `S`. -/
theorem withDensity_prod_rpow_mem_effectiveSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {S : Set (Measure Ω)} {ρ : Measure Ω} {s : ι → Ω → ℝ≥0∞} (hs : ∀ i ∈ t, AEMeasurable (s i) ρ)
    (hsS : ∀ i ∈ t, ρ.withDensity (s i) ∈ effectiveSet S) (hw : ∑ i ∈ t, w i = 1)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) :
    ρ.withDensity (fun x ↦ ∏ i ∈ t, s i x ^ w i) ∈ effectiveSet S := by
  refine mem_effectiveSet_iff.2 fun X hX ↦ ?_
  exact (lintegral_withDensity_prod_rpow_le t hs hw hw0 hX.measurable.aemeasurable).trans
    (Finset.prod_le_one fun i hi ↦
      ENNReal.rpow_le_one (mem_effectiveSet_iff.1 (hsS i hi) X hX) (hw0 i hi))

/-- **The effective null and products of geometric mixtures.** Let `ρ j` be σ-finite measures, and
`(ρ j).withDensity (s i j)` finite measures with `s i j` almost everywhere measurable for `ρ j`, for
`i ∈ t` and `j` in a finite type. If for every `i ∈ t` the product over `j` of these measures is in
the effective null of `S`, and if the weights `w i ≥ 0` sum to one, then the product over `j` of the
geometric mixtures `(ρ j).withDensity (∏ i ∈ t, s i j ^ w i)` is in the effective null of `S`. -/
theorem pi_withDensity_prod_rpow_mem_effectiveSet {κ : Type*} [Fintype κ] {𝓧 : κ → Type*}
    {m𝓧 : ∀ j, MeasurableSpace (𝓧 j)} {S : Set (Measure (∀ j, 𝓧 j))} {ρ : ∀ j, Measure (𝓧 j)}
    [∀ j, SigmaFinite (ρ j)] {s : ι → ∀ j, 𝓧 j → ℝ≥0∞}
    (hs : ∀ i ∈ t, ∀ j, AEMeasurable (s i j) (ρ j))
    (hfin : ∀ i ∈ t, ∀ j, IsFiniteMeasure ((ρ j).withDensity (s i j)))
    (hsS : ∀ i ∈ t, Measure.pi (fun j ↦ (ρ j).withDensity (s i j)) ∈ effectiveSet S)
    (hw : ∑ i ∈ t, w i = 1) (hw0 : ∀ i ∈ t, 0 ≤ w i) :
    Measure.pi (fun j ↦ (ρ j).withDensity fun x ↦ ∏ i ∈ t, s i j x ^ w i) ∈ effectiveSet S := by
  have hgm (j : κ) : AEMeasurable (fun x ↦ ∏ i ∈ t, s i j x ^ w i) (ρ j) :=
    Finset.aemeasurable_fun_prod _ fun i hi ↦ (hs i hi j).pow_const _
  have hG (j : κ) : IsFiniteMeasure ((ρ j).withDensity fun x ↦ ∏ i ∈ t, s i j x ^ w i) :=
    isFiniteMeasure_withDensity_prod_rpow t (fun i hi ↦ hs i hi j) hw hw0 fun i hi ↦ hfin i hi j
  -- the product of the geometric mixtures is the geometric mixture of the products
  have h : (Measure.pi fun j ↦ (ρ j).withDensity fun x ↦ ∏ i ∈ t, s i j x ^ w i) =
      (Measure.pi ρ).withDensity fun x ↦ ∏ i ∈ t, (∏ j, s i j (x j)) ^ w i := by
    rw [TauCeti.pi_withDensity₀ _ hgm]
    congr 1
    funext x
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i hi ↦ ENNReal.prod_rpow_of_nonneg (hw0 i hi)
  rw [h]
  refine withDensity_prod_rpow_mem_effectiveSet (fun i hi ↦ ?_) (fun i hi ↦ ?_) hw hw0
  · exact aemeasurable_prod_comp_eval fun j _ ↦ hs i hi j
  · have := hfin i hi
    rw [← TauCeti.pi_withDensity₀ _ fun j ↦ hs i hi j]
    exact hsS i hi

end ProbabilityTheory
