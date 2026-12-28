/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.Probability.Kernel.Randomization

/-!
# Replacing a random choice by a function of the past

A player who knows `H` makes a choice `Y`, which can also depend on other information, and receives
`ψ (H, Y) ≥ 0`. If the mean of `ψ (H, Y)` is finite, some choice that is a measurable function of
`H` only has at least the same mean.

## Main statements

* `MeasureTheory.exists_measurable_lintegral_le_lintegral_comp`: for a finite measure and choices in
  a nonempty standard Borel space, there is a measurable `φ` such that the integral of
  `ψ (H, φ H)` is finite and at least that of `ψ (H, Y)`, if the latter is finite.

## Implementation notes

The pair `(H, Y)` has the law of `(H, f H u)`, for a measurable function `f` and an independent
uniform variable `u` (`TauCeti.Probability.exists_measurable_map_map_prod_volume_eq_map_prodMk`).
Some value of `u` is at least as good as the mean over `u`.

This file is adapted from a step of a proof of
`EValuesResearch/ForLMLExplore/Probability/Process/Derandomization.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open scoped ENNReal unitInterval

namespace MeasureTheory

variable {Ω 𝓗 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓗 : MeasurableSpace 𝓗}
  {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω}

/-- **A choice that is a function of the past is at least as good as a random one.** Let `P` be a
finite measure, `H` and `Y` almost everywhere measurable, with `Y` in a nonempty standard Borel
space, and `ψ ≥ 0` measurable. If the integral of `ψ (H, Y)` is finite, there is a measurable
function `φ` such that the integral of `ψ (H, φ H)` is at least that of `ψ (H, Y)`, and finite. -/
theorem exists_measurable_lintegral_le_lintegral_comp [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [IsFiniteMeasure P] {H : Ω → 𝓗} {Y : Ω → 𝓨} {ψ : 𝓗 × 𝓨 → ℝ≥0∞} (hH : AEMeasurable H P)
    (hY : AEMeasurable Y P) (hψ : Measurable ψ) (h_top : ∫⁻ ω, ψ (H ω, Y ω) ∂P ≠ ∞) :
    ∃ φ : 𝓗 → 𝓨, Measurable φ ∧ ∫⁻ ω, ψ (H ω, Y ω) ∂P ≤ ∫⁻ ω, ψ (H ω, φ (H ω)) ∂P ∧
      ∫⁻ ω, ψ (H ω, φ (H ω)) ∂P ≠ ∞ := by
  -- `Y` is a function of `H` and of an independent uniform variable
  obtain ⟨f, hf, hfeq⟩ :=
    TauCeti.Probability.exists_measurable_map_map_prod_volume_eq_map_prodMk H Y hH hY
  have hf' : Measurable fun p : 𝓗 × I ↦ (p.1, f p.1 p.2) := measurable_fst.prodMk hf
  have hmean : ∫⁻ ω, ψ (H ω, Y ω) ∂P = ∫⁻ u : I, ∫⁻ h, ψ (h, f h u) ∂P.map H := by
    rw [← lintegral_map' hψ.aemeasurable (hH.prodMk hY), ← hfeq, lintegral_map hψ hf',
      lintegral_prod_symm (fun p : 𝓗 × I ↦ ψ (p.1, f p.1 p.2)) (hψ.comp hf').aemeasurable]
  -- some value `u` of this variable is at least as good as the mean, and gives a finite mean
  rw [hmean] at h_top ⊢
  have hae := ae_lt_top (hψ.comp hf').lintegral_prod_left' h_top
  obtain ⟨u, hu_top, hu⟩ := exists_notMem_null_lintegral_le h_top (ae_iff.1 hae)
  have hfu : Measurable fun h ↦ f h u := hf.comp measurable_prodMk_right
  have hmap : ∫⁻ h, ψ (h, f h u) ∂P.map H = ∫⁻ ω, ψ (H ω, f (H ω) u) ∂P :=
    lintegral_map' (hψ.comp (measurable_id.prodMk hfu)).aemeasurable hH
  simp only [Set.mem_ofPred_eq, not_not] at hu_top
  refine ⟨fun h ↦ f h u, hfu, ?_⟩
  rw [← hmap]
  exact ⟨hu, hu_top.ne⟩

end MeasureTheory
