/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of derivatives and of the evaluation of continuous linear maps

Mathlib proves that `deriv f` is measurable, for every function `f : 𝕜 → F` with values in a
complete space `F`, and that it is almost everywhere strongly measurable if also `𝕜` or `F` is
second countable. A function `f'` that is the derivative of such an `f` at the points of a
measurable set is thus almost everywhere strongly measurable on this set.

Mathlib's `ContinuousLinearMap.measurable_apply₂` states that `(L, x) ↦ L x` is measurable. This
file gives the composition form for `fun_prop`, the counterpart of `Continuous.clm_apply`.

## Main statements

* `Measurable.clm_apply`: `a ↦ L a (f a)` is measurable, for measurable `L` and `f`.
* `MeasureTheory.aestronglyMeasurable_restrict_of_hasDerivAt`: for `f : 𝕜 → F` with `F` a complete
  normed space, and `𝕜` or `F` second countable, if `f` has the derivative `f' x` at every point `x`
  of a measurable set `s`, then `f'` is almost everywhere strongly measurable for `μ.restrict s`.

## Implementation notes

The proof of `MeasureTheory.aestronglyMeasurable_restrict_of_hasDerivAt` is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

section Apply

open TopologicalSpace

variable {α 𝕜 E F : Type*} {mα : MeasurableSpace α} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopologyEither (E →L[𝕜] F) E]
  [MeasurableSpace F] [BorelSpace F]

/-- The value at a measurable point of a measurable family of continuous linear maps is
measurable. -/
@[fun_prop]
theorem Measurable.clm_apply {L : α → E →L[𝕜] F} {f : α → E} (hL : Measurable L)
    (hf : Measurable f) : Measurable fun a ↦ L a (f a) :=
  ContinuousLinearMap.measurable_apply₂.comp (hL.prodMk hf)

end Apply

namespace MeasureTheory

/-- Let `f : 𝕜 → F` with `F` a complete normed space, and `𝕜` or `F` second countable. If `f` has
the derivative `f' x` at every point `x` of a measurable set `s`, then `f'` is almost everywhere
strongly measurable for the restriction to `s` of any measure on `𝕜`, where the open sets of `𝕜` are
measurable. -/
theorem aestronglyMeasurable_restrict_of_hasDerivAt {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] [SecondCountableTopologyEither 𝕜 F] {f f' : 𝕜 → F} {s : Set 𝕜}
    (μ : Measure 𝕜) (hs : MeasurableSet s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) :
    AEStronglyMeasurable f' (μ.restrict s) :=
  (aestronglyMeasurable_deriv f _).congr <|
    ae_restrict_of_forall_mem hs fun x hx ↦ (hf x hx).deriv

end MeasureTheory
