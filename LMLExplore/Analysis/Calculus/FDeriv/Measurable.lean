/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Measurability of the evaluation of continuous linear maps

Mathlib's `ContinuousLinearMap.measurable_apply₂` states that `(L, x) ↦ L x` is measurable. This
file gives the composition form for `fun_prop`, the counterpart of `Continuous.clm_apply`.

## Main statements

* `Measurable.clm_apply`: `a ↦ L a (f a)` is measurable, for measurable `L` and `f`.
-/

public section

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
