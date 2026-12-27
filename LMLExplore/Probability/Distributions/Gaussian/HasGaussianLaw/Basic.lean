/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gaussian random variables

Complements to Mathlib's `ProbabilityTheory.HasGaussianLaw`.

## Main statements

* `ProbabilityTheory.HasGaussianLaw.hasLaw_gaussianReal`: a real Gaussian variable has the law
  `gaussianReal` with its mean and its variance.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- A real Gaussian variable `X` has the law `gaussianReal P[X] Var[X; P].toNNReal`. -/
lemma HasGaussianLaw.hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasGaussianLaw X P) :
    HasLaw X (gaussianReal P[X] Var[X; P].toNNReal) P :=
  ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩

end ProbabilityTheory
