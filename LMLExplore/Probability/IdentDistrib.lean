/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.IdentDistrib

/-!
# Identically distributed random variables

A complement to `Mathlib/Probability/IdentDistrib.lean`.

## Main statements

* `ProbabilityTheory.IdentDistrib.ae_ne_iff`: of two identically distributed variables with values
  in a space with measurable singletons, one is almost everywhere different from `c` if and only if
  the other is.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω Ω' 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {m𝓧 : MeasurableSpace 𝓧} {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → 𝓧} {Y : Ω' → 𝓧}

/-- Let `X` and `Y` be identically distributed, with values in a space with measurable singletons.
Then `X` is almost everywhere different from `c` if and only if `Y` is. -/
lemma IdentDistrib.ae_ne_iff [MeasurableSingletonClass 𝓧] (h : IdentDistrib X Y μ ν) (c : 𝓧) :
    (∀ᵐ ω ∂μ, X ω ≠ c) ↔ ∀ᵐ ω ∂ν, Y ω ≠ c :=
  ⟨h.ae_snd (p := (· ≠ c)) (measurableSet_singleton c).compl,
    h.symm.ae_snd (p := (· ≠ c)) (measurableSet_singleton c).compl⟩

end ProbabilityTheory
