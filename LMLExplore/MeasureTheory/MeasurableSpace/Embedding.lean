/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable equivalences of the coordinates of a product

Mathlib's `MeasurableEquiv.piCongrRight e` is the measurable equivalence of the products
`∀ i, X i` and `∀ i, Y i` given by a family `e` of measurable equivalences of the coordinates. This
file gives its inverse, as Mathlib does for `Equiv.piCongrRight`
(`MeasurableEquiv.piCongrRight_symm`).

LML's `MeasurableEquiv.finSuccProd` splits off the last entry of a tuple. It maps the first `n + 1`
terms of a sequence to its first `n` terms and its term `n` (`MeasurableEquiv.finSuccProd_initSeg`).
Mathlib's `MeasurableEquiv.funUnique` identifies a tuple of length `1` with its entry. It maps the
initial segment of length `1` of a sequence to its term `0` (`MeasurableEquiv.funUnique_initSeg`).
-/

public section

namespace MeasurableEquiv

variable {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

/-- The inverse of `MeasurableEquiv.piCongrRight e` is given by the inverses of the `e i`. -/
@[simp]
lemma piCongrRight_symm (e : ∀ i, X i ≃ᵐ Y i) :
    (piCongrRight e).symm = piCongrRight fun i ↦ (e i).symm :=
  (rfl)

/-- Splitting off the last of the first `n + 1` terms of a sequence gives its first `n` terms and
its term `n`. -/
lemma finSuccProd_initSeg {𝓧 : Type*} [MeasurableSpace 𝓧] (n : ℕ) (ω : ℕ → 𝓧) :
    finSuccProd 𝓧 n (MeasureTheory.initSeg (n + 1) ω) = (MeasureTheory.initSeg n ω, ω n) :=
  Prod.ext (funext fun i ↦ by simp) (by simp)

/-- The entry of the initial segment of length `1` of a sequence is its term `0`. -/
lemma funUnique_initSeg {𝓧 : Type*} [MeasurableSpace 𝓧] (ω : ℕ → 𝓧) :
    funUnique (Fin 1) 𝓧 (MeasureTheory.initSeg 1 ω) = ω 0 := by
  simp

end MeasurableEquiv
