/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Measurable embeddings and equivalences of the coordinates of a product

A countable product of measurable embeddings of the coordinates is a measurable embedding
(`MeasureTheory.measurableEmbedding_piMap`).

Mathlib's `MeasurableEquiv.piCongrRight e` is the measurable equivalence of the products
`∀ i, X i` and `∀ i, Y i` given by a family `e` of measurable equivalences of the coordinates. This
file gives its underlying function and its inverse, as Mathlib does for `Equiv.piCongrRight`.

LML's `MeasurableEquiv.finSuccProd` splits off the last entry of a tuple. It maps the first `n + 1`
terms of a sequence to its first `n` terms and its term `n` (`MeasurableEquiv.finSuccProd_initSeg`).
Mathlib's `MeasurableEquiv.funUnique` identifies a tuple of length `1` with its entry. It maps the
initial segment of length `1` of a sequence to its term `0` (`MeasurableEquiv.funUnique_initSeg`).

## Implementation notes

`MeasureTheory.measurableEmbedding_piMap` is Tau Ceti's `MeasurableEmbedding.piMap`, and its proof
is adapted from there. It is stated again because the module
`TauCeti.MeasureTheory.MeasurableSpace.Embedding` cannot be imported together with
`LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding`: both declare
`MeasurableEquiv.coe_prodCongr`.
-/

public section

namespace MeasureTheory

/-- A countable product of measurable embeddings is a measurable embedding. -/
lemma measurableEmbedding_piMap {κ : Type*} [Countable κ] {α β : κ → Type*}
    [mα : ∀ i, MeasurableSpace (α i)] [mβ : ∀ i, MeasurableSpace (β i)] {f : ∀ i, α i → β i}
    (hf : ∀ i, MeasurableEmbedding (f i)) : MeasurableEmbedding (Pi.map f) := by
  refine MeasurableEmbedding.iff_comap_eq.2 ⟨.piMap fun i ↦ (hf i).injective, ?_, ?_⟩
  · -- the coordinate `i` of `Pi.map f x` is `f i (x i)`
    have h_eval (i : κ) : (fun y : ∀ i, β i ↦ y i) ∘ Pi.map f = f i ∘ fun x ↦ x i :=
      funext fun x ↦ Pi.map_apply f x i
    simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, h_eval,
      ← MeasurableSpace.comap_comp, (hf _).comap_eq]
  · rw [Set.range_piMap]
    exact .univ_pi fun i ↦ (hf i).measurableSet_range

end MeasureTheory

namespace MeasurableEquiv

variable {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

/-- The equivalence `MeasurableEquiv.piCongrRight e` applies `e i` to the coordinate `i`. -/
@[simp]
lemma coe_piCongrRight (e : ∀ i, X i ≃ᵐ Y i) : ⇑(piCongrRight e) = fun x i ↦ e i (x i) :=
  (rfl)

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
