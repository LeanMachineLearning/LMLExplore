/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Kernel.Composition.Pi
public import Statlib.Divergence.KullbackLeibler.CondKL
import LMLExplore.InformationTheory.KullbackLeibler.ChainRule
import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
import LMLExplore.Probability.Kernel.Composition.KernelLemmas
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.ChainRule
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Relative entropy and conditionally independent coordinates

Let `ρ` be a law on `Ω × ∀ i, 𝓨 i`, with finitely many coordinates `y i` and first marginal `μ`. For
Markov kernels `η i` from `Ω` to `𝓨 i`, `μ ⊗ₘ Kernel.pi η` is the law under which the `y i` are
independent given `x`, with the conditional laws `η i`. If `κ i` is a conditional law of `y i` given
`x` under `ρ`, the relative entropy of `ρ` with respect to `μ ⊗ₘ Kernel.pi η` is the sum of the
conditional relative entropies `condKL (κ i) (η i) μ` and of the relative entropy of `ρ` with
respect to `μ ⊗ₘ Kernel.pi κ`. The last term is `0` when the `y i` are independent given `x` under
`ρ`.

This is the conditional form of the compensation identity
`InformationTheory.klDiv_infinitePi_eq_tsum_klDiv_map_eval_add`. The measurable spaces are
arbitrary, `ρ` is a finite measure, and the relative entropies can be infinite.

## Main statements

* `InformationTheory.klDiv_compProd_prod_eq_condKL_add`: for two coordinates, the effect of
  replacing the conditional law of the first one.
* `InformationTheory.klDiv_compProd_pi_eq_sum_condKL_add`: the identity for a finite family.

## Implementation notes

The identity for a finite family is adapted from `klDiv_withDensity_prod_add_sum_klDiv` in
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/CondProduct.lean`, in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the kernels `η i` are constant, the
kernels `κ i` have densities and the relative entropy of `ρ` is finite. Here it is deduced from the
chain rule `InformationTheory.klDiv_compProd_eq_klDiv_fst_add`, without densities.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Replacing the conditional law of one coordinate.** Let `ρ` be a finite measure on
`Ω × 𝓨 × 𝓩` and `κ` a finite kernel that is a conditional law of the second coordinate given the
first one under `ρ`. For a finite kernel `η` and a Markov kernel `ξ`, the relative entropy of `ρ`
with respect to `ρ.fst ⊗ₘ (η ×ₖ ξ)` is the sum of the conditional relative entropy of `κ` with
respect to `η` and of the relative entropy of `ρ` with respect to `ρ.fst ⊗ₘ (κ ×ₖ ξ)`. -/
theorem klDiv_compProd_prod_eq_condKL_add {𝓨 𝓩 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    {m𝓩 : MeasurableSpace 𝓩} {ρ : Measure (Ω × 𝓨 × 𝓩)} [IsFiniteMeasure ρ] {κ η : Kernel Ω 𝓨}
    [IsFiniteKernel κ] [IsFiniteKernel η] (ξ : Kernel Ω 𝓩) [IsMarkovKernel ξ]
    (hκ : ρ.map (fun p ↦ (p.1, p.2.1)) = ρ.fst ⊗ₘ κ) :
    klDiv ρ (ρ.fst ⊗ₘ (η ×ₖ ξ)) =
      condKL κ η ρ.fst + klDiv ρ (ρ.fst ⊗ₘ (κ ×ₖ ξ)) := by
  set ρ' := ρ.map MeasurableEquiv.prodAssoc.symm
  have hρ' : ρ'.fst = ρ.fst ⊗ₘ κ := by
    rw [Measure.fst, Measure.map_map (by fun_prop) (by fun_prop), ← hκ]
    -- the first component of `((x, y), z)` is `(x, y)`, by definition of `prodAssoc`
    rfl
  have h (κ' : Kernel Ω 𝓨) [IsFiniteKernel κ'] : klDiv ρ (ρ.fst ⊗ₘ (κ' ×ₖ ξ)) =
      klDiv ρ' (ρ.fst ⊗ₘ κ' ⊗ₘ ξ.prodMkRight 𝓨) := by
    rw [← klDiv_map_measurableEmbedding _ _ MeasurableEquiv.prodAssoc.symm.measurableEmbedding,
      ← Kernel.compProd_prodMkRight_eq_prod, Measure.compProd_assoc]
  rw [h, h, klDiv_compProd_eq_klDiv_fst_add, hρ', condKL]

variable {ι : Type*} [Fintype ι] {𝓨 : ι → Type*} [∀ i, MeasurableSpace (𝓨 i)]
  {ρ : Measure (Ω × ∀ i, 𝓨 i)} [IsFiniteMeasure ρ]

/-- For Markov kernels `κ j` and `η j` that are equal for `j ≠ i`, with `κ i` a conditional law of
the coordinate `i` given the first one under `ρ`, the relative entropy of `ρ` with respect to
`ρ.fst ⊗ₘ Kernel.pi η` is the sum of the conditional relative entropy of `κ i` with respect to `η i`
and of the relative entropy of `ρ` with respect to `ρ.fst ⊗ₘ Kernel.pi κ`. -/
private lemma klDiv_compProd_pi_eq_condKL_add {κ η : ∀ i, Kernel Ω (𝓨 i)}
    [∀ i, IsMarkovKernel (κ i)] [∀ i, IsMarkovKernel (η i)] {i : ι} (h : ∀ j ≠ i, κ j = η j)
    (hκ : ρ.map (fun p ↦ (p.1, p.2 i)) = ρ.fst ⊗ₘ κ i) :
    klDiv ρ (ρ.fst ⊗ₘ Kernel.pi η) =
      condKL (κ i) (η i) ρ.fst + klDiv ρ (ρ.fst ⊗ₘ Kernel.pi κ) := by
  classical
  -- `e` separates the coordinate `i` from the others
  let e : (∀ j, 𝓨 j) ≃ᵐ 𝓨 i × ∀ j : {j // j ≠ i}, 𝓨 j :=
    ⟨Equiv.piSplitAt i 𝓨, (measurable_pi_apply i).prodMk (by fun_prop),
      measurable_piSplitAt_symm i⟩
  set ρ' := ρ.map (Prod.map id e)
  have hρ' : ρ'.fst = ρ.fst := by
    rw [Measure.fst, Measure.map_map (by fun_prop) (by fun_prop)]
    -- `Prod.map id e` keeps the first component, by definition of `Prod.map`
    rfl
  have hκ' : ρ'.map (fun p ↦ (p.1, p.2.1)) = ρ'.fst ⊗ₘ κ i := by
    rw [hρ', ← hκ, Measure.map_map (by fun_prop) (by fun_prop)]
    -- the first component of `e y` is `y i`, by definition of `Equiv.piSplitAt`
    rfl
  have he (θ : ∀ j, Kernel Ω (𝓨 j)) [∀ j, IsMarkovKernel (θ j)] :
      klDiv ρ (ρ.fst ⊗ₘ Kernel.pi θ) =
        klDiv ρ' (ρ'.fst ⊗ₘ (θ i ×ₖ Kernel.pi fun j : {j // j ≠ i} ↦ θ j)) := by
    have hθ : (Kernel.pi θ).map e = θ i ×ₖ Kernel.pi fun j : {j // j ≠ i} ↦ θ j :=
      Kernel.map_piSplitAt_pi θ i
    rw [← klDiv_map_measurableEmbedding _ _ (MeasurableEmbedding.id.prodMap e.measurableEmbedding),
      ← Measure.compProd_map e.measurable, hθ, hρ']
  have hη : (fun j : {j // j ≠ i} ↦ η j) = fun j : {j // j ≠ i} ↦ κ j :=
    funext fun j ↦ (h j j.property).symm
  rw [he η, he κ, klDiv_compProd_prod_eq_condKL_add _ hκ', hρ']
  simp only [hη]

/-- **Conditional compensation identity.** Let `ρ` be a finite measure on `Ω × ∀ i, 𝓨 i`, with
finitely many `i`, and let the Markov kernels `κ i` be conditional laws of the coordinates `i` given
the first coordinate under `ρ`. For Markov kernels `η i`, the relative entropy of `ρ` with respect
to `ρ.fst ⊗ₘ Kernel.pi η` is the sum over `i` of the conditional relative entropies of `κ i` with
respect to `η i`, plus the relative entropy of `ρ` with respect to `ρ.fst ⊗ₘ Kernel.pi κ`. Infinite
values are included. -/
theorem klDiv_compProd_pi_eq_sum_condKL_add {κ : ∀ i, Kernel Ω (𝓨 i)} [∀ i, IsMarkovKernel (κ i)]
    (η : ∀ i, Kernel Ω (𝓨 i)) [∀ i, IsMarkovKernel (η i)]
    (hκ : ∀ i, ρ.map (fun p ↦ (p.1, p.2 i)) = ρ.fst ⊗ₘ κ i) :
    klDiv ρ (ρ.fst ⊗ₘ Kernel.pi η) =
      ∑ i, condKL (κ i) (η i) ρ.fst + klDiv ρ (ρ.fst ⊗ₘ Kernel.pi κ) := by
  classical
  -- replace the kernels `η i` by the `κ i` one after the other
  have h (s : Finset ι) (θ : ∀ i, Kernel Ω (𝓨 i)) [∀ i, IsMarkovKernel (θ i)]
      (hθ : ∀ i, θ i = if i ∈ s then κ i else η i) :
      klDiv ρ (ρ.fst ⊗ₘ Kernel.pi η) =
        ∑ i ∈ s, condKL (κ i) (η i) ρ.fst + klDiv ρ (ρ.fst ⊗ₘ Kernel.pi θ) := by
    induction s using Finset.induction_on generalizing θ with
    | empty =>
      obtain rfl : θ = η := funext fun i ↦ by simp [hθ]
      simp
    | insert i s hi ih =>
      let θ' (j : ι) : Kernel Ω (𝓨 j) := if j ∈ s then κ j else η j
      have (j : ι) : IsMarkovKernel (θ' j) := by
        by_cases hj : j ∈ s <;> simp only [θ', hj, ite_true, ite_false] <;> infer_instance
      have hθi : θ i = κ i := by simp [hθ]
      have hθ'i : θ' i = η i := by simp [θ', hi]
      have hθ' := klDiv_compProd_pi_eq_condKL_add (κ := θ) (η := θ') (i := i)
        (fun j hj ↦ by simp [hθ, θ', hj]) (by rw [hθi, hκ])
      rw [hθi, hθ'i] at hθ'
      rw [ih θ' fun _ ↦ rfl, hθ', Finset.sum_insert hi]
      ring
  exact h Finset.univ κ (by simp)

end InformationTheory
