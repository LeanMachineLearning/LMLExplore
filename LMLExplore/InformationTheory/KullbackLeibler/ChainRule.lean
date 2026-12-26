/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Statlib.ForMathlib.InformationTheory.KullbackLeibler.ChainRule
public import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing
public import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.Restrict
public import Statlib.Divergence.MutualInformation.Basic
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Composition-products and products inside the Kullback–Leibler divergence

The divergence from a law `ρ` on `α × β` to a product `μ.prod ν` splits along the marginals of `ρ`.
Fixing the first one gives the chain rule, whose mirror image for the second marginal is Statlib's
`InformationTheory.klDiv_prod_eq_klDiv_snd_add`. Fixing both gives the compensation identity: the
divergence to `μ.prod ν` is the sum of those from the two marginals to `μ` and `ν` and of the mutual
information of `ρ`, which does not depend on `μ` and `ν`. These identities hold for all measurable
spaces and with infinite values: they do not disintegrate `ρ`.

The measures `μ ⊗ₘ (κ ⊗ₖ η)` on `α × β × γ` and `μ ⊗ₘ κ ⊗ₘ η` on `(α × β) × γ` are images of
each other under `MeasurableEquiv.prodAssoc` (`MeasureTheory.Measure.compProd_assoc`), and the
Kullback–Leibler divergence is invariant under measurable equivalences.

If the second kernel `Kernel.piecewise hs η κ` agrees with the first kernel `κ` outside a
measurable set `s`, the divergence between `μ ⊗ₘ κ` and `μ ⊗ₘ Kernel.piecewise hs η κ` only
collects the points of `s`: it is the divergence between the composition-products with the
restriction `μ.restrict s`. This is how a change of measure that only acts on an event, such as
the rounds before a stopping time, is computed.

## Main statements

* `InformationTheory.klDiv_prod_eq_klDiv_fst_add`: the chain rule,
  `klDiv ρ (μ.prod ν) = klDiv ρ.fst μ + klDiv ρ (ρ.fst.prod ν)`.
* `InformationTheory.klDiv_prod_eq_klDiv_fst_add_klDiv_snd_add_mutualInfo`: the compensation
  identity, `klDiv ρ (μ.prod ν) = klDiv ρ.fst μ + klDiv ρ.snd ν + mutualInfo ρ`.
* `InformationTheory.klDiv_compProd_assoc`:
  `klDiv (μ ⊗ₘ (κ ⊗ₖ η)) (ν ⊗ₘ (κ' ⊗ₖ η')) = klDiv (μ ⊗ₘ κ ⊗ₘ η) (ν ⊗ₘ κ' ⊗ₘ η')`.
* `InformationTheory.klDiv_compProd_piecewise`:
  `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.piecewise hs η κ) = klDiv (μ.restrict s ⊗ₘ κ) (μ.restrict s ⊗ₘ η)`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace InformationTheory

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ ν : Measure α} {κ κ' : Kernel α β} {η η' : Kernel (α × β) γ}

/-- **Chain rule** for a law on a product and a product law: the divergence from a finite measure
`ρ` on `α × β` to `μ.prod ν`, for a finite measure `μ` and a probability measure `ν`, is the sum of
the divergence from the first marginal of `ρ` to `μ` and of the divergence from `ρ` to the product
of this marginal and `ν`. -/
theorem klDiv_prod_eq_klDiv_fst_add (ρ : Measure (α × β)) [IsFiniteMeasure ρ] (μ : Measure α)
    [IsFiniteMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    klDiv ρ (μ.prod ν) = klDiv ρ.fst μ + klDiv ρ (ρ.fst.prod ν) := by
  simpa only [Measure.compProd_const] using klDiv_compProd_eq_klDiv_fst_add ρ μ (Kernel.const α ν)

/-- **Compensation identity** for a law on a product and a product law: the divergence from a
probability measure `ρ` on `α × β` to `μ.prod ν`, for a finite measure `μ` and a probability measure
`ν`, is the sum of the divergences from the marginals of `ρ` to `μ` and to `ν` and of the mutual
information of `ρ`, its divergence to the product of its marginals. -/
theorem klDiv_prod_eq_klDiv_fst_add_klDiv_snd_add_mutualInfo (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β)
    [IsProbabilityMeasure ν] :
    klDiv ρ (μ.prod ν) = klDiv ρ.fst μ + klDiv ρ.snd ν + mutualInfo ρ := by
  rw [klDiv_prod_eq_klDiv_fst_add, klDiv_prod_eq_klDiv_snd_add ρ ρ.fst ν, mutualInfo, add_assoc]

/-- The Kullback–Leibler divergence between two three-step composition-products does not depend
on how the products are associated. -/
lemma klDiv_compProd_assoc [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteKernel κ]
    [IsFiniteKernel κ'] [IsFiniteKernel η] [IsFiniteKernel η'] :
    klDiv (μ ⊗ₘ (κ ⊗ₖ η)) (ν ⊗ₘ (κ' ⊗ₖ η')) = klDiv (μ ⊗ₘ κ ⊗ₘ η) (ν ⊗ₘ κ' ⊗ₘ η') := by
  rw [← klDiv_map_measurableEquiv _ _ MeasurableEquiv.prodAssoc.symm, Measure.compProd_assoc,
    Measure.compProd_assoc]

/-- The divergence between `μ ⊗ₘ κ` and `μ ⊗ₘ Kernel.piecewise hs η κ`, whose second kernel is
`η` on `s` and `κ` elsewhere, is the divergence between the composition-products of the
restriction of `μ` to `s` with `κ` and with `η`. -/
lemma klDiv_compProd_piecewise (μ : Measure α) [IsFiniteMeasure μ] (κ η : Kernel α β)
    [IsFiniteKernel κ] [IsFiniteKernel η] {s : Set α} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ Kernel.piecewise hs η κ) =
      klDiv (μ.restrict s ⊗ₘ κ) (μ.restrict s ⊗ₘ η) := by
  -- The piecewise kernel agrees with `η` almost everywhere on `s` and with `κ` on `sᶜ`.
  have h_on : μ.restrict s ⊗ₘ Kernel.piecewise hs η κ = μ.restrict s ⊗ₘ η :=
    Measure.compProd_congr ((ae_restrict_mem hs).mono fun x hx ↦ by
      simp [Kernel.piecewise_apply, hx])
  have h_off : μ.restrict sᶜ ⊗ₘ Kernel.piecewise hs η κ = μ.restrict sᶜ ⊗ₘ κ :=
    Measure.compProd_congr ((ae_restrict_mem hs.compl).mono fun x hx ↦ by
      simp [Kernel.piecewise_apply, Set.notMem_of_mem_compl hx])
  have h_compl : (s ×ˢ (Set.univ : Set β))ᶜ = sᶜ ×ˢ Set.univ := by ext; simp
  -- Split the divergence over `s` and `sᶜ`; the part over `sᶜ` vanishes.
  rw [← klDiv_restrict_add_restrict_compl (hs.prod .univ), h_compl,
    ← Measure.compProd_restrict_left _ _ hs, ← Measure.compProd_restrict_left _ _ hs,
    ← Measure.compProd_restrict_left _ _ hs.compl, ← Measure.compProd_restrict_left _ _ hs.compl,
    h_on, h_off, klDiv_self, add_zero]

end InformationTheory
