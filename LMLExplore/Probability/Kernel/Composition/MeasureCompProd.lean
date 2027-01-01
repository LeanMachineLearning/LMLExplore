/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import LMLExplore.MeasureTheory.Measure.Singletons
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Composition-products: pointwise congruence, piecewise kernels, constant kernels and masses

The value of a composition-product of kernels `κ ⊗ₖ η` at a point `a` is the composition-product
of measures `κ a ⊗ₘ η.sectR a`, so it depends only on `κ a` and on the measures `η (a, b)`.
The composition-product of the restriction of a measure to a set `s` with a kernel equal to `κ` on
`s` and to `η` elsewhere is the one with `κ`, and on the complement of `s` it is the one with `η`.
The composition-product `μ ⊗ₘ Kernel.const α ν` of a measure with a constant kernel is the product
`μ.prod ν`, so a function integrable for `ν` is integrable in the second coordinate for it.
At a measurable singleton `{a}`, the composition-product `μ ⊗ₘ κ` splits into its part above `a` and
its part above the other points. The composition-product commutes with the multiplication of the
measure by a scalar in `ℝ≥0`.

## Main statements

* `ProbabilityTheory.Kernel.compProd_apply_congr`: if `κ a = κ' a` and `η (a, b) = η' (a, b)`
  for all `b`, then `(κ ⊗ₖ η) a = (κ' ⊗ₖ η') a`.
* `MeasureTheory.Measure.restrict_compProd_piecewise`,
  `MeasureTheory.Measure.restrict_compl_compProd_piecewise`: the composition-products of the
  restrictions of a measure to `s` and to `sᶜ` with `Kernel.piecewise hs κ η`.
* `MeasureTheory.Integrable.comp_snd_compProd_const`: if `f` is integrable for `ν`, then
  `fun p ↦ f p.2` is integrable for `μ ⊗ₘ Kernel.const α ν`, for a finite measure `μ`.
* `MeasureTheory.Measure.compProd_apply_singleton`: `(μ ⊗ₘ κ) {p} = μ {p.1} * κ p.1 {p.2}`.
* `MeasureTheory.Measure.map_snd_prodMk_compProd_apply_prod`: for measurable `f`, `s` and `t`, the
  law of `(b, f a)` under `μ ⊗ₘ κ` gives mass `∫⁻ a in f ⁻¹' s, κ a t ∂μ` to `t ×ˢ s`.
* `MeasureTheory.Measure.compProd_nnreal_smul_left`: `(c • μ) ⊗ₘ κ = c • (μ ⊗ₘ κ)` for `c : ℝ≥0`.
* `MeasureTheory.Measure.compProd_eq_smul_map_add_restrict`: on a space with measurable singletons,
  `μ ⊗ₘ κ` is the sum of its part `μ {a} • (κ a).map (Prod.mk a)` above a point `a` and of its part
  `μ.restrict {a}ᶜ ⊗ₘ κ` above the other points.
* `MeasureTheory.Measure.absolutelyContinuous_compProd_of_forall_singleton`: on countable spaces,
  `μ ⊗ₘ κ ≪ μ ⊗ₘ η` if `η a {b} ≠ 0` for every pair `(a, b)` with a positive mass under `μ ⊗ₘ κ`.
-/

public section

open ProbabilityTheory
open scoped NNReal

namespace ProbabilityTheory.Kernel

variable {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {κ κ' : Kernel α β} {η η' : Kernel (α × β) γ} {a : α}

/-- Two composition-products of kernels agree at a point `a` if the first kernels agree at `a`
and the second kernels agree at every `(a, b)`. -/
lemma compProd_apply_congr [IsSFiniteKernel κ] [IsSFiniteKernel κ'] [IsSFiniteKernel η]
    [IsSFiniteKernel η'] (hκ : κ a = κ' a) (hη : ∀ b, η (a, b) = η' (a, b)) :
    (κ ⊗ₖ η) a = (κ' ⊗ₖ η') a := by
  rw [compProd_apply_eq_compProd_sectR, compProd_apply_eq_compProd_sectR, hκ]
  congr 1
  ext b : 1
  exact hη b

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {s : Set α}
  [DecidablePred (· ∈ s)]

/-- On `s`, the kernel equal to `κ` on `s` and to `η` elsewhere can be replaced by `κ` in a
composition-product. -/
lemma restrict_compProd_piecewise (μ : Measure α) (κ η : Kernel α β) [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (hs : MeasurableSet s) :
    μ.restrict s ⊗ₘ Kernel.piecewise hs κ η = μ.restrict s ⊗ₘ κ :=
  compProd_congr ((ae_restrict_mem hs).mono fun x hx ↦ by simp [Kernel.piecewise_apply, hx])

/-- On the complement of `s`, the kernel equal to `κ` on `s` and to `η` elsewhere can be replaced by
`η` in a composition-product. -/
lemma restrict_compl_compProd_piecewise (μ : Measure α) (κ η : Kernel α β) [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (hs : MeasurableSet s) :
    μ.restrict sᶜ ⊗ₘ Kernel.piecewise hs κ η = μ.restrict sᶜ ⊗ₘ η :=
  compProd_congr ((ae_restrict_mem hs.compl).mono fun x hx ↦ by
    simp [Kernel.piecewise_apply, Set.notMem_of_mem_compl hx])

end MeasureTheory.Measure

namespace MeasureTheory.Integrable

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} [NormedAddCommGroup E]
  {ν : Measure β} {f : β → E}

/-- If `f` is integrable for `ν`, then `fun p ↦ f p.2` is integrable for the composition-product
`μ ⊗ₘ Kernel.const α ν` of a finite measure `μ` and the constant kernel of `ν`. -/
lemma comp_snd_compProd_const [SFinite ν] (hf : Integrable f ν) (μ : Measure α)
    [IsFiniteMeasure μ] : Integrable (fun p ↦ f p.2) (μ ⊗ₘ Kernel.const α ν) := by
  rw [Measure.compProd_const]
  exact hf.comp_snd μ

end MeasureTheory.Integrable

namespace MeasureTheory.Measure

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {κ η : Kernel α β}

/-- The mass of a point under the composition-product of a measure and a kernel. -/
lemma compProd_apply_singleton [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ] (p : α × β) :
    (μ ⊗ₘ κ) {p} = μ {p.1} * κ p.1 {p.2} := by
  have hp : ({p} : Set (α × β)) = {p.1} ×ˢ {p.2} := by simp
  rw [hp, compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton, mul_comm]

/-- Under the composition-product `μ ⊗ₘ κ` of an s-finite measure and an s-finite kernel, for
measurable `f`, `s` and `t`, the mass of the pairs whose second coordinate is in `t` and whose first
coordinate `a` satisfies `f a ∈ s` is the integral of `κ a t` over the points `a` with
`f a ∈ s`. -/
lemma map_snd_prodMk_compProd_apply_prod {γ : Type*} {mγ : MeasurableSpace γ} [SFinite μ]
    [IsSFiniteKernel κ] {f : α → γ} (hf : Measurable f) {t : Set β} (ht : MeasurableSet t)
    {s : Set γ} (hs : MeasurableSet s) :
    (μ ⊗ₘ κ).map (fun p ↦ (p.2, f p.1)) (t ×ˢ s) = ∫⁻ a in f ⁻¹' s, κ a t ∂μ := by
  rw [map_apply (by fun_prop) (ht.prod hs), ← compProd_apply_prod (hf hs) ht]
  congr 1
  ext p
  simp [and_comm]

/-- The composition-product of a multiple `c • μ` of an s-finite measure, for `c : ℝ≥0`, with an
s-finite kernel. This is Mathlib's `compProd_smul_left` for a scalar in `ℝ≥0`. -/
lemma compProd_nnreal_smul_left [SFinite μ] [IsSFiniteKernel κ] (c : ℝ≥0) :
    (c • μ) ⊗ₘ κ = c • (μ ⊗ₘ κ) := by
  rw [← coe_nnreal_smul, compProd_smul_left, coe_nnreal_smul]

/-- On a space with measurable singletons, the composition-product `μ ⊗ₘ κ` of an s-finite measure
and an s-finite kernel is the sum of its part `μ {a} • (κ a).map (Prod.mk a)` above the point `a`
and of its part `μ.restrict {a}ᶜ ⊗ₘ κ` above the other points. -/
lemma compProd_eq_smul_map_add_restrict [MeasurableSingletonClass α] (μ : Measure α) [SFinite μ]
    (κ : Kernel α β) [IsSFiniteKernel κ] (a : α) :
    μ ⊗ₘ κ = μ {a} • (κ a).map (Prod.mk a) + μ.restrict {a}ᶜ ⊗ₘ κ := by
  rw [← restrict_singleton_compProd, ← compProd_add_left,
    restrict_add_restrict_compl (measurableSet_singleton a)]

/-- On countable spaces, `μ ⊗ₘ κ ≪ μ ⊗ₘ η` if `η a {b} ≠ 0` for every pair `(a, b)` with a positive
mass under `μ ⊗ₘ κ`. -/
lemma absolutelyContinuous_compProd_of_forall_singleton [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [Countable α] [Countable β] [SFinite μ] [IsSFiniteKernel κ]
    [IsSFiniteKernel η] (h : ∀ p : α × β, (μ ⊗ₘ κ) {p} ≠ 0 → η p.1 {p.2} ≠ 0) :
    μ ⊗ₘ κ ≪ μ ⊗ₘ η := by
  refine absolutelyContinuous_iff_forall_singleton.2 fun p h1 ↦ ?_
  by_contra h2
  have h3 := h2
  rw [compProd_apply_singleton] at h1 h3
  exact mul_ne_zero (left_ne_zero_of_mul h3) (h p h2) h1

end MeasureTheory.Measure
