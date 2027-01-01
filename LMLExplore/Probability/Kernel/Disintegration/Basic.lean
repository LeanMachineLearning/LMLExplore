/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Basic
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Conditional kernels of measures on a product

Mathlib's predicate `MeasureTheory.Measure.IsCondKernel ρ κ` says that the kernel `κ` disintegrates
the measure `ρ` on a product: `ρ.fst ⊗ₘ κ = ρ`. This file gives conditional kernels of some
measures, and the dependence of a measure on its conditional kernel at one point.

* A product measure `μ.prod ν` with `ν` a probability measure is disintegrated by the constant
  kernel `Kernel.const α ν`: the second coordinate is independent of the first, with law `ν`.
  Statements about measures `ρ` with a conditional kernel therefore apply to products.
* An s-finite measure on `α × Ω`, where `Ω` has a measurable diagonal, is disintegrated by a
  deterministic kernel if and only if the second coordinate is almost surely that function of the
  first one.
* Let `ρ₁` and `ρ₂` be finite measures on `α × Ω`, where `α` has measurable singletons, whose
  conditional kernels `κ₁` and `κ₂` agree with `κ` except at a point `a` charged by both first
  marginals. If `κ a` is a mixture of `κ₁ a` and `κ₂ a` with positive weights, then some mixture of
  `ρ₁` and `ρ₂` with positive weights is disintegrated by `κ`. Its weights differ from those of
  `κ a`, because `ρ₁` and `ρ₂` may give different masses to the points above `a`.

## Main statements

* `MeasureTheory.Measure.instIsCondKernelProdConst`: `(μ.prod ν).IsCondKernel (Kernel.const α ν)`
  for a probability measure `ν`.
* `MeasureTheory.Measure.instIsCondKernelMapSwapProdConst`: read with the second coordinate first,
  `((μ.prod ν).map Prod.swap).IsCondKernel (Kernel.const Ω μ)` for a probability measure `μ`.
* `MeasureTheory.Measure.IsCondKernel.congr`: a kernel almost everywhere equal to a conditional
  kernel is a conditional kernel.
* `MeasureTheory.Measure.isCondKernel_deterministic_iff`: for an s-finite measure `ρ` and a space
  `Ω` with measurable diagonal, `ρ.IsCondKernel (.deterministic f hf)` if and only if `p.2 = f p.1`
  for `ρ`-almost every `p`.
* `MeasureTheory.Measure.exists_isCondKernel_smul_add_smul`: on a space `α` with measurable
  singletons, the mixture of two finite measures whose conditional kernels differ at one point.
-/

public section

open ProbabilityTheory
open scoped NNReal

namespace MeasureTheory.Measure

variable {α Ω : Type*} {mα : MeasurableSpace α} {mΩ : MeasurableSpace Ω}

/-- The constant kernel `Kernel.const α ν` disintegrates the product `μ.prod ν` of a measure `μ`
and a probability measure `ν`. -/
instance instIsCondKernelProdConst (μ : Measure α) [SFinite μ] (ν : Measure Ω)
    [IsProbabilityMeasure ν] : (μ.prod ν).IsCondKernel (Kernel.const α ν) where
  disintegrate := by rw [fst_prod, compProd_const]

/-- The constant kernel `Kernel.const Ω μ` disintegrates the product `μ.prod ν` of a probability
measure `μ` and a measure `ν`, read with the second coordinate first. -/
instance instIsCondKernelMapSwapProdConst (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [SFinite ν] : ((μ.prod ν).map Prod.swap).IsCondKernel (Kernel.const Ω μ) := by
  rw [prod_swap]
  exact instIsCondKernelProdConst ν μ

/-! ### Change of the conditional kernel -/

/-- A kernel almost everywhere equal to a conditional kernel of `ρ`, for the first marginal of `ρ`,
is a conditional kernel of `ρ`. -/
lemma IsCondKernel.congr {ρ : Measure (α × Ω)} {κ η : Kernel α Ω} [IsSFiniteKernel κ]
    [IsSFiniteKernel η] [ρ.IsCondKernel κ] (h : κ =ᵐ[ρ.fst] η) : ρ.IsCondKernel η where
  disintegrate := by rw [← compProd_congr h, ρ.disintegrate κ]

/-- For an s-finite measure `ρ` on `α × Ω` and a space `Ω` with measurable diagonal, the
deterministic kernel of a measurable function `f` disintegrates `ρ` if and only if the second
coordinate is the image by `f` of the first one, `ρ`-almost everywhere. -/
lemma isCondKernel_deterministic_iff [MeasurableEq Ω] {ρ : Measure (α × Ω)} [SFinite ρ]
    {f : α → Ω} (hf : Measurable f) :
    ρ.IsCondKernel (Kernel.deterministic f hf) ↔ ∀ᵐ p ∂ρ, p.2 = f p.1 := by
  have hm : Measurable fun a ↦ (a, f a) := measurable_id.prodMk hf
  have h_graph : ρ.fst ⊗ₘ Kernel.deterministic f hf = ρ.map fun p ↦ (p.1, f p.1) := by
    simp [compProd_deterministic, fst, map_map hm measurable_fst, Function.comp_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_⟩⟩
  · rw [← ρ.disintegrate (Kernel.deterministic f hf), compProd_deterministic,
      ae_map_iff hm.aemeasurable (p := fun p ↦ p.2 = f p.1)
        (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))]
    simp
  · rw [h_graph]
    conv_rhs => rw [← map_id (μ := ρ)]
    exact map_congr (h.mono fun p hp ↦ by simp [← hp])

/-- On a space `α` with measurable singletons, if an s-finite conditional kernel `κ` of an s-finite
measure `ρ` on `α × Ω` agrees with an s-finite kernel `η` except at the point `a`, then `ρ` is the
sum of `ρ.fst {a} • (κ a).map (Prod.mk a)`, its part above `a`, and of
`ρ.fst.restrict {a}ᶜ ⊗ₘ η`. -/
lemma eq_smul_map_add_restrict_of_isCondKernel [MeasurableSingletonClass α]
    (ρ : Measure (α × Ω)) [SFinite ρ] (κ : Kernel α Ω) {η : Kernel α Ω} [IsSFiniteKernel κ]
    [IsSFiniteKernel η] [ρ.IsCondKernel κ] {a : α} (h : ∀ b ≠ a, κ b = η b) :
    ρ = ρ.fst {a} • (κ a).map (Prod.mk a) + ρ.fst.restrict {a}ᶜ ⊗ₘ η := by
  have h_ae : κ =ᵐ[ρ.fst.restrict {a}ᶜ] η :=
    (ae_restrict_mem (measurableSet_singleton a).compl).mono h
  rw [← compProd_congr h_ae, ← compProd_eq_smul_map_add_restrict, ρ.disintegrate κ]

/-- **Mixing measures whose conditional kernels differ at one point**: on a space `α` with
measurable singletons, let the finite measures `ρ₁` and `ρ₂` on `α × Ω` have s-finite conditional
kernels `κ₁` and `κ₂` that agree with the s-finite kernel `κ` except at a point `a` charged by both
first marginals. If `κ a = p₁ • κ₁ a + p₂ • κ₂ a` with positive weights of sum `1`, then `κ`
disintegrates a mixture `c₁ • ρ₁ + c₂ • ρ₂` with positive weights of sum `1`. -/
theorem exists_isCondKernel_smul_add_smul [MeasurableSingletonClass α] {ρ₁ ρ₂ : Measure (α × Ω)}
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] {κ κ₁ κ₂ : Kernel α Ω} [IsSFiniteKernel κ]
    [IsSFiniteKernel κ₁] [IsSFiniteKernel κ₂] [ρ₁.IsCondKernel κ₁] [ρ₂.IsCondKernel κ₂] {a : α}
    (h₁ : ∀ b ≠ a, κ₁ b = κ b) (h₂ : ∀ b ≠ a, κ₂ b = κ b) (ha₁ : ρ₁.fst {a} ≠ 0)
    (ha₂ : ρ₂.fst {a} ≠ 0) {p₁ p₂ : ℝ≥0} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hκ : κ a = p₁ • κ₁ a + p₂ • κ₂ a) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧ c₁ + c₂ = 1 ∧ (c₁ • ρ₁ + c₂ • ρ₂).IsCondKernel κ := by
  have e₁ := eq_smul_map_add_restrict_of_isCondKernel ρ₁ κ₁ h₁
  have e₂ := eq_smul_map_add_restrict_of_isCondKernel ρ₂ κ₂ h₂
  have d₁ := compProd_eq_smul_map_add_restrict ρ₁.fst κ a
  have d₂ := compProd_eq_smul_map_add_restrict ρ₂.fst κ a
  have hκ' : (κ a).map (Prod.mk a) =
      p₁ • (κ₁ a).map (Prod.mk a) + p₂ • (κ₂ a).map (Prod.mk a) := by
    rw [hκ, Measure.map_add _ _ measurable_prodMk_left,
      Measure.map_smul _ measurable_prodMk_left.aemeasurable,
      Measure.map_smul _ measurable_prodMk_left.aemeasurable]
  -- the weights `cᵢ` are proportional to `pᵢ / mᵢ`, with `mᵢ` the mass of `a` under `ρᵢ.fst`
  lift ρ₁.fst {a} to ℝ≥0 using measure_ne_top _ _ with m₁
  lift ρ₂.fst {a} to ℝ≥0 using measure_ne_top _ _ with m₂
  have hm₁ : 0 < m₁ := pos_iff_ne_zero.2 (by exact_mod_cast ha₁)
  have hm₂ : 0 < m₂ := pos_iff_ne_zero.2 (by exact_mod_cast ha₂)
  rw [Measure.coe_nnreal_smul] at e₁ e₂ d₁ d₂
  set w : ℝ≥0 := (p₁ / m₁ + p₂ / m₂)⁻¹
  have hw : 0 < p₁ / m₁ + p₂ / m₂ := by positivity
  have hc₁ : w * (p₁ / m₁) * m₁ = w * p₁ := by field_simp
  have hc₂ : w * (p₂ / m₂) * m₂ = w * p₂ := by field_simp
  refine ⟨w * (p₁ / m₁), w * (p₂ / m₂), by positivity, by positivity, ?_, ⟨?_⟩⟩
  · rw [← mul_add, inv_mul_cancel₀ hw.ne']
  -- above `a`, the two mixtures agree
  have h_atom : (w * p₁) • (κ a).map (Prod.mk a) + (w * p₂) • (κ a).map (Prod.mk a) =
      (w * p₁) • (κ₁ a).map (Prod.mk a) + (w * p₂) • (κ₂ a).map (Prod.mk a) := by
    rw [← add_smul, ← mul_add, hp, mul_one, hκ', smul_add, smul_smul, smul_smul]
  conv_rhs => rw [e₁, e₂]
  simp only [fst_add, fst_smul, compProd_add_left, compProd_nnreal_smul_left, d₁, d₂, smul_add,
    ← mul_smul, hc₁, hc₂]
  rw [add_add_add_comm, h_atom, add_add_add_comm]

end MeasureTheory.Measure
