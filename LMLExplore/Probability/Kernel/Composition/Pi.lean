/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt
import LMLExplore.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Products of finitely many kernels

For finitely many finite kernels `κ i` from `Ω` to `𝓨 i`, the kernel `Kernel.pi κ` from `Ω` to the
product `∀ i, 𝓨 i` sends `x` to the product measure of the `κ i x`. Given `x`, the coordinates of a
point drawn from it are independent. It extends Mathlib's `κ ×ₖ η` from two kernels to a finite
family.

## Main definitions

* `ProbabilityTheory.Kernel.pi`: the product of a finite family of finite kernels.

## Main statements

* `ProbabilityTheory.Kernel.pi_apply`: `Kernel.pi κ x = Measure.pi fun i ↦ κ i x`.
* `ProbabilityTheory.Kernel.pi_const`: a product of constant kernels is constant.
* `ProbabilityTheory.Kernel.map_eval_pi`: the coordinate `i` of a product of Markov kernels has the
  kernel `κ i`.
* `ProbabilityTheory.Kernel.map_piSplitAt_pi`: `Kernel.pi κ` is the product `×ₖ` of the kernel `κ i`
  and of the product of the other kernels, up to the equivalence
  `MeasurableEquiv.piSplitAt i 𝓨`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {Ω ι : Type*} [Fintype ι] {𝓨 : ι → Type*} {mΩ : MeasurableSpace Ω}
  [∀ i, MeasurableSpace (𝓨 i)]

/-- The product of finitely many finite kernels `κ i` from `Ω` to `𝓨 i`: the kernel from `Ω` to
`∀ i, 𝓨 i` that sends `x` to the product measure of the `κ i x`. -/
protected noncomputable def pi (κ : ∀ i, Kernel Ω (𝓨 i)) [∀ i, IsFiniteKernel (κ i)] :
    Kernel Ω (∀ i, 𝓨 i) where
  toFun x := Measure.pi fun i ↦ κ i x
  measurable' := Measure.measurable_pi fun i ↦ (κ i).measurable

variable (κ : ∀ i, Kernel Ω (𝓨 i))

/-- The value of `Kernel.pi κ` at `x` is the product measure of the `κ i x`. -/
@[simp]
lemma pi_apply [∀ i, IsFiniteKernel (κ i)] (x : Ω) :
    Kernel.pi κ x = Measure.pi fun i ↦ κ i x := (rfl)

/-- A finite product of Markov kernels is a Markov kernel. -/
instance [∀ i, IsMarkovKernel (κ i)] : IsMarkovKernel (Kernel.pi κ) :=
  ⟨fun x ↦ by rw [pi_apply]; infer_instance⟩

/-- A finite product of finite kernels is a finite kernel. -/
instance [∀ i, IsFiniteKernel (κ i)] : IsFiniteKernel (Kernel.pi κ) :=
  ⟨∏ i, (κ i).bound, ENNReal.prod_lt_top fun i _ ↦ (κ i).bound_lt_top, fun x ↦ by
    rw [pi_apply, Measure.pi_univ]
    exact Finset.prod_le_prod fun i _ ↦ (κ i).measure_le_bound x _⟩

/-- The product of the constant kernels with values the finite measures `μ i` is the constant kernel
with value their product. -/
@[simp]
lemma pi_const (μ : ∀ i, Measure (𝓨 i)) [∀ i, IsFiniteMeasure (μ i)] :
    Kernel.pi (fun i ↦ const Ω (μ i)) = const Ω (Measure.pi μ) := by
  ext x : 1
  simp

/-- **Marginals of a product.** The image of a product of Markov kernels under the evaluation at `i`
is the kernel `κ i`. -/
@[simp]
lemma map_eval_pi [∀ i, IsMarkovKernel (κ i)] (i : ι) :
    (Kernel.pi κ).map (Function.eval i) = κ i := by
  ext x : 1
  rw [map_apply _ (measurable_pi_apply i), pi_apply]
  exact (measurePreserving_eval (fun i ↦ κ i x) i).map_eq

/-- **Splitting off one kernel of a product.** The equivalence `MeasurableEquiv.piSplitAt i 𝓨`
sends a point of `∀ j, 𝓨 j` to the pair of its coordinate `i` and of its other coordinates. The
image under it of a product of finite kernels is the product of the kernel `κ i` and of the product
of the others. -/
lemma map_piSplitAt_pi [DecidableEq ι] [∀ i, IsFiniteKernel (κ i)] (i : ι) :
    (Kernel.pi κ).map (MeasurableEquiv.piSplitAt i 𝓨) =
      κ i ×ₖ Kernel.pi fun j : {j // j ≠ i} ↦ κ j := by
  ext x : 1
  have h := TauCeti.measurePreserving_piSplitAt (fun i ↦ κ i x) i
  simpa only [map_apply _ h.measurable, prod_apply, pi_apply] using h.map_eq

end ProbabilityTheory.Kernel
