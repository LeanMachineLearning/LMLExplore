/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp

/-!
# Positive linear functionals on `L²`

A real function in `L²` is nonnegative when its integrals against the nonnegative functions of `L²`
are. With the Riesz representation theorem, a continuous linear functional on a finite product of
spaces `L²(m a)` that is nonnegative on the nonnegative functions is a sum of integrals against
nonnegative weights.

## Main statements

* `MeasureTheory.Lp.nonneg_of_forall_integral_mul_nonneg`: `g : L²` is nonnegative if
  `0 ≤ ∫ g * p` for every `p ≥ 0` in `L²`.
* `MeasureTheory.L2.exists_nonneg_forall_eq_sum_integral_mul_of_nonneg`: the representation of the
  positive continuous linear functionals on a finite product of spaces `L²(m a)`.
-/

public section

open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

/-- A real function `g` in `L²` such that `0 ≤ ∫ g * p` for every nonnegative `p` in `L²` is
nonnegative. -/
theorem Lp.nonneg_of_forall_integral_mul_nonneg {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}
    {μ : Measure 𝓧} {g : Lp ℝ 2 μ} (h : ∀ p : Lp ℝ 2 μ, 0 ≤ p → 0 ≤ ∫ x, g x * p x ∂μ) :
    0 ≤ g := by
  have hg : AEFinStronglyMeasurable g μ :=
    (Lp.memLp g).aefinStronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top
  refine (Lp.coeFn_nonneg g).1 <| hg.ae_nonneg_of_forall_setIntegral_nonneg
    (fun s _ hμs ↦ integrableOn_Lp_of_measure_ne_top g one_le_two hμs.ne) fun s hs hμs ↦ ?_
  -- the integral over `s` is the integral against the indicator of `s`
  have h0 : 0 ≤ indicatorConstLp 2 hs hμs.ne (1 : ℝ) := (Lp.coeFn_nonneg _).1 <| by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs.ne) (c := (1 : ℝ))]
      with x hx
    rw [Pi.zero_apply, hx]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  rw [← L2.inner_indicatorConstLp_one hs hμs.ne g, L2.inner_def]
  simpa using h _ h0

/-- **Positive linear functionals on a finite product of `L²` spaces.** A continuous linear
functional on the product of the spaces `L²(m a)`, for `a` in a finite type, that is nonnegative on
the nonnegative functions is a sum of integrals against nonnegative weights in `L²(m a)`. -/
theorem L2.exists_nonneg_forall_eq_sum_integral_mul_of_nonneg {α : Type*} [Fintype α]
    {𝓧 : α → Type*} {m𝓧 : ∀ a, MeasurableSpace (𝓧 a)} {m : ∀ a, Measure (𝓧 a)}
    (ℓ : StrongDual ℝ (∀ a, Lp ℝ 2 (m a))) (hℓ : ∀ p, 0 ≤ p → 0 ≤ ℓ p) :
    ∃ g : ∀ a, Lp ℝ 2 (m a), (∀ a, 0 ≤ g a) ∧ ∀ v, ℓ v = ∑ a, ∫ x, g a x * v a x ∂m a := by
  classical
  set g : ∀ a, Lp ℝ 2 (m a) := fun a ↦ (InnerProductSpace.toDual ℝ (Lp ℝ 2 (m a))).symm
    (ℓ.comp (ContinuousLinearMap.single ℝ (fun a ↦ Lp ℝ 2 (m a)) a))
  have hg (a : α) (v : Lp ℝ 2 (m a)) : ℓ (Pi.single a v) = ∫ x, g a x * v x ∂m a := by
    rw [← ContinuousLinearMap.single_apply ℝ, ← ContinuousLinearMap.comp_apply,
      ← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  refine ⟨g, fun a ↦ Lp.nonneg_of_forall_integral_mul_nonneg fun p hp ↦ ?_, fun v ↦ ?_⟩
  · rw [← hg]
    exact hℓ _ (Pi.single_nonneg.2 hp)
  · conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hg a (v a)

end MeasureTheory
