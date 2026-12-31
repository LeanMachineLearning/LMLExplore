/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Normed.Module.DualitySet
import LMLExplore.Analysis.Normed.Module.DualitySet
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# The duality map of the finite `ℓᵖ` spaces

For `1 < p < ∞` with Hölder conjugate exponent `q`, half the squared norm of
`PiLp p (fun _ : ι ↦ ℝ)` is differentiable. Its derivative at `x`, read in
`PiLp q (fun _ : ι ↦ ℝ)` through the isometry `PiLp.dualEquiv`, is the vector with coordinates
`‖x‖ ^ (2 - p) * |x i| ^ (p - 2) * x i`: this is the *duality map* `PiLp.dualityMap p q`. It
preserves the norm and pairs with `x` to `‖x‖ ^ 2`, and it is the only map with these two
properties. The duality map of `PiLp q (fun _ : ι ↦ ℝ)` is its inverse.

In mirror descent with the potential `‖·‖ ^ 2 / 2` on `PiLp p (fun _ : ι ↦ ℝ)`, the duality map and
its inverse are the two mirror maps of the `p`-norm algorithms [Ora, Section 6.7].

## Main definitions

* `PiLp.dualityMap p q x`: the vector with coordinates
  `‖x‖ ^ (2 - p.toReal) * |x i| ^ (p.toReal - 2) * x i`.

## Main statements

The duality map commutes with scalar multiplication (`PiLp.dualityMap_smul`). For Hölder
conjugate exponents `p, q ≠ ∞`:

* `PiLp.hasFDerivAt_norm_sq_div_two`: the derivative of `‖·‖ ^ 2 / 2` at `x` is
  `dualEquiv ℝ ι q p (dualityMap p q x)`.
* `PiLp.dualitySet_eq_singleton`: the duality set of `x` is the singleton of this linear form.
* `PiLp.norm_dualityMap`, `PiLp.sum_dualityMap_mul_self`: `‖dualityMap p q x‖ = ‖x‖` and
  `∑ i, dualityMap p q x i * x i = ‖x‖ ^ 2`.
* `PiLp.dualityMap_dualityMap`: `dualityMap q p (dualityMap p q x) = x`.
* `PiLp.dualEquiv_dualityMap_eq_iff`: a linear form `f` is `dualEquiv ℝ ι q p (dualityMap p q x)`
  if and only if `x` is the image under `dualityMap q p` of the vector of coefficients of `f`.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset WithLp
open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] {p q : ℝ≥0∞}

section Def

variable (p q)

/-- The duality map of `PiLp p (fun _ : ι ↦ ℝ)`, with values in `PiLp q (fun _ : ι ↦ ℝ)`: the
coordinates of `dualityMap p q x` are `‖x‖ ^ (2 - p.toReal) * |x i| ^ (p.toReal - 2) * x i`. For
Hölder conjugate `p, q ≠ ∞` it represents the derivative of `‖·‖ ^ 2 / 2` at `x`. -/
noncomputable def dualityMap (x : PiLp p fun _ : ι ↦ ℝ) : PiLp q fun _ : ι ↦ ℝ :=
  toLp q fun i ↦ ‖x‖ ^ (2 - p.toReal) * |x i| ^ (p.toReal - 2) * x i

@[simp]
theorem dualityMap_apply (x : PiLp p fun _ : ι ↦ ℝ) (i : ι) :
    dualityMap p q x i = ‖x‖ ^ (2 - p.toReal) * |x i| ^ (p.toReal - 2) * x i :=
  (rfl)

@[simp]
theorem dualityMap_zero : dualityMap p q (0 : PiLp p fun _ : ι ↦ ℝ) = 0 := by
  ext i
  simp

@[simp]
theorem dualityMap_smul [Fact (1 ≤ p)] (c : ℝ) (x : PiLp p fun _ : ι ↦ ℝ) :
    dualityMap p q (c • x) = c • dualityMap p q x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  ext i
  have h : |c| ^ (2 - p.toReal) * |c| ^ (p.toReal - 2) = 1 := by
    rw [← Real.rpow_add (abs_pos.2 hc), sub_add_sub_cancel, sub_self, Real.rpow_zero]
  simp only [dualityMap_apply, smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _), Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  linear_combination (‖x‖ ^ (2 - p.toReal) * |x i| ^ (p.toReal - 2) * (c * x i)) * h

end Def

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- **The derivative of half the squared `ℓᵖ` norm is the duality map**, for `1 < p < ∞`. -/
theorem hasFDerivAt_norm_sq_div_two (hp : p ≠ ∞) (hq : q ≠ ∞) (x : PiLp p fun _ : ι ↦ ℝ) :
    HasFDerivAt (fun y ↦ ‖y‖ ^ 2 / 2) (dualEquiv ℝ ι q p (dualityMap p q x)) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [dualityMap_zero, map_zero]
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) ?_ one_lt_two
    refine Asymptotics.isBigO_of_le _ fun y ↦ ?_
    rw [sub_zero, norm_div, Real.norm_two]
    linarith [norm_nonneg (‖y‖ ^ 2)]
  have hP : 1 < p.toReal := (ENNReal.HolderConjugate.toReal_of_ne_top hp hq).lt
  have hP₀ : 0 < p.toReal := zero_lt_one.trans hP
  have hx_norm : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- differentiate `‖y‖ ^ 2 / 2 = (∑ i, |y i| ^ p) ^ (2 / p) / 2`
  have h_fun : (fun y : PiLp p fun _ : ι ↦ ℝ ↦ ‖y‖ ^ 2 / 2) =
      fun y ↦ (∑ i, |y i| ^ p.toReal) ^ (2 / p.toReal) / 2 := by
    simp only [norm_sq_eq_sum_rpow hP₀, Real.norm_eq_abs]
  have h_sum : ∑ i, |x i| ^ p.toReal = ‖x‖ ^ p.toReal := by
    simpa only [Real.norm_eq_abs] using (norm_rpow_eq_sum hP₀ x).symm
  have h_deriv : HasFDerivAt (fun y : PiLp p fun _ : ι ↦ ℝ ↦ ∑ i, |y i| ^ p.toReal)
      (∑ i, (p.toReal * |x i| ^ (p.toReal - 2) * x i) • proj (𝕜 := ℝ) p (fun _ : ι ↦ ℝ) i) x := by
    refine .fun_sum fun i _ ↦ ?_
    have h := (hasDerivAt_abs_rpow (proj (𝕜 := ℝ) p (fun _ : ι ↦ ℝ) i x) hP).comp_hasFDerivAt x
      (proj (𝕜 := ℝ) p (fun _ : ι ↦ ℝ) i).hasFDerivAt
    simpa only [Function.comp_def, proj_apply] using h
  have h_ne : ∑ i, |x i| ^ p.toReal ≠ 0 := h_sum ▸ (Real.rpow_pos_of_pos hx_norm _).ne'
  rw [h_fun]
  refine ((h_deriv.rpow_const (p := 2 / p.toReal) (Or.inl h_ne)).mul_const 2⁻¹).congr_fderiv ?_
  have h_exp : p.toReal * (2 / p.toReal - 1) = 2 - p.toReal := by field_simp
  rw [h_sum, ← Real.rpow_mul hx_norm.le, h_exp, dualEquiv_eq_sum_smul_proj, smul_smul, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, dualityMap_apply]
  congr 1
  field_simp

/-- For `1 < p < ∞`, the linear form represented by `dualityMap p q x` is the only one with value
`‖x‖ ^ 2` at `x` and norm `‖x‖`. -/
theorem dualitySet_eq_singleton (hp : p ≠ ∞) (hq : q ≠ ∞) (x : PiLp p fun _ : ι ↦ ℝ) :
    TauCeti.dualitySet ℝ x = {dualEquiv ℝ ι q p (dualityMap p q x)} :=
  (hasFDerivAt_norm_sq_div_two hp hq x).dualitySet_eq_singleton

private lemma dualEquiv_dualityMap_mem_dualitySet (hp : p ≠ ∞) (hq : q ≠ ∞)
    (x : PiLp p fun _ : ι ↦ ℝ) :
    dualEquiv ℝ ι q p (dualityMap p q x) ∈ TauCeti.dualitySet ℝ x := by
  rw [dualitySet_eq_singleton hp hq]
  exact Set.mem_singleton _

/-- For `1 < p < ∞`, the duality map preserves the norm. -/
@[simp]
theorem norm_dualityMap (hp : p ≠ ∞) (hq : q ≠ ∞) (x : PiLp p fun _ : ι ↦ ℝ) :
    ‖dualityMap p q x‖ = ‖x‖ := by
  simpa only [LinearIsometryEquiv.norm_map] using
    (TauCeti.mem_dualitySet_iff.1 (dualEquiv_dualityMap_mem_dualitySet hp hq x)).2

/-- For `1 < p < ∞`, the pairing of `dualityMap p q x` with `x` is `‖x‖ ^ 2`. -/
theorem sum_dualityMap_mul_self (hp : p ≠ ∞) (hq : q ≠ ∞) (x : PiLp p fun _ : ι ↦ ℝ) :
    ∑ i, dualityMap p q x i * x i = ‖x‖ ^ 2 := by
  simpa only [dualEquiv_apply, RCLike.ofReal_real_eq_id, id] using
    (TauCeti.mem_dualitySet_iff.1 (dualEquiv_dualityMap_mem_dualitySet hp hq x)).1

/-- **The duality maps of `ℓᵖ` and `ℓ^q` are inverse to each other**, for Hölder conjugate
`p, q ≠ ∞`. -/
@[simp]
theorem dualityMap_dualityMap (hp : p ≠ ∞) (hq : q ≠ ∞) (x : PiLp p fun _ : ι ↦ ℝ) :
    dualityMap q p (dualityMap p q x) = x := by
  -- `x`, as a linear form on `ℓ^q`, is in the duality set of `dualityMap p q x`
  have h : dualEquiv ℝ ι p q x ∈ TauCeti.dualitySet ℝ (dualityMap p q x) := by
    refine TauCeti.mem_dualitySet_iff.2 ⟨?_, by simp [hp, hq]⟩
    rw [dualEquiv_apply, norm_dualityMap hp hq, RCLike.ofReal_real_eq_id, id,
      ← sum_dualityMap_mul_self hp hq]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [dualitySet_eq_singleton hq hp, Set.mem_singleton_iff] at h
  exact ((dualEquiv ℝ ι p q).injective h).symm

/-- For Hölder conjugate `p, q ≠ ∞`, a linear form `f` is represented by `dualityMap p q x` if and
only if `x` is the image under `dualityMap q p` of the vector of coefficients of `f`. -/
theorem dualEquiv_dualityMap_eq_iff (hp : p ≠ ∞) (hq : q ≠ ∞) {x : PiLp p fun _ : ι ↦ ℝ}
    {f : PiLp p (fun _ : ι ↦ ℝ) →L[ℝ] ℝ} :
    dualEquiv ℝ ι q p (dualityMap p q x) = f ↔
      x = dualityMap q p ((dualEquiv ℝ ι q p).symm f) := by
  have : q.HolderConjugate p := .symm
  rw [← LinearIsometryEquiv.eq_symm_apply]
  constructor
  · intro h
    rw [← h, dualityMap_dualityMap hp hq]
  · rintro rfl
    rw [dualityMap_dualityMap hq hp]

end PiLp
