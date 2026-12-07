/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import LMLExplore.Analysis.Convex.Simplex

/-!
# Linear maps on `PiLp p (fun _ : ι ↦ R)` and their values at the basis vectors

Over a finite type `ι`, a linear map on `PiLp p (fun _ : ι ↦ R)` is determined by its values at
the basis vectors `PiLp.single p i 1`: it sends `x` to `∑ i, x i • L (PiLp.single p i 1)`.
In online linear optimization on the probability simplex, this identifies a linear loss with the
vector of the losses of the vertices. On `PiLp 1 (fun _ : ι ↦ ℝ)`, the dual norm of the linear
form `x ↦ ∑ i, c i * x i` is at most the largest `|c i|`: the dual of the `ℓ¹` norm is the `ℓ^∞`
norm.

## Main statements

* `PiLp.apply_eq_sum_smul_apply_single`: `L x = ∑ i, x i • L (PiLp.single p i 1)`.
* `PiLp.norm_sum_smul_proj_le`: on `PiLp 1 (fun _ : ι ↦ ℝ)`, `‖∑ i, c i • proj i‖ ≤ C` for every
  `C ≥ 0` with `|c i| ≤ C` for all `i`.
* `LMLExplore.norm_eq_one_of_ofLp_mem_simplex`: the vectors of the simplex have `ℓ¹` norm `1`.
-/

public section

open Finset WithLp
open scoped ENNReal

namespace PiLp

variable {ι : Type*} [Fintype ι] (p : ℝ≥0∞)

/-- A linear map on `PiLp p (fun _ : ι ↦ R)` is determined by its values at the basis vectors:
`L x = ∑ i, x i • L (PiLp.single p i 1)`. -/
theorem apply_eq_sum_smul_apply_single [DecidableEq ι] {R M F : Type*} [Ring R]
    [AddCommMonoid M] [Module R M] [FunLike F (PiLp p fun _ : ι ↦ R) M] [LinearMapClass F R _ M]
    (L : F) (x : PiLp p fun _ : ι ↦ R) :
    L x = ∑ i, x i • L (single p i 1) := by
  conv_lhs => rw [← (basisFun p R ι).sum_repr x]
  simp [map_sum, map_smul, basisFun_apply]

/-- **The dual of the `ℓ¹` norm is the `ℓ^∞` norm**, one inequality. On `PiLp 1 (fun _ : ι ↦ ℝ)`,
the linear form `x ↦ ∑ i, c i * x i` has operator norm at most every `C ≥ 0` with `|c i| ≤ C` for
all `i`. -/
theorem norm_sum_smul_proj_le {c : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    ‖∑ i, c i • proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have h_apply : (∑ i, c i • proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i) x = ∑ i, c i * x i := by simp
  rw [h_apply, norm_eq_of_L1, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)

end PiLp

namespace LMLExplore

/-- The vectors of the simplex have `ℓ¹` norm `1`. -/
theorem norm_eq_one_of_ofLp_mem_simplex {ι : Type*} [Fintype ι] {x : PiLp 1 fun _ : ι ↦ ℝ}
    (hx : ofLp x ∈ simplex ι) : ‖x‖ = 1 := by
  obtain ⟨hx0, hx1⟩ := mem_simplex_iff.1 hx
  rw [PiLp.norm_eq_of_L1, ← hx1]
  exact sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hx0 i)]

end LMLExplore
