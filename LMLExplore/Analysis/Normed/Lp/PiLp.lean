/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.ENNReal.Holder
import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Finite `ℓᵖ` spaces: the squared norm, linear maps and duality

Over a finite type `ι`, a linear map on `PiLp p (fun _ : ι ↦ R)` is determined by its values at
the basis vectors `PiLp.single p i 1`: it sends `x` to `∑ i, x i • L (PiLp.single p i 1)`.
In online linear optimization on the probability simplex, this identifies a linear loss with the
vector of the losses of the vertices.

For `0 < p < ∞`, the square of the norm of `PiLp p E` is the power `2 / p` of the sum of the `p`-th
powers of the norms of the coordinates.

Over the real or complex numbers `𝕜` and for Hölder conjugate exponents `p` and `q`, the dual norm
of the linear form `x ↦ ∑ i, a i * x i` on `PiLp q (fun _ : ι ↦ 𝕜)` is the `ℓᵖ` norm of `a`, so the
dual of `PiLp q (fun _ : ι ↦ 𝕜)` is `PiLp p (fun _ : ι ↦ 𝕜)`. Tau Ceti's `lp.dualEquiv` is the same
statement for an arbitrary index type, where it needs `q ≠ ∞`. For a finite one, `q = ∞` is
allowed.

## Main definitions

* `PiLp.dualEquiv 𝕜 ι p q`: the linear isometry `a ↦ (x ↦ ∑ i, a i * x i)` of
  `PiLp p (fun _ : ι ↦ 𝕜)` onto the dual of `PiLp q (fun _ : ι ↦ 𝕜)`.

## Main statements

* `PiLp.apply_eq_sum_smul_apply_single`: `L x = ∑ i, x i • L (PiLp.single p i 1)`.
* `PiLp.norm_sq_eq_sum_rpow`: `‖x‖ ^ 2 = (∑ i, ‖x i‖ ^ p) ^ (2 / p)` for `0 < p < ∞`.
* `PiLp.norm_le_sum_norm`: `‖x‖ ≤ ∑ i, ‖x i‖`.
* `PiLp.opNorm_le_card_rpow_mul`: a linear form on `PiLp q (fun _ : ι ↦ 𝕜)` whose values at the
  basis vectors have norm at most `C` has operator norm at most `k ^ (1 / p) * C`, with `k` the
  cardinality of `ι`.
* `PiLp.norm_sum_smul_proj`: `‖∑ i, a i • proj i‖ = ‖a‖`, with the operator norm on
  `PiLp q (fun _ : ι ↦ 𝕜)` on the left and the `ℓᵖ` norm on the right.
* `PiLp.norm_sum_smul_proj_le`: on `PiLp 1 (fun _ : ι ↦ ℝ)`, `‖∑ i, c i • proj i‖ ≤ C` for every
  `C ≥ 0` with `|c i| ≤ C` for all `i`.
-/

public section

open Finset WithLp
open scoped ENNReal

namespace PiLp

/-- A linear map on `PiLp p (fun _ : ι ↦ R)` is determined by its values at the basis vectors:
`L x = ∑ i, x i • L (PiLp.single p i 1)`. -/
theorem apply_eq_sum_smul_apply_single {ι : Type*} [Fintype ι] (p : ℝ≥0∞) [DecidableEq ι]
    {R M F : Type*} [Ring R]
    [AddCommMonoid M] [Module R M] [FunLike F (PiLp p fun _ : ι ↦ R) M] [LinearMapClass F R _ M]
    (L : F) (x : PiLp p fun _ : ι ↦ R) :
    L x = ∑ i, x i • L (single p i 1) := by
  conv_lhs => rw [← (basisFun p R ι).sum_repr x]
  simp [map_sum, map_smul, basisFun_apply]

/-- For `0 < p < ∞`, the square of the `ℓᵖ` norm is the power `2 / p` of the sum of the `p`-th
powers of the norms of the coordinates. -/
theorem norm_sq_eq_sum_rpow {ι : Type*} [Fintype ι] {p : ℝ≥0∞} {E : ι → Type*}
    [∀ i, SeminormedAddGroup (E i)] (hp : 0 < p.toReal) (x : PiLp p E) :
    ‖x‖ ^ 2 = (∑ i, ‖x i‖ ^ p.toReal) ^ (2 / p.toReal) := by
  rw [norm_eq_sum hp, ← Real.rpow_two,
    ← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity), one_div_mul_eq_div]

/-- The `ℓᵖ` norm is at most the sum of the norms of the coordinates, which is the `ℓ¹` norm. -/
theorem norm_le_sum_norm {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp p E) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  classical
  calc ‖x‖ = ‖∑ i, single p i (x i)‖ := by rw [univ_sum_single]
    _ ≤ ∑ i, ‖single p i (x i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ := by simp only [norm_single]

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

section Dual

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- For Hölder conjugate exponents `p` and `q`, the linear form `x ↦ ∑ i, a i * x i` on
`PiLp q (fun _ : ι ↦ 𝕜)` has operator norm the `ℓᵖ` norm of `a`. -/
theorem norm_sum_smul_proj (a : PiLp p fun _ : ι ↦ 𝕜) :
    ‖∑ i, a i • proj (𝕜 := 𝕜) q (fun _ : ι ↦ 𝕜) i‖ = ‖a‖ := by
  classical
  -- transfer the pairing of `ℓᵖ` and `ℓ^q` through the isometries `lpPiLpₗᵢ`
  let e := lpPiLpₗᵢ (p := q) (fun _ : ι ↦ 𝕜) 𝕜
  let a' : lp (fun _ : ι ↦ 𝕜) p := (lpPiLpₗᵢ (fun _ : ι ↦ 𝕜) 𝕜).symm a
  have ha' : ‖a'‖ = ‖a‖ := LinearIsometryEquiv.norm_map _ a
  have hmul : ‖ContinuousLinearMap.mul 𝕜 𝕜‖ ≤ ((1 : NNReal) : ℝ) := by
    simp
  let P := lp.dualPairing (𝕜 := 𝕜) p q (fun _ : ι ↦ ContinuousLinearMap.mul 𝕜 𝕜) (fun _ ↦ hmul)
  have h_eq : (∑ i, a i • proj (𝕜 := 𝕜) q (fun _ : ι ↦ 𝕜) i).comp
      (e.toContinuousLinearEquiv : lp (fun _ : ι ↦ 𝕜) q →L[𝕜] PiLp q fun _ : ι ↦ 𝕜) = P a' := by
    ext x
    simp [P, a', e, lp.dualPairing_apply, tsum_fintype, coe_lpPiLpₗᵢ, coe_lpPiLpₗᵢ_symm]
  have h_norm : ‖∑ i, a i • proj (𝕜 := 𝕜) q (fun _ : ι ↦ 𝕜) i‖ = ‖P a'‖ := by
    rw [← h_eq]
    exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e).symm
  rw [h_norm, ← ha']
  refine le_antisymm ?_ ((P a').norm_le_opNorm_of_forall_eq_lp_single a' fun i ↦ ?_)
  · simpa using (P.le_opNorm a').trans (mul_le_mul_of_nonneg_right
      (lp.norm_dualPairing (p := p) (q := q) _ fun _ ↦ hmul) (norm_nonneg a'))
  · simp [P, lp.dualPairing_apply, lp.single_apply, Pi.single_apply]

variable (𝕜 ι p q)

/-- **The dual of a finite `ℓ^q` space**: for Hölder conjugate exponents `p` and `q`, `1` and `∞`
included, `a ↦ (x ↦ ∑ i, a i * x i)` is a linear isometry of `PiLp p (fun _ : ι ↦ 𝕜)` onto the
dual of `PiLp q (fun _ : ι ↦ 𝕜)`. -/
noncomputable def dualEquiv : PiLp p (fun _ : ι ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜) :=
  .ofSurjective
    { toFun a := ∑ i, a i • proj q (fun _ : ι ↦ 𝕜) i
      map_add' a b := by simp [add_smul, sum_add_distrib]
      map_smul' c a := by simp [mul_smul, smul_sum]
      norm_map' := norm_sum_smul_proj } fun f ↦ by
    classical
    refine ⟨toLp p fun i ↦ f (single q i 1), ContinuousLinearMap.ext fun x ↦ ?_⟩
    simp [apply_eq_sum_smul_apply_single q f x, mul_comm]

variable {𝕜 ι p q}

theorem dualEquiv_eq_sum_smul_proj (a : PiLp p fun _ : ι ↦ 𝕜) :
    dualEquiv 𝕜 ι p q a = ∑ i, a i • proj q (fun _ : ι ↦ 𝕜) i := by
  simp only [dualEquiv, LinearIsometryEquiv.coe_ofSurjective, LinearIsometry.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem dualEquiv_apply (a : PiLp p fun _ : ι ↦ 𝕜) (x : PiLp q fun _ : ι ↦ 𝕜) :
    dualEquiv 𝕜 ι p q a x = ∑ i, a i * x i := by
  simp [dualEquiv_eq_sum_smul_proj]

/-- The coordinates of the vector representing a linear form are its values at the basis
vectors. -/
@[simp]
theorem dualEquiv_symm_apply [DecidableEq ι] (f : StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜)) (i : ι) :
    (dualEquiv 𝕜 ι p q).symm f i = f (single q i 1) := by
  obtain ⟨a, rfl⟩ := (dualEquiv 𝕜 ι p q).surjective f
  simp

/-- For Hölder conjugate exponents `p` and `q`, a linear form on `PiLp q (fun _ : ι ↦ 𝕜)` whose
values at the basis vectors have norm at most `C ≥ 0` has operator norm at most `k ^ (1 / p) * C`,
with `k` the cardinality of `ι`: the `ℓᵖ` norm is at most `k ^ (1 / p)` times the sup norm. -/
theorem opNorm_le_card_rpow_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] [p.HolderConjugate q] [DecidableEq ι]
    (f : StrongDual 𝕜 (PiLp q fun _ : ι ↦ 𝕜)) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, ‖f (single q i 1)‖ ≤ C) :
    ‖f‖ ≤ (Fintype.card ι : ℝ) ^ (1 / p).toReal * C := by
  have h := (lipschitzWith_toLp p fun _ : ι ↦ 𝕜).norm_le_mul (toLp_zero p)
    (ofLp ((dualEquiv 𝕜 ι p q).symm f))
  rw [toLp_ofLp, LinearIsometryEquiv.norm_map] at h
  push_cast at h
  refine h.trans ?_
  gcongr
  exact (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ by simpa using hf i

end Dual

/-- **The dual of the `ℓ¹` norm is the `ℓ^∞` norm**, one inequality. On `PiLp 1 (fun _ : ι ↦ ℝ)`,
the linear form `x ↦ ∑ i, c i * x i` has operator norm at most every `C ≥ 0` with `|c i| ≤ C` for
all `i`. -/
theorem norm_sum_smul_proj_le {c : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    ‖∑ i, c i • proj (𝕜 := ℝ) 1 (fun _ : ι ↦ ℝ) i‖ ≤ C := by
  refine (norm_sum_smul_proj (toLp ∞ c)).trans_le ?_
  rw [norm_toLp]
  exact (pi_norm_le_iff_of_nonneg hC).2 hc

end PiLp
