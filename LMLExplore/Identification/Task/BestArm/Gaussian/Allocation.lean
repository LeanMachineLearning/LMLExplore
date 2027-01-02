/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Gaussian.Basic
public import Mathlib.Analysis.Analytic.Basic
import LMLExplore.Topology.Order.OrderClosed
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Analytic.Inverse

/-!
# The optimal allocation of Gaussian best arm identification

For best arm identification with Gaussian arms `𝒩(μ c, v c)` of known variances `v c ≠ 0`, at a
vector of means `μ` with unique best arm `a` and at least two arms, let `e_b = (μ a - μ b)² / 2` for
`b ≠ a`. This file gives the value `D*(μ) = 1 / T*(μ)` of the pure exploration game and its optimal
allocation `w*(μ)` as functions of the root `r` of a scalar equation:
`∑_{b ≠ a} v b (r / (e_b - r))² = v a`, with `0 < r < e_b` for all `b ≠ a`. They are
`D* = (v a / r + ∑_{b ≠ a} v b / (e_b - r))⁻¹`, `w*_a = D* v a / r` and
`w*_b = D* v b / (e_b - r)` for `b ≠ a`. For arms of variance one, the equation is
`∑_{b ≠ a} (r / (e_b - r))² = 1`, its root satisfies `r ≤ e_b / 2`, and `w*_a = D* / r`,
`w*_b = D* / (e_b - r)` [EVR26, Note 67, Lemma 1]. This is the Gaussian case of
[GK16, Theorem 5]: with `x_b(r) = r / (e_b - r)`, the equation is the equation `F_μ(r) = 1` of that
theorem, and the allocation is the one given there, `w*_a = 1 / (1 + ∑_{c ≠ a} x_c(r))` and
`w*_b = x_b(r) w*_a`.

The root, the value and the optimal allocation are analytic functions of `μ` near every vector of
means with a unique best arm. So near `μ` the optimal allocation and the value are Lipschitz, and
the value has a Lipschitz derivative. These are the regularity conditions on the game under which
[EVR26, Note 67] bounds the second-order term of the expected number of observations.

## Main definitions

* `LMLExplore.Identification.IsGaussianBaiRoot v μ a r`: `r` is a root of the scalar equation.
* `LMLExplore.Identification.gaussianBaiRoot v μ a`: the root of the scalar equation.
* `LMLExplore.Identification.gaussianBaiValue v μ a`: the value `D*`, as a function of the root.
* `LMLExplore.Identification.gaussianBaiAlloc v μ a`: the allocation `w*`, as a function of the
  root.

## Main statements

The variances are not zero, there are at least two arms (except in the last item) and `ν` is a
family of bandits with arms `ν μ c = 𝒩(μ c, v c)`.

* `LMLExplore.Identification.isGaussianBaiRoot_gaussianBaiRoot`,
  `LMLExplore.Identification.IsGaussianBaiRoot.eq_gaussianBaiRoot`: if `μ b ≠ μ a` for all `b ≠ a`,
  then `gaussianBaiRoot v μ a` is the only root of the scalar equation.
* `LMLExplore.Identification.isGaussianBaiRoot_one_iff`: the scalar equation for variance one.
* `LMLExplore.Identification.optAlloc_baiTask_gaussianReal`,
  `LMLExplore.Identification.gameValue_baiTask_gaussianReal`: if `a` is the unique best arm of `μ`,
  then `gaussianBaiAlloc v μ a` is the only optimal allocation and `gaussianBaiValue v μ a` is the
  value of the game. For arms of the same variance `σ2`,
  `LMLExplore.Identification.optAlloc_baiTask_gaussianBandit` and
  `LMLExplore.Identification.gameValue_baiTask_gaussianBandit` express them with the functions for
  variance one.
* `LMLExplore.Identification.exists_sum_mul_sq_sub_lt_gaussianBaiValue`: if `a` is the unique best
  arm of `μ`, then every allocation other than `gaussianBaiAlloc v μ a` has an alternative of cost
  less than `gaussianBaiValue v μ a`.
* `LMLExplore.Identification.analyticAt_gaussianBaiRoot`,
  `LMLExplore.Identification.analyticAt_gaussianBaiValue`,
  `LMLExplore.Identification.analyticAt_gaussianBaiAlloc`: the root, the value and the allocation
  are analytic at every `μ` with `μ b ≠ μ a` for all `b ≠ a`.
* `LMLExplore.Identification.exists_pos_forall_le_toReal_gameValue_baiTask_gaussianReal`: the value
  has a positive lower bound on every compact set of vectors of means with a unique best arm.
* `LMLExplore.Identification.hasFDerivAt_gaussianBaiRoot`: the derivative of the root at such a `μ`.
* `LMLExplore.Identification.hasFDerivAt_gaussianBaiValue`: the derivative of the value at such a
  `μ`, in the direction `x`, is `∑_{b ≠ a} (w*_b² / v b) (μ a - μ b) (x a - x b)`.
* `LMLExplore.Identification.exists_lipschitzOnWith_of_mem_optAlloc_baiTask_gaussianReal`,
  `LMLExplore.Identification.exists_lipschitzOnWith_toReal_gameValue_baiTask_gaussianReal`,
  `LMLExplore.Identification.exists_lipschitzOnWith_fderiv_toReal_gameValue_baiTask_gaussianReal`:
  for any number of arms, if `a` is the unique best arm of `μ`, then the optimal allocations, the
  value of the game and its derivative are Lipschitz on a neighbourhood of `μ`.

## Implementation notes

The optimality of `gaussianBaiAlloc v μ a` is the characterization
`mem_optAlloc_baiTask_gaussianReal_iff` of
`LMLExplore/Identification/Task/BestArm/Gaussian/Basic.lean`: `v c D* / w*_c` is `r` for `c = a` and
`e_c - r` otherwise, so that the costs of the pairs `(a, b)` are all equal to `D*`, and the equation
`∑_{b ≠ a} w b² / v b = w a² / v a` is the scalar equation.
The regularity of the root is Tau Ceti's analytic implicit root theorem.

The facts about the scalar equation and its root only need `μ b ≠ μ a` for `b ≠ a`. They are stated
under this hypothesis.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/FirstOrder.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms have variance one and the
optimality is proved without the characterization. The derivative of the root is adapted from
`AltChart.lean` in the same directory, where it is computed in one direction. The alternative of
cost less than `D*` is adapted from `GaussianCounts.lean` in the same directory, at commit
`d64e10e`, where it is an explicit vector.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Lemma 1.
* [GK16] A. Garivier and E. Kaufmann, *Optimal best arm identification with fixed confidence*,
  COLT 2016, Theorem 5.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] {v : α → ℝ≥0} {μ : α → ℝ} {a b : α} {r r' : ℝ}

/-! ### The scalar equation -/

/-- `IsGaussianBaiRoot v μ a r` says that `r` is a root of the scalar equation of best arm
identification with Gaussian arms `𝒩(μ c, v c)`, for the best arm `a`: with
`e_b = (μ a - μ b)² / 2`, `0 < r < e_b` for all `b ≠ a` and
`∑_{b ≠ a} v b (r / (e_b - r))² = v a`. -/
structure IsGaussianBaiRoot (v : α → ℝ≥0) (μ : α → ℝ) (a : α) (r : ℝ) : Prop where
  /-- A root of the scalar equation is positive. -/
  pos : 0 < r
  /-- A root of the scalar equation is smaller than `e_b = (μ a - μ b)² / 2` for all `b ≠ a`. -/
  lt : ∀ b ≠ a, r < (μ a - μ b) ^ 2 / 2
  /-- The scalar equation `∑_{b ≠ a} v b (r / (e_b - r))² = v a`. -/
  sum_eq : ∑ b ∈ Finset.univ.erase a, v b * (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2 = (v a : ℝ)

/-- For `v a ≠ 0`, the scalar equation has at most one root. -/
theorem IsGaussianBaiRoot.eq (h : IsGaussianBaiRoot v μ a r) (h' : IsGaussianBaiRoot v μ a r')
    (hva : v a ≠ 0) : r = r' := by
  wlog hlt : r < r' generalizing r r'
  · exact (not_lt.1 hlt).eq_or_lt.elim Eq.symm fun hlt ↦ (this h' h hlt).symm
  -- All the terms are larger at `r'` than at `r`, and some arm `b ≠ a` has `v b ≠ 0`.
  have h_term {c : α} (hc : c ∈ Finset.univ.erase a) :
      (r / ((μ a - μ c) ^ 2 / 2 - r)) ^ 2 < (r' / ((μ a - μ c) ^ 2 / 2 - r')) ^ 2 := by
    have hr := h.pos
    have hr' := h'.pos
    have h_sub' := sub_pos.2 (h'.lt c (Finset.ne_of_mem_erase hc))
    have h_sub : 0 < (μ a - μ c) ^ 2 / 2 - r := by linarith
    gcongr
  obtain ⟨b, hb, hvb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (h.sum_eq.trans_ne (NNReal.coe_ne_zero.2 hva))
  have hvb' : (0 : ℝ) < v b := (v b).coe_nonneg.lt_of_ne' (left_ne_zero_of_mul hvb)
  refine absurd (h.sum_eq.trans h'.sum_eq.symm) (Finset.sum_lt_sum (fun c hc ↦ ?_) ⟨b, hb, ?_⟩).ne
  · exact mul_le_mul_of_nonneg_left (h_term hc).le (v c).coe_nonneg
  · exact mul_lt_mul_of_pos_left (h_term hb) hvb'

/-- Dividing the scalar equation by `r²`: `∑_{b ≠ a} v b / (e_b - r)² = v a / r²`, with
`e_b = (μ a - μ b)² / 2`. -/
theorem IsGaussianBaiRoot.sum_div_sq_eq (h : IsGaussianBaiRoot v μ a r) :
    ∑ b ∈ Finset.univ.erase a, v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 2 = v a / r ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 h.pos.ne'), ← h.sum_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]

/-- A root `r` of the scalar equation satisfies `(√(v a) + √(v b)) r ≤ √(v a) e_b` for all `b ≠ a`,
with `e_b = (μ a - μ b)² / 2`. For equal variances, this is `r ≤ e_b / 2`. -/
theorem IsGaussianBaiRoot.sqrt_add_sqrt_mul_le (h : IsGaussianBaiRoot v μ a r) (hb : b ≠ a) :
    (√(v a) + √(v b)) * r ≤ √(v a) * ((μ a - μ b) ^ 2 / 2) := by
  have hlt := sub_pos.2 (h.lt b hb)
  have h_le : v b * (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2 ≤ v a := by
    rw [← h.sum_eq]
    exact Finset.single_le_sum
      (f := fun b ↦ (v b : ℝ) * (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2) (fun c _ ↦ by positivity)
      (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
  have h_sqrt := Real.sqrt_le_sqrt h_le
  rw [Real.sqrt_mul (v b).coe_nonneg, Real.sqrt_sq (div_nonneg h.pos.le hlt.le), mul_div_assoc',
    div_le_iff₀ hlt] at h_sqrt
  linarith

/-- If `v a ≠ 0` and `v a ≤ v b` for an arm `b ≠ a`, then a root `r` of the scalar equation is at
most `e_b / 2`, with `e_b = (μ a - μ b)² / 2`. -/
theorem IsGaussianBaiRoot.le_div_two (h : IsGaussianBaiRoot v μ a r) (hva : v a ≠ 0)
    (hb : b ≠ a) (hvb : v a ≤ v b) : r ≤ (μ a - μ b) ^ 2 / 2 / 2 := by
  have h_pos : 0 < √(v a) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hva))
  have h_sqrt : √(v a) ≤ √(v b) := Real.sqrt_le_sqrt hvb
  refine le_of_mul_le_mul_left ?_ h_pos
  linarith [h.sqrt_add_sqrt_mul_le hb, mul_le_mul_of_nonneg_right h_sqrt h.pos.le]

/-- For arms of variance one, `r` is a root of the scalar equation if and only if `0 < r ≤ e_b / 2`
for all `b ≠ a`, with `e_b = (μ a - μ b)² / 2`, and `∑_{b ≠ a} (r / (e_b - r))² = 1`. -/
theorem isGaussianBaiRoot_one_iff :
    IsGaussianBaiRoot 1 μ a r ↔ 0 < r ∧ (∀ b ≠ a, r ≤ (μ a - μ b) ^ 2 / 2 / 2) ∧
      ∑ b ∈ Finset.univ.erase a, (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2 = 1 :=
  ⟨fun h ↦ ⟨h.pos, fun b hb ↦ h.le_div_two one_ne_zero hb le_rfl, by simpa using h.sum_eq⟩,
    fun ⟨h0, hle, h_sum⟩ ↦ ⟨h0, fun b hb ↦ by linarith [hle b hb], by simpa using h_sum⟩⟩

/-- For `c ≠ 0`, the variances `c v` and `v` have the same scalar equation. -/
@[simp]
lemma isGaussianBaiRoot_smul_iff {c : ℝ≥0} (hc : c ≠ 0) :
    IsGaussianBaiRoot (c • v) μ a r ↔ IsGaussianBaiRoot v μ a r := by
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  refine ⟨fun h ↦ ⟨h.pos, h.lt, mul_left_cancel₀ hc' ?_⟩, fun h ↦ ⟨h.pos, h.lt, ?_⟩⟩
  · rw [Finset.mul_sum]
    simpa only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_assoc] using h.sum_eq
  · simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_assoc]
    rw [← Finset.mul_sum, h.sum_eq]

omit [Fintype α] [DecidableEq α] in
/-- For `v a ≠ 0`, `v b ≠ 0` and `μ b ≠ μ a`, the term `v b (r / (e_b - r))²` of the arm `b` in the
scalar equation, with `e_b = (μ a - μ b)² / 2`, is equal to `v a` at some `r` in `(0, e_b)`. -/
private lemma exists_scalarEquation_term_eq (hva : v a ≠ 0) (hvb : v b ≠ 0) (hb : μ b ≠ μ a) :
    ∃ r, 0 < r ∧ r < (μ a - μ b) ^ 2 / 2 ∧
      v b * (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2 = (v a : ℝ) := by
  have he : 0 < (μ a - μ b) ^ 2 / 2 := by
    have := sub_ne_zero.2 hb.symm
    positivity
  set e := (μ a - μ b) ^ 2 / 2
  have hsa : 0 < √(v a) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hva))
  have hsb : 0 < √(v b) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hvb))
  have h_sub : e - √(v a) * e / (√(v a) + √(v b)) = √(v b) * e / (√(v a) + √(v b)) := by
    field_simp
    ring
  refine ⟨√(v a) * e / (√(v a) + √(v b)), by positivity, ?_, ?_⟩
  · rw [← sub_pos, h_sub]
    positivity
  · rw [h_sub, div_div_div_cancel_right₀ (by positivity), mul_div_mul_right _ _ he.ne', div_pow,
      Real.sq_sqrt (v a).coe_nonneg, Real.sq_sqrt (v b).coe_nonneg]
    exact mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hvb)

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, the scalar equation
has a root. -/
theorem exists_isGaussianBaiRoot [Nontrivial α] (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    ∃ r, IsGaussianBaiRoot v μ a r := by
  -- The term of the arm `b` is equal to `v a` at `ρ b`. Let `j` be the arm with the smallest `ρ`.
  choose! ρ hρ_pos hρ_lt hρ using fun b (hb : b ≠ a) ↦
    exists_scalarEquation_term_eq (hv a) (hv b) (hμ b hb)
  obtain ⟨j, hj, h_min⟩ := (Finset.univ.erase a).exists_min_image ρ
    Finset.univ_nontrivial.erase_nonempty
  have hja := Finset.ne_of_mem_erase hj
  have h_lt {r : ℝ} (hr : r ≤ ρ j) {b : α} (hb : b ∈ Finset.univ.erase a) :
      r < (μ a - μ b) ^ 2 / 2 :=
    (hr.trans (h_min b hb)).trans_lt (hρ_lt b (Finset.ne_of_mem_erase hb))
  -- The sum of the terms is `0` at `0` and at least `v a` at `ρ j`, and it is continuous.
  set f : ℝ → ℝ := fun r ↦
    ∑ b ∈ Finset.univ.erase a, v b * (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2 with hf
  have h_cont : ContinuousOn f (Icc 0 (ρ j)) := by
    refine continuousOn_finsetSum _ fun b hb ↦ continuousOn_const.mul (.pow (.div continuousOn_id
      (continuousOn_const.sub continuousOn_id) fun r hr ↦ ?_) 2)
    exact (sub_pos.2 (h_lt hr.2 hb)).ne'
  have h0 : f 0 = 0 := by simp [hf]
  have h1 : v a ≤ f (ρ j) := by
    rw [← hρ j hja]
    exact Finset.single_le_sum
      (f := fun b ↦ (v b : ℝ) * (ρ j / ((μ a - μ b) ^ 2 / 2 - ρ j)) ^ 2)
      (fun b _ ↦ by positivity) hj
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (hρ_pos j hja).le h_cont
    (mem_Icc.2 ⟨h0.trans_le (v a).coe_nonneg, h1⟩)
  refine ⟨r, hr.1.lt_of_ne ?_, fun b hb ↦
    h_lt hr.2 (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩), hfr⟩
  rintro rfl
  exact NNReal.coe_ne_zero.2 (hv a) (hfr.symm.trans h0)

/-! ### The explicit value and allocation -/

/-- The root of the scalar equation of best arm identification with Gaussian arms `𝒩(μ c, v c)`,
for the best arm `a`. It is an arbitrary real number when this equation has no root. -/
noncomputable def gaussianBaiRoot (v : α → ℝ≥0) (μ : α → ℝ) (a : α) : ℝ :=
  Classical.epsilon (IsGaussianBaiRoot v μ a)

/-- The value `D* = (v a / r + ∑_{b ≠ a} v b / (e_b - r))⁻¹` of best arm identification with
Gaussian arms `𝒩(μ c, v c)`, for the best arm `a`, where `e_b = (μ a - μ b)² / 2` and `r` is the
root `gaussianBaiRoot v μ a` of the scalar equation. See `gameValue_baiTask_gaussianReal`. -/
noncomputable def gaussianBaiValue (v : α → ℝ≥0) (μ : α → ℝ) (a : α) : ℝ :=
  (v a / gaussianBaiRoot v μ a +
    ∑ b ∈ Finset.univ.erase a, v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a))⁻¹

/-- The optimal allocation of best arm identification with Gaussian arms `𝒩(μ c, v c)`, for the best
arm `a`: `D* v a / r` for the arm `a` and `D* v b / (e_b - r)` for the arms `b ≠ a`, where
`e_b = (μ a - μ b)² / 2`, `r` is the root `gaussianBaiRoot v μ a` of the scalar equation and `D*` is
the value `gaussianBaiValue v μ a`. See `optAlloc_baiTask_gaussianReal`. -/
noncomputable def gaussianBaiAlloc (v : α → ℝ≥0) (μ : α → ℝ) (a c : α) : ℝ :=
  gaussianBaiValue v μ a * v c /
    if c = a then gaussianBaiRoot v μ a else (μ a - μ c) ^ 2 / 2 - gaussianBaiRoot v μ a

/-- The definition of `gaussianBaiValue v μ a`:
`D* = (v a / r + ∑_{b ≠ a} v b / (e_b - r))⁻¹`, with `r = gaussianBaiRoot v μ a` and
`e_b = (μ a - μ b)² / 2`. -/
lemma gaussianBaiValue_def : gaussianBaiValue v μ a = (v a / gaussianBaiRoot v μ a +
    ∑ b ∈ Finset.univ.erase a, v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a))⁻¹ := (rfl)

/-- The allocation of the best arm `a` is `D* v a / r`, with `D* = gaussianBaiValue v μ a` and
`r = gaussianBaiRoot v μ a`. -/
@[simp]
lemma gaussianBaiAlloc_self :
    gaussianBaiAlloc v μ a a = gaussianBaiValue v μ a * v a / gaussianBaiRoot v μ a := by
  simp [gaussianBaiAlloc]

/-- The allocation of an arm `b ≠ a` is `D* v b / (e_b - r)`, with `D* = gaussianBaiValue v μ a`,
`r = gaussianBaiRoot v μ a` and `e_b = (μ a - μ b)² / 2`. -/
@[simp]
lemma gaussianBaiAlloc_of_ne (hb : b ≠ a) : gaussianBaiAlloc v μ a b =
    gaussianBaiValue v μ a * v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a) := by
  simp [gaussianBaiAlloc, hb]

/-- `w*_b² / v b = D*² v b / (e_b - r)²` for `b ≠ a`, also when `v b = 0`. -/
private lemma gaussianBaiAlloc_sq_div (hb : b ≠ a) : gaussianBaiAlloc v μ a b ^ 2 / v b =
    gaussianBaiValue v μ a ^ 2 * (v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a) ^ 2) := by
  rw [gaussianBaiAlloc_of_ne hb]
  rcases eq_or_ne (v b : ℝ) 0 with hvb | hvb
  · simp [hvb]
  · field_simp

/-- For `v a ≠ 0`, a root of the scalar equation is equal to `gaussianBaiRoot v μ a`. -/
theorem IsGaussianBaiRoot.eq_gaussianBaiRoot (h : IsGaussianBaiRoot v μ a r) (hva : v a ≠ 0) :
    r = gaussianBaiRoot v μ a :=
  h.eq (Classical.epsilon_spec ⟨r, h⟩) hva

/-- For `c ≠ 0`, the root of the scalar equation is the same for the variances `c v` and `v`. -/
@[simp]
lemma gaussianBaiRoot_smul {c : ℝ≥0} (hc : c ≠ 0) :
    gaussianBaiRoot (c • v) μ a = gaussianBaiRoot v μ a :=
  congrArg Classical.epsilon (funext fun _ ↦ propext (isGaussianBaiRoot_smul_iff hc))

/-- For `c ≠ 0`, the value `D*` for the variances `c v` is the value for the variances `v` divided
by `c`. -/
@[simp]
lemma gaussianBaiValue_smul {c : ℝ≥0} (hc : c ≠ 0) :
    gaussianBaiValue (c • v) μ a = gaussianBaiValue v μ a / c := by
  simp only [gaussianBaiValue_def, gaussianBaiRoot_smul hc, Pi.smul_apply, smul_eq_mul,
    NNReal.coe_mul, mul_div_assoc, ← Finset.mul_sum, ← mul_add]
  rw [mul_inv, inv_mul_eq_div]

/-- For `c ≠ 0`, the optimal allocation is the same for the variances `c v` and `v`. -/
@[simp]
lemma gaussianBaiAlloc_smul {c : ℝ≥0} (hc : c ≠ 0) :
    gaussianBaiAlloc (c • v) μ a = gaussianBaiAlloc v μ a := by
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  ext b
  simp only [gaussianBaiAlloc, gaussianBaiRoot_smul hc, gaussianBaiValue_smul hc, Pi.smul_apply,
    smul_eq_mul, NNReal.coe_mul]
  field_simp

variable [Nontrivial α]

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`,
`gaussianBaiRoot v μ a` is a root of the scalar equation. -/
theorem isGaussianBaiRoot_gaussianBaiRoot (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    IsGaussianBaiRoot v μ a (gaussianBaiRoot v μ a) :=
  Classical.epsilon_spec (exists_isGaussianBaiRoot hv hμ)

/-- The number `v a / r + ∑_{b ≠ a} v b / (e_b - r)` of the definition of `gaussianBaiValue`, the
inverse of the value, is positive. -/
private lemma inv_gaussianBaiValue_pos (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    0 < v a / gaussianBaiRoot v μ a +
      ∑ b ∈ Finset.univ.erase a, v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a) := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hva : (0 : ℝ) < v a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv a))
  exact add_pos_of_pos_of_nonneg (div_pos hva h.pos) (Finset.sum_nonneg fun b hb ↦
    div_nonneg (v b).coe_nonneg (sub_pos.2 (h.lt b (Finset.ne_of_mem_erase hb))).le)

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`,
`gaussianBaiValue v μ a` is positive. -/
lemma gaussianBaiValue_pos (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    0 < gaussianBaiValue v μ a :=
  inv_pos.2 (inv_gaussianBaiValue_pos hv hμ)

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`,
`gaussianBaiAlloc v μ a` gives a positive weight to every arm. -/
lemma gaussianBaiAlloc_pos (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) (c : α) :
    0 < gaussianBaiAlloc v μ a c := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have h_num := mul_pos (gaussianBaiValue_pos hv hμ)
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv c)))
  rcases eq_or_ne c a with rfl | hc
  · simpa using div_pos h_num h.pos
  · rw [gaussianBaiAlloc_of_ne hc]
    exact div_pos h_num (sub_pos.2 (h.lt c hc))

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`,
`gaussianBaiAlloc v μ a` is in the simplex. -/
lemma gaussianBaiAlloc_mem_simplex (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    gaussianBaiAlloc v μ a ∈ simplex α := by
  refine mem_simplex_iff.2 ⟨fun c ↦ (gaussianBaiAlloc_pos hv hμ c).le, ?_⟩
  have h_erase : ∑ b ∈ Finset.univ.erase a, gaussianBaiAlloc v μ a b = gaussianBaiValue v μ a *
      ∑ b ∈ Finset.univ.erase a, v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb ↦ by
      rw [gaussianBaiAlloc_of_ne (Finset.ne_of_mem_erase hb), mul_div_assoc]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), h_erase, gaussianBaiAlloc_self,
    mul_div_assoc, ← mul_add]
  exact inv_mul_cancel₀ (inv_gaussianBaiValue_pos hv hμ).ne'

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, the allocation
`w = gaussianBaiAlloc v μ a` satisfies `∑_{b ≠ a} w b² / v b = w a² / v a`. -/
lemma sum_gaussianBaiAlloc_sq_div (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    ∑ b ∈ Finset.univ.erase a, gaussianBaiAlloc v μ a b ^ 2 / v b =
      gaussianBaiAlloc v μ a a ^ 2 / v a := by
  have hva : (v a : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (hv a)
  rw [Finset.sum_congr rfl fun b hb ↦ gaussianBaiAlloc_sq_div (Finset.ne_of_mem_erase hb),
    ← Finset.mul_sum, (isGaussianBaiRoot_gaussianBaiRoot hv hμ).sum_div_sq_eq,
    gaussianBaiAlloc_self]
  field_simp

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, the costs
`w a w b (μ a - μ b)² / (2 (v a w b + v b w a))` of the pairs `(a, b)`, `b ≠ a`, for the allocation
`w = gaussianBaiAlloc v μ a` are all equal to `gaussianBaiValue v μ a`. -/
lemma cost_gaussianBaiAlloc (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) (hb : b ≠ a) :
    gaussianBaiAlloc v μ a a * gaussianBaiAlloc v μ a b * (μ a - μ b) ^ 2 /
        (2 * (v a * gaussianBaiAlloc v μ a b + v b * gaussianBaiAlloc v μ a a)) =
      gaussianBaiValue v μ a := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hr := h.pos
  have h_sub := sub_pos.2 (h.lt b hb)
  have hD := gaussianBaiValue_pos hv hμ
  have hva : (0 : ℝ) < v a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv a))
  have hvb : (0 : ℝ) < v b := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv b))
  rw [gaussianBaiAlloc_self, gaussianBaiAlloc_of_ne hb]
  set s := (μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a with hs
  rw [show (μ a - μ b) ^ 2 = 2 * (gaussianBaiRoot v μ a + s) by rw [hs]; ring,
    div_eq_iff (by positivity)]
  field_simp

/-! ### Analyticity, and the derivative of the value -/

/-- With at least two arms and variances `v c ≠ 0`, the derivative in `r` of
`∑_{b ≠ a} v b (r / (e_b - r))² - v a`, with `e_b = (μ a - μ b)² / 2`, is positive at a root `r` of
the scalar equation. -/
private lemma IsGaussianBaiRoot.deriv_pos (h : IsGaussianBaiRoot v μ a r) (hv : ∀ c, v c ≠ 0) :
    0 < deriv (fun r ↦ ∑ b ∈ Finset.univ.erase a,
      v b * (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2 - (v a : ℝ)) r := by
  have h_deriv (b : α) (hb : b ∈ Finset.univ.erase a) :
      HasDerivAt (fun r ↦ (v b : ℝ) * (r / ((μ a - μ b) ^ 2 / 2 - r)) ^ 2)
        (v b * (r * (μ a - μ b) ^ 2 / ((μ a - μ b) ^ 2 / 2 - r) ^ 3)) r := by
    have h_sub := (sub_pos.2 (h.lt b (Finset.ne_of_mem_erase hb))).ne'
    refine ((((hasDerivAt_id' r).fun_div ((hasDerivAt_id' r).const_sub _) h_sub).fun_pow
      2).const_mul _).congr_deriv ?_
    push_cast
    field_simp
    ring
  rw [((HasDerivAt.fun_sum h_deriv).sub_const _).deriv]
  refine Finset.sum_pos (fun b hb ↦ ?_) Finset.univ_nontrivial.erase_nonempty
  have hvb : (0 : ℝ) < v b := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv b))
  have hr := h.pos
  have h_lt := h.lt b (Finset.ne_of_mem_erase hb)
  have h_sub := sub_pos.2 h_lt
  have h_sq : 0 < (μ a - μ b) ^ 2 := by linarith
  positivity

/-- **Analyticity of the root.** With at least two arms and variances `v c ≠ 0`, the root of the
scalar equation is an analytic function of the vector of means at every `μ` with `μ b ≠ μ a` for all
`b ≠ a`. -/
theorem analyticAt_gaussianBaiRoot (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    AnalyticAt ℝ (fun μ ↦ gaussianBaiRoot v μ a) μ := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  set r := gaussianBaiRoot v μ a
  -- The scalar equation is `F (μ, r) = 0`, for a function `F` analytic at `(μ, r)`.
  set F : (α → ℝ) × ℝ → ℝ := fun p ↦
    ∑ b ∈ Finset.univ.erase a, v b * (p.2 / ((p.1 a - p.1 b) ^ 2 / 2 - p.2)) ^ 2 - (v a : ℝ)
  have hF : AnalyticAt ℝ F (μ, r) := by
    refine (Finset.analyticAt_fun_sum _ fun b hb ↦ analyticAt_const.mul
      ((analyticAt_snd.fun_div ?_ ?_).fun_pow 2)).fun_sub analyticAt_const
    · exact ContDiffAt.analyticAt (by fun_prop)
    · exact (sub_pos.2 (h.lt b (Finset.ne_of_mem_erase hb))).ne'
  -- The solutions near `(μ, r)` are the graph of an analytic function `g`, and `g μ'` is a root of
  -- the scalar equation at `μ'` for all `μ'` near `μ`.
  obtain ⟨g, hg, hgμ, hg0, -⟩ :=
    hF.exists_analyticAt_eventually_eq_zero_iff (sub_eq_zero.2 h.sum_eq) (h.deriv_pos hv).ne'
  refine hg.congr ?_
  have h_pos : ∀ᶠ μ' in 𝓝 μ, 0 < g μ' :=
    hg.continuousAt.eventually_const_lt (h.pos.trans_eq hgμ.symm)
  have h_lt : ∀ᶠ μ' in 𝓝 μ, ∀ b ≠ a, g μ' < (μ' a - μ' b) ^ 2 / 2 :=
    eventually_all.2 fun b ↦ eventually_imp_distrib_left.2 fun hb ↦
      hg.continuousAt.eventually_lt (by fun_prop) (hgμ.trans_lt (h.lt b hb))
  filter_upwards [hg0, h_pos, h_lt] with μ' h0 h1 h2
  exact (IsGaussianBaiRoot.mk h1 h2 (sub_eq_zero.1 h0)).eq_gaussianBaiRoot (hv a)

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- The derivative at `t = 0` of `(μ' a - μ' b)² / 2`, for `μ' = μ + t x`, is
`(μ a - μ b) (x a - x b)`. -/
private lemma hasDerivAt_sq_sub_div_two (μ x : α → ℝ) (a b : α) :
    HasDerivAt (fun t : ℝ ↦ ((μ + t • x) a - (μ + t • x) b) ^ 2 / 2)
      ((μ a - μ b) * (x a - x b)) 0 := by
  have h_apply (c : α) : HasDerivAt (fun t : ℝ ↦ (μ + t • x) c) (x c) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (x c)).const_add (μ c)
  refine ((((h_apply a).fun_sub (h_apply b)).fun_pow 2).div_const 2).congr_deriv ?_
  simp only [zero_smul, add_zero]
  ring

/-- **The derivative of the root.** With at least two arms and variances `v c ≠ 0`, at every `μ`
with `μ b ≠ μ a` for all `b ≠ a`, the derivative of the root `r` of the scalar equation in the
direction `x` is `r (∑_{b ≠ a} q_b (μ a - μ b) (x a - x b)) / ∑_{b ≠ a} q_b e_b`, with
`e_b = (μ a - μ b)² / 2` and `q_b = v b / (e_b - r)³`. -/
theorem hasFDerivAt_gaussianBaiRoot (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    HasFDerivAt (fun μ ↦ gaussianBaiRoot v μ a)
      ((gaussianBaiRoot v μ a / ∑ b ∈ Finset.univ.erase a,
          v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a) ^ 3 * ((μ a - μ b) ^ 2 / 2)) •
        ∑ b ∈ Finset.univ.erase a,
          (v b / ((μ a - μ b) ^ 2 / 2 - gaussianBaiRoot v μ a) ^ 3 * (μ a - μ b)) •
            (.proj a - .proj b : (α → ℝ) →L[ℝ] ℝ)) μ := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hr := (analyticAt_gaussianBaiRoot hv hμ).differentiableAt.hasFDerivAt
  refine hr.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  have h_root := hr.hasLineDerivAt x
  have h_sub (b : α) (hb : b ∈ Finset.univ.erase a) :=
    sub_pos.2 (h.lt b (Finset.ne_of_mem_erase hb))
  set r := gaussianBaiRoot v μ a with hr_def
  set ρ := fderiv ℝ (fun μ ↦ gaussianBaiRoot v μ a) μ x
  -- The left-hand side of the scalar equation is constant along `t ↦ μ + t • x`, near `0`.
  have h_sum := HasDerivAt.fun_sum fun b (hb : b ∈ Finset.univ.erase a) ↦
    ((h_root.fun_div ((hasDerivAt_sq_sub_div_two μ x a b).fun_sub h_root)
      (by simpa using (h_sub b hb).ne')).fun_pow 2).const_mul (v b : ℝ)
  have h_ne : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ b ≠ a, (μ + t • x) b ≠ (μ + t • x) a :=
    eventually_all.2 fun b ↦ eventually_imp_distrib_left.2 fun hb ↦
      (ContinuousAt.ne_iff_eventually_ne (by fun_prop) (by fun_prop)).1 (by simpa using hμ b hb)
  have h_zero := (h_sum.congr_of_eventuallyEq (h_ne.mono fun t ht ↦
    (isGaussianBaiRoot_gaussianBaiRoot hv ht).sum_eq.symm)).unique (hasDerivAt_const _ _)
  -- So the derivative of the left-hand side is zero: this is a linear equation for `ρ`.
  have h_term (b : α) (hb : b ∈ Finset.univ.erase a) :
      v b * (2 * (r / ((μ a - μ b) ^ 2 / 2 - r)) *
        ((ρ * ((μ a - μ b) ^ 2 / 2 - r) - r * ((μ a - μ b) * (x a - x b) - ρ)) /
          ((μ a - μ b) ^ 2 / 2 - r) ^ 2)) =
      2 * r * (v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 3 * ((μ a - μ b) ^ 2 / 2) * ρ -
        r * (v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 3 * (μ a - μ b) * (x a - x b))) := by
    obtain ⟨s, hs⟩ : ∃ s, s = (μ a - μ b) ^ 2 / 2 - r := ⟨_, rfl⟩
    have hs0 : s ≠ 0 := hs.trans_ne (h_sub b hb).ne'
    rw [← hs, show (μ a - μ b) ^ 2 / 2 = r + s by rw [hs]; ring]
    field_simp
    ring
  have h_pos : 0 < ∑ b ∈ Finset.univ.erase a,
      v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 3 * ((μ a - μ b) ^ 2 / 2) :=
    Finset.sum_pos (fun b hb ↦ mul_pos
      (div_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv b))) (pow_pos (h_sub b hb) 3))
      (h.pos.trans (h.lt b (Finset.ne_of_mem_erase hb)))) Finset.univ_nontrivial.erase_nonempty
  simp only [zero_smul, add_zero, ← hr_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h_zero
  rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum] at h_zero
  simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff h_pos.ne']
  linarith [(mul_eq_zero.1 h_zero).resolve_left (mul_pos two_pos h.pos).ne']

/-- **Analyticity of the value.** With at least two arms and variances `v c ≠ 0`, the value
`gaussianBaiValue v μ a` is an analytic function of the vector of means at every `μ` with
`μ b ≠ μ a` for all `b ≠ a`. -/
theorem analyticAt_gaussianBaiValue (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    AnalyticAt ℝ (fun μ ↦ gaussianBaiValue v μ a) μ := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hr := analyticAt_gaussianBaiRoot hv hμ
  refine ((analyticAt_const.fun_div hr h.pos.ne').fun_add (Finset.analyticAt_fun_sum _ fun b hb ↦
    analyticAt_const.fun_div (.fun_sub ?_ hr) ?_)).fun_inv (inv_gaussianBaiValue_pos hv hμ).ne'
  · exact ContDiffAt.analyticAt (by fun_prop)
  · exact (sub_pos.2 (h.lt b (Finset.ne_of_mem_erase hb))).ne'

/-- **Analyticity of the optimal allocation.** With at least two arms and variances `v c ≠ 0`, the
allocation `gaussianBaiAlloc v μ a` is an analytic function of the vector of means at every `μ`
with `μ b ≠ μ a` for all `b ≠ a`. -/
theorem analyticAt_gaussianBaiAlloc (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    AnalyticAt ℝ (fun μ ↦ gaussianBaiAlloc v μ a) μ := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hr := analyticAt_gaussianBaiRoot hv hμ
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  have h_num := (analyticAt_gaussianBaiValue hv hμ).fun_mul (analyticAt_const (v := (v c : ℝ)))
  rcases eq_or_ne c a with rfl | hc
  · simpa only [gaussianBaiAlloc_self] using h_num.fun_div hr h.pos.ne'
  · simp only [gaussianBaiAlloc_of_ne hc]
    exact h_num.fun_div (.fun_sub (ContDiffAt.analyticAt (by fun_prop)) hr)
      (sub_pos.2 (h.lt c hc)).ne'

/-- **The derivative of the value.** With at least two arms and variances `v c ≠ 0`, at every `μ`
with `μ b ≠ μ a` for all `b ≠ a`, the derivative of `μ ↦ gaussianBaiValue v μ a` in the direction
`x` is `∑_{b ≠ a} (w b² / v b) (μ a - μ b) (x a - x b)`, for the allocation
`w = gaussianBaiAlloc v μ a`.
The partial derivatives are `-(w b² / v b) (μ a - μ b)` for the mean of an arm `b ≠ a` and
`∑_{b ≠ a} (w b² / v b) (μ a - μ b)` for the mean of `a`. -/
theorem hasFDerivAt_gaussianBaiValue (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    HasFDerivAt (fun μ ↦ gaussianBaiValue v μ a)
      (∑ b ∈ Finset.univ.erase a, (gaussianBaiAlloc v μ a b ^ 2 / v b * (μ a - μ b)) •
        (.proj a - .proj b : (α → ℝ) →L[ℝ] ℝ)) μ := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  set r := gaussianBaiRoot v μ a with hr
  have hD := (analyticAt_gaussianBaiValue hv hμ).differentiableAt.hasFDerivAt
  refine hD.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  -- Compare the derivatives at `0` of `t ↦ gaussianBaiValue v (μ + t • x) a`.
  have h_root := (analyticAt_gaussianBaiRoot hv hμ).differentiableAt.hasFDerivAt.hasLineDerivAt x
  set ρ := fderiv ℝ (fun μ ↦ gaussianBaiRoot v μ a) μ x
  have h_sum := ((hasDerivAt_const (0 : ℝ) (v a : ℝ)).fun_div h_root
    (by simpa using h.pos.ne')).fun_add (HasDerivAt.fun_sum fun b (hb : b ∈ Finset.univ.erase a) ↦
      (hasDerivAt_const (0 : ℝ) (v b : ℝ)).fun_div
        ((hasDerivAt_sq_sub_div_two μ x a b).fun_sub h_root)
        (by simpa using (sub_pos.2 (h.lt b (Finset.ne_of_mem_erase hb))).ne'))
  refine (hD.hasLineDerivAt x).unique ((h_sum.fun_inv ?_).congr_deriv ?_)
  · simpa using (inv_gaussianBaiValue_pos hv hμ).ne'
  -- The scalar equation cancels the terms with the derivative `ρ` of the root.
  have h_term (b : α) : (0 * ((μ a - μ b) ^ 2 / 2 - r) -
        v b * ((μ a - μ b) * (x a - x b) - ρ)) / ((μ a - μ b) ^ 2 / 2 - r) ^ 2 =
      v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 2 * ρ -
        v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 2 * ((μ a - μ b) * (x a - x b)) := by
    ring
  simp only [zero_smul, add_zero, ← hr, h_term]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h.sum_div_sq_eq]
  simp only [sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h_rhs : ∑ b ∈ Finset.univ.erase a,
        gaussianBaiAlloc v μ a b ^ 2 / v b * (μ a - μ b) * (x a - x b) =
      gaussianBaiValue v μ a ^ 2 * ∑ b ∈ Finset.univ.erase a,
        v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 2 * ((μ a - μ b) * (x a - x b)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb ↦ by
      rw [gaussianBaiAlloc_sq_div (Finset.ne_of_mem_erase hb), mul_assoc, mul_assoc]
  rw [h_rhs, gaussianBaiValue_def, inv_pow]
  ring

/-! ### The value and the optimal allocation of the game -/

section Task

variable {mα : MeasurableSpace α} {ν : (α → ℝ) → Kernel α ℝ} [∀ μ, IsMarkovKernel (ν μ)]

/-- **The optimal allocation of Gaussian best arm identification.** For Gaussian arms `𝒩(μ c, v c)`
with variances `v c ≠ 0`, at least two of them, and a vector of means `μ` with unique best arm `a`,
the only optimal allocation is `gaussianBaiAlloc v μ a`: with `e_b = (μ a - μ b)² / 2`, the root `r`
of the scalar equation and the value `D*`, it is `D* v a / r` for the arm `a` and
`D* v b / (e_b - r)` for the arms `b ≠ a`. For variance one, this is the Gaussian case of
[GK16, Theorem 5] and part of [EVR26, Note 67, Lemma 1]. -/
theorem optAlloc_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask ν id).optAlloc μ a = {gaussianBaiAlloc v μ a} := by
  have hμ : ∀ b ≠ a, μ b ≠ μ a := fun b hb ↦ (ha b hb).ne
  obtain ⟨b₀, hb₀⟩ := exists_ne a
  have h_mem : gaussianBaiAlloc v μ a ∈ (baiTask ν id).optAlloc μ a :=
    (mem_optAlloc_baiTask_gaussianReal_iff hv hν ha hb₀).2 ⟨gaussianBaiAlloc_mem_simplex hv hμ,
      gaussianBaiAlloc_pos hv hμ a,
      fun b hb c hc ↦ (cost_gaussianBaiAlloc hv hμ hb).trans (cost_gaussianBaiAlloc hv hμ hc).symm,
      sum_gaussianBaiAlloc_sq_div hv hμ⟩
  have h_sub := subsingleton_optAlloc_baiTask_restrict ν
    (fun c ↦ isDifferentiableDivergenceOn_expFamilyDiv_gaussianReal 0 (hv c)) ordConnected_univ
    (fun c ↦ mem_univ (μ c))
    (fun μ' _ ↦ Bandits.klDiv_eq_ofReal_expFamilyDiv_gaussianReal hv hν μ μ') ha
  simp only [mem_univ, implies_true, ofPred_true, IdentTask.restrict_univ] at h_sub
  exact h_sub.eq_singleton_of_mem h_mem

/-- **The value of the best arm in Gaussian best arm identification.** For Gaussian arms
`𝒩(μ c, v c)` with variances `v c ≠ 0`, at least two of them, and a vector of means `μ` with unique
best arm `a`, `D(μ, ¬a) = gaussianBaiValue v μ a`. -/
theorem answerValue_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask ν id).answerValue μ a = ENNReal.ofReal (gaussianBaiValue v μ a) := by
  have hμ : ∀ b ≠ a, μ b ≠ μ a := fun b hb ↦ (ha b hb).ne
  have h_mem : gaussianBaiAlloc v μ a ∈ (baiTask ν id).optAlloc μ a := by
    simp [optAlloc_baiTask_gaussianReal hv hν ha, -IdentTask.mem_optAlloc_iff]
  have : Nonempty {b // b ≠ a} := nonempty_subtype.2 (exists_ne a)
  rw [← ((IdentTask.mem_optAlloc_iff _).1 h_mem).2, altCost_baiTask_gaussianReal hv hν
    (apply_le_of_forall_ne_lt ha) fun c ↦ (gaussianBaiAlloc_pos hv hμ c).le, iInf_subtype']
  exact (iInf_congr fun b ↦ by rw [cost_gaussianBaiAlloc hv hμ b.property]).trans ciInf_const

/-- **The value of Gaussian best arm identification.** For Gaussian arms `𝒩(μ c, v c)` with
variances `v c ≠ 0`, at least two of them, and a vector of means `μ` with unique best arm `a`, the
value `D*(μ) = 1 / T*(μ)` of the game is `gaussianBaiValue v μ a`, which is
`(v a / r + ∑_{b ≠ a} v b / (e_b - r))⁻¹` with `e_b = (μ a - μ b)² / 2` and the root `r` of the
scalar equation. For variance one, this is part of [EVR26, Note 67, Lemma 1], and the scalar
equation is the Gaussian case of the equation `F_μ(r) = 1` of [GK16, Theorem 5]. -/
theorem gameValue_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask ν id).gameValue μ = ENNReal.ofReal (gaussianBaiValue v μ a) := by
  rw [IdentTask.gameValue_eq_answerValue _ ((correct_baiTask_eq_singleton_iff ν id).2 ha),
    answerValue_baiTask_gaussianReal hv hν ha]

/-- **An allocation that is not optimal has an alternative of cost less than `D*`.** For Gaussian
arms `𝒩(μ c, v c)` with variances `v c ≠ 0`, at least two of them, and a vector of means `μ` with
unique best arm `a`, let `w` be an allocation in the simplex other than `gaussianBaiAlloc v μ a`.
Then there is a vector of means `l` with a unique best arm `b ≠ a` and the cost
`∑ c, w c (μ c - l c)² / (2 v c) < gaussianBaiValue v μ a`. -/
theorem exists_sum_mul_sq_sub_lt_gaussianBaiValue (hv : ∀ c, v c ≠ 0) (ha : ∀ b ≠ a, μ b < μ a)
    {w : α → ℝ} (hw : w ∈ simplex α) (hne : w ≠ gaussianBaiAlloc v μ a) :
    ∃ l : α → ℝ, (∃ b ≠ a, ∀ c ≠ b, l c < l b) ∧
      ∑ c, w c * ((μ c - l c) ^ 2 / (2 * v c)) < gaussianBaiValue v μ a := by
  -- the bandits with these arms, for the discrete σ-algebra on the arms
  let : MeasurableSpace α := ⊤
  let ν : (α → ℝ) → Kernel α ℝ := fun μ ↦ Bandits.gaussianMeanVarBandit fun c ↦ (μ c, v c)
  have hν (μ : α → ℝ) (c : α) : ν μ c = gaussianReal (μ c) (v c) := by simp [ν]
  have hw_opt : w ∉ (baiTask ν id).optAlloc μ a := by
    rwa [optAlloc_baiTask_gaussianReal hv hν ha, mem_singleton_iff]
  have h_lt : (baiTask ν id).altCost μ w a < ENNReal.ofReal (gaussianBaiValue v μ a) := by
    rw [← answerValue_baiTask_gaussianReal hv hν ha]
    exact lt_of_le_of_ne (IdentTask.altCost_le_answerValue _ hw)
      fun h ↦ hw_opt ((IdentTask.mem_optAlloc_iff _).2 ⟨hw, h⟩)
  simp only [IdentTask.altCost_def, iInf_lt_iff, exists_prop] at h_lt
  obtain ⟨l, hl, hlt⟩ := h_lt
  rw [IdentTask.cost_gaussianReal hv (by simpa using hν) (mem_simplex_iff.1 hw).1,
    ENNReal.ofReal_lt_ofReal_iff (gaussianBaiValue_pos hv fun b hb ↦ (ha b hb).ne)] at hlt
  exact ⟨l, (mem_alt_baiTask_iff ν id).1 hl, by simpa only [mul_div_assoc] using hlt⟩

/-- For Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`, at least two of them, and a vector of
means `μ` with unique best arm `a`, the value `D*` of the game, as a real number, is
`gaussianBaiValue v μ' a` at every `μ'` near `μ`. -/
theorem eventuallyEq_toReal_gameValue_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a) :
    (fun μ ↦ ((baiTask ν id).gameValue μ).toReal) =ᶠ[𝓝 μ] (gaussianBaiValue v · a) := by
  filter_upwards [eventually_forall_ne_lt_of_tendsto
    (fun b ↦ (continuous_apply b).tendsto μ) ha] with μ' ha'
  rw [gameValue_baiTask_gaussianReal hv hν ha',
    ENNReal.toReal_ofReal (gaussianBaiValue_pos hv fun b hb ↦ (ha' b hb).ne).le]

omit [DecidableEq α] [Nontrivial α] in
/-- For Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0` and a vector of means `μ` with unique
best arm `a`, a map `w` such that `w μ'` is an optimal allocation of the answer `a` at every `μ'`
near `μ` is analytic at `μ`. -/
theorem analyticAt_of_mem_optAlloc_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a)
    {w : (α → ℝ) → α → ℝ} (hw : ∀ᶠ μ' in 𝓝 μ, w μ' ∈ (baiTask ν id).optAlloc μ' a) :
    AnalyticAt ℝ w μ := by
  classical
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- With one arm, `w μ'` is the only point of the simplex.
    refine (analyticAt_const (v := fun _ ↦ 1)).congr (hw.mono fun μ' hw' ↦ ?_)
    exact (eq_one_of_mem_simplex ((IdentTask.mem_optAlloc_iff _).1 hw').1).symm
  refine (analyticAt_gaussianBaiAlloc hv fun b hb ↦ (ha b hb).ne).congr ?_
  filter_upwards [hw, eventually_forall_ne_lt_of_tendsto
    (fun b ↦ (continuous_apply b).tendsto μ) ha] with μ' hw' ha'
  rw [optAlloc_baiTask_gaussianReal hv hν ha'] at hw'
  exact (mem_singleton_iff.1 hw').symm

omit [DecidableEq α] [Nontrivial α] in
/-- For Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`, the value `D*` of the game, as a real
number, is an analytic function of the vector of means at every `μ` with a unique best arm. With one
arm, where `D* = ∞`, it is the constant `0`. -/
theorem analyticAt_toReal_gameValue_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a) :
    AnalyticAt ℝ (fun μ ↦ ((baiTask ν id).gameValue μ).toReal) μ := by
  classical
  rcases subsingleton_or_nontrivial α with hα | hα
  · -- With one arm, there is no alternative and the value of the game is infinite.
    have : Nonempty α := ⟨a⟩
    have h_alt : (baiTask ν id).alt a = ∅ := Set.eq_empty_of_forall_notMem fun θ hθ ↦ by
      obtain ⟨b, hb, -⟩ := (mem_alt_baiTask_iff ν id).1 hθ
      exact hb (Subsingleton.elim b a)
    have h_top (μ' : α → ℝ) : (baiTask ν id).gameValue μ' = ∞ := by
      rw [IdentTask.gameValue_eq_answerValue _ ((correct_baiTask_eq_singleton_iff ν id).2
        fun b hb ↦ absurd (Subsingleton.elim b a) hb),
        IdentTask.answerValue_eq_top_of_alt_eq_empty _ h_alt]
    simp only [h_top, analyticAt_const]
  exact (analyticAt_gaussianBaiValue hv fun b hb ↦ (ha b hb).ne).congr
    (eventuallyEq_toReal_gameValue_baiTask_gaussianReal hv hν ha).symm

omit [DecidableEq α] in
/-- For at least two Gaussian arms `𝒩(μ c, v c)` with variances `v c ≠ 0`, the value `D*` of the
game, as a real number, has a positive lower bound on every compact set of vectors of means with a
unique best arm. -/
theorem exists_pos_forall_le_toReal_gameValue_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) {U : Set (α → ℝ)} (hU : IsCompact U)
    (hUM : U ⊆ (baiTask ν id).M) :
    ∃ d > 0, ∀ μ ∈ U, d ≤ ((baiTask ν id).gameValue μ).toReal := by
  classical
  refine hU.exists_forall_le' (fun μ hμ ↦ ?_) fun μ hμ ↦ ?_ <;>
    obtain ⟨a, ha⟩ : ∃ a, ∀ b ≠ a, μ b < μ a := by simpa using hUM hμ
  · exact (analyticAt_toReal_gameValue_baiTask_gaussianReal hv hν
      ha).continuousAt.continuousWithinAt
  · have hD := gaussianBaiValue_pos hv fun b hb ↦ (ha b hb).ne
    rwa [gameValue_baiTask_gaussianReal hv hν ha, ENNReal.toReal_ofReal hD.le]

omit [DecidableEq α] [Nontrivial α] in
/-- **The optimal allocations are locally Lipschitz.** For Gaussian arms `𝒩(μ c, v c)` with
variances `v c ≠ 0` and a vector of means `μ` with unique best arm `a`, a map `w` such that `w μ'`
is an optimal allocation of the answer `a` at every `μ'` near `μ` is Lipschitz on a neighbourhood
of `μ`. -/
theorem exists_lipschitzOnWith_of_mem_optAlloc_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a)
    {w : (α → ℝ) → α → ℝ} (hw : ∀ᶠ μ' in 𝓝 μ, w μ' ∈ (baiTask ν id).optAlloc μ' a) :
    ∃ L, ∃ s ∈ 𝓝 μ, LipschitzOnWith L w s :=
  (analyticAt_of_mem_optAlloc_baiTask_gaussianReal hv hν ha hw).contDiffAt.exists_lipschitzOnWith

omit [DecidableEq α] [Nontrivial α] in
/-- **The value of the game is locally Lipschitz.** For Gaussian arms `𝒩(μ c, v c)` with variances
`v c ≠ 0` and a vector of means `μ` with a unique best arm, the value `D*` of the game, as a real
number, is Lipschitz on a neighbourhood of `μ`. -/
theorem exists_lipschitzOnWith_toReal_gameValue_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a) :
    ∃ L, ∃ s ∈ 𝓝 μ, LipschitzOnWith L (fun μ ↦ ((baiTask ν id).gameValue μ).toReal) s :=
  (analyticAt_toReal_gameValue_baiTask_gaussianReal hv hν ha).contDiffAt.exists_lipschitzOnWith

omit [DecidableEq α] [Nontrivial α] in
/-- **The derivative of the value of the game is locally Lipschitz.** For Gaussian arms
`𝒩(μ c, v c)` with variances `v c ≠ 0` and a vector of means `μ` with a unique best arm, the
derivative of the value `D*` of the game, as a real number, is Lipschitz on a neighbourhood of `μ`.
The value is differentiable near `μ`: see `analyticAt_toReal_gameValue_baiTask_gaussianReal`. -/
theorem exists_lipschitzOnWith_fderiv_toReal_gameValue_baiTask_gaussianReal (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (ha : ∀ b ≠ a, μ b < μ a) :
    ∃ L, ∃ s ∈ 𝓝 μ,
      LipschitzOnWith L (fderiv ℝ fun μ ↦ ((baiTask ν id).gameValue μ).toReal) s :=
  (analyticAt_toReal_gameValue_baiTask_gaussianReal hv hν
    ha).fderiv.contDiffAt.exists_lipschitzOnWith

end Task

section CommonVariance

/-! ### Gaussian arms with a common variance -/

variable {mα : MeasurableSpace α} [MeasurableSingletonClass α] {σ2 : ℝ≥0}

/-- For at least two Gaussian arms with a common variance `σ2 ≠ 0` and a vector of means `μ` with
unique best arm `a`, the only optimal allocation is `gaussianBaiAlloc 1 μ a`, the one for variance
one: with `e_b = (μ a - μ b)² / 2`, the `r` of `isGaussianBaiRoot_one_iff` and
`D₁ = gaussianBaiValue 1 μ a`, it is `D₁ / r` for the arm `a` and `D₁ / (e_b - r)` for the arms
`b ≠ a`. -/
theorem optAlloc_baiTask_gaussianBandit (hσ2 : σ2 ≠ 0) (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).optAlloc μ a = {gaussianBaiAlloc 1 μ a} := by
  have h_const : (fun _ : α ↦ σ2) = σ2 • 1 := by ext; simp
  rw [optAlloc_baiTask_gaussianReal (v := fun _ ↦ σ2) (fun _ ↦ hσ2)
    (fun μ c ↦ Bandits.gaussianBandit_apply μ σ2 c) ha, h_const, gaussianBaiAlloc_smul hσ2]

/-- For at least two Gaussian arms with a common variance `σ2 ≠ 0` and a vector of means `μ` with
unique best arm `a`, the value `D*(μ) = 1 / T*(μ)` of the game is `gaussianBaiValue 1 μ a / σ2`. -/
theorem gameValue_baiTask_gaussianBandit (hσ2 : σ2 ≠ 0) (ha : ∀ b ≠ a, μ b < μ a) :
    (baiTask (Bandits.gaussianBandit · σ2) id).gameValue μ =
      ENNReal.ofReal (gaussianBaiValue 1 μ a / σ2) := by
  have h_const : (fun _ : α ↦ σ2) = σ2 • 1 := by ext; simp
  rw [gameValue_baiTask_gaussianReal (v := fun _ ↦ σ2) (fun _ ↦ hσ2)
    (fun μ c ↦ Bandits.gaussianBandit_apply μ σ2 c) ha, h_const, gaussianBaiValue_smul hσ2]

end CommonVariance

end LMLExplore.Identification
