/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Gaussian.Allocation
public import LMLExplore.Identification.Task.BestArm.RivalNoise
import LMLExplore.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The coordinates of a Gaussian instance given by its closest alternatives

Consider best arm identification with Gaussian arms `𝒩(μ c, v c)` of known variances `v c ≠ 0`, at a
vector of means `μ` with `μ b ≠ μ a` for all `b ≠ a`. Let `r = gaussianBaiRoot v μ a` be the root of
the scalar equation and `w = gaussianBaiAlloc v μ a` the optimal allocation when `a` is the best
arm. For a rival `j ≠ a`, let `x_j = μ a - 2 r / (μ a - μ j)`. This is the average of `μ a` and
`μ j` with the weights `w a / v a` and `w j / v j`. When `a` is the unique best arm, the vector of
means with the arms `a` and `j` at `x_j`, and the other arms as in `μ`, is the closest alternative
of `j`: the vector with `j` at least as good as `a` that has the smallest cost for the allocation
`w`. For arms of variance one, this is part of [EVR26, Note 67, Lemma 1].

The closest alternative of `j` has one coordinate less than `μ`. Together with the gap `μ a - μ j`,
it gives a map from `α → ℝ` to itself, which sends `μ` to the vector with coordinates `x_j` at `a`,
`μ a - μ j` at `j`, and `μ c` at `c ≠ a, j` [EVR26, Note 67, Section 6]. If `v a ≤ v c` for all
`c`, for instance for arms with the same variance, this file proves that near `μ` the vector of
means is a Lipschitz function of these coordinates. The stopping rule of
[EVR26, Note 67, Theorem 7 (2)] compares mixtures concentrated around the vectors of means with a
given closest alternative, that is, with given coordinates except the gap.

## Main definitions

* `LMLExplore.Identification.gaussianBaiAltChart v μ a j`: the coordinates of `μ` given by its
  closest alternative for the rival `j` of `a`.

## Main statements

In all the statements, the variances are not zero and `μ b ≠ μ a` for all `b ≠ a`.

* `LMLExplore.Identification.analyticAt_gaussianBaiAltChart`: the coordinates are analytic functions
  of the vector of means.
* `LMLExplore.Identification.injective_fderiv_gaussianBaiAltChart`: if `v a ≤ v c` for all `c`, then
  their derivative is injective.
* `LMLExplore.Identification.exists_seq_lipschitzWith_leftInverse_gaussianBaiAltChart`: if
  `v a ≤ v c` for all `c`, then there is a sequence of Lipschitz functions such that, on every
  compact set of such vectors of means, finitely many of them are local left inverses of the
  coordinates.
* `LMLExplore.Identification.gaussianBaiAltChart_self_eq_sub_mul_rivalShare`,
  `LMLExplore.Identification.abs_gaussianBaiAltChart_self_sub_le`: `x_j` is the average of `μ a` and
  `μ j` with the weights `w a / v a` and `w j / v j`, and a bound on its distance to their average
  with other nonnegative weights, not both zero, by the distance of these weights to
  `t w a / v a` and `t w j / v j`, for any `t > 0`.

## Implementation notes

For `j = a`, the definition gives the coordinates of `μ`, and the statements hold. So they do not
assume `j ≠ a`.

Adapted from `EValuesResearch/Results/SecondOrderIdentification/AltChart.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms have variance one and `a` is the
best arm.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Sections 1 and 6.
-/

public section

open Filter Function Metric

open scoped NNReal Topology

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] {v : α → ℝ≥0} {μ : α → ℝ} {a j c : α}

/-! ### The coordinates -/

/-- The **coordinates of `μ` given by its closest alternative** for the rival `j` of the arm `a`,
for best arm identification with Gaussian arms `𝒩(μ c, v c)`: `μ a - 2 r / (μ a - μ j)` at the arm
`a`, where `r = gaussianBaiRoot v μ a`, the gap `μ a - μ j` at the arm `j`, and `μ c` at the other
arms `c`. The first number is the mean of the arms `a` and `j` in the closest alternative. For
`j = a`, these are the coordinates of `μ`: see `gaussianBaiAltChart_eq_self`. -/
noncomputable def gaussianBaiAltChart (v : α → ℝ≥0) (μ : α → ℝ) (a j c : α) : ℝ :=
  if c = a then μ a - 2 * gaussianBaiRoot v μ a / (μ a - μ j) else if c = j then μ a - μ j else μ c

/-- The coordinate at the arm `a` is `μ a - 2 r / (μ a - μ j)`, with
`r = gaussianBaiRoot v μ a`. -/
@[simp]
lemma gaussianBaiAltChart_self :
    gaussianBaiAltChart v μ a j a = μ a - 2 * gaussianBaiRoot v μ a / (μ a - μ j) := by
  simp [gaussianBaiAltChart]

/-- For `j ≠ a`, the coordinate at the arm `j` is the gap `μ a - μ j`. -/
@[simp]
lemma gaussianBaiAltChart_rival (hj : j ≠ a) : gaussianBaiAltChart v μ a j j = μ a - μ j := by
  simp [gaussianBaiAltChart, hj]

/-- The coordinates at the arms other than `a` and `j` are those of `μ`. -/
@[simp]
lemma gaussianBaiAltChart_of_ne (hca : c ≠ a) (hcj : c ≠ j) :
    gaussianBaiAltChart v μ a j c = μ c := by
  simp [gaussianBaiAltChart, hca, hcj]

/-- For `j = a`, the coordinates are those of `μ`. -/
@[simp]
lemma gaussianBaiAltChart_eq_self : gaussianBaiAltChart v μ a a = μ := by
  ext c
  rcases eq_or_ne c a with rfl | hc
  · simp
  · exact gaussianBaiAltChart_of_ne hc hc

/-- **Analyticity of the coordinates.** For variances `v c ≠ 0`, the coordinates given by the
closest alternative of `j` are analytic functions of the vector of means at every `μ` with
`μ b ≠ μ a` for all `b ≠ a`. -/
theorem analyticAt_gaussianBaiAltChart (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) (j : α) :
    AnalyticAt ℝ (fun μ ↦ gaussianBaiAltChart v μ a j) μ := by
  rcases eq_or_ne j a with rfl | hj
  · simp only [gaussianBaiAltChart_eq_self]
    exact analyticAt_id
  have := nontrivial_of_ne j a hj
  have h_apply (c : α) : AnalyticAt ℝ (fun μ : α → ℝ ↦ μ c) μ := ContDiffAt.analyticAt (by fun_prop)
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  by_cases hca : c = a
  · simp only [hca, gaussianBaiAltChart_self]
    exact (h_apply a).fun_sub ((analyticAt_const.fun_mul (analyticAt_gaussianBaiRoot hv hμ)).fun_div
      ((h_apply a).fun_sub (h_apply j)) (sub_ne_zero.2 (hμ j hj).symm))
  by_cases hcj : c = j
  · simpa only [hcj, gaussianBaiAltChart_rival hj] using (h_apply a).fun_sub (h_apply j)
  · simpa only [gaussianBaiAltChart_of_ne hca hcj] using h_apply c

/-! ### Injectivity of the derivative, and local inverses -/

/-- Let `v a ≠ 0`, `v a ≤ v c` for all `c`, `μ b ≠ μ a` for all `b ≠ a` and `j ≠ a`. If the
direction `x` moves the arms `a` and `j` together and fixes the other arms, and if the derivative of
the root of the scalar equation in this direction is `(μ a - μ j) x a / 2`, then `x a = 0`. -/
private lemma eq_zero_of_two_mul_fderiv_gaussianBaiRoot_eq (hva : v a ≠ 0) (hle : ∀ c, v a ≤ v c)
    (hμ : ∀ b ≠ a, μ b ≠ μ a) (hj : j ≠ a) {x : α → ℝ} (hx0 : ∀ c, c ≠ a → c ≠ j → x c = 0)
    (hxj : x a = x j)
    (hx : 2 * fderiv ℝ (fun μ ↦ gaussianBaiRoot v μ a) μ x = (μ a - μ j) * x a) : x a = 0 := by
  have := nontrivial_of_ne j a hj
  have hv (c : α) : v c ≠ 0 := ((pos_iff_ne_zero.2 hva).trans_le (hle c)).ne'
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hΔ := sub_ne_zero.2 (hμ j hj).symm
  rw [(hasFDerivAt_gaussianBaiRoot hv hμ).fderiv] at hx
  simp only [smul_apply, sum_apply, sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at hx
  set r := gaussianBaiRoot v μ a
  set S := ∑ b ∈ Finset.univ.erase a, v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 3 * ((μ a - μ b) ^ 2 / 2)
    with hS_def
  set T := ∑ b ∈ Finset.univ.erase a,
    v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 3 * (μ a - μ b) * (x a - x b) with hT_def
  by_contra hxa
  have hS : S ≠ 0 := fun hS ↦ mul_ne_zero hΔ hxa (by simpa [hS] using hx.symm)
  have h_eq : (μ a - μ j) * x a * S = 2 * r * T := by
    rw [← hx]
    field_simp
  -- So a sum over the arms `b ≠ a` is zero. Its term for `b = j` is positive.
  have h_sum : ∑ b ∈ Finset.univ.erase a, v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 3 *
      (((μ a - μ j) * x a) ^ 2 * ((μ a - μ b) ^ 2 / 2) -
        2 * r * ((μ a - μ j) * x a) * ((μ a - μ b) * (x a - x b))) = 0 := by
    calc _ = (μ a - μ j) * x a * ((μ a - μ j) * x a * S - 2 * r * T) := by
          simp only [hS_def, hT_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = 0 := by rw [h_eq, sub_self, mul_zero]
  have h_q (b : α) (hb : b ≠ a) : 0 < v b / ((μ a - μ b) ^ 2 / 2 - r) ^ 3 :=
    div_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv b))) (pow_pos (sub_pos.2 (h.lt b hb)) 3)
  have h_pos : 0 < ((μ a - μ j) * x a) ^ 2 * ((μ a - μ j) ^ 2 / 2) -
      2 * r * ((μ a - μ j) * x a) * ((μ a - μ j) * (x a - x j)) := by
    rw [← hxj, sub_self, mul_zero, mul_zero, sub_zero]
    positivity
  refine h_sum.not_gt (Finset.sum_pos' (fun b hb ↦ ?_)
    ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩, mul_pos (h_q j hj) h_pos⟩)
  have hba := Finset.ne_of_mem_erase hb
  refine mul_nonneg (h_q b hba).le ?_
  rcases eq_or_ne b j with rfl | hbj
  · exact h_pos.le
  -- The other terms are nonnegative: `4 r p ≤ p ^ 2` for `p = (μ a - μ j) (μ a - μ b)`, since
  -- `4 r ≤ (μ a - μ j) ^ 2` and `4 r ≤ (μ a - μ b) ^ 2`.
  have h_sq : 4 * r * (4 * r) ≤ (μ a - μ j) ^ 2 * (μ a - μ b) ^ 2 := by
    have := h.pos
    gcongr
    · linarith [h.le_div_two hva hj (hle j)]
    · linarith [h.le_div_two hva hba (hle b)]
  have h_le : 4 * r * ((μ a - μ j) * (μ a - μ b)) ≤ ((μ a - μ j) * (μ a - μ b)) ^ 2 := by
    nlinarith [sq_nonneg (4 * r - (μ a - μ j) * (μ a - μ b))]
  rw [hx0 b hba hbj]
  linarith [mul_nonneg (sq_nonneg (x a)) (sub_nonneg.2 h_le)]

/-- **The derivative of the coordinates is injective.** Let `v a ≠ 0` and `v a ≤ v c` for all `c`.
Then the derivative of the coordinates given by the closest alternative of `j` is injective at every
`μ` with `μ b ≠ μ a` for all `b ≠ a`. -/
theorem injective_fderiv_gaussianBaiAltChart (hva : v a ≠ 0) (hle : ∀ c, v a ≤ v c)
    (hμ : ∀ b ≠ a, μ b ≠ μ a) (j : α) :
    Injective (fderiv ℝ (fun μ ↦ gaussianBaiAltChart v μ a j) μ) := by
  rcases eq_or_ne j a with rfl | hj
  · simp [injective_id]
  have := nontrivial_of_ne j a hj
  have hv (c : α) : v c ≠ 0 := ((pos_iff_ne_zero.2 hva).trans_le (hle c)).ne'
  have hΔ := sub_ne_zero.2 (hμ j hj).symm
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- Along `t ↦ μ + t • x`, the derivatives at `0` of all the coordinates are zero.
  have h_chart (c : α) : HasDerivAt (fun t : ℝ ↦ gaussianBaiAltChart v (μ + t • x) a j c) 0 0 := by
    have := (analyticAt_gaussianBaiAltChart hv hμ j).differentiableAt.hasFDerivAt.hasLineDerivAt x
    rw [hx] at this
    exact hasDerivAt_pi.1 this c
  have h_line : HasDerivAt (fun t : ℝ ↦ μ + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add μ
  have h_apply (c : α) : HasDerivAt (fun t : ℝ ↦ (μ + t • x) c) (x c) 0 := hasDerivAt_pi.1 h_line c
  have h_root := (analyticAt_gaussianBaiRoot hv hμ).differentiableAt.hasFDerivAt.hasLineDerivAt x
  have hx0 (c : α) (hca : c ≠ a) (hcj : c ≠ j) : x c = 0 :=
    (h_apply c).unique (by simpa only [gaussianBaiAltChart_of_ne hca hcj] using h_chart c)
  have hxj : x a - x j = 0 := ((h_apply a).fun_sub (h_apply j)).unique
    (by simpa only [gaussianBaiAltChart_rival hj] using h_chart j)
  have hxa := ((h_apply a).fun_sub ((h_root.const_mul 2).fun_div ((h_apply a).fun_sub (h_apply j))
    (by simpa using hΔ))).unique (by simpa only [gaussianBaiAltChart_self] using h_chart a)
  simp only [zero_smul, add_zero, hxj, mul_zero, sub_zero] at hxa
  have hxa0 := eq_zero_of_two_mul_fderiv_gaussianBaiRoot_eq hva hle hμ hj hx0 (sub_eq_zero.1 hxj)
    (by field_simp at hxa; linarith)
  ext c
  by_cases hca : c = a
  · rw [hca, hxa0, Pi.zero_apply]
  by_cases hcj : c = j
  · rw [hcj, ← sub_eq_zero.1 hxj, hxa0, Pi.zero_apply]
  · exact hx0 c hca hcj

/-- **A sequence of local inverses of the coordinates.** Let `v a ≠ 0` and `v a ≤ v c` for all `c`.
There is a sequence of Lipschitz functions `g n` such that, for every compact set `K` of vectors of
means `μ` with `μ b ≠ μ a` for all `b ≠ a`, there are `N` and `ε > 0` for which every `μ ∈ K` has an
`n ≤ N` such that `g n` maps the coordinates of `μ'` given by the closest alternative of `j` to
`μ'`, for all `μ'` in the closed ball of radius `ε` around `μ`. -/
theorem exists_seq_lipschitzWith_leftInverse_gaussianBaiAltChart (hva : v a ≠ 0)
    (hle : ∀ c, v a ≤ v c) (j : α) :
    ∃ (g : ℕ → (α → ℝ) → α → ℝ) (L : ℕ → ℝ≥0), (∀ n, LipschitzWith (L n) (g n)) ∧
      ∀ K ⊆ {μ : α → ℝ | ∀ b ≠ a, μ b ≠ μ a}, IsCompact K → ∃ N, ∃ ε > 0, ∀ μ ∈ K, ∃ n ≤ N,
        ∀ μ' ∈ closedBall μ ε, g n (gaussianBaiAltChart v μ' a j) = μ' :=
  exists_seq_lipschitzWith_leftInverse
    (fun _ hμ ↦ (analyticAt_gaussianBaiAltChart
      (fun c ↦ ((pos_iff_ne_zero.2 hva).trans_le (hle c)).ne') hμ j).hasStrictFDerivAt)
    fun _ hμ ↦ injective_fderiv_gaussianBaiAltChart hva hle hμ j

/-! ### The mean of the arms `a` and `j` in the closest alternative -/

/-- For variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, the coordinate at `a` is
`μ a - (μ a - μ j) ϱ_j`, for the share `ϱ_j` of `j` in the ratios `w c / v c` of the optimal
allocation `w = gaussianBaiAlloc v μ a` and of the variances. So it is the average of `μ a` and
`μ j` with the weights `w a / v a` and `w j / v j`. -/
lemma gaussianBaiAltChart_self_eq_sub_mul_rivalShare (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    gaussianBaiAltChart v μ a j a =
      μ a - (μ a - μ j) * rivalShare (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j := by
  rcases eq_or_ne j a with rfl | hj
  · simp
  have := nontrivial_of_ne j a hj
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hr := h.pos
  have hD := gaussianBaiValue_pos hv hμ
  have hs := sub_pos.2 (h.lt j hj)
  have hva := NNReal.coe_ne_zero.2 (hv a)
  have hvj := NNReal.coe_ne_zero.2 (hv j)
  have hΔ := sub_ne_zero.2 (hμ j hj).symm
  rw [gaussianBaiAltChart_self, rivalShare_def, gaussianBaiAlloc_self, gaussianBaiAlloc_of_ne hj]
  set s := (μ a - μ j) ^ 2 / 2 - gaussianBaiRoot v μ a with hs_def
  field_simp
  rw [hs_def]
  ring

/-- **The mean of the arms `a` and `j` in the closest alternative, and their average for other
weights.** Let `v c ≠ 0` for all `c`, `μ b ≠ μ a` for all `b ≠ a` and `t > 0`, and let
`w = gaussianBaiAlloc v μ a`. If the weights `n a, n j ≥ 0`, not both zero, differ from
`t w a / v a` and `t w j / v j` by at most `R`, then the average of `μ a` and `μ j` with the weights
`n a` and `n j` differs from the coordinate at `a` by at most
`|μ a - μ j| R / (t (w a / v a + w j / v j))`. For instance, `n c` is the number of observations of
the arm `c` divided by `v c`, and `t` is the number of rounds. -/
theorem abs_gaussianBaiAltChart_self_sub_le (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a)
    {n : α → ℝ} {t R : ℝ} (ht : 0 < t) (hna : 0 ≤ n a) (hnj : 0 ≤ n j) (hn : n a + n j ≠ 0)
    (haR : |n a - t * (gaussianBaiAlloc v μ a a / v a)| ≤ R)
    (hjR : |n j - t * (gaussianBaiAlloc v μ a j / v j)| ≤ R) :
    |gaussianBaiAltChart v μ a j a - (n a * μ a + n j * μ j) / (n a + n j)| ≤ |μ a - μ j| *
      (R / (t * (gaussianBaiAlloc v μ a a / v a + gaussianBaiAlloc v μ a j / v j))) := by
  rcases eq_or_ne j a with rfl | hj
  · simp [← add_mul, hn]
  have := nontrivial_of_ne j a hj
  have hw (c : α) : 0 < t * (gaussianBaiAlloc v μ a c / v c) := mul_pos ht
    (div_pos (gaussianBaiAlloc_pos hv hμ c) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv c))))
  have h_avg : (n a * μ a + n j * μ j) / (n a + n j) = μ a - (μ a - μ j) * rivalShare n a j := by
    rw [rivalShare_def]
    field_simp
    ring
  have h_share : rivalShare (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j =
      rivalShare (fun c ↦ t * (gaussianBaiAlloc v μ a c / v c)) a j := by
    rw [rivalShare_def, rivalShare_def, ← mul_add, mul_div_mul_left _ _ ht.ne']
  rw [gaussianBaiAltChart_self_eq_sub_mul_rivalShare hv hμ, h_avg, h_share, sub_sub_sub_cancel_left,
    ← mul_sub, abs_mul, mul_add t]
  gcongr
  exact abs_rivalShare_sub_rivalShare_le (add_pos (hw a) (hw j)) hna hnj haR hjR

end LMLExplore.Identification
