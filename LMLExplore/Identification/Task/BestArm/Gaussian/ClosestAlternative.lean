/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.BestArm.Gaussian.Allocation
public import LMLExplore.Identification.Task.BestArm.RivalNoise
public import LMLExplore.SequentialLearning.LogLikelihoodRatio
import LMLExplore.Algebra.Order.Floor.Ring
import LMLExplore.SequentialLearning.FiniteActions

/-!
# The closest alternatives of Gaussian best arm identification

Consider best arm identification with Gaussian arms `𝒩(μ c, v c)` of known variances, with optimal
allocation `w = gaussianBaiAlloc v μ a` and value `D* = gaussianBaiValue v μ a` for the best arm
`a`. For a rival `j ≠ a`, let `e_j = (μ a - μ j)² / 2`, and let `r = gaussianBaiRoot v μ a`. The
closest alternative `l_j` of `j` is the vector of means at which the arms `a` and `j` are both at
`μ a - 2 r / (μ a - μ j)`, and the other arms are as in `μ`. Its cost
`∑ c, w c (μ c - l_j c)² / (2 v c)` is `D*`, the infimum of the costs of the alternatives to `a` for
the allocation `w`: no alternative is harder to distinguish from `μ` by observations in the
proportions `w`.

The dual weights `q_j = D* v j e_j / (e_j - r)²` are positive and have sum one. On average with
these weights, the `l_j` are equally distant from `μ` at every arm:
`∑_{j ≠ a} q_j (μ c - l_j c)² / (2 v c) = D*` for all `c` [EVR26, Note 67, (1.1)]. This gives an
identity for the runs of all algorithms: the average with the weights `q_j` of the log-likelihood
ratios of `n` rounds between `μ` and the `l_j` is
`D* n + ∑_{j ≠ a} (w j² / v j) (μ a - μ j) (M_a / w a - M_j / w j)`, where `M_c` is the noise of the
arm `c`. The sum is the derivative of the value at `μ` in the direction `(M_c / w c)_c`, by
`hasFDerivAt_gaussianBaiValue`. So at every time, one of these log-likelihood ratios is at most
`D* n` plus a linear function of the noise. An algorithm with a small probability of error rarely
stops before all of them are large: this is a tool for the second order of its stopping time.

In a lower bound in the worst case over many vectors `μ`, the alternatives should not depend on `μ`.
The closest alternatives of all the `μ` with `‖μ‖ ≤ r` can be replaced by `O(b ^ ((K - 1) / 2))`
vectors, on a grid of step `1 / √b`, if one accepts to add `O(∑ c, n c / b)` to the costs for the
numbers of pulls `n c`.

In the docstrings, `r`, `D*`, `w`, `e_j`, `l_j` and `q_j` are as above. The main statements assume
that the variances are not zero and that `μ b ≠ μ a` for all `b ≠ a`; the existence of a second arm
is either an assumption or a consequence of the presence of a rival `j ≠ a`.

## Main definitions

* `LMLExplore.Identification.gaussianBaiAlt v μ a j`: the closest alternative `l_j`.
* `LMLExplore.Identification.gaussianBaiDualWeight v μ a j`: the dual weight `q_j`, defined from
  `rivalDualWeight`, to which it is equal for arms of variance one.

## Main statements

* `LMLExplore.Identification.sum_gaussianBaiAlloc_mul_sq_sub_gaussianBaiAlt`: the cost of `l_j` for
  the allocation `w` is `D*`.
* `LMLExplore.Identification.lt_gaussianBaiAlt_self`: if `a` is the unique best arm of `μ`, then the
  arms `a` and `j` are better in `l_j` than all the arms `k ≠ a` in `μ`.
* `LMLExplore.Identification.gaussianLLR_gaussianBaiAlt_sqrt_mul`: for deterministic numbers of
  pulls `T w c`, if `a` is the unique best arm of `μ`, the noise of the log-likelihood ratio between
  `μ` and `l_j` is `√(2 D* T) (√ϱ_j g a - √(1 - ϱ_j) g j)`, where `ϱ_j = rivalShare (w / v) a j` and
  `g` is the vector of the normalized noises of the arms.
* `LMLExplore.Identification.gaussianBaiDualWeight_of_ne`,
  `LMLExplore.Identification.sum_gaussianBaiDualWeight`: the formula of `q_j`, and
  `∑_{j ≠ a} q_j = 1`.
* `LMLExplore.Identification.exists_le_of_sum_gaussianBaiDualWeight_mul_le`: if
  `∑_{j ≠ a} q_j x_j ≤ y`, then `x_j ≤ y` for some `j ≠ a`.
* `LMLExplore.Identification.sum_gaussianBaiDualWeight_mul_sq_sub_gaussianBaiAlt`: the identity
  `∑_{j ≠ a} q_j (μ c - l_j c)² / (2 v c) = D*` for all `c`.
* `LMLExplore.Identification.sum_gaussianBaiDualWeight_mul_sum_mul_sq_sub_gaussianBaiAlt`,
  `LMLExplore.Identification.exists_sum_mul_sq_sub_gaussianBaiAlt_le`: for every vector `n`, the
  average of the costs `∑ c, n c (μ c - l_j c)² / (2 v c)` with the dual weights is `D* ∑ c, n c`,
  so one of them is at most `D* ∑ c, n c`.
* `LMLExplore.Identification.exists_finset_sum_mul_sq_sub_le`: at most `K ((2 r + 5) √b) ^ (K - 1)`
  vectors with a tie for `a` that replace the closest alternatives of all the `μ` with `‖μ‖ ≤ r` and
  unique best arm `a`.
* `LMLExplore.Identification.ae_forall_sumLLR_gaussianBaiAlt_eq`: the log-likelihood ratio of a run
  between `μ` and `l_j`, in terms of the numbers of pulls and of the noises of `a` and `j`.
* `LMLExplore.Identification.ae_forall_sum_gaussianBaiDualWeight_mul_sumLLR_eq`,
  `LMLExplore.Identification.ae_forall_exists_sumLLR_gaussianBaiAlt_le`: the average of these
  log-likelihood ratios with the dual weights, and the bound on the smallest one.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/Lemmas.lean` and
`EValuesResearch/Results/SecondOrderIdentification/FirstOrder.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the arms have variance one. The finite set
of alternatives is not in that repository, where the proof of the lower bound uses random vectors
around the closest alternatives. The noise of the log-likelihood ratios for deterministic numbers of
pulls is adapted from `GaussianCounts.lean` in the same directory, at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Sections 1 and 3.
-/

public section

open MeasureTheory ProbabilityTheory Learning

open scoped NNReal

namespace LMLExplore.Identification

variable {α : Type*} [Fintype α] [DecidableEq α] {v : α → ℝ≥0} {μ : α → ℝ} {a j c k : α}

/-! ### The closest alternatives -/

/-- The **closest alternative** `l_j` of the rival `j` of the arm `a`, for best arm identification
with Gaussian arms `𝒩(μ c, v c)`: the arms `a` and `j` have the mean `μ a - 2 r / (μ a - μ j)`,
where `r = gaussianBaiRoot v μ a`, and the other arms have the same mean as in `μ`. -/
noncomputable def gaussianBaiAlt (v : α → ℝ≥0) (μ : α → ℝ) (a j c : α) : ℝ :=
  if c = a ∨ c = j then μ a - 2 * gaussianBaiRoot v μ a / (μ a - μ j) else μ c

/-- The mean of the arm `a` in `l_j` is `μ a - 2 r / (μ a - μ j)`. -/
@[simp]
lemma gaussianBaiAlt_self :
    gaussianBaiAlt v μ a j a = μ a - 2 * gaussianBaiRoot v μ a / (μ a - μ j) := by
  simp [gaussianBaiAlt]

/-- The arms `a` and `j` have the same mean in `l_j`. So `a` is not the unique best arm of `l_j` if
`j ≠ a`. -/
@[simp]
lemma gaussianBaiAlt_rival : gaussianBaiAlt v μ a j j = gaussianBaiAlt v μ a j a := by
  simp [gaussianBaiAlt]

/-- The means of the arms other than `a` and `j` are the same in `l_j` and in `μ`. -/
@[simp]
lemma gaussianBaiAlt_of_ne (hca : c ≠ a) (hcj : c ≠ j) : gaussianBaiAlt v μ a j c = μ c := by
  simp [gaussianBaiAlt, hca, hcj]

/-- For `c ≠ 0`, the closest alternatives are the same for the variances `c v` and `v`. -/
@[simp]
lemma gaussianBaiAlt_smul {c : ℝ≥0} (hc : c ≠ 0) :
    gaussianBaiAlt (c • v) μ a j = gaussianBaiAlt v μ a j := by
  ext b
  simp only [gaussianBaiAlt, gaussianBaiRoot_smul hc]

/-- A sum over the arms of a function that vanishes at the arms with the same mean in `l_j` and in
`μ` reduces to the arms `a` and `j`. -/
private lemma sum_eq_add_of_gaussianBaiAlt (v : α → ℝ≥0) (μ : α → ℝ) (hj : j ≠ a) {f : α → ℝ}
    (hf : ∀ c, μ c - gaussianBaiAlt v μ a j c = 0 → f c = 0) : ∑ c, f c = f a + f j :=
  Fintype.sum_eq_add a j hj.symm fun c hc ↦ hf c (by simp [gaussianBaiAlt_of_ne hc.1 hc.2])

/-- For `μ j ≠ μ a`, the difference between the mean of `j` in `l_j` and in `μ` is
`2 (e_j - r) / (μ a - μ j)`. -/
lemma gaussianBaiAlt_self_sub (hj : μ j ≠ μ a) : gaussianBaiAlt v μ a j a - μ j =
    2 * ((μ a - μ j) ^ 2 / 2 - gaussianBaiRoot v μ a) / (μ a - μ j) := by
  have hΔ := sub_ne_zero.2 hj.symm
  rw [gaussianBaiAlt_self]
  field_simp
  ring

/-- For `μ j ≠ μ a`, half the square of the change of the mean of `a` from `μ` to `l_j` is
`r² / e_j`. -/
lemma sq_sub_gaussianBaiAlt_self_div_two (hj : μ j ≠ μ a) :
    (μ a - gaussianBaiAlt v μ a j a) ^ 2 / 2 =
      gaussianBaiRoot v μ a ^ 2 / ((μ a - μ j) ^ 2 / 2) := by
  have hΔ := sub_ne_zero.2 hj.symm
  rw [gaussianBaiAlt_self]
  field_simp
  ring

/-- For `μ j ≠ μ a`, half the square of the change of the mean of `j` from `μ` to `l_j` is
`(e_j - r)² / e_j`. -/
lemma sq_sub_gaussianBaiAlt_rival_div_two (hj : μ j ≠ μ a) :
    (μ j - gaussianBaiAlt v μ a j a) ^ 2 / 2 =
      ((μ a - μ j) ^ 2 / 2 - gaussianBaiRoot v μ a) ^ 2 / ((μ a - μ j) ^ 2 / 2) := by
  have hΔ := sub_ne_zero.2 hj.symm
  rw [← neg_sub, neg_sq, gaussianBaiAlt_self_sub hj]
  field_simp

/-- With `s = e_j - r`, the facts about the rival `j` on which the computations below rest. -/
private lemma exists_pos_sq_div_two_eq_add (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a)
    (hj : j ≠ a) : 0 < gaussianBaiRoot v μ a ∧ 0 < gaussianBaiValue v μ a ∧
      ∃ s, 0 < s ∧ (μ a - μ j) ^ 2 / 2 = gaussianBaiRoot v μ a + s := by
  have := nontrivial_of_ne j a hj
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  exact ⟨h.pos, gaussianBaiValue_pos hv hμ, _, sub_pos.2 (h.lt j hj), (add_sub_cancel _ _).symm⟩

/-- For variances `v c ≠ 0`, if `a` is the unique best arm of `μ` and `j ≠ a`, then the mean of `a`
is smaller in `l_j` than in `μ`. -/
lemma gaussianBaiAlt_self_lt (hv : ∀ c, v c ≠ 0) (ha : ∀ b ≠ a, μ b < μ a) (hj : j ≠ a) :
    gaussianBaiAlt v μ a j a < μ a := by
  have hr := (exists_pos_sq_div_two_eq_add hv (fun b hb ↦ (ha b hb).ne) hj).1
  have hΔ := sub_pos.2 (ha j hj)
  rw [gaussianBaiAlt_self]
  exact sub_lt_self _ (by positivity)

/-- For variances `v c ≠ 0`, if `a` is the unique best arm of `μ` and `j ≠ a`, then the common mean
of `a` and `j` in `l_j` is larger than the means `μ k` of all the arms `k ≠ a`. -/
lemma lt_gaussianBaiAlt_self (hv : ∀ c, v c ≠ 0) (ha : ∀ b ≠ a, μ b < μ a) (hj : j ≠ a)
    (hk : k ≠ a) : μ k < gaussianBaiAlt v μ a j a := by
  have hμ (b : α) (hb : b ≠ a) : μ b ≠ μ a := (ha b hb).ne
  obtain ⟨-, -, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hj
  obtain ⟨-, -, s', hs', he'⟩ := exists_pos_sq_div_two_eq_add hv hμ hk
  have hΔj := sub_pos.2 (ha j hj)
  have hΔk := sub_pos.2 (ha k hk)
  rw [gaussianBaiAlt_self, lt_sub_comm, div_lt_iff₀ hΔj]
  rcases le_total (μ a - μ j) (μ a - μ k) with hle | hle <;> nlinarith

/-- For variances `v c ≠ 0`, if `a` is the unique best arm of `μ` and `j ≠ a`, then the means of
`l_j` are at most `‖μ‖` in absolute value. -/
lemma abs_gaussianBaiAlt_le (hv : ∀ c, v c ≠ 0) (ha : ∀ b ≠ a, μ b < μ a) (hj : j ≠ a) (c : α) :
    |gaussianBaiAlt v μ a j c| ≤ ‖μ‖ := by
  have h (b : α) : |μ b| ≤ ‖μ‖ := norm_le_pi_norm μ b
  have ha' : |gaussianBaiAlt v μ a j a| ≤ ‖μ‖ :=
    abs_le.2 ⟨(abs_le.1 (h j)).1.trans (lt_gaussianBaiAlt_self hv ha hj hj).le,
      (gaussianBaiAlt_self_lt hv ha hj).le.trans (abs_le.1 (h a)).2⟩
  by_cases hca : c = a
  · rwa [hca]
  by_cases hcj : c = j
  · rwa [hcj, gaussianBaiAlt_rival]
  · rw [gaussianBaiAlt_of_ne hca hcj]
    exact h c

/-- For variances `v c ≠ 0`, `μ b ≠ μ a` for all `b ≠ a` and `j ≠ a`, the share `rivalShare` of `j`
for the ratios `w c / v c` is `r / e_j`. So the common mean of `a` and `j` in `l_j` is the mean of
`μ a` and `μ j` with the weights `w a / v a` and `w j / v j`. -/
lemma rivalShare_gaussianBaiAlloc_div (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) (hj : j ≠ a) :
    rivalShare (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j =
      gaussianBaiRoot v μ a / ((μ a - μ j) ^ 2 / 2) := by
  obtain ⟨hr, hD, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hj
  have hva := NNReal.coe_ne_zero.2 (hv a)
  have hvj := NNReal.coe_ne_zero.2 (hv j)
  rw [rivalShare_def, gaussianBaiAlloc_self, gaussianBaiAlloc_of_ne hj, he, add_sub_cancel_left]
  field_simp
  ring

/-- For variances `v c ≠ 0`, `μ b ≠ μ a` for all `b ≠ a` and `j ≠ a`, the cost
`∑ c, w c (μ c - l_j c)² / (2 v c)` of the closest alternative `l_j` for the allocation `w` is `D*`.
If `a` is the unique best arm of `μ`, this is the infimum of the costs of the alternatives to `a`,
by `optAlloc_baiTask_gaussianReal`. -/
theorem sum_gaussianBaiAlloc_mul_sq_sub_gaussianBaiAlt (hv : ∀ c, v c ≠ 0)
    (hμ : ∀ b ≠ a, μ b ≠ μ a) (hj : j ≠ a) :
    ∑ c, gaussianBaiAlloc v μ a c * ((μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) =
      gaussianBaiValue v μ a := by
  obtain ⟨hr, -, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hj
  have hva := NNReal.coe_ne_zero.2 (hv a)
  have hvj := NNReal.coe_ne_zero.2 (hv j)
  simp only [← div_div]
  rw [sum_eq_add_of_gaussianBaiAlt v μ hj fun c hc ↦ by simp [hc], gaussianBaiAlt_rival,
    sq_sub_gaussianBaiAlt_self_div_two (hμ j hj), sq_sub_gaussianBaiAlt_rival_div_two (hμ j hj)]
  rw [gaussianBaiAlloc_self, gaussianBaiAlloc_of_ne hj, he, add_sub_cancel_left]
  field_simp

/-- **The noise of the log-likelihood ratios against the closest alternatives**
[EVR26, Note 67, Section 3]. Let the variances be `v c ≠ 0`, let `a` be the unique best arm of `μ`
and let `j ≠ a`. For the noises `√(T w c v c) * g c`, the noises of `T w c` observations of each arm
`c` if the `g c` are independent standard Gaussian variables, and for any vector `n`, the
log-likelihood ratio `gaussianLLR` between `μ` and `l_j` is
`∑ c, n c (μ c - l_j c)² / (2 v c) + √(2 D* T) (√ϱ_j g a - √(1 - ϱ_j) g j)`, where `ϱ_j` is the
share `rivalShare` of `j` for the ratios `w c / v c`. -/
theorem gaussianLLR_gaussianBaiAlt_sqrt_mul (hv : ∀ c, v c ≠ 0) (ha : ∀ b ≠ a, μ b < μ a)
    (hj : j ≠ a) (n g : α → ℝ) (T : ℝ) :
    gaussianLLR v μ (gaussianBaiAlt v μ a j) n
        (fun c ↦ √(T * gaussianBaiAlloc v μ a c * v c) * g c) =
      ∑ c, n c * ((μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) +
        √(2 * gaussianBaiValue v μ a * T) *
          (√(rivalShare (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j) * g a -
            √(1 - rivalShare (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j) * g j) := by
  have hμ (b : α) (hb : b ≠ a) : μ b ≠ μ a := (ha b hb).ne
  obtain ⟨hr, hD, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hj
  have hva : (0 : ℝ) < v a := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv a))
  have hvj : (0 : ℝ) < v j := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv j))
  have hΔ := sub_pos.2 (ha j hj)
  have hΔ2 : (μ a - μ j) ^ 2 = 2 * (gaussianBaiRoot v μ a + s) := by rw [← he]; ring
  rw [rivalShare_gaussianBaiAlloc_div hv hμ hj, he]
  have h_share : 1 - gaussianBaiRoot v μ a / (gaussianBaiRoot v μ a + s) =
      s / (gaussianBaiRoot v μ a + s) := by
    field_simp
    ring
  have h_sqrt {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
      (h : x ^ 2 * y = 2 * gaussianBaiValue v μ a * T * z) :
      x * √y = √(2 * gaussianBaiValue v μ a * T) * √z := by
    rw [← Real.sqrt_mul' _ hz, ← h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  -- the coefficients of the noises of `a` and `j`
  have h_self : (μ a - gaussianBaiAlt v μ a j a) / v a * √(T * gaussianBaiAlloc v μ a a * v a) =
      √(2 * gaussianBaiValue v μ a * T) *
        √(gaussianBaiRoot v μ a / (gaussianBaiRoot v μ a + s)) := by
    refine h_sqrt (div_nonneg (sub_pos.2 (gaussianBaiAlt_self_lt hv ha hj)).le hva.le)
      (by positivity) ?_
    rw [gaussianBaiAlt_self, gaussianBaiAlloc_self]
    field_simp
    rw [hΔ2]
    ring
  have h_rival : (gaussianBaiAlt v μ a j a - μ j) / v j *
      √(T * gaussianBaiAlloc v μ a j * v j) = √(2 * gaussianBaiValue v μ a * T) *
        √(1 - gaussianBaiRoot v μ a / (gaussianBaiRoot v μ a + s)) := by
    rw [h_share]
    refine h_sqrt (div_nonneg (sub_pos.2 (lt_gaussianBaiAlt_self hv ha hj hj)).le hvj.le)
      (by positivity) ?_
    rw [gaussianBaiAlt_self_sub (hμ j hj), gaussianBaiAlloc_of_ne hj, he, add_sub_cancel_left]
    field_simp
    rw [hΔ2]
    ring
  rw [gaussianLLR_def, Finset.sum_add_distrib, sum_eq_add_of_gaussianBaiAlt v μ hj
    (f := fun c ↦ (μ c - gaussianBaiAlt v μ a j c) / v c * _) fun c hc ↦ by simp [hc],
    gaussianBaiAlt_rival]
  linear_combination g a * h_self - g j * h_rival

/-! ### The dual weights -/

/-- The **dual weight** `q_j` of the rival `j` of the arm `a`, for best arm identification with
Gaussian arms `𝒩(μ c, v c)`: `v j` times the weight `rivalDualWeight` of `j` for the ratios
`w c / v c` of the optimal allocation `w = gaussianBaiAlloc v μ a` and of the variances. -/
noncomputable def gaussianBaiDualWeight (v : α → ℝ≥0) (μ : α → ℝ) (a j : α) : ℝ :=
  v j * rivalDualWeight (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j

/-- The defining formula of `gaussianBaiDualWeight`. -/
lemma gaussianBaiDualWeight_def : gaussianBaiDualWeight v μ a j =
    v j * rivalDualWeight (fun c ↦ gaussianBaiAlloc v μ a c / v c) a j := (rfl)

/-- For arms of variance one, the dual weights are the weights `rivalDualWeight` of the optimal
allocation. -/
@[simp]
lemma gaussianBaiDualWeight_one :
    gaussianBaiDualWeight 1 μ a j = rivalDualWeight (gaussianBaiAlloc 1 μ a) a j := by
  simp [gaussianBaiDualWeight_def]

/-- For `c ≠ 0`, the dual weights are the same for the variances `c v` and `v`. -/
@[simp]
lemma gaussianBaiDualWeight_smul {c : ℝ≥0} (hc : c ≠ 0) :
    gaussianBaiDualWeight (c • v) μ a j = gaussianBaiDualWeight v μ a j := by
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  simp only [gaussianBaiDualWeight_def, rivalDualWeight_def, gaussianBaiAlloc_smul hc,
    Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  field_simp

/-- For variances `v c ≠ 0`, `μ b ≠ μ a` for all `b ≠ a` and `j ≠ a`, the dual weight of `j` is
`q_j = D* v j e_j / (e_j - r)²`. -/
lemma gaussianBaiDualWeight_of_ne (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) (hj : j ≠ a) :
    gaussianBaiDualWeight v μ a j = gaussianBaiValue v μ a * v j * ((μ a - μ j) ^ 2 / 2) /
      ((μ a - μ j) ^ 2 / 2 - gaussianBaiRoot v μ a) ^ 2 := by
  obtain ⟨hr, hD, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hj
  have hva := NNReal.coe_ne_zero.2 (hv a)
  have hvj := NNReal.coe_ne_zero.2 (hv j)
  simp only [gaussianBaiDualWeight_def, rivalDualWeight_def, gaussianBaiAlloc_self,
    gaussianBaiAlloc_of_ne hj, he, add_sub_cancel_left]
  field_simp
  ring

/-- For variances `v c ≠ 0`, `μ b ≠ μ a` for all `b ≠ a` and `j ≠ a`, the linear form
`∑ c, (μ c - l_j c) / v c * M c` of a vector `M`, multiplied by `q_j`, is
`(w j² / v j) (μ a - μ j) (M a / w a - M j / w j)`. -/
private lemma gaussianBaiDualWeight_mul_sum_sub_gaussianBaiAlt_mul (hv : ∀ c, v c ≠ 0)
    (hμ : ∀ b ≠ a, μ b ≠ μ a) (hj : j ≠ a) (M : α → ℝ) :
    gaussianBaiDualWeight v μ a j * ∑ c, (μ c - gaussianBaiAlt v μ a j c) / v c * M c =
      gaussianBaiAlloc v μ a j ^ 2 / v j * (μ a - μ j) *
        (M a / gaussianBaiAlloc v μ a a - M j / gaussianBaiAlloc v μ a j) := by
  obtain ⟨hr, hD, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hj
  have hva := NNReal.coe_ne_zero.2 (hv a)
  have hvj := NNReal.coe_ne_zero.2 (hv j)
  have hΔ := sub_ne_zero.2 (hμ j hj).symm
  have he' : (μ a - μ j) ^ 2 = 2 * (gaussianBaiRoot v μ a + s) := by rw [← he]; ring
  rw [sum_eq_add_of_gaussianBaiAlt v μ hj fun c hc ↦ by simp [hc], gaussianBaiAlt_rival,
    ← neg_sub _ (μ j), gaussianBaiAlt_self_sub (hμ j hj), gaussianBaiAlt_self]
  simp only [gaussianBaiDualWeight_of_ne hv hμ hj, gaussianBaiAlloc_self,
    gaussianBaiAlloc_of_ne hj, he, add_sub_cancel_left]
  field_simp
  rw [he']
  ring

variable [Nontrivial α]

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, the dual weights
are positive. -/
lemma gaussianBaiDualWeight_pos (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) (j : α) :
    0 < gaussianBaiDualWeight v μ a j := by
  have hv' (c : α) : (0 : ℝ) < v c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (hv c))
  have hw (c : α) := div_pos (gaussianBaiAlloc_pos hv hμ c) (hv' c)
  exact mul_pos (hv' j) (rivalDualWeight_pos (hw a) (hw j))

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, the dual weights of
the rivals of `a` have sum one. -/
theorem sum_gaussianBaiDualWeight (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    ∑ j ∈ Finset.univ.erase a, gaussianBaiDualWeight v μ a j = 1 := by
  have hva := NNReal.coe_ne_zero.2 (hv a)
  have hwa := (gaussianBaiAlloc_pos hv hμ a).ne'
  -- the dual weight of `j` is the sum of `w j` and of a multiple of `w j² / v j`
  have hq (j : α) : gaussianBaiDualWeight v μ a j = gaussianBaiAlloc v μ a j +
      gaussianBaiAlloc v μ a j ^ 2 / v j * (v a / gaussianBaiAlloc v μ a a) := by
    have hvj := NNReal.coe_ne_zero.2 (hv j)
    rw [gaussianBaiDualWeight_def, rivalDualWeight_def]
    field_simp
  -- these multiples have sum `w a`
  rw [Finset.sum_congr rfl fun j _ ↦ hq j, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_gaussianBaiAlloc_sq_div hv hμ,
    ← (mem_simplex_iff.1 (gaussianBaiAlloc_mem_simplex hv hμ)).2,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  field_simp

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, if the average of
`x` with the dual weights is at most `y`, that is `∑_{j ≠ a} q_j x_j ≤ y`, then `x_j ≤ y` for some
`j ≠ a`. -/
lemma exists_le_of_sum_gaussianBaiDualWeight_mul_le (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a)
    {x : α → ℝ} {y : ℝ}
    (h : ∑ j ∈ Finset.univ.erase a, gaussianBaiDualWeight v μ a j * x j ≤ y) :
    ∃ j ≠ a, x j ≤ y := by
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le Finset.univ_nontrivial.erase_nonempty
    (h.trans_eq (by rw [← Finset.sum_mul, sum_gaussianBaiDualWeight hv hμ, one_mul]) :
      _ ≤ ∑ j ∈ Finset.univ.erase a, gaussianBaiDualWeight v μ a j * y)
  exact ⟨j, Finset.ne_of_mem_erase hj,
    le_of_mul_le_mul_left hle (gaussianBaiDualWeight_pos hv hμ j)⟩

/-- **On average, the closest alternatives are equally distant from `μ` at every arm**
[EVR26, Note 67, (1.1)]. With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all
`b ≠ a`, `∑_{j ≠ a} q_j (μ c - l_j c)² / (2 v c) = D*` for every arm `c`. -/
theorem sum_gaussianBaiDualWeight_mul_sq_sub_gaussianBaiAlt (hv : ∀ c, v c ≠ 0)
    (hμ : ∀ b ≠ a, μ b ≠ μ a) (c : α) :
    ∑ j ∈ Finset.univ.erase a, gaussianBaiDualWeight v μ a j *
      ((μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) = gaussianBaiValue v μ a := by
  have h := isGaussianBaiRoot_gaussianBaiRoot hv hμ
  have hr := h.pos
  have hvc := NNReal.coe_ne_zero.2 (hv c)
  simp only [← div_div]
  rcases eq_or_ne c a with rfl | hc
  · -- at the best arm, this is the scalar equation
    have hq (j : α) (hj : j ∈ Finset.univ.erase c) : gaussianBaiDualWeight v μ c j *
        ((μ c - gaussianBaiAlt v μ c j c) ^ 2 / 2 / v c) =
          gaussianBaiValue v μ c * gaussianBaiRoot v μ c ^ 2 / v c *
            (v j / ((μ c - μ j) ^ 2 / 2 - gaussianBaiRoot v μ c) ^ 2) := by
      have hjc := Finset.ne_of_mem_erase hj
      obtain ⟨-, -, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hjc
      rw [gaussianBaiDualWeight_of_ne hv hμ hjc, sq_sub_gaussianBaiAlt_self_div_two (hμ j hjc),
        he, add_sub_cancel_left]
      field_simp
    rw [Finset.sum_congr rfl hq, ← Finset.mul_sum, h.sum_div_sq_eq]
    field_simp
  · -- at an arm `c ≠ a`, only the closest alternative of `c` contributes
    obtain ⟨-, -, s, hs, he⟩ := exists_pos_sq_div_two_eq_add hv hμ hc
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)
      fun j _ hj ↦ by simp [gaussianBaiAlt_of_ne hc hj.symm], gaussianBaiAlt_rival,
      sq_sub_gaussianBaiAlt_rival_div_two (hμ c hc), gaussianBaiDualWeight_of_ne hv hμ hc]
    rw [he, add_sub_cancel_left]
    field_simp

/-- **The average cost of the closest alternatives for any numbers of pulls.** With at least two
arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, for every vector `n`,
`∑_{j ≠ a} q_j ∑ c, n c (μ c - l_j c)² / (2 v c) = D* ∑ c, n c`. -/
theorem sum_gaussianBaiDualWeight_mul_sum_mul_sq_sub_gaussianBaiAlt (hv : ∀ c, v c ≠ 0)
    (hμ : ∀ b ≠ a, μ b ≠ μ a) (n : α → ℝ) :
    ∑ j ∈ Finset.univ.erase a, gaussianBaiDualWeight v μ a j *
      ∑ c, n c * ((μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) =
        gaussianBaiValue v μ a * ∑ c, n c := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← sum_gaussianBaiDualWeight_mul_sq_sub_gaussianBaiAlt hv hμ c, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- With at least two arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`, for every vector
`n`, some closest alternative `l_j` has the cost
`∑ c, n c (μ c - l_j c)² / (2 v c) ≤ D* ∑ c, n c`. -/
theorem exists_sum_mul_sq_sub_gaussianBaiAlt_le (hv : ∀ c, v c ≠ 0) (hμ : ∀ b ≠ a, μ b ≠ μ a)
    (n : α → ℝ) :
    ∃ j ≠ a, ∑ c, n c * ((μ c - gaussianBaiAlt v μ a j c) ^ 2 / (2 * v c)) ≤
      gaussianBaiValue v μ a * ∑ c, n c :=
  exists_le_of_sum_gaussianBaiDualWeight_mul_le hv hμ
    (sum_gaussianBaiDualWeight_mul_sum_mul_sq_sub_gaussianBaiAlt hv hμ n).le

/-! ### Finitely many alternatives that replace the closest ones -/

omit [Nontrivial α] in
/-- For `K` arms, the vectors of integers in `[-M, M]` whose coordinate at the arm `a` is `0` are
`(2 M + 1) ^ (K - 1)`. -/
private lemma card_piFinset_ite_Icc (a : α) (M : ℕ) :
    (Fintype.piFinset fun c ↦ if c = a then {0} else Finset.Icc (-M : ℤ) M).card =
      (2 * M + 1) ^ (Fintype.card α - 1) := by
  have h (c : α) (hc : c ∈ Finset.univ.erase a) :
      (if c = a then {0} else Finset.Icc (-M : ℤ) M).card = 2 * M + 1 := by
    rw [ite_eq_right (Finset.ne_of_mem_erase hc), Int.card_Icc]
    omega
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    Finset.prod_congr rfl h, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a)]
  simp

/-- **Finitely many alternatives that replace the closest ones at the scale `1 / √b`.** Let there be
`K ≥ 2` arms, with variances `v c ≠ 0`, and let `r ≥ 0` and `b ≥ 1`. For each arm `a` there is a set
`Λ` of at most `K ((2 r + 5) √b) ^ (K - 1)` vectors of means, in each of which `a` is tied with
another arm, such that for every vector `μ` with `‖μ‖ ≤ r` and unique best arm `a` and for all
`n c ≥ 0`, some `l ∈ Λ` has the cost
`∑ c, n c (μ c - l c)² / (2 v c) ≤ D* ∑ c, n c + (∑ c, n c / (2 v c)) / b`.
The first term is the bound of `exists_sum_mul_sq_sub_gaussianBaiAlt_le` for the closest
alternatives, which depend on `μ`, while `Λ` does not. -/
theorem exists_finset_sum_mul_sq_sub_le (hv : ∀ c, v c ≠ 0) (a : α) {r b : ℝ} (hr : 0 ≤ r)
    (hb : 1 ≤ b) :
    ∃ Λ : Finset (α → ℝ),
      (Λ.card : ℝ) ≤ Fintype.card α * ((2 * r + 5) * √b) ^ (Fintype.card α - 1) ∧
      (∀ l ∈ Λ, ∃ k ≠ a, l a = l k) ∧
      ∀ μ : α → ℝ, ‖μ‖ ≤ r → (∀ c ≠ a, μ c < μ a) → ∀ n : α → ℝ, (∀ c, 0 ≤ n c) →
        ∃ l ∈ Λ, ∑ c, n c * ((μ c - l c) ^ 2 / (2 * v c)) ≤
          gaussianBaiValue v μ a * ∑ c, n c + (∑ c, n c / (2 * v c)) / b := by
  have hb0 : 0 < b := one_pos.trans_le hb
  have hsb : 1 ≤ √b := Real.one_le_sqrt.2 hb
  have hs : 0 < (√b)⁻¹ := by positivity
  -- the alternatives: the arms `c ≠ a` are at multiples of `1 / √b`, and `a` is tied with `j`
  set M : ℕ := ⌈(r + 1) * √b⌉₊
  set G : Finset (α → ℤ) := Fintype.piFinset fun c ↦ if c = a then {0} else Finset.Icc (-M : ℤ) M
  refine ⟨(Finset.univ.erase a ×ˢ G).image fun p c ↦ (√b)⁻¹ * p.2 (if c = a then p.1 else c),
    ?_, fun l hl ↦ ?_, fun μ hμr ha n hn ↦ ?_⟩
  · have hM : (M : ℝ) ≤ (r + 1) * √b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    rw [Finset.card_product, Nat.cast_mul, card_piFinset_ite_Icc, Nat.cast_pow]
    push_cast
    gcongr
    · exact Finset.card_le_univ _
    · linarith
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hl
    have hj := Finset.ne_of_mem_erase (Finset.mem_product.1 hp).1
    exact ⟨p.1, hj, by simp [hj]⟩
  -- a closest alternative of `μ` with a small cost, rounded to such an alternative
  obtain ⟨j, hj, hcost⟩ := exists_sum_mul_sq_sub_gaussianBaiAlt_le hv (fun c hc ↦ (ha c hc).ne) n
  obtain ⟨u, hu, hround⟩ := exists_int_sum_mul_sq_sub_le (A := fun c ↦ n c / (2 * v c))
    (fun c ↦ div_nonneg (hn c) (by positivity)) hs μ (fun c ↦ if c = a then j else c)
    (gaussianBaiAlt v μ a j)
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product (b := Function.update u a 0)
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) (Fintype.mem_piFinset.2 fun c ↦ ?_)), ?_⟩
  · by_cases hc : c = a
    · simp [hc]
    have h1 : |(√b)⁻¹ * u c| ≤ r + 1 := by
      linarith [hu c, (abs_gaussianBaiAlt_le hv ha hj c).trans hμr, inv_le_one_of_one_le₀ hsb,
        abs_sub_abs_le_abs_sub ((√b)⁻¹ * u c) (gaussianBaiAlt v μ a j c)]
    rw [abs_mul, abs_of_pos hs, inv_mul_le_iff₀ (by positivity), mul_comm] at h1
    have h2 : |(u c : ℝ)| ≤ M := h1.trans (Nat.le_ceil _)
    simp only [hc, ite_false, ne_eq, not_false_eq_true, Function.update_of_ne, Finset.mem_Icc]
    exact abs_le.1 (by exact_mod_cast h2)
  · have hf (c : α) : (if c = a then j else c) ≠ a := by split_ifs with hc <;> assumption
    have hf' (c : α) : gaussianBaiAlt v μ a j (if c = a then j else c) =
        gaussianBaiAlt v μ a j c := by split_ifs with hc <;> simp [hc]
    simp only [hf', div_mul_eq_mul_div, inv_pow, Real.sq_sqrt hb0.le, inv_mul_eq_div] at hround
    simp only [Function.update_of_ne (hf _), mul_div_assoc', inv_mul_eq_div] at hcost ⊢
    exact hround.trans (by gcongr)

/-! ### The log-likelihood ratios of a run -/

section Run

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {mα : MeasurableSpace α}
  [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ} {ν : (α → ℝ) → Kernel α ℝ}
  [∀ μ, IsMarkovKernel (ν μ)] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}

omit [Nontrivial α] in
/-- **The log-likelihood ratio of a run against a closest alternative**; for arms of variance one,
this is [EVR26, Note 67, (1.3)]. Let `ν μ` be the bandit with Gaussian arms `𝒩(μ c, v c)`, with
variances `v c ≠ 0`, and let `μ j ≠ μ a`. Along a run of any algorithm against `ν μ`, almost surely,
for every number of rounds `n`, the log-likelihood ratio of the first `n` rounds between `μ` and
`l_j` is, with `Δ_j = μ a - μ j`,
`N_a r² / (e_j v a) + N_j (e_j - r)² / (e_j v j) + (2 r / Δ_j) M_a / v a -
(2 (e_j - r) / Δ_j) M_j / v j`, where `N_c` and `M_c` are the number of pulls and the noise of the
arm `c`. -/
theorem ae_forall_sumLLR_gaussianBaiAlt_eq
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit (ν μ)) P) (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hj : μ j ≠ μ a) :
    ∀ᵐ ω ∂P, ∀ n, sumLLR (ν μ) (ν (gaussianBaiAlt v μ a j)) A Y n ω =
      pullCount A a n ω * (gaussianBaiRoot v μ a ^ 2 / ((μ a - μ j) ^ 2 / 2) / v a) +
      pullCount A j n ω * (((μ a - μ j) ^ 2 / 2 - gaussianBaiRoot v μ a) ^ 2 /
        ((μ a - μ j) ^ 2 / 2) / v j) +
      2 * gaussianBaiRoot v μ a / (μ a - μ j) *
        (noiseSum (Environment.bandit (ν μ)) O A Y a n ω / v a) -
      2 * ((μ a - μ j) ^ 2 / 2 - gaussianBaiRoot v μ a) / (μ a - μ j) *
        (noiseSum (Environment.bandit (ν μ)) O A Y j n ω / v j) := by
  filter_upwards [h.ae_forall_sumLLR_eq_of_gaussianReal hv (hν μ) (hν (gaussianBaiAlt v μ a j))]
    with ω hω n
  rw [hω, gaussianLLR_def, sum_eq_add_of_gaussianBaiAlt v μ (ne_of_apply_ne μ hj)
      fun c hc ↦ by simp [hc],
    gaussianBaiAlt_rival, ← sq_sub_gaussianBaiAlt_self_div_two hj,
    ← sq_sub_gaussianBaiAlt_rival_div_two hj, ← gaussianBaiAlt_self_sub hj]
  rw [← sub_sub_cancel (μ a) (2 * gaussianBaiRoot v μ a / (μ a - μ j)), ← gaussianBaiAlt_self]
  ring

/-- **The average of the log-likelihood ratios of a run against the closest alternatives**
[EVR26, Note 67, (1.4)]. Let `ν μ` be the bandit with Gaussian arms `𝒩(μ c, v c)`, with at least two
arms, variances `v c ≠ 0` and `μ b ≠ μ a` for all `b ≠ a`. Along a run of any algorithm against
`ν μ`, almost surely, for every number of rounds `n`, the average with the weights `q_j` of the
log-likelihood ratios of the first `n` rounds between `μ` and the `l_j` is
`D* n + ∑_{j ≠ a} (w j² / v j) (μ a - μ j) (M_a / w a - M_j / w j)`, where `M_c` is the noise of the
arm `c`. -/
theorem ae_forall_sum_gaussianBaiDualWeight_mul_sumLLR_eq
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit (ν μ)) P) (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    ∀ᵐ ω ∂P, ∀ n, ∑ j ∈ Finset.univ.erase a, gaussianBaiDualWeight v μ a j *
        sumLLR (ν μ) (ν (gaussianBaiAlt v μ a j)) A Y n ω =
      gaussianBaiValue v μ a * n +
        ∑ j ∈ Finset.univ.erase a, gaussianBaiAlloc v μ a j ^ 2 / v j * (μ a - μ j) *
          (noiseSum (Environment.bandit (ν μ)) O A Y a n ω / gaussianBaiAlloc v μ a a -
            noiseSum (Environment.bandit (ν μ)) O A Y j n ω / gaussianBaiAlloc v μ a j) := by
  filter_upwards [ae_all_iff.2 fun j ↦
    h.ae_forall_sumLLR_eq_of_gaussianReal hv (hν μ) (hν (gaussianBaiAlt v μ a j))] with ω hω n
  simp only [hω, gaussianLLR_def, Finset.sum_add_distrib, mul_add]
  congr 1
  · -- the pulls
    rw [← sum_natCast_pullCount (A := A) ω n]
    exact sum_gaussianBaiDualWeight_mul_sum_mul_sq_sub_gaussianBaiAlt hv hμ _
  · exact Finset.sum_congr rfl fun j hj ↦ gaussianBaiDualWeight_mul_sum_sub_gaussianBaiAlt_mul hv hμ
      (Finset.ne_of_mem_erase hj) fun c ↦ noiseSum (Environment.bandit (ν μ)) O A Y c n ω

/-- **At every time, the log-likelihood ratio of a run is small for one closest alternative.** Let
`ν μ` be the bandit with Gaussian arms `𝒩(μ c, v c)`, with at least two arms, variances `v c ≠ 0`
and `μ b ≠ μ a` for all `b ≠ a`. Along a run of any algorithm against `ν μ`, almost surely, for
every number of rounds `n`, there is a rival `j ≠ a` such that the log-likelihood ratio of the first
`n` rounds between `μ` and `l_j` is at most
`D* n + ∑_{b ≠ a} (w b² / v b) (μ a - μ b) (M_a / w a - M_b / w b)`, where `M_c` is the noise of the
arm `c`. -/
theorem ae_forall_exists_sumLLR_gaussianBaiAlt_le
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit (ν μ)) P) (hv : ∀ c, v c ≠ 0)
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) (hμ : ∀ b ≠ a, μ b ≠ μ a) :
    ∀ᵐ ω ∂P, ∀ n, ∃ j ≠ a, sumLLR (ν μ) (ν (gaussianBaiAlt v μ a j)) A Y n ω ≤
      gaussianBaiValue v μ a * n +
        ∑ b ∈ Finset.univ.erase a, gaussianBaiAlloc v μ a b ^ 2 / v b * (μ a - μ b) *
          (noiseSum (Environment.bandit (ν μ)) O A Y a n ω / gaussianBaiAlloc v μ a a -
            noiseSum (Environment.bandit (ν μ)) O A Y b n ω / gaussianBaiAlloc v μ a b) := by
  filter_upwards [ae_forall_sum_gaussianBaiDualWeight_mul_sumLLR_eq h hv hν hμ] with ω hω n
  exact exists_le_of_sum_gaussianBaiDualWeight_mul_le hv hμ (hω n).le

end Run

end LMLExplore.Identification
