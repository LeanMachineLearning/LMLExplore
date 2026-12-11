/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Smooth
public import LMLExplore.Analysis.Convex.SpecificFunctions.Basic

/-!
# The squared hinge loss and the smoothed hinge loss

In binary classification with labels `y ∈ {-1, 1}`, a linear classifier predicts with a real
score `m`, and a *margin loss* charges `ψ (y * m)` for a function `ψ` of the margin `y * m`. Two
margin losses are convex, nonnegative and smooth enough for the analysis of online linear
classification [Ora, Example 8.6]:

* the **squared hinge loss** `(1 - y * m)⁺ ^ 2`;
* the **smoothed hinge loss** `smoothedHinge (y * m)`, where `smoothedHinge v` is `1 - 2 v` for
  `v < 0`, `(1 - v) ^ 2` for `0 ≤ v ≤ 1` and `0` for `v > 1`. It is at most the squared hinge
  loss.

Both are `2`-self-bounded in the score, for every label `y` with `|y| ≤ 1`
(`selfBoundedOn_univ_posPart_one_sub_mul_sq`, `selfBoundedOn_univ_smoothedHinge_mul`): for the
loss `L = fun m ↦ ψ (y * m)`, every subgradient `g` of `L` at `m` satisfies
`g ^ 2 ≤ 4 * (L m - inf L)`. The hinge loss `(1 - m)⁺` itself is `s`-self-bounded for no `s`
(`not_selfBoundedOn_univ_posPart_one_sub`): its subgradient `-1` stays away from `0` at scores
just below `1`, where the loss tends to `0`. The squared and smoothed hinge losses have the
subgradients `-2 y (1 - y m)⁺` and `2 y ((-(y m))⁺ - (1 - y m)⁺)` at `m`
(`hasSubgradientWithinAt_posPart_one_sub_mul_sq`, `hasSubgradientWithinAt_smoothedHinge_mul`).
For both, the losses of the two labels sum to at least `2` at every score
(`two_le_posPart_one_sub_sq_add`, `two_le_smoothedHinge_add_smoothedHinge_neg`). These are the
hypotheses of the mistake bound of the Gaptron.

## Main definitions

* `LMLExplore.OnlineLearning.smoothedHinge`: the smoothed hinge loss of a margin.

## Main statements

* `smoothedHinge_le_posPart_sq`: the smoothed hinge loss is at most the squared hinge loss.
* `smoothedHinge_add_mul_sub_le`, `smoothedHinge_le_add_mul_sub_add_sq`: its tangent line and
  tangent parabola of curvature `2` at every point bound it below and above.
* `hasSubgradientWithinAt_posPart_one_sub_mul_sq`, `hasSubgradientWithinAt_smoothedHinge_mul`:
  the subgradients of the two losses in the score.
* `selfBoundedOn_univ_posPart_one_sub_mul_sq`, `selfBoundedOn_univ_smoothedHinge_mul`: the two
  losses are `2`-self-bounded in the score.
* `not_selfBoundedOn_univ_posPart_one_sub`: the hinge loss is not self-bounded.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Set ContinuousLinearMap
open scoped NNReal

namespace LMLExplore.OnlineLearning

/-- The **smoothed hinge loss** of a margin `v` [Ora, (8.6)]: `1 - 2 v` for `v < 0`, and
`(1 - v)⁺ ^ 2` for `v ≥ 0`, that is `(1 - v) ^ 2` for `0 ≤ v ≤ 1` and `0` for `v > 1`. -/
noncomputable def smoothedHinge (v : ℝ) : ℝ := if v < 0 then 1 - 2 * v else (1 - v)⁺ ^ 2

variable {v y : ℝ}

/-- The smoothed hinge loss of a negative margin `v` is `1 - 2 v`. -/
lemma smoothedHinge_of_neg (hv : v < 0) : smoothedHinge v = 1 - 2 * v := by
  simp [smoothedHinge, hv]

/-- The smoothed hinge loss of a nonnegative margin `v` is `(1 - v)⁺ ^ 2`. -/
lemma smoothedHinge_of_nonneg (hv : 0 ≤ v) : smoothedHinge v = (1 - v)⁺ ^ 2 := by
  simp [smoothedHinge, hv.not_gt]

/-- The smoothed hinge loss of a nonpositive margin `v` is `1 - 2 v`. -/
lemma smoothedHinge_of_nonpos (hv : v ≤ 0) : smoothedHinge v = 1 - 2 * v := by
  rcases hv.lt_or_eq with hv | rfl
  · exact smoothedHinge_of_neg hv
  · simp [smoothedHinge_of_nonneg]

/-- The smoothed hinge loss of a margin `v ≥ 1` is `0`. -/
lemma smoothedHinge_of_one_le (hv : 1 ≤ v) : smoothedHinge v = 0 := by
  rw [smoothedHinge_of_nonneg (zero_le_one.trans hv), posPart_eq_zero.mpr (by linarith)]
  simp

/-- The smoothed hinge loss of the margin `0` is `1`. -/
@[simp]
lemma smoothedHinge_zero : smoothedHinge 0 = 1 := by simp [smoothedHinge_of_nonpos]

/-- The smoothed hinge loss is the difference `(1 - v)⁺ ^ 2 - (-v)⁺ ^ 2` of two squared positive
parts. -/
lemma smoothedHinge_eq_posPart_sq_sub_posPart_sq (v : ℝ) :
    smoothedHinge v = (1 - v)⁺ ^ 2 - (-v)⁺ ^ 2 := by
  rcases le_total v 0 with hv | hv
  · rw [smoothedHinge_of_nonpos hv, posPart_eq_self.mpr (by linarith),
      posPart_eq_self.mpr (by linarith)]
    ring
  · rw [smoothedHinge_of_nonneg hv, posPart_eq_zero.mpr (by linarith : -v ≤ 0)]
    ring

/-- The smoothed hinge loss is continuous. -/
@[fun_prop]
lemma continuous_smoothedHinge : Continuous smoothedHinge := by
  simp_rw [funext smoothedHinge_eq_posPart_sq_sub_posPart_sq]
  fun_prop

/-- The smoothed hinge loss is nonnegative. -/
lemma smoothedHinge_nonneg (v : ℝ) : 0 ≤ smoothedHinge v := by
  rcases le_total v 0 with hv | hv
  · rw [smoothedHinge_of_nonpos hv]
    linarith
  · rw [smoothedHinge_of_nonneg hv]
    positivity

/-- The smoothed hinge loss is at most the squared hinge loss: `smoothedHinge v ≤ (1 - v)⁺ ^ 2`. -/
lemma smoothedHinge_le_posPart_sq (v : ℝ) : smoothedHinge v ≤ (1 - v)⁺ ^ 2 := by
  rw [smoothedHinge_eq_posPart_sq_sub_posPart_sq]
  have := sq_nonneg (-v)⁺
  linarith

/-- The smoothed hinge loss is antitone. -/
lemma antitone_smoothedHinge : Antitone smoothedHinge := by
  intro a b hab
  rw [smoothedHinge_eq_posPart_sq_sub_posPart_sq, smoothedHinge_eq_posPart_sq_sub_posPart_sq]
  rcases le_total 0 (1 - a) with h1 | h1 <;> rcases le_total 0 (-a) with h2 | h2 <;>
    rcases le_total 0 (1 - b) with h3 | h3 <;> rcases le_total 0 (-b) with h4 | h4 <;>
    simp only [posPart_eq_self.mpr, posPart_eq_zero.mpr, h1, h2, h3, h4] <;> nlinarith

/-- **The smoothed hinge loss lies above its tangent lines**: for all `a` and `b`,
`smoothedHinge a + 2 ((-a)⁺ - (1 - a)⁺) (b - a) ≤ smoothedHinge b`, where
`2 ((-a)⁺ - (1 - a)⁺)` is its slope at `a`. -/
lemma smoothedHinge_add_mul_sub_le (a b : ℝ) :
    smoothedHinge a + 2 * ((-a)⁺ - (1 - a)⁺) * (b - a) ≤ smoothedHinge b := by
  rw [smoothedHinge_eq_posPart_sq_sub_posPart_sq, smoothedHinge_eq_posPart_sq_sub_posPart_sq]
  rcases le_total 0 (1 - a) with h1 | h1 <;> rcases le_total 0 (-a) with h2 | h2 <;>
    rcases le_total 0 (1 - b) with h3 | h3 <;> rcases le_total 0 (-b) with h4 | h4 <;>
    simp only [posPart_eq_self.mpr, posPart_eq_zero.mpr, h1, h2, h3, h4] <;>
    nlinarith [sq_nonneg (b - a)]

/-- **The smoothed hinge loss lies below its tangent parabolas of curvature `2`**: for all `a`
and `b`, `smoothedHinge b ≤ smoothedHinge a + 2 ((-a)⁺ - (1 - a)⁺) (b - a) + (b - a) ^ 2`. -/
lemma smoothedHinge_le_add_mul_sub_add_sq (a b : ℝ) :
    smoothedHinge b ≤ smoothedHinge a + 2 * ((-a)⁺ - (1 - a)⁺) * (b - a) + (b - a) ^ 2 := by
  rw [smoothedHinge_eq_posPart_sq_sub_posPart_sq, smoothedHinge_eq_posPart_sq_sub_posPart_sq]
  -- the parabola above `(1 - ·)⁺ ^ 2` and the tangent line below `(- ·)⁺ ^ 2`
  have h₁ := Real.posPart_sq_le_posPart_sq_add (1 - a) (1 - b)
  have h₂ := Real.posPart_sq_add_le_posPart_sq (-a) (-b)
  linear_combination h₁ + h₂

/-- At every score `m`, the squared hinge losses of the two labels `1` and `-1` sum to at least
`2`. -/
lemma two_le_posPart_one_sub_sq_add (m : ℝ) : 2 ≤ (1 - m)⁺ ^ 2 + (1 + m)⁺ ^ 2 := by
  rcases le_total 0 (1 - m) with h1 | h1 <;> rcases le_total 0 (1 + m) with h2 | h2 <;>
    simp only [posPart_eq_self.mpr, posPart_eq_zero.mpr, h1, h2] <;> nlinarith [sq_nonneg m]

/-- At every margin `v`, the smoothed hinge losses of `v` and `-v` sum to at least `2`. -/
lemma two_le_smoothedHinge_add_smoothedHinge_neg (v : ℝ) :
    2 ≤ smoothedHinge v + smoothedHinge (-v) := by
  rcases le_total v 0 with hv | hv
  · rw [smoothedHinge_of_nonpos hv, smoothedHinge_of_nonneg (neg_nonneg.mpr hv)]
    nlinarith [le_posPart (1 - -v), posPart_nonneg (1 - -v)]
  · rw [smoothedHinge_of_nonneg hv, smoothedHinge_of_nonpos (neg_nonpos.mpr hv)]
    nlinarith [le_posPart (1 - v), posPart_nonneg (1 - v)]

/-- **The subgradients of the squared hinge loss.** For a label `y`, the squared hinge loss
`w ↦ (1 - y * w)⁺ ^ 2` of the score has the subgradient `-2 y (1 - y m)⁺` at every score `m`. -/
theorem hasSubgradientWithinAt_posPart_one_sub_mul_sq (y m : ℝ) :
    HasSubgradientWithinAt (fun w ↦ (1 - y * w)⁺ ^ 2)
      (toSpanSingleton ℝ (-2 * y * (1 - y * m)⁺)) univ m := by
  refine hasSubgradientWithinAt_iff_le.mpr fun w _ ↦ ?_
  have h := Real.posPart_sq_add_le_posPart_sq (1 - y * m) (1 - y * w)
  rw [toSpanSingleton_apply, smul_eq_mul]
  linear_combination h

/-- **The squared hinge loss is `2`-self-bounded.** For a label `y` with `|y| ≤ 1`, the squared
hinge loss `w ↦ (1 - y * w)⁺ ^ 2` of the score is `2`-self-bounded within `ℝ`. -/
theorem selfBoundedOn_univ_posPart_one_sub_mul_sq (hy : |y| ≤ 1) :
    SelfBoundedOn univ 2 (fun w ↦ (1 - y * w)⁺ ^ 2) := by
  refine selfBoundedOn_univ_of_forall_le_add_sq
    (f' := fun m ↦ toSpanSingleton ℝ (-2 * y * (1 - y * m)⁺))
    ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩ fun m w ↦ ?_
  have h := Real.posPart_sq_le_posPart_sq_add (1 - y * m) (1 - y * w)
  have hy2 : y ^ 2 * (w - m) ^ 2 ≤ (w - m) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (sq_le_one_iff_abs_le_one y |>.mpr hy)
  rw [toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, NNReal.coe_ofNat]
  linear_combination h + hy2

/-- **The subgradients of the smoothed hinge loss.** For a label `y`, the smoothed hinge loss
`w ↦ smoothedHinge (y * w)` of the score has the subgradient `2 y ((-(y m))⁺ - (1 - y m)⁺)` at
every score `m`. -/
theorem hasSubgradientWithinAt_smoothedHinge_mul (y m : ℝ) :
    HasSubgradientWithinAt (fun w ↦ smoothedHinge (y * w))
      (toSpanSingleton ℝ (2 * y * ((-(y * m))⁺ - (1 - y * m)⁺))) univ m := by
  refine hasSubgradientWithinAt_iff_le.mpr fun w _ ↦ ?_
  have h := smoothedHinge_add_mul_sub_le (y * m) (y * w)
  rw [toSpanSingleton_apply, smul_eq_mul]
  linear_combination h

/-- **The smoothed hinge loss is `2`-self-bounded.** For a label `y` with `|y| ≤ 1`, the smoothed
hinge loss `w ↦ smoothedHinge (y * w)` of the score is `2`-self-bounded within `ℝ`. -/
theorem selfBoundedOn_univ_smoothedHinge_mul (hy : |y| ≤ 1) :
    SelfBoundedOn univ 2 (fun w ↦ smoothedHinge (y * w)) := by
  refine selfBoundedOn_univ_of_forall_le_add_sq
    (f' := fun m ↦ toSpanSingleton ℝ (2 * y * ((-(y * m))⁺ - (1 - y * m)⁺)))
    ⟨0, by rintro _ ⟨w, rfl⟩; exact smoothedHinge_nonneg _⟩ fun m w ↦ ?_
  have h := smoothedHinge_le_add_mul_sub_add_sq (y * m) (y * w)
  have hy2 : y ^ 2 * (w - m) ^ 2 ≤ (w - m) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (sq_le_one_iff_abs_le_one y |>.mpr hy)
  rw [toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs, NNReal.coe_ofNat]
  linear_combination h + hy2

/-- **The hinge loss is not self-bounded.** For no `s` is the hinge loss `m ↦ (1 - m)⁺` of the
score `s`-self-bounded within `ℝ`. -/
theorem not_selfBoundedOn_univ_posPart_one_sub (s : ℝ≥0) :
    ¬SelfBoundedOn univ s (fun m ↦ (1 - m)⁺) := by
  intro h
  -- at the score `1 - δ`, with `2 s δ < 1`, the subgradient `-1` has norm `1`
  set δ : ℝ := 1 / (4 * s + 4) with hδ_def
  have hδ : 0 < δ := by positivity
  have hsδ : 2 * s * δ < 1 := by
    rw [hδ_def, mul_one_div, div_lt_one (by positivity)]
    linarith [NNReal.coe_nonneg s]
  have hg : HasSubgradientWithinAt (fun m : ℝ ↦ (1 - m)⁺) (toSpanSingleton ℝ (-1)) univ
      (1 - δ) := hasSubgradientWithinAt_iff_le.mpr fun w _ ↦ by
    rw [toSpanSingleton_apply, smul_eq_mul, posPart_eq_self.mpr (by linarith)]
    linarith [le_posPart (1 - w)]
  have h_inf : 0 ≤ sInf ((fun m : ℝ ↦ (1 - m)⁺) '' univ) :=
    le_csInf (image_nonempty.mpr univ_nonempty) (by rintro _ ⟨m, _, rfl⟩; exact posPart_nonneg _)
  have h1 := h.norm_sq_le (1 - δ) (mem_univ _) _ hg
  rw [norm_toSpanSingleton, norm_neg, norm_one, posPart_eq_self.mpr (by linarith)] at h1
  nlinarith [NNReal.coe_nonneg s]

end LMLExplore.OnlineLearning
