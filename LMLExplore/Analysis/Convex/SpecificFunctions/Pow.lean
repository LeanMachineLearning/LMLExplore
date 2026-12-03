/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Powers of nonnegative concave functions, and powers on `ℝ≥0∞`

Mathlib proves that `x ↦ x ^ p` is concave on `[0, ∞)` for `p ∈ [0, 1]` (`Real.concaveOn_rpow`).
Since it is also nondecreasing there, it preserves concavity: for a nonnegative concave function
`f` on a set `s` of a real vector space, `x ↦ f x ^ p` is concave on `s`. More generally the
weighted geometric mean `(a, b) ↦ a ^ p * b ^ q`, `p, q ≥ 0`, `p + q = 1`, is concave and
nondecreasing on the nonnegative quadrant (`Real.rpow_mul_rpow_add_rpow_mul_rpow_le`), so
`x ↦ f x ^ p * g x ^ q` is concave on `s` for nonnegative concave `f` and `g`.

These are the facts behind the calculus of exp-concave functions: `f` is `α`-exp-concave when
`exp (-(α * f))` is concave, and `exp (-(β * f)) = exp (-(α * f)) ^ (β / α)`,
`exp (-(γ * (f + g))) = exp (-(α * f)) ^ (γ / α) * exp (-(β * g)) ^ (γ / β)`.

For `p ≤ 0`, the function `x ↦ x ^ p` is convex on all of `ℝ≥0∞`, with weights in `ℝ≥0`: with the
conventions `0 ^ p = ∞` for `p < 0` and `∞ ^ p = 0`, no positivity or finiteness hypothesis is
needed. It follows from the weighted arithmetic-geometric mean inequality
`x ^ a * y ^ b ≤ a * x + b * y` (Mathlib's `ENNReal.geom_mean_le_arith_mean2_weighted`), applied
once to `x, y` and once to `x ^ p, y ^ p`, and the antitonicity of `t ↦ t ^ p` (Tau Ceti's
`ENNReal.rpow_le_rpow_of_nonpos`). It makes the power utilities `x ↦ x ^ (1 - γ) / (1 - γ)`,
`γ > 1`, concave on `ℝ≥0∞`.

For `p < 0`, `x ↦ x ^ p` is strictly convex on `(0, ∞)`, since `x ^ p = exp (p * log x)` with
`exp` strictly convex and increasing and `p * log` convex. On `ℝ≥0∞` it stays strictly convex on
the nonzero elements, `∞` included: `∞ ^ p = 0` is below every other value. For `p ∈ (0, 1)`,
Mathlib's strict concavity of `x ↦ x ^ p` on `ℝ≥0` (`NNReal.strictConcaveOn_rpow`) transfers to
the finite elements of `ℝ≥0∞`. These strict inequalities make the maximizers of an expected power
utility, or of an affinity `∫⁻ (dμ/dν) ^ p dν`, unique.

## Main statements

* `ConcaveOn.rpow`: a nonnegative concave function raised to a power `p ∈ [0, 1]` is concave.
* `ConcaveOn.rpow_mul_rpow`: for nonnegative concave `f` and `g` and `p, q ≥ 0` with `p + q = 1`,
  `x ↦ f x ^ p * g x ^ q` is concave.
* `ENNReal.convexOn_rpow_of_nonpos`: `x ↦ x ^ p` is convex on `ℝ≥0∞` for `p ≤ 0`.
* `Real.strictConvexOn_rpow_of_neg`: `x ↦ x ^ p` is strictly convex on `(0, ∞)` for `p < 0`.
* `ENNReal.strictConvexOn_rpow_of_neg`: `x ↦ x ^ p` is strictly convex on the nonzero elements of
  `ℝ≥0∞` for `p < 0`.
* `ENNReal.strictConcaveOn_rpow`: `x ↦ x ^ p` is strictly concave on the finite elements of
  `ℝ≥0∞` for `p ∈ (0, 1)`.

## Implementation notes

The three strict inequalities generalize, from midpoints to all weights, private lemmas of
`Larsson2025Numeraire/ForLMLExplore/EValues/Utility/Power.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `1421fd8`.
-/

public section

open Set
open scoped ENNReal NNReal

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f g : E → ℝ} {p q : ℝ}

namespace ConcaveOn

/-- For nonnegative concave functions `f` and `g` and exponents `p, q ≥ 0` with `p + q = 1`, the
weighted geometric mean `x ↦ f x ^ p * g x ^ q` is concave. -/
theorem rpow_mul_rpow (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) (hf₀ : ∀ x ∈ s, 0 ≤ f x)
    (hg₀ : ∀ x ∈ s, 0 ≤ g x) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ConcaveOn ℝ s fun x ↦ f x ^ p * g x ^ q := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hfx := hf₀ x hx
  have hfy := hf₀ y hy
  have hgx := hg₀ x hx
  have hgy := hg₀ y hy
  -- the weighted geometric mean is positively homogeneous
  have hhom {c u v : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      c * (u ^ p * v ^ q) = (c * u) ^ p * (c * v) ^ q := by
    rw [Real.mul_rpow hc hu, Real.mul_rpow hc hv]
    nth_rw 1 [← Real.rpow_one c]
    rw [← hpq, Real.rpow_add' hc (by rw [hpq]; exact one_ne_zero)]
    ring
  simp only [smul_eq_mul]
  rw [hhom ha hfx hgx, hhom hb hfy hgy]
  calc (a * f x) ^ p * (a * g x) ^ q + (b * f y) ^ p * (b * g y) ^ q
      ≤ (a * f x + b * f y) ^ p * (a * g x + b * g y) ^ q :=
        Real.rpow_mul_rpow_add_rpow_mul_rpow_le (by positivity) (by positivity) (by positivity)
          (by positivity) hp hq hpq
    _ ≤ f (a • x + b • y) ^ p * g (a • x + b • y) ^ q := by
        have hz := hf.1 hx hy ha hb hab
        gcongr
        · exact Real.rpow_nonneg (hf₀ _ hz) p
        · simpa only [smul_eq_mul] using hf.2 hx hy ha hb hab
        · simpa only [smul_eq_mul] using hg.2 hx hy ha hb hab

/-- A nonnegative concave function raised to a power `p ∈ [0, 1]` is concave. -/
theorem rpow (hf : ConcaveOn ℝ s f) (hf₀ : ∀ x ∈ s, 0 ≤ f x) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ConcaveOn ℝ s fun x ↦ f x ^ p :=
  (hf.rpow_mul_rpow (concaveOn_const 1 hf.1) hf₀ (fun _ _ ↦ zero_le_one) hp₀ (sub_nonneg.2 hp₁)
    (add_sub_cancel _ _)).congr fun x _ ↦ by simp only [Real.one_rpow, mul_one]

end ConcaveOn

namespace Real

/-- For `p < 0`, the function `x ↦ x ^ p` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_rpow_of_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ (Ioi 0) fun x : ℝ ↦ x ^ p := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [mem_Ioi] at hx hy
  have h_log : a * log x + b * log y ≤ log (a * x + b * y) := by
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha.le hb.le hab
  have h_ne : p * log x ≠ p * log y := fun h ↦
    hxy (log_injOn_pos hx hy (mul_left_cancel₀ hp.ne h))
  simp only [smul_eq_mul]
  calc (a * x + b * y) ^ p
  _ = exp (p * log (a * x + b * y)) := by rw [rpow_def_of_pos (by positivity), mul_comm]
  _ ≤ exp (a * (p * log x) + b * (p * log y)) :=
    exp_le_exp.2 ((mul_le_mul_of_nonpos_left h_log hp.le).trans_eq (by ring))
  _ < a * exp (p * log x) + b * exp (p * log y) := by
    simpa only [smul_eq_mul] using strictConvexOn_exp.2 (mem_univ _) (mem_univ _) h_ne ha hb hab
  _ = a * x ^ p + b * y ^ p := by rw [rpow_def_of_pos hx, rpow_def_of_pos hy, mul_comm (log x),
    mul_comm (log y)]

end Real

namespace ENNReal

/-- For `p ≤ 0`, the function `x ↦ x ^ p` is convex on `ℝ≥0∞`, with weights in `ℝ≥0`. -/
theorem convexOn_rpow_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ≥0 univ fun x : ℝ≥0∞ ↦ x ^ p := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_def, smul_eq_mul]
  rcases eq_or_ne a 0 with rfl | ha
  · simp_all
  rcases eq_or_ne b 0 with rfl | hb
  · simp_all
  rcases eq_or_ne x 0 with rfl | hx
  · rcases hp.lt_or_eq with hp | rfl
    · simp [ENNReal.zero_rpow_of_neg hp, ha]
    · simp [← ENNReal.coe_add, hab]
  rcases eq_or_ne y 0 with rfl | hy
  · rcases hp.lt_or_eq with hp | rfl
    · simp [ENNReal.zero_rpow_of_neg hp, hb]
    · simp [← ENNReal.coe_add, hab]
  calc (a * x + b * y) ^ p
  _ ≤ (x ^ (a : ℝ) * y ^ (b : ℝ)) ^ p :=
    rpow_le_rpow_of_nonpos (geom_mean_le_arith_mean2_weighted a b x y hab) hp
  _ = (x ^ p) ^ (a : ℝ) * (y ^ p) ^ (b : ℝ) := by
    rw [mul_rpow_of_ne_zero (by simp [hx]) (by simp [hy]), ← rpow_mul, ← rpow_mul, ← rpow_mul,
      ← rpow_mul, mul_comm (a : ℝ), mul_comm (b : ℝ)]
  _ ≤ a * x ^ p + b * y ^ p := geom_mean_le_arith_mean2_weighted a b _ _ hab

/-- For `p < 0`, the function `x ↦ x ^ p` is strictly convex on the nonzero elements of `ℝ≥0∞`,
with weights in `ℝ≥0`. -/
theorem strictConvexOn_rpow_of_neg {p : ℝ} (hp : p < 0) :
    StrictConvexOn ℝ≥0 {x : ℝ≥0∞ | x ≠ 0} fun x ↦ x ^ p := by
  refine ⟨fun x hx y hy a b _ _ hab ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · rw [mem_ofPred_eq] at hx hy ⊢
    simp only [smul_def, smul_eq_mul, ne_eq, add_eq_zero, mul_eq_zero, coe_eq_zero, hx, hy,
      or_false]
    rintro ⟨rfl, rfl⟩
    simp at hab
  rw [mem_ofPred_eq] at hx hy
  simp only [smul_def, smul_eq_mul]
  -- where one of the points is `∞`, the left-hand side is `0` and the right-hand side is not
  have h_top {v : ℝ≥0∞} {c d : ℝ≥0} (hc : 0 < c) (hd : 0 < d) (hv : v ≠ 0) (hv_top : v ≠ ∞) :
      ((c : ℝ≥0∞) * ∞ + d * v) ^ p < c * ∞ ^ p + d * v ^ p := by
    rw [mul_top (by simpa using hc.ne'), top_add, top_rpow_of_neg hp, mul_zero, zero_add]
    exact ENNReal.mul_pos (by simpa using hd.ne') (rpow_pos (pos_iff_ne_zero.2 hv) hv_top).ne'
  rcases eq_or_ne x ∞ with rfl | hx_top
  · exact h_top ha hb hy (Ne.symm hxy)
  rcases eq_or_ne y ∞ with rfl | hy_top
  · rw [add_comm, add_comm ((a : ℝ≥0∞) * _)]
    exact h_top hb ha hx hxy
  lift x to ℝ≥0 using hx_top
  lift y to ℝ≥0 using hy_top
  have hx' : x ≠ 0 := by exact_mod_cast hx
  have hy' : y ≠ 0 := by exact_mod_cast hy
  have hm : a * x + b * y ≠ 0 := by
    simp only [ne_eq, add_eq_zero, mul_eq_zero, hx', hy', or_false, not_and]
    rintro rfl
    exact hb.ne'
  have h := (Real.strictConvexOn_rpow_of_neg hp).2 (x := x) (y := y)
    (mem_Ioi.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx')))
    (mem_Ioi.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hy'))) (by exact_mod_cast hxy)
    (NNReal.coe_pos.2 ha) (NNReal.coe_pos.2 hb) (by exact_mod_cast hab)
  simp only [smul_eq_mul] at h
  rw [← coe_mul, ← coe_mul, ← coe_add, ← coe_rpow_of_ne_zero hm, ← coe_rpow_of_ne_zero hx',
    ← coe_rpow_of_ne_zero hy', ← coe_mul, ← coe_mul, ← coe_add, coe_lt_coe, ← NNReal.coe_lt_coe]
  push_cast
  exact h

/-- For `p ∈ (0, 1)`, the function `x ↦ x ^ p` is strictly concave on the finite elements of
`ℝ≥0∞`, with weights in `ℝ≥0`. -/
theorem strictConcaveOn_rpow {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    StrictConcaveOn ℝ≥0 {x : ℝ≥0∞ | x ≠ ∞} fun x ↦ x ^ p := by
  refine ⟨fun x hx y hy a b _ _ _ ↦ ?_, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  · rw [mem_ofPred_eq] at hx hy ⊢
    simp only [smul_def, smul_eq_mul]
    exact add_ne_top.2 ⟨mul_ne_top coe_ne_top hx, mul_ne_top coe_ne_top hy⟩
  rw [mem_ofPred_eq] at hx hy
  lift x to ℝ≥0 using hx
  lift y to ℝ≥0 using hy
  have h := (NNReal.strictConcaveOn_rpow hp₀ hp₁).2 (mem_univ x) (mem_univ y)
    (by exact_mod_cast hxy) ha hb hab
  simp only [smul_def, smul_eq_mul] at h ⊢
  rw [← coe_mul, ← coe_mul, ← coe_add, ← coe_rpow_of_nonneg _ hp₀.le,
    ← coe_rpow_of_nonneg _ hp₀.le, ← coe_rpow_of_nonneg _ hp₀.le, ← coe_mul, ← coe_mul,
    ← coe_add]
  exact_mod_cast h

end ENNReal
