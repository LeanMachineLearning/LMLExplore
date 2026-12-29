/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import LMLExplore.Analysis.Convex.Slope
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Inequalities for the Gamma function

This file proves the inequalities for the real Gamma function that the regret bounds of
parameter-free and universal online algorithms use [Ora, Appendix A.2.2].

* **Wendel's inequality**: for `x > 0` and `s ∈ [0, 1]`,
  `x * Γ(x) ≤ (x + s) ^ (1 - s) * Γ(x + s)` and `Γ(x + s) ≤ x ^ s * Γ(x)`. Dividing by
  `x ^ s * Γ(x)`, this is the usual form `(x / (x + s)) ^ (1 - s) ≤ Γ(x + s) / (x ^ s Γ(x)) ≤ 1`.
  Both halves follow from the log-convexity of `Γ` (Mathlib's
  `Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma`) and `Γ(x + 1) = x Γ(x)`.
* **Shifts of at least `1 / 2`** [Ora, Lemma A.11]: for `x > 0` and `s ≥ 1 / 2`,
  `Γ(x + s) ≤ (x + s - 1 / 2) ^ s * Γ(x)`. With `z = x + s - 1 / 2`, the slope of `log Γ` on
  `[x, z]` is at most its slope `log z` on `[z, z + 1]`, and Wendel's inequality gives
  `Γ(z + 1 / 2) ≤ z ^ (1 / 2) Γ(z)`. [Ora] uses the digamma function instead.
* **Batir's lower bound at the half-integers** [Ora, Proposition A.10(c)]: for `y = (k + 1) / 2`
  with `k : ℕ`, `√(2e) (y / e) ^ y ≤ Γ(y + 1 / 2)`. It holds with equality at `y = 1 / 2`, follows
  from `8 < π e` at `y = 1`, and passes from `y` to `y + 1` by
  `(y + 1) log (y + 1) - y log y - log (y + 1 / 2) ≤ 1`.
* **Convexity of `x log x - log Γ(x + 1 / 2)` on `[0, ∞)`** [Ora, Lemma A.13]. Its second
  derivative is `1 / x - ψ'(x + 1 / 2)`, where `ψ'` is the trigamma function. The proof needs no
  digamma function: by the Bohr–Mollerup limit `Real.BohrMollerup.tendsto_log_gamma`, the function
  is the pointwise limit of `x log x - logGammaSeq (x + 1 / 2) N`, whose second derivative
  `1 / x - ∑ m ≤ N, 1 / (x + 1 / 2 + m) ^ 2` is nonnegative because
  `1 / (y + 1 / 2) ^ 2 ≤ 1 / y - 1 / (y + 1)` telescopes. A pointwise limit of convex functions is
  convex.
* **The vertex lemma** [Ora, Lemma A.13]: for nonnegative `a i`, the sum
  `∑ i ∈ s, (a i log (a i) - log Γ(a i + 1 / 2))` is largest, among the vectors of the same sum,
  when all the mass sits on one index. At integer points, this bounds the maximum likelihood
  `∏ i ∈ s, (N i / n) ^ N i` of counts `N` of sum `n` by
  `√π / Γ(n + 1 / 2) * ∏ i ∈ s, Γ(N i + 1 / 2) / √π`.
* **Lemma A.12 of [Ora]**: for `T ≥ 0` and an integer `d ≥ 2`,
  `log (√π Γ(T + d / 2) / (Γ(d / 2) Γ(T + 1 / 2))) ≤
  (d - 1) / 2 * log (T / ((d - 1) / 2) + 1) + d / 2 - 1 + log (π / 2) / 2`, from Lemma A.11
  and Batir's bound; and the form `√π Γ(t + 1) ≤ e √t Γ(t + 1 / 2)` of the case `d = 2`, for
  `t ≥ 1`, from the upper half of Wendel's inequality `Γ(t + 1) ≤ √(t + 1 / 2) Γ(t + 1 / 2)`. At
  the integers `n ≥ 1` the constant `e` can be replaced by `2`, with equality for `n = 1`.

## Main statements

* `Real.mul_Gamma_le_rpow_mul_Gamma_add`, `Real.Gamma_add_le_rpow_mul_Gamma`: Wendel's inequality.
* `Real.Gamma_add_le_add_sub_half_rpow_mul_Gamma`: [Ora, Lemma A.11].
* `Real.Gamma_add_le_add_rpow_mul_Gamma`: `Γ(x + s) ≤ (x + s) ^ s * Γ(x)` for every `s ≥ 0`.
* `Real.sqrt_pi_le_two_mul_Gamma_natCast_div_two`: `√π ≤ 2 Γ(m / 2)` for every integer `m ≥ 1`.
* `Real.mul_log_sub_add_le_log_Gamma_add_half`: Batir's lower bound at the half-integers.
* `Real.convexOn_mul_log_sub_log_Gamma_add_half`: the convexity of `x log x - log Γ(x + 1 / 2)`.
* `Real.sum_mul_log_sub_log_Gamma_add_half_le`: the vertex lemma, and
  `Real.mul_log_add_mul_log_sub_log_Gamma_add_half_le`: its case of two coordinates.
* `Real.prod_div_pow_le_sqrt_pi_div_Gamma_mul_prod_Gamma_add_half_div`: the vertex lemma at integer
  points, in multiplicative form.
* `Real.log_sqrt_pi_mul_Gamma_div_Gamma_mul_Gamma_le`: [Ora, Lemma A.12].
* `Real.sqrt_pi_mul_Gamma_add_one_le_sqrt_pi_mul`: `√π Γ(t + 1) ≤ √(π (t + 1 / 2)) Γ(t + 1 / 2)`
  for `t > -1 / 2`.
* `Real.sqrt_pi_mul_Gamma_natCast_add_one_le`: `√π Γ(n + 1) ≤ 2 √n Γ(n + 1 / 2)` for `n ≥ 1`.
* `Real.sqrt_pi_mul_Gamma_add_one_le`: [Ora, Lemma A.12] for `d = 2`, and its logarithmic form
  `Real.log_pi_div_two_add_log_Gamma_add_one_sub_log_Gamma_add_half_le`.

## References

* [Batir08] N. Batir, *Inequalities for the gamma function*, Arch. Math. 91 (2008).
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* J. G. Wendel, *Note on the gamma function*, Amer. Math. Monthly 55 (1948).
-/

public section

open Filter Finset Topology

namespace Real

section Wendel

variable {x s : ℝ}

/-- **Wendel's inequality, lower half**: for `x > 0` and `s ∈ [0, 1]`,
`x * Γ(x) ≤ (x + s) ^ (1 - s) * Γ(x + s)`, that is,
`(x / (x + s)) ^ (1 - s) ≤ Γ(x + s) / (x ^ s * Γ(x))`. By log-convexity,
`Γ(x + 1) ≤ Γ(x + s) ^ s * Γ(x + s + 1) ^ (1 - s)`. -/
theorem mul_Gamma_le_rpow_mul_Gamma_add (hx : 0 < x) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    x * Gamma x ≤ (x + s) ^ (1 - s) * Gamma (x + s) := by
  have hxs : 0 < x + s := by linarith
  have hG := Gamma_pos_of_pos hxs
  rw [← Gamma_add_one hx.ne']
  rcases hs₀.eq_or_lt with rfl | hs₀
  · rw [sub_zero, rpow_one, add_zero, Gamma_add_one hx.ne']
  rcases hs₁.eq_or_lt with rfl | hs₁
  · simp
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x + s) (t := x + s + 1) hxs
    (by linarith) hs₀ (sub_pos.2 hs₁) (by ring)
  rw [Gamma_add_one hxs.ne', mul_rpow hxs.le hG.le] at h
  calc Gamma (x + 1) = Gamma (s * (x + s) + (1 - s) * (x + s + 1)) := by ring_nf
    _ ≤ Gamma (x + s) ^ s * ((x + s) ^ (1 - s) * Gamma (x + s) ^ (1 - s)) := h
    _ = (x + s) ^ (1 - s) * (Gamma (x + s) ^ s * Gamma (x + s) ^ (1 - s)) := by ring
    _ = (x + s) ^ (1 - s) * Gamma (x + s) := by
      rw [← rpow_add hG, add_sub_cancel, rpow_one]

/-- **Wendel's inequality, upper half**: for `x > 0` and `s ∈ [0, 1]`, `Γ(x + s) ≤ x ^ s * Γ(x)`.
By log-convexity, `Γ(x + s) ≤ Γ(x) ^ (1 - s) * Γ(x + 1) ^ s`. -/
theorem Gamma_add_le_rpow_mul_Gamma (hx : 0 < x) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Gamma (x + s) ≤ x ^ s * Gamma x := by
  have hG := Gamma_pos_of_pos hx
  rcases hs₀.eq_or_lt with rfl | hs₀
  · simp
  rcases hs₁.eq_or_lt with rfl | hs₁
  · rw [rpow_one, Gamma_add_one hx.ne']
  have h := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x) (t := x + 1) hx
    (by linarith) (sub_pos.2 hs₁) hs₀ (by ring)
  rw [Gamma_add_one hx.ne', mul_rpow hx.le hG.le] at h
  calc Gamma (x + s) = Gamma ((1 - s) * x + s * (x + 1)) := by ring_nf
    _ ≤ Gamma x ^ (1 - s) * (x ^ s * Gamma x ^ s) := h
    _ = x ^ s * (Gamma x ^ (1 - s) * Gamma x ^ s) := by ring
    _ = x ^ s * Gamma x := by rw [← rpow_add hG, sub_add_cancel, rpow_one]

/-- **The growth of `Γ` over a shift of at least `1 / 2`** [Ora, Lemma A.11]: for `x > 0` and
`s ≥ 1 / 2`, `Γ(x + s) ≤ (x + s - 1 / 2) ^ s * Γ(x)`. [Ora, Lemma A.11] is the case `x = T + 1 / 2`
and `s = (d - 1) / 2` for integers `T ≥ 1` and `d ≥ 2`:
`Γ(T + d / 2) ≤ (T + d / 2 - 1 / 2) ^ ((d - 1) / 2) * Γ(T + 1 / 2)`. -/
theorem Gamma_add_le_add_sub_half_rpow_mul_Gamma (hx : 0 < x) (hs : 1 / 2 ≤ s) :
    Gamma (x + s) ≤ (x + s - 1 / 2) ^ s * Gamma x := by
  set z := x + s - 1 / 2 with hz
  have hzx : z - x = s - 1 / 2 := by rw [hz]; ring
  have hz₀ : 0 < z := by linarith
  have hGz := Gamma_pos_of_pos hz₀
  have hGx := Gamma_pos_of_pos hx
  -- by log-convexity, the slope of `log Γ` on `[x, z]` is at most its slope `log z` on `[z, z + 1]`
  have hslope : log (Gamma z) ≤ log (Gamma x) + (s - 1 / 2) * log z := by
    rcases (show x ≤ z by linarith).eq_or_lt with h | h
    · rw [← h, show s - 1 / 2 = 0 by linarith, zero_mul, add_zero]
    have hm := convexOn_log_Gamma.slope_mono_adjacent (Set.mem_Ioi.2 hx)
      (Set.mem_Ioi.2 (by linarith : 0 < z + 1)) h (lt_add_one z)
    simp only [Function.comp_apply, add_sub_cancel_left, div_one, Gamma_add_one hz₀.ne',
      log_mul hz₀.ne' hGz.ne'] at hm
    rw [div_le_iff₀ (sub_pos.2 h), hzx] at hm
    linarith
  have hΓ : Gamma z ≤ z ^ (s - 1 / 2) * Gamma x := by
    rw [← log_le_log_iff hGz (by positivity), log_mul (by positivity) hGx.ne', log_rpow hz₀]
    linarith
  -- with the upper half of Wendel's inequality, `Γ(z + 1 / 2) ≤ z ^ (1 / 2) Γ(z)`
  calc Gamma (x + s) = Gamma (z + 1 / 2) := by rw [hz]; ring_nf
    _ ≤ z ^ (1 / 2 : ℝ) * Gamma z :=
      Gamma_add_le_rpow_mul_Gamma hz₀ (by norm_num) (by norm_num)
    _ ≤ z ^ (1 / 2 : ℝ) * (z ^ (s - 1 / 2) * Gamma x) := by gcongr
    _ = z ^ s * Gamma x := by rw [← mul_assoc, ← rpow_add hz₀, add_sub_cancel]

/-- For `x > 0` and `s ≥ 0`, `Γ(x + s) ≤ (x + s) ^ s * Γ(x)`. This holds for all shifts `s`, and is
weaker than Wendel's inequality for `s ≤ 1` and than [Ora, Lemma A.11] for `s ≥ 1 / 2`. -/
theorem Gamma_add_le_add_rpow_mul_Gamma (hx : 0 < x) (hs : 0 ≤ s) :
    Gamma (x + s) ≤ (x + s) ^ s * Gamma x := by
  have hG := Gamma_pos_of_pos hx
  rcases le_total s 1 with hs₁ | hs₁
  · refine (Gamma_add_le_rpow_mul_Gamma hx hs hs₁).trans ?_
    gcongr
    linarith
  · refine (Gamma_add_le_add_sub_half_rpow_mul_Gamma hx (by linarith)).trans ?_
    gcongr
    · linarith
    · linarith

end Wendel

/-- At the positive half-integers, `Γ(m / 2)` is at least `√π / 2`, its value at `3 / 2`. -/
theorem sqrt_pi_le_two_mul_Gamma_natCast_div_two {m : ℕ} (hm : m ≠ 0) :
    √π ≤ 2 * Gamma (m / 2) := by
  have hpi : √π ≤ 2 := by
    rw [sqrt_le_left (by norm_num)]
    linarith [pi_le_four]
  obtain rfl | rfl | rfl | hm4 : m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m := by lia
  · rw [Nat.cast_one, Gamma_one_half_eq]
    linarith [sqrt_nonneg π]
  · rwa [Nat.cast_ofNat, div_self two_ne_zero, Gamma_one, mul_one]
  · rw [show ((3 : ℕ) : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      Gamma_one_half_eq]
    linarith
  · have hm2 : (2 : ℝ) ≤ m / 2 := by
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      linarith
    have h := Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hm2) hm2
    rw [Gamma_two] at h
    linarith

section Batir

/-- The step of `mul_log_sub_add_le_log_Gamma_add_half`, from `y` to `y + 1`. -/
private lemma mul_log_sub_add_le_log_Gamma_add_half_succ {y : ℝ} (hy : 0 ≤ y)
    (h : y * log y - y + (1 + log 2) / 2 ≤ log (Gamma (y + 1 / 2))) :
    (y + 1) * log (y + 1) - (y + 1) + (1 + log 2) / 2 ≤ log (Gamma (y + 1 + 1 / 2)) := by
  have hy' : 0 < y + 1 / 2 := by linarith
  rw [show y + 1 + 1 / 2 = y + 1 / 2 + 1 by ring, Gamma_add_one hy'.ne',
    log_mul hy'.ne' (Gamma_pos_of_pos hy').ne']
  linarith [add_one_mul_log_sub_le_one hy]

/-- **Batir's lower bound on `Γ` at the half-integers** [Ora, Proposition A.10(c)]: for every
`k : ℕ`, with `y = (k + 1) / 2`, `y log y - y + (1 + log 2) / 2 ≤ log Γ(y + 1 / 2)`, that is,
`√(2e) (y / e) ^ y ≤ Γ(y + 1 / 2)`. [Batir08, Theorem 1.5] proves it for every real `y ≥ 1 / 2`;
these are the values `Γ(d / 2)` for the integers `d ≥ 2`. -/
theorem mul_log_sub_add_le_log_Gamma_add_half (k : ℕ) :
    ((k : ℝ) + 1) / 2 * log (((k : ℝ) + 1) / 2) - ((k : ℝ) + 1) / 2 + (1 + log 2) / 2 ≤
      log (Gamma (((k : ℝ) + 1) / 2 + 1 / 2)) := by
  -- induction from `y = 1 / 2` and `y = 1` by steps of `1`
  suffices h : ∀ k : ℕ, (((k : ℝ) + 1) / 2 * log (((k : ℝ) + 1) / 2) - ((k : ℝ) + 1) / 2 +
      (1 + log 2) / 2 ≤ log (Gamma (((k : ℝ) + 1) / 2 + 1 / 2))) ∧
      (((k : ℝ) + 2) / 2 * log (((k : ℝ) + 2) / 2) - ((k : ℝ) + 2) / 2 + (1 + log 2) / 2 ≤
      log (Gamma (((k : ℝ) + 2) / 2 + 1 / 2))) from (h k).1
  intro k
  induction k with
  | zero =>
    constructor
    · -- `y = 1 / 2`: both sides vanish
      have : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
      norm_num [this]
      linarith
    · -- `y = 1`: `Γ(3 / 2) = √π / 2`, and `8 < π e`
      have hΓ : Gamma (3 / 2) = √π / 2 := by
        rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
          Gamma_one_half_eq]
        ring
      have hlog : log (√π / 2) = log π / 2 - log 2 := by
        rw [log_div (by positivity) two_ne_zero, log_sqrt pi_pos.le]
      have h8 : log (2 ^ 3) ≤ log π + 1 := by
        rw [← log_exp 1, ← log_mul pi_pos.ne' (exp_pos 1).ne']
        refine log_le_log (by norm_num) ?_
        nlinarith [pi_gt_d2, exp_one_gt_d9]
      rw [log_pow, Nat.cast_ofNat] at h8
      norm_num [hΓ, hlog]
      linarith
  | succ k ih =>
    refine ⟨by simpa [add_assoc, one_add_one_eq_two] using ih.2, ?_⟩
    have h := mul_log_sub_add_le_log_Gamma_add_half_succ (by positivity) ih.1
    rw [show ((k : ℝ) + 1) / 2 + 1 = (((k + 1 : ℕ) : ℝ) + 2) / 2 by push_cast; ring] at h
    exact h

end Batir

section Convexity

/-- The telescoping bound `∑ m < k, 1 / (x + 1 / 2 + m) ^ 2 ≤ 1 / x - 1 / (x + k)`, from
`1 / (y + 1 / 2) ^ 2 ≤ 1 / y - 1 / (y + 1)`, which is `y (y + 1) ≤ (y + 1 / 2) ^ 2`. -/
private lemma sum_inv_add_half_sq_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ∑ m ∈ range k, ((x + 1 / 2 + m) ^ 2)⁻¹ ≤ x⁻¹ - (x + k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 0 < x + k := by positivity
    have hstep : ((x + 1 / 2 + k) ^ 2)⁻¹ ≤ (x + k)⁻¹ - (x + ((k + 1 : ℕ) : ℝ))⁻¹ := by
      have e : (x + k)⁻¹ - (x + ((k + 1 : ℕ) : ℝ))⁻¹ = ((x + k) * (x + k + 1))⁻¹ := by
        push_cast
        field_simp
        ring
      rw [e]
      exact inv_anti₀ (by positivity) (by nlinarith)
    rw [sum_range_succ]
    linarith

/-- The approximation `x log x - logGammaSeq (x + 1 / 2) N` of `x log x - log Γ(x + 1 / 2)` is
convex on `[0, ∞)`: its second derivative is `1 / x - ∑ m ≤ N, 1 / (x + 1 / 2 + m) ^ 2 ≥ 0`. -/
private lemma convexOn_mul_log_sub_logGammaSeq_add_half (N : ℕ) :
    ConvexOn ℝ (Set.Ici 0) fun x ↦ x * log x - BohrMollerup.logGammaSeq (x + 1 / 2) N := by
  have hpos {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : 0 < x + 1 / 2 + m := by positivity
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (f' := fun x ↦ log x + 1 - log N + ∑ m ∈ range (N + 1), (x + 1 / 2 + m)⁻¹)
    (f'' := fun x ↦ x⁻¹ - ∑ m ∈ range (N + 1), ((x + 1 / 2 + m) ^ 2)⁻¹) ?_ ?_ ?_ ?_
  · simp only [BohrMollerup.logGammaSeq]
    refine (continuous_mul_log.continuousOn.sub (ContinuousOn.sub (by fun_prop) ?_))
    exact continuousOn_finsetSum _ fun m _ ↦
      ContinuousOn.log (by fun_prop) fun x hx ↦ (hpos hx m).ne'
  · intro x hx
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    refine HasDerivAt.hasDerivWithinAt ?_
    simp only [BohrMollerup.logGammaSeq]
    have hsum : HasDerivAt (fun y : ℝ ↦ ∑ m ∈ range (N + 1), log (y + 1 / 2 + m))
        (∑ m ∈ range (N + 1), (x + 1 / 2 + m)⁻¹) x := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      simpa using (((hasDerivAt_id x).add_const (1 / 2 : ℝ)).add_const (m : ℝ)).log
        (hpos hx.le m).ne'
    have hlin : HasDerivAt (fun y : ℝ ↦ (y + 1 / 2) * log N + log (N.factorial : ℝ)) (log N) x := by
      simpa using (((hasDerivAt_id x).add_const (1 / 2 : ℝ)).mul_const (log N)).add_const
        (log (N.factorial : ℝ))
    convert (hasDerivAt_mul_log hx.ne').sub (hlin.sub hsum) using 1
    ring
  · intro x hx
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    refine HasDerivAt.hasDerivWithinAt ?_
    have hsum : HasDerivAt (fun y : ℝ ↦ ∑ m ∈ range (N + 1), (y + 1 / 2 + m)⁻¹)
        (∑ m ∈ range (N + 1), -((x + 1 / 2 + m) ^ 2)⁻¹) x := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      convert (((hasDerivAt_id x).add_const (1 / 2 : ℝ)).add_const (m : ℝ)).inv
        (hpos hx.le m).ne' using 1
      · rfl
      · simp only [id, neg_div, one_div]
    convert (((hasDerivAt_log hx.ne').add_const 1).sub_const (log N)).add hsum using 1
    rw [sum_neg_distrib, sub_eq_add_neg]
  · intro x hx
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    have h := sum_inv_add_half_sq_le hx (N + 1)
    have : 0 < (x + ((N + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith

/-- **The convexity of `x log x - log Γ(x + 1 / 2)`** on `[0, ∞)` [Ora, Lemma A.13], with
`0 log 0 = 0`. It is the pointwise limit of the convex functions
`x log x - logGammaSeq (x + 1 / 2) N` (Bohr–Mollerup). -/
theorem convexOn_mul_log_sub_log_Gamma_add_half :
    ConvexOn ℝ (Set.Ici 0) fun x ↦ x * log x - log (Gamma (x + 1 / 2)) := by
  have hlim (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) :
      Tendsto (fun N ↦ x * log x - BohrMollerup.logGammaSeq (x + 1 / 2) N) atTop
        (𝓝 (x * log x - log (Gamma (x + 1 / 2)))) :=
    (BohrMollerup.tendsto_log_gamma (by linarith [Set.mem_Ici.1 hx])).const_sub _
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  exact le_of_tendsto_of_tendsto' (hlim _ (convex_Ici 0 hx hy ha hb hab))
    (((hlim x hx).const_smul a).add ((hlim y hy).const_smul b))
    fun N ↦ (convexOn_mul_log_sub_logGammaSeq_add_half N).2 hx hy ha hb hab

/-- **The vertex lemma for two coordinates** [Ora, Lemma A.13]: for `a, b ≥ 0`,
`a log a + b log b - log Γ(a + 1 / 2) - log Γ(b + 1 / 2)` is at most its value
`(a + b) log (a + b) - log Γ(a + b + 1 / 2) - log Γ(1 / 2)` at the endpoint `(a + b, 0)` of the
segment of the pairs with sum `a + b`. Equivalently, with `0 ^ 0 = 1`,
`a ^ a b ^ b / (Γ(a + 1 / 2) Γ(b + 1 / 2)) ≤ (a + b) ^ (a + b) / (Γ(a + b + 1 / 2) √π)`. -/
theorem mul_log_add_mul_log_sub_log_Gamma_add_half_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * log a + b * log b - log (Gamma (a + 1 / 2)) - log (Gamma (b + 1 / 2)) ≤
      (a + b) * log (a + b) - log (Gamma (a + b + 1 / 2)) - log (Gamma (1 / 2)) := by
  have h := convexOn_mul_log_sub_log_Gamma_add_half.map_add_map_le_map_add_map
    (x := 0) (y := a + b) (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (add_nonneg ha hb)) ha
    (le_add_of_nonneg_right hb) (zero_add _).symm
  simp only [zero_add, zero_mul, zero_sub] at h
  linarith

/-- **The vertex lemma** [Ora, Lemma A.13]: for nonnegative `a i`, the sum
`∑ i ∈ s, (a i log (a i) - log Γ(a i + 1 / 2))` is at most its value when all the mass
`∑ i ∈ s, a i` sits on one index, `(∑ i ∈ s, a i) log (∑ i ∈ s, a i) - log Γ(∑ i ∈ s, a i + 1 / 2)
- (#s - 1) log Γ(1 / 2)`. Equivalently, with `0 ^ 0 = 1`, `∏ i ∈ s, a i ^ a i / Γ(a i + 1 / 2)` is
largest over `{a ≥ 0, ∑ i ∈ s, a i = T}` at the vertices of this scaled simplex. -/
theorem sum_mul_log_sub_log_Gamma_add_half_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i * log (a i) - log (Gamma (a i + 1 / 2))) ≤
      (∑ i ∈ s, a i) * log (∑ i ∈ s, a i) - log (Gamma (∑ i ∈ s, a i + 1 / 2)) -
        ((#s : ℝ) - 1) * log (Gamma (1 / 2)) := by
  have h := convexOn_mul_log_sub_log_Gamma_add_half.sum_map_le_map_sum_add_mul_map_zero s ha
  simp only [zero_add, zero_mul, zero_sub, mul_neg] at h
  linarith

/-- **The maximum likelihood of counts against the half-integer Gamma ratios**: for counts `N` on
`s` with sum `n`, `∏ i ∈ s, (N i / n) ^ N i ≤ √π / Γ(n + 1 / 2) * ∏ i ∈ s, Γ(N i + 1 / 2) / √π`.
This is the vertex lemma `Real.sum_mul_log_sub_log_Gamma_add_half_le` at integer points, in
multiplicative form. With `k = #s`, the right-hand side is
`√π Γ(n + k / 2) / (Γ(k / 2) Γ(n + 1 / 2))` times the moment `∫ ∏ i ∈ s, p i ^ N i` of the
Dirichlet law of parameters `1 / 2`. -/
theorem prod_div_pow_le_sqrt_pi_div_Gamma_mul_prod_Gamma_add_half_div {ι : Type*}
    (s : Finset ι) (N : ι → ℕ) :
    ∏ i ∈ s, ((N i : ℝ) / ∑ j ∈ s, N j) ^ N i ≤
      √π / Gamma (∑ i ∈ s, N i + 1 / 2) * ∏ i ∈ s, Gamma (N i + 1 / 2) / √π := by
  rw [Nat.cast_sum]
  set n : ℝ := ∑ j ∈ s, (N j : ℝ) with hn
  have hn₀ : 0 ≤ n := by positivity
  have hpi : 0 < √π := sqrt_pos.2 pi_pos
  have hG (x : ℝ) (hx : 0 ≤ x) : 0 < Gamma (x + 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hΓ : ∀ i ∈ s, 0 < Gamma (N i + 1 / 2) / √π := fun i _ ↦ div_pos (hG _ (by positivity)) hpi
  have hL : 0 < ∏ i ∈ s, ((N i : ℝ) / n) ^ N i := by
    simpa only [hn, Nat.cast_sum] using prod_natCast_div_sum_pow_pos s N
  have hR : 0 < √π / Gamma (n + 1 / 2) * ∏ i ∈ s, Gamma (N i + 1 / 2) / √π :=
    mul_pos (div_pos hpi (hG n hn₀)) (prod_pos hΓ)
  have hlogL : log (∏ i ∈ s, ((N i : ℝ) / n) ^ N i) = ∑ i ∈ s, N i * log (N i) - n * log n := by
    have h := log_prod_natCast_div_sum_pow_div s N one_ne_zero
    simp only [Nat.cast_one, div_one, Nat.cast_sum, ← hn, negMulLog, neg_mul,
      sum_neg_distrib] at h
    linarith
  have hlogR : log (√π / Gamma (n + 1 / 2) * ∏ i ∈ s, Gamma (N i + 1 / 2) / √π) =
      log √π - log (Gamma (n + 1 / 2)) + (∑ i ∈ s, log (Gamma (N i + 1 / 2)) - #s * log √π) := by
    rw [log_mul (div_pos hpi (hG n hn₀)).ne' (prod_pos hΓ).ne', log_div hpi.ne' (hG n hn₀).ne',
      log_prod fun i hi ↦ (hΓ i hi).ne',
      sum_congr rfl fun i _ ↦ log_div (hG _ (by positivity)).ne' hpi.ne']
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hvertex := sum_mul_log_sub_log_Gamma_add_half_le s (a := fun i ↦ (N i : ℝ))
    fun i _ ↦ by positivity
  simp only [← hn, Gamma_one_half_eq, sum_sub_distrib] at hvertex
  rw [← log_le_log_iff hL hR, hlogL, hlogR]
  linarith

/-- **Wendel's inequality from `t + 1 / 2` to `t + 1`**: for `t > -1 / 2`,
`√π Γ(t + 1) ≤ √(π (t + 1 / 2)) Γ(t + 1 / 2)`. -/
theorem sqrt_pi_mul_Gamma_add_one_le_sqrt_pi_mul {t : ℝ} (ht : -(1 / 2) < t) :
    √π * Gamma (t + 1) ≤ √(π * (t + 1 / 2)) * Gamma (t + 1 / 2) := by
  have hW := Gamma_add_le_rpow_mul_Gamma (show 0 < t + 1 / 2 by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [add_assoc, add_halves, ← sqrt_eq_rpow] at hW
  rw [sqrt_mul pi_pos.le, mul_assoc]
  gcongr

/-- **[Ora, Lemma A.12] for `d = 2`**: for `t ≥ 1`, `√π Γ(t + 1) ≤ e √t Γ(t + 1 / 2)`, that is,
`log (√π Γ(t + 1) / Γ(t + 1 / 2)) ≤ log t / 2 + 1`. -/
theorem sqrt_pi_mul_Gamma_add_one_le {t : ℝ} (ht : 1 ≤ t) :
    √π * Gamma (t + 1) ≤ exp 1 * √t * Gamma (t + 1 / 2) := by
  have ht' : 0 < t + 1 / 2 := by linarith
  refine (sqrt_pi_mul_Gamma_add_one_le_sqrt_pi_mul (by linarith)).trans
    (mul_le_mul_of_nonneg_right ?_ (Gamma_pos_of_pos ht').le)
  -- `π (t + 1 / 2) ≤ e ^ 2 t`, since `π < 3.15` and `e > 2.7`
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
  have he2 : (7 : ℝ) < exp 1 ^ 2 := by nlinarith
  rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right he2 (by linarith : (0 : ℝ) < t),
    mul_lt_mul_of_pos_right pi_lt_d2 ht']

/-- For an integer `n ≥ 1`, `√π Γ(n + 1) ≤ 2 √n Γ(n + 1 / 2)`, with equality for `n = 1`. -/
theorem sqrt_pi_mul_Gamma_natCast_add_one_le {n : ℕ} (hn : n ≠ 0) :
    √π * Gamma (n + 1) ≤ 2 * √n * Gamma (n + 1 / 2) := by
  rcases (Nat.one_le_iff_ne_zero.2 hn).eq_or_lt with rfl | hn2
  · -- both sides are `√π`
    rw [Nat.cast_one, one_add_one_eq_two, Gamma_two, add_comm (1 : ℝ),
      Gamma_add_one one_half_pos.ne', Gamma_one_half_eq]
    simp
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  refine (sqrt_pi_mul_Gamma_add_one_le_sqrt_pi_mul (by linarith)).trans
    (mul_le_mul_of_nonneg_right ?_ (Gamma_pos_of_pos (by positivity)).le)
  -- `π (n + 1 / 2) ≤ 4 n`, since `π < 3.15`
  rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [pi_lt_d2]

/-- **The logarithmic form of [Ora, Lemma A.12] for `d = 2`**: for `t ≥ 1`,
`log π / 2 + log Γ(t + 1) - log Γ(t + 1 / 2) ≤ log t / 2 + 1`, the logarithm of
`Real.sqrt_pi_mul_Gamma_add_one_le`. -/
theorem log_pi_div_two_add_log_Gamma_add_one_sub_log_Gamma_add_half_le {t : ℝ} (ht : 1 ≤ t) :
    log π / 2 + log (Gamma (t + 1)) - log (Gamma (t + 1 / 2)) ≤ log t / 2 + 1 := by
  have h₁ := Gamma_pos_of_pos (show 0 < t + 1 by linarith)
  have h₂ := Gamma_pos_of_pos (show 0 < t + 1 / 2 by linarith)
  have h := log_le_log (by positivity) (sqrt_pi_mul_Gamma_add_one_le ht)
  rw [log_mul (by positivity) h₁.ne', log_mul (by positivity) h₂.ne',
    log_mul (by positivity) (by positivity), log_exp, log_sqrt pi_pos.le,
    log_sqrt (by linarith)] at h
  linarith

/-- **[Ora, Lemma A.12]**: for `T ≥ 0` and an integer `d ≥ 2`,
`log (√π Γ(T + d / 2) / (Γ(d / 2) Γ(T + 1 / 2)))` is at most
`(d - 1) / 2 * log (T / ((d - 1) / 2) + 1) + d / 2 - 1 + log (π / 2) / 2`. [Ora] states it for
integers `T ≥ 1`. -/
theorem log_sqrt_pi_mul_Gamma_div_Gamma_mul_Gamma_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (hd : 2 ≤ d) :
    log (√π * Gamma (T + d / 2) / (Gamma (d / 2) * Gamma (T + 1 / 2))) ≤
      (d - 1) / 2 * log (T / ((d - 1) / 2) + 1) + d / 2 - 1 + log (π / 2) / 2 := by
  set m : ℝ := (d - 1) / 2 with hm
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm₀ : 0 < m := by linarith
  have hTm : 0 < T + m := by linarith
  have h₁ := Gamma_pos_of_pos (show 0 < T + d / 2 by positivity)
  have h₂ := Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < T + 1 / 2 by positivity)
  -- `Γ(T + d / 2) ≤ (T + m) ^ m Γ(T + 1 / 2)` [Ora, Lemma A.11]
  have hA := Gamma_add_le_add_sub_half_rpow_mul_Gamma (show 0 < T + 1 / 2 by positivity)
    (show 1 / 2 ≤ m by linarith)
  rw [show T + 1 / 2 + m - 1 / 2 = T + m by ring, show T + 1 / 2 + m = T + d / 2 by rw [hm]; ring]
    at hA
  have hA' : log (Gamma (T + d / 2)) ≤ m * log (T + m) + log (Gamma (T + 1 / 2)) := by
    rw [← log_rpow hTm, ← log_mul (rpow_pos_of_pos hTm _).ne' h₃.ne']
    exact log_le_log h₁ hA
  -- `√(2e) (m / e) ^ m ≤ Γ(d / 2)` (Batir)
  have hB := mul_log_sub_add_le_log_Gamma_add_half (d - 2)
  rw [show (((d - 2 : ℕ) : ℝ) + 1) / 2 = m by rw [hm, Nat.cast_sub hd]; push_cast; ring,
    show m + 1 / 2 = d / 2 by rw [hm]; ring] at hB
  have hL : log (√π * Gamma (T + d / 2) / (Gamma (d / 2) * Gamma (T + 1 / 2))) =
      log π / 2 + log (Gamma (T + d / 2)) - (log (Gamma (d / 2)) + log (Gamma (T + 1 / 2))) := by
    rw [log_div (by positivity) (mul_pos h₂ h₃).ne', log_mul (by positivity) h₁.ne',
      log_mul h₂.ne' h₃.ne', log_sqrt pi_pos.le]
  have hR : log (T / m + 1) = log (T + m) - log m := by
    rw [div_add_one hm₀.ne', log_div hTm.ne' hm₀.ne']
  rw [hL, hR, log_div pi_pos.ne' two_ne_zero]
  have : (d : ℝ) / 2 = m + 1 / 2 := by rw [hm]; ring
  linarith

end Convexity

end Real
