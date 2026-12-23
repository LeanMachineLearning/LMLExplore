/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The two-point inequality for powers between one and two

For `p ∈ [1, 2]` and real numbers `a` and `b`,

`(a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2`.

At `p = 2` this is the parallelogram identity. The constant `p - 1` is the best one: it is the
modulus of strong convexity of half the squared `ℓᵖ` norm, and the inequality is the scalar case of
the `2`-uniform convexity of `ℓᵖ` for `1 < p ≤ 2` [BCL94].

## Main statements

* `Real.two_mul_mul_le_one_add_rpow_sub_one_sub_rpow`: for `q ∈ [0, 1]` and `x ∈ [0, 1]`,
  `2 * q * x ≤ (1 + x) ^ q - (1 - x) ^ q`.
* `Real.two_add_mul_sq_le_rpow_add_rpow`: for `p ∈ [1, 2]` and `|x| ≤ 1`,
  `2 + p * (p - 1) * x ^ 2 ≤ (1 + x) ^ p + (1 - x) ^ p`.
* `Real.sq_add_mul_sq_rpow_le`: the two-point inequality, for `p ∈ [1, 2]`.

## References

* [BCL94] K. Ball, E. A. Carlen and E. H. Lieb, *Sharp uniform convexity and smoothness
  inequalities for trace norms*, Inventiones Mathematicae 115 (1994).
-/

public section

open Set

namespace Real

variable {p : ℝ}

/-- For `q ∈ [0, 1]` and `x ∈ [0, 1]`, `2 * q * x ≤ (1 + x) ^ q - (1 - x) ^ q`: up to the factor
`q + 1`, this is the derivative of the inequality `two_add_mul_sq_le_rpow_add_rpow` at `q + 1`. -/
theorem two_mul_mul_le_one_add_rpow_sub_one_sub_rpow {q x : ℝ} (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) : 2 * q * x ≤ (1 + x) ^ q - (1 - x) ^ q := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (1 + t) ^ q - (1 - t) ^ q - 2 * q * t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t ↦ q * (1 + t) ^ (q - 1) + q * (1 - t) ^ (q - 1) - 2 * q) ?_ ?_ ?_
    · have h₁ : Continuous fun t : ℝ ↦ (1 + t) ^ q := by fun_prop (disch := exact hq₀)
      have h₂ : Continuous fun t : ℝ ↦ (1 - t) ^ q := by fun_prop (disch := exact hq₀)
      exact (by fun_prop : Continuous _).continuousOn
    · intro t ht
      rw [interior_Icc, mem_Ioo] at ht
      have h₁ := ((hasDerivAt_id t).const_add 1).rpow_const (p := q)
        (Or.inl (by simp only [id]; linarith))
      have h₂ := ((hasDerivAt_id t).const_sub 1).rpow_const (p := q)
        (Or.inl (by simp only [id]; linarith))
      refine (((h₁.sub h₂).sub ((hasDerivAt_id t).const_mul (2 * q))).congr_deriv
        ?_).hasDerivWithinAt
      simp only [id]
      ring
    · intro t ht
      rw [interior_Icc, mem_Ioo] at ht
      -- the two powers have product `(1 - t ^ 2) ^ (q - 1) ≥ 1`, hence sum at least `2`
      have h₁ : 0 < (1 + t) ^ (q - 1) := rpow_pos_of_pos (by linarith) _
      have h₂ : 0 < (1 - t) ^ (q - 1) := rpow_pos_of_pos (by linarith) _
      have h_prod : 1 ≤ (1 + t) ^ (q - 1) * (1 - t) ^ (q - 1) := by
        rw [← mul_rpow (by linarith) (by linarith)]
        exact one_le_rpow_of_pos_of_le_one_of_nonpos (by nlinarith) (by nlinarith) (by linarith)
      have h_sum : 2 ≤ (1 + t) ^ (q - 1) + (1 - t) ^ (q - 1) := by
        nlinarith [sq_nonneg ((1 + t) ^ (q - 1) - (1 - t) ^ (q - 1))]
      nlinarith
  have h := hmono (left_mem_Icc.2 zero_le_one) hx hx.1
  simp only [add_zero, sub_zero, one_rpow, mul_zero, sub_self] at h
  linarith

/-- For `p ∈ [1, 2]` and `|x| ≤ 1`, `2 + p * (p - 1) * x ^ 2 ≤ (1 + x) ^ p + (1 - x) ^ p`: the even
function on the right is at least its Taylor polynomial of order two at `0`. -/
theorem two_add_mul_sq_le_rpow_add_rpow {x : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (hx : |x| ≤ 1) :
    2 + p * (p - 1) * x ^ 2 ≤ (1 + x) ^ p + (1 - x) ^ p := by
  wlog hx₀ : 0 ≤ x generalizing x
  · have h := this (x := -x) (by rwa [abs_neg]) (by linarith)
    rwa [neg_sq, sub_neg_eq_add, ← sub_eq_add_neg, add_comm ((1 - x) ^ p)] at h
  rw [abs_of_nonneg hx₀] at hx
  have hp₀ : 0 ≤ p := zero_le_one.trans hp₁
  have hmono : MonotoneOn (fun t : ℝ ↦ (1 + t) ^ p + (1 - t) ^ p - p * (p - 1) * t ^ 2)
      (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun t ↦ p * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1) - 2 * (p - 1) * t)) ?_ ?_ ?_
    · have h₁ : Continuous fun t : ℝ ↦ (1 + t) ^ p := by fun_prop (disch := exact hp₀)
      have h₂ : Continuous fun t : ℝ ↦ (1 - t) ^ p := by fun_prop (disch := exact hp₀)
      exact (by fun_prop : Continuous _).continuousOn
    · intro t _
      have h₁ := ((hasDerivAt_id t).const_add 1).rpow_const (p := p) (Or.inr hp₁)
      have h₂ := ((hasDerivAt_id t).const_sub 1).rpow_const (p := p) (Or.inr hp₁)
      refine (((h₁.add h₂).sub ((hasDerivAt_pow 2 t).const_mul (p * (p - 1)))).congr_deriv
        ?_).hasDerivWithinAt
      simp only [id]
      push_cast
      ring
    · intro t ht
      rw [interior_Icc] at ht
      exact mul_nonneg hp₀ (sub_nonneg.2 (two_mul_mul_le_one_add_rpow_sub_one_sub_rpow
        (sub_nonneg.2 hp₁) (by linarith) (Ioo_subset_Icc_self ht)))
  have h := hmono (left_mem_Icc.2 zero_le_one) ⟨hx₀, hx⟩ hx₀
  norm_num at h
  linarith

/-- The two-point inequality when `|b| ≤ a`. -/
private lemma sq_add_mul_sq_rpow_le_of_abs_le {a b : ℝ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (hab : |b| ≤ a) :
    (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp₁
  rcases ((abs_nonneg b).trans hab).eq_or_lt with rfl | ha
  · obtain rfl : b = 0 := abs_nonpos_iff.1 hab
    simp [zero_rpow hp₀.ne', zero_rpow (half_pos hp₀).ne']
  -- both sides are homogeneous of degree `p` and even in `b`: reduce to `a = 1`, `b = x ≥ 0`
  obtain ⟨x, hx⟩ : ∃ x, x = |b| / a := ⟨_, rfl⟩
  have hx₀ : 0 ≤ x := hx ▸ by positivity
  have hx₁ : x ≤ 1 := hx ▸ (div_le_one ha).2 hab
  have hb : |b| = a * x := by rw [hx]; field_simp
  have h_left : (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) = a ^ p * (1 + (p - 1) * x ^ 2) ^ (p / 2) := by
    have h_nonneg : 0 ≤ 1 + (p - 1) * x ^ 2 := by nlinarith [sq_nonneg x]
    rw [← sq_abs b, hb, show a ^ 2 + (p - 1) * (a * x) ^ 2 = a ^ 2 * (1 + (p - 1) * x ^ 2) by ring,
      mul_rpow (sq_nonneg a) h_nonneg, ← rpow_natCast_mul ha.le]
    congr 2
    push_cast
    ring
  have h_right : |a + b| ^ p + |a - b| ^ p = a ^ p * ((1 + x) ^ p + (1 - x) ^ p) := by
    have h : |a + b| ^ p + |a - b| ^ p = (a + |b|) ^ p + (a - |b|) ^ p := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hab
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      rcases abs_choice b with h | h <;> rw [h]
      rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
    rw [h, hb, show a + a * x = a * (1 + x) by ring, show a - a * x = a * (1 - x) by ring,
      mul_rpow ha.le (by linarith), mul_rpow ha.le (by linarith), mul_add]
  rw [h_left, h_right, mul_div_assoc]
  gcongr
  calc (1 + (p - 1) * x ^ 2) ^ (p / 2)
      ≤ 1 + p / 2 * ((p - 1) * x ^ 2) :=
        rpow_one_add_le_one_add_mul_self (by nlinarith [sq_nonneg x]) (by positivity)
          (by linarith)
    _ ≤ ((1 + x) ^ p + (1 - x) ^ p) / 2 := by
        linarith [two_add_mul_sq_le_rpow_add_rpow hp₁ hp₂ ((abs_of_nonneg hx₀).trans_le hx₁)]

/-- **The two-point inequality** [BCL94]: for `p ∈ [1, 2]` and real numbers `a` and `b`,
`(a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2`. -/
theorem sq_add_mul_sq_rpow_le (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) (a b : ℝ) :
    (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) ≤ (|a + b| ^ p + |a - b| ^ p) / 2 := by
  wlog ha : 0 ≤ a generalizing a b
  · have h := this (-a) (-b) (by linarith)
    rwa [neg_sq, neg_sq, ← neg_add, abs_neg, neg_sub_neg, abs_sub_comm] at h
  rcases le_total |b| a with hab | hab
  · exact sq_add_mul_sq_rpow_le_of_abs_le hp₁ hp₂ hab
  -- exchanging `a` and `|b|` increases the left-hand side, since `p - 1 ≤ 1`
  · have h_sq : a ^ 2 ≤ b ^ 2 := by simpa [abs_of_nonneg ha] using sq_le_sq' (by linarith) hab
    have h := sq_add_mul_sq_rpow_le_of_abs_le (a := |b|) (b := a) hp₁ hp₂
      (by rwa [abs_of_nonneg ha])
    have h_eq : |(|b| + a)| ^ p + |(|b| - a)| ^ p = |a + b| ^ p + |a - b| ^ p := by
      rcases abs_choice b with hb | hb <;> rw [hb]
      · rw [add_comm b a, abs_sub_comm b a]
      · rw [neg_add_eq_sub, ← neg_add', abs_neg, add_comm b a, add_comm]
    rw [h_eq, sq_abs] at h
    refine (rpow_le_rpow ?_ ?_ (by linarith)).trans h
    · nlinarith [sq_nonneg a, sq_nonneg b]
    · nlinarith

end Real
