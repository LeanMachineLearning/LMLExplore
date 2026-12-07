/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv

/-!
# Inverses of extended nonnegative reals

## Main statements

* `ENNReal.exists_nnreal_lt_one_lt_mul_of_inv_lt`: if `D⁻¹ < c` for `D : ℝ≥0∞` and `c : ℝ≥0`,
  then some `κ : ℝ≥0` satisfies `κ < D` and `1 < κ * c`.
* `ENNReal.div_le_inv_mul_of_le_inv`: if `H ≤ a⁻¹`, then `a / b ≤ (H * b)⁻¹`.
* `ENNReal.le_of_forall_natCast_mul_le_add_mul`: if `m * a ≤ (m + K) * b` for every positive
  integer `m`, then `a ≤ b`.
* `ENNReal.two_le_add_inv`, `ENNReal.add_inv_eq_two_iff`: `2 ≤ x + x⁻¹`, with equality exactly at
  `x = 1`.
* `ENNReal.mul_add_tsub_mul_div_tsub_eq_one`: for `a < 1` and `m ≤ 1`,
  `a * m + (1 - a) * ((1 - a * m) / (1 - a)) = 1`.
* `ENNReal.one_le_div`: for `b ∉ {0, ∞}`, `1 ≤ a / b` exactly when `b ≤ a`.
* `ENNReal.div_mul_add_one_add_div_add_one`: `a / (x * (x + 1)) + a / (x + 1) = a / x`.
* `ENNReal.div_div_le`: `a / (a / b) ≤ b`, with equality when `a` is positive and finite.
* `ENNReal.div_le_comm`, `ENNReal.div_le_div_iff_left`: for `a ∉ {0, ∞}`, `a / b ≤ c` exactly
  when `a / c ≤ b`, and `a / b ≤ a / c` exactly when `c ≤ b`, with no condition on `b` and `c`:
  the analogues in `ℝ≥0∞` of `div_le_comm₀` and `div_le_div_iff_of_pos_left`.
* `ENNReal.one_le_midpoint_div_mul_midpoint_div`,
  `ENNReal.midpoint_div_mul_midpoint_div_eq_one_iff`: the inequality of arithmetic and geometric
  means for two positive finite numbers `x` and `y`, as `1 ≤ (z / x) * (z / y)` for their midpoint
  `z = 2⁻¹ * x + 2⁻¹ * y`, with equality exactly when `x = y`. These two lemmas and their private
  helper are adapted from `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/LogOptimal.lean`
  in the paper project `RemyDegenne/Larsson2025Numeraire` at commit
  `77e709e01f193a2587166f5dfb93ba20dc67b12d`.
* `ENNReal.exists_antitone_eq_iUnion_Ici`: a nonempty upper set of `ℝ≥0∞` is the union of the
  intervals `Ici (u n)` for an antitone sequence `u`, constant when the set is an interval
  `Ici a`, and `a + (n + 1)⁻¹` when it is an interval `Ioi a`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- If `D⁻¹ < c` for `D : ℝ≥0∞` and `c : ℝ≥0`, then some `κ : ℝ≥0` lies strictly below `D` and
satisfies `1 < κ * c`. -/
lemma exists_nnreal_lt_one_lt_mul_of_inv_lt {D : ℝ≥0∞} {c : ℝ≥0} (hc : D⁻¹ < c) :
    ∃ κ : ℝ≥0, (κ : ℝ≥0∞) < D ∧ 1 < κ * c := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact not_lt_zero (ENNReal.coe_zero ▸ hc)
  rw [ENNReal.inv_lt_iff_inv_lt, ← ENNReal.coe_inv hc0] at hc
  obtain ⟨κ, hcκ, hκ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  refine ⟨κ, hκ, ?_⟩
  rw [← inv_mul_cancel₀ hc0]
  exact mul_lt_mul_of_pos_right (ENNReal.coe_lt_coe.1 hcκ) (pos_iff_ne_zero.2 hc0)

/-- If `H ≤ a⁻¹`, then `a / b ≤ (H * b)⁻¹` for every `b`. -/
lemma div_le_inv_mul_of_le_inv {a b H : ℝ≥0∞} (hH : H ≤ a⁻¹) : a / b ≤ (H * b)⁻¹ := by
  rw [ENNReal.le_inv_iff_mul_le] at hH ⊢
  calc a / b * (H * b) = H * a * (b⁻¹ * b) := by rw [div_eq_mul_inv]; ring
    _ ≤ 1 * 1 := mul_le_mul' hH (ENNReal.inv_mul_le_one b)
    _ = 1 := one_mul 1

/-- If `m * a ≤ (m + K) * b` for every positive integer `m`, then `a ≤ b`: the ratio
`(m + K) / m` tends to `1`. -/
lemma le_of_forall_natCast_mul_le_add_mul {a b : ℝ≥0∞} (K : ℕ)
    (h : ∀ m : ℕ, 0 < m → (m : ℝ≥0∞) * a ≤ (m + K) * b) : a ≤ b := by
  rcases eq_or_ne b ⊤ with hb | hb
  · rw [hb]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) hb) (ENNReal.coe_ne_zero.2 hε.ne'))
  have hm' : (K : ℝ≥0∞) * b ≤ (m + 1 : ℕ) * ε := by
    rw [ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 hε.ne')) (Or.inl ENNReal.coe_ne_top)]
      at hm
    exact hm.le.trans (mul_le_mul_left (by exact_mod_cast Nat.le_succ m) _)
  have hm0 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  refine (ENNReal.mul_le_mul_iff_right hm0 (ENNReal.natCast_ne_top _)).1 ?_
  calc ((m + 1 : ℕ) : ℝ≥0∞) * a ≤ ((m + 1 : ℕ) + K) * b := h (m + 1) m.succ_pos
  _ = (m + 1 : ℕ) * b + K * b := add_mul _ _ _
  _ ≤ (m + 1 : ℕ) * b + (m + 1 : ℕ) * ε := by gcongr
  _ = (m + 1 : ℕ) * (b + ε) := (mul_add _ _ _).symm

/-- In `ℝ`, `x + x⁻¹ - 2 = (x - 1) ^ 2 / x`, for `x ≠ 0, ∞`. -/
private lemma toReal_add_inv_sub_two {x : ℝ≥0∞} (h0 : x ≠ 0) (htop : x ≠ ∞) :
    (x + x⁻¹).toReal - 2 = (x.toReal - 1) ^ 2 / x.toReal := by
  have hx : 0 < x.toReal := ENNReal.toReal_pos h0 htop
  rw [ENNReal.toReal_add htop (ENNReal.inv_ne_top.mpr h0), ENNReal.toReal_inv]
  field_simp
  ring

/-- `2 ≤ x + x⁻¹` for every `x : ℝ≥0∞`. -/
lemma two_le_add_inv (x : ℝ≥0∞) : 2 ≤ x + x⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rcases eq_or_ne x ∞ with rfl | htop
  · simp
  rw [← ENNReal.toReal_le_toReal (by simp) (by simp [htop, h0]), ENNReal.toReal_ofNat,
    ← sub_nonneg, toReal_add_inv_sub_two h0 htop]
  positivity

/-- `x + x⁻¹ = 2` exactly when `x = 1`, for `x : ℝ≥0∞`. -/
lemma add_inv_eq_two_iff {x : ℝ≥0∞} : x + x⁻¹ = 2 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_one, one_add_one_eq_two]⟩
  have h0 : x ≠ 0 := by rintro rfl; simp at h
  have htop : x ≠ ∞ := by rintro rfl; simp at h
  -- in `ℝ`, `(x - 1) ^ 2 / x = 0`
  have h' := toReal_add_inv_sub_two h0 htop
  rw [h, ENNReal.toReal_ofNat, sub_self] at h'
  have hx : x.toReal = 1 := by
    simpa [(ENNReal.toReal_pos h0 htop).ne', sub_eq_zero] using h'.symm
  exact (ENNReal.toReal_eq_one_iff x).mp hx

/-- For `a < 1` and `m ≤ 1`, the average with weights `a` and `1 - a` of `m` and
`(1 - a * m) / (1 - a)` is `1`: mixing a law of mean `m` with weight `a` and the Dirac mass at
`(1 - a * m) / (1 - a)` gives a law of mean `1`. -/
lemma mul_add_tsub_mul_div_tsub_eq_one {a m : ℝ≥0∞} (ha : a < 1) (hm : m ≤ 1) :
    a * m + (1 - a) * ((1 - a * m) / (1 - a)) = 1 := by
  rw [ENNReal.mul_div_cancel (tsub_pos_of_lt ha).ne' (ENNReal.sub_ne_top ENNReal.one_ne_top),
    add_tsub_cancel_of_le (mul_le_one' ha.le hm)]

/-- For `b ∉ {0, ∞}`, `1 ≤ a / b` exactly when `b ≤ a`. -/
protected lemma one_le_div {a b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb : b ≠ ∞) : 1 ≤ a / b ↔ b ≤ a := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl hb₀) (Or.inl hb), one_mul]

/-- The quotients of `a` by `x` and by `x + 1` differ by `a / (x * (x + 1))`. -/
lemma div_mul_add_one_add_div_add_one (a x : ℝ≥0∞) :
    a / (x * (x + 1)) + a / (x + 1) = a / x := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · rcases eq_or_ne a 0 with rfl | ha <;> simp [ENNReal.div_zero, *]
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  rw [← ENNReal.mul_div_mul_left a (x + 1) hx₀ hx, ENNReal.div_add_div_same,
    ← ENNReal.mul_div_mul_left a x (c := x + 1) (by positivity) (by finiteness)]
  congr 1 <;> ring

/-- Dividing `a` by `a / b` gives at most `b`: exactly `b` when `a` is positive and finite, and
`0` or `b` otherwise. -/
lemma div_div_le (a b : ℝ≥0∞) : a / (a / b) ≤ b := by
  rcases eq_or_ne a 0 with rfl | ha₀
  · simp
  rcases eq_or_ne a ∞ with rfl | ha
  · rcases eq_or_ne b ∞ with rfl | hb <;> simp [ENNReal.top_div_of_ne_top, *]
  rw [ENNReal.div_div_cancel ha₀ ha]

/-- For `a ∉ {0, ∞}`, `a / b ≤ c` exactly when `a / c ≤ b`. -/
lemma div_le_comm {a b c : ℝ≥0∞} (ha₀ : a ≠ 0) (ha : a ≠ ∞) : a / b ≤ c ↔ a / c ≤ b := by
  rw [← ENNReal.inv_le_inv, ENNReal.inv_div (Or.inr ha) (Or.inr ha₀),
    ENNReal.le_div_iff_mul_le (Or.inl ha₀) (Or.inl ha), div_eq_mul_inv, mul_comm]

/-- For `a ∉ {0, ∞}`, `a / b ≤ a / c` exactly when `c ≤ b`. -/
lemma div_le_div_iff_left {a b c : ℝ≥0∞} (ha₀ : a ≠ 0) (ha : a ≠ ∞) : a / b ≤ a / c ↔ c ≤ b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_le_mul_iff_right ha₀ ha, ENNReal.inv_le_inv]

section Midpoint

variable {x y : ℝ≥0∞}

/-- The midpoint `z = 2⁻¹ * x + 2⁻¹ * y` of two positive finite numbers satisfies
`1 ≤ (z / x) * (z / y)`, with equality only when `x = y`. -/
private lemma one_le_midpoint_div_mul_midpoint_div_and (hx0 : x ≠ 0) (hx : x ≠ ∞) (hy0 : y ≠ 0)
    (hy : y ≠ ∞) :
    1 ≤ (2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) ∧
      ((2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) = 1 → x = y) := by
  have hxr : 0 < x.toReal := ENNReal.toReal_pos hx0 hx
  have hyr : 0 < y.toReal := ENNReal.toReal_pos hy0 hy
  have hz : 2⁻¹ * x + 2⁻¹ * y ≠ ∞ := by finiteness
  have hprod : (2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top hz hx0) (ENNReal.div_ne_top hz hy0)
  -- the real form of the product is `((x + y) / 2) ^ 2 / (x * y)`
  have h_real : ((2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y)).toReal =
      ((x.toReal + y.toReal) / 2) ^ 2 / (x.toReal * y.toReal) := by
    simp [ENNReal.toReal_div, ENNReal.toReal_add (by finiteness : 2⁻¹ * x ≠ ∞)
      (by finiteness : 2⁻¹ * y ≠ ∞)]
    field_simp
  constructor
  · rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top hprod, h_real, ENNReal.toReal_one,
      one_le_div (by positivity)]
    nlinarith [sq_nonneg (x.toReal - y.toReal)]
  · intro h
    have h1 := congrArg ENNReal.toReal h
    rw [h_real, ENNReal.toReal_one, div_eq_one_iff_eq (by positivity)] at h1
    exact (ENNReal.toReal_eq_toReal_iff' hx hy).1 (by nlinarith [sq_nonneg (x.toReal - y.toReal)])

/-- **The inequality of arithmetic and geometric means** for two positive finite numbers `x` and
`y`, with their midpoint `z = 2⁻¹ * x + 2⁻¹ * y`: `1 ≤ (z / x) * (z / y)`. -/
lemma one_le_midpoint_div_mul_midpoint_div (hx0 : x ≠ 0) (hx : x ≠ ∞) (hy0 : y ≠ 0)
    (hy : y ≠ ∞) :
    1 ≤ (2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) :=
  (one_le_midpoint_div_mul_midpoint_div_and hx0 hx hy0 hy).1

/-- **The equality case of the inequality of arithmetic and geometric means**: for two positive
finite numbers `x` and `y`, with their midpoint `z = 2⁻¹ * x + 2⁻¹ * y`,
`(z / x) * (z / y) = 1` exactly when `x = y`. -/
lemma midpoint_div_mul_midpoint_div_eq_one_iff (hx0 : x ≠ 0) (hx : x ≠ ∞) (hy0 : y ≠ 0)
    (hy : y ≠ ∞) :
    (2⁻¹ * x + 2⁻¹ * y) / x * ((2⁻¹ * x + 2⁻¹ * y) / y) = 1 ↔ x = y := by
  refine ⟨(one_le_midpoint_div_mul_midpoint_div_and hx0 hx hy0 hy).2, ?_⟩
  rintro rfl
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul, ENNReal.div_self hx0 hx, mul_one]

end Midpoint

/-- A nonempty upper set of `ℝ≥0∞` is the union of the intervals `Ici (u n)` for an antitone
sequence `u`. -/
lemma exists_antitone_eq_iUnion_Ici {U : Set ℝ≥0∞} (hU : IsUpperSet U) (hne : U.Nonempty) :
    ∃ u : ℕ → ℝ≥0∞, Antitone u ∧ U = ⋃ n, Set.Ici (u n) := by
  by_cases h : sInf U ∈ U
  · refine ⟨fun _ ↦ sInf U, antitone_const, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_iUnion, Set.mem_Ici, exists_const]
    exact ⟨fun hx ↦ sInf_le hx, fun hx ↦ hU hx h⟩
  -- Otherwise `U = Ioi a`, with `a = sInf U < ∞`, and `u n = a + 1 / (n + 1)`.
  set a := sInf U with ha_def
  have hlt : ∀ x ∈ U, a < x := fun x hx ↦ (sInf_le hx).lt_of_ne fun hax ↦ h (by rwa [ha_def, hax])
  obtain ⟨x₀, hx₀⟩ := hne
  have ha : a ≠ ∞ := (hlt x₀ hx₀).ne_top
  refine ⟨fun n ↦ a + ((n : ℝ≥0∞) + 1)⁻¹, fun m n hmn ↦ ?_, Set.ext fun x ↦ ?_⟩
  · dsimp only
    gcongr
  simp only [Set.mem_iUnion, Set.mem_Ici]
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt (hlt x hx)).ne'
    exact ⟨n, (add_le_add_right (ENNReal.inv_le_inv.2 le_self_add) a).trans
      (lt_tsub_iff_left.1 hn).le⟩
  · obtain ⟨y, hy, hya⟩ := sInf_lt_iff.1 (ENNReal.lt_add_right ha (by simp) :
      a < a + ((n : ℝ≥0∞) + 1)⁻¹)
    exact hU (hya.le.trans hn) hy

end ENNReal
