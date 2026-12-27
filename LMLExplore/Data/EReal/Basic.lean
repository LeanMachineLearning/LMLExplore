/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Data.EReal.Inv
public import Mathlib.Basic.ENNReal.BigOperators
import LMLExplore.Data.EReal.BigOperators

/-!
# Comparing reals with extended nonnegative reals in `EReal`, and order-connected images

Real numbers and values in `ℝ≥0∞` are compared in `EReal`: the bounds of a large deviation
principle compare real exponents `r` with values of a rate function in `ℝ≥0∞`, and a bound on the
time to reach a level compares real rates with an extended real rate. This file collects five
such comparisons.

* A real `r` below a finite sum `∑ a ∈ s, f a` of values in `ℝ≥0∞` splits into reals `g a` below
  each `f a` with `r < ∑ a ∈ s, g a`, and symmetrically above, where the `f a` may be extended reals
  that do not include both `⊥` and `⊤`. This divides an exponent of a product of measures between
  its factors.
* A real `r` is below `w * c`, for `w > 0` and `c : ℝ≥0∞`, if and only if `r / w` is below `c`,
  and similarly above. This rescales an exponent when the speed of a principle changes.
* The inverse `L.toENNReal⁻¹` of an extended real `L` is the infimum of the inverses `c⁻¹` of the
  reals `0 < c < L`, and the supremum of the inverses of the reals `c > 0` above `L`. A bound
  `1 / c` on a time to reach a level, from above for every rate `c` below `L` or from below for
  every rate `c` above `L`, gives the bound `1 / L`.
* A bound `c < 1 / x` in `ℝ≥0∞`, for a real `c` and `x : ℝ≥0∞`, gives `c x < 1` in `EReal`. This
  turns a bound on the inverse of a rate into a bound on the rate.
* A value `t : ℝ≥0∞` is below the positive part of an extended real `x` if and only if it is below
  `x`. The superlevel sets of a function with extended real values are thus those of its positive
  part, at nonnegative levels.

The minimum of an extended real and of a real, a truncation, is a real unless the first is `⊥`. The
image in `EReal` of an order-connected set of reals, such as a convex set of parameters, is
order-connected.

## Main statements

* `EReal.exists_forall_lt_and_lt_sum`: if `r < ∑ a ∈ s, f a`, there are reals `g a < f a` with
  `r < ∑ a ∈ s, g a`.
* `EReal.exists_forall_gt_and_sum_lt`: if `∑ a ∈ s, f a < b`, for extended reals `f a` that do not
  include both `⊥` and `⊤`, there are reals `g a > f a` with `∑ a ∈ s, g a < b`.
* `EReal.coe_ennreal_ofReal_mul_coe`: `ofReal w * c = w * c` in `EReal`, for `w ≥ 0` and `c : ℝ≥0`.
* `EReal.coe_ennreal_ofReal_mul`: `ofReal w * c = w * c` in `EReal`, for `w ≥ 0` and `c : ℝ≥0∞`.
* `EReal.coe_lt_coe_ennreal_ofReal_mul_iff`: `r < w * c ↔ r / w < c` for `w > 0`.
* `EReal.coe_ennreal_ofReal_mul_lt_coe_iff`: `w * c < r ↔ c < r / w` for `w > 0`.
* `EReal.le_inv_toENNReal_iff`: `x ≤ L.toENNReal⁻¹` if and only if `x ≤ c⁻¹` for every real
  `0 < c < L`.
* `EReal.inv_toENNReal_le_iff`: `L.toENNReal⁻¹ ≤ x` if and only if `c⁻¹ ≤ x` for every real `c > 0`
  above `L`.
* `EReal.coe_mul_coe_ennreal_lt_one_of_ofReal_lt_inv`: if `ENNReal.ofReal c < x⁻¹` for a real `c`
  and `x : ℝ≥0∞`, then `c x < 1` in `EReal`.
* `EReal.lt_toENNReal_iff`: `t < x.toENNReal` if and only if `t < x` in `EReal`, for `t : ℝ≥0∞`.
* `EReal.coe_toReal_min_coe`: the minimum of an extended real `x ≠ ⊥` and of a real is a real.
* `EReal.ordConnected_image_coe`: the image in `EReal` of an order-connected set of reals is
  order-connected.
-/

public section

open Finset

open scoped ENNReal NNReal

namespace EReal

variable {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} {r : ℝ}

/-- A real `r` below a finite sum of reals `x a` stays below the sum when every term is lowered by
a common margin `δ > 0`. -/
private lemma exists_pos_lt_sum_sub {x : ι → ℝ} (h : r < ∑ a ∈ s, x a) :
    ∃ δ > 0, r < ∑ a ∈ s, (x a - δ) := by
  set δ := (∑ a ∈ s, x a - r) / (#s + 1) with hδ_def
  have hδ' : (#s + 1 : ℝ) * δ = ∑ a ∈ s, x a - r := by
    rw [hδ_def, mul_div_cancel₀ _ (by positivity)]
  have hδ : 0 < δ := _root_.div_pos (by linarith) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  rw [sum_sub_distrib, sum_const, _root_.nsmul_eq_mul]
  linarith

/-- **Splitting a real below a sum.** If a real `r` is below the sum `∑ a ∈ s, f a` of values in
`ℝ≥0∞`, then there are reals `g a`, each below `f a`, whose sum is still above `r`. -/
lemma exists_forall_lt_and_lt_sum (h : (r : EReal) < ((∑ a ∈ s, f a : ℝ≥0∞) : EReal)) :
    ∃ g : ι → ℝ, (∀ a ∈ s, (g a : EReal) < f a) ∧ r < ∑ a ∈ s, g a := by
  classical
  by_cases htop : ∑ a ∈ s, f a = ∞
  · -- One term is infinite: it takes a large real, the others take `-1`.
    obtain ⟨a₀, ha₀, hfa₀⟩ := ENNReal.sum_eq_top.1 htop
    refine ⟨fun a ↦ -1 + if a = a₀ then r + #s + 1 else 0, fun a _ ↦ ?_, ?_⟩
    · by_cases ha : a = a₀
      · rw [ha, hfa₀, coe_ennreal_top]
        exact coe_lt_top _
      · simp only [ha, ite_false, add_zero]
        exact (EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < 0)).trans_le (coe_ennreal_nonneg _)
    · simp only [sum_add_distrib, sum_const, sum_ite_eq', ha₀, ite_true, _root_.nsmul_eq_mul,
        mul_neg, mul_one]
      linarith
  · -- All terms are finite: each takes its value minus a common margin.
    have hf : ∀ a ∈ s, f a ≠ ∞ := fun a ha h' ↦ htop (ENNReal.sum_eq_top.2 ⟨a, ha, h'⟩)
    rw [← coe_ennreal_toReal htop, EReal.coe_lt_coe_iff, ENNReal.toReal_sum hf] at h
    obtain ⟨δ, hδ, hδr⟩ := exists_pos_lt_sum_sub h
    refine ⟨fun a ↦ (f a).toReal - δ, fun a ha ↦ ?_, mod_cast hδr⟩
    rw [← coe_ennreal_toReal (hf a ha), EReal.coe_lt_coe_iff]
    linarith

/-- **Splitting a value above a sum.** If a sum `∑ a ∈ s, f a` of extended reals, which do not
include both `⊥` and `⊤`, is below `b`, then there are reals `g a`, each above `f a`, whose sum is
still below `b`. -/
lemma exists_forall_gt_and_sum_lt {f : ι → EReal} {b : EReal}
    (h : (∀ a ∈ s, f a ≠ ⊥) ∨ ∀ a ∈ s, f a ≠ ⊤) (hb : ∑ a ∈ s, f a < b) :
    ∃ g : ι → ℝ, (∀ a ∈ s, f a < g a) ∧ ((∑ a ∈ s, g a : ℝ) : EReal) < b := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨0, by simpa using hb⟩
  | insert j s hj ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [sum_insert hj] at hb
    -- Lower `b` to a sum `x + y` with `x` above `f j` and `y` above the other terms.
    have h_bot : f j ≠ ⊥ ∨ ∑ a ∈ s, f a ≠ ⊤ :=
      h.imp (·.1) fun h ↦ sum_induction _ (· ≠ ⊤) (fun _ _ ↦ add_ne_top) zero_ne_top h.2
    have h_top : f j ≠ ⊤ ∨ ∑ a ∈ s, f a ≠ ⊥ := h.symm.imp (·.1) fun h ↦ sum_ne_bot.2 h.2
    obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x > f j, ∃ y > ∑ a ∈ s, f a, x + y < b := by
      by_contra! H
      exact hb.not_ge (le_add_of_forall_gt h_bot h_top H)
    obtain ⟨g, hg, hgy⟩ := ih (h.imp (·.2) (·.2)) hy
    obtain ⟨r, hr, hrx⟩ := lt_iff_exists_real_btwn.1 hx
    have hne (a : ι) (ha : a ∈ s) : a ≠ j := fun haj ↦ hj (haj ▸ ha)
    refine ⟨Function.update g j r, ?_, ?_⟩
    · simp only [Finset.forall_mem_insert, Function.update_self]
      exact ⟨hr, fun a ha ↦ by simpa [hne a ha] using hg a ha⟩
    · rw [sum_insert hj, Function.update_self, sum_update_of_notMem hj, coe_add]
      exact (add_le_add hrx.le hgy.le).trans_lt hxy

/-- For `w ≥ 0` and `c : ℝ≥0`, the product `w * c` in `ℝ≥0∞`, cast to `EReal`, is the real
`w * c`. -/
lemma coe_ennreal_ofReal_mul_coe {w : ℝ} (hw : 0 ≤ w) (c : ℝ≥0) :
    ((ENNReal.ofReal w * c : ℝ≥0∞) : EReal) = ((w * c : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hw, coe_ennreal_ofReal,
    max_eq_left (by positivity)]

/-- For `w ≥ 0` and `c : ℝ≥0∞`, the product `ofReal w * c` in `ℝ≥0∞`, cast to `EReal`, is the
product `w * c` in `EReal`. -/
lemma coe_ennreal_ofReal_mul {w : ℝ} (hw : 0 ≤ w) (c : ℝ≥0∞) :
    ((ENNReal.ofReal w * c : ℝ≥0∞) : EReal) = (w : EReal) * c := by
  rw [coe_ennreal_mul, coe_ennreal_ofReal, max_eq_left hw]

/-- For `w > 0`, a real `r` is below `w * c`, for `c : ℝ≥0∞`, if and only if `r / w` is below
`c`. -/
lemma coe_lt_coe_ennreal_ofReal_mul_iff {w : ℝ} (hw : 0 < w) {c : ℝ≥0∞} :
    (r : EReal) < ((ENNReal.ofReal w * c : ℝ≥0∞) : EReal) ↔ ((r / w : ℝ) : EReal) < c := by
  induction c using ENNReal.recTopCoe with
  | top => simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 hw).ne']
  | coe c =>
    rw [coe_ennreal_ofReal_mul_coe hw.le, coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff,
      EReal.coe_lt_coe_iff, div_lt_iff₀' hw]

/-- For `w > 0`, `w * c`, for `c : ℝ≥0∞`, is below a real `r` if and only if `c` is below
`r / w`. -/
lemma coe_ennreal_ofReal_mul_lt_coe_iff {w : ℝ} (hw : 0 < w) {c : ℝ≥0∞} :
    ((ENNReal.ofReal w * c : ℝ≥0∞) : EReal) < r ↔ (c : EReal) < ((r / w : ℝ) : EReal) := by
  induction c using ENNReal.recTopCoe with
  | top => simp [ENNReal.mul_top (ENNReal.ofReal_pos.2 hw).ne']
  | coe c =>
    rw [coe_ennreal_ofReal_mul_coe hw.le, coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff,
      EReal.coe_lt_coe_iff, lt_div_iff₀' hw]

/-- An element `x` of `ℝ≥0∞` is at most the inverse of `L.toENNReal`, for an extended real `L`, if
and only if it is at most `c⁻¹` for every real `c` with `0 < c < L`. For `L ≤ 0` both sides hold
for every `x`, and for `L = ⊤` they say that `x = 0`. -/
lemma le_inv_toENNReal_iff {x : ℝ≥0∞} {L : EReal} :
    x ≤ L.toENNReal⁻¹ ↔ ∀ c : ℝ, 0 < c → (c : EReal) < L → x ≤ ENNReal.ofReal c⁻¹ := by
  refine ⟨fun h c hc hcL ↦ h.trans ?_, fun h ↦ ?_⟩
  · rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.inv_le_inv]
    simpa using (toENNReal_lt_toENNReal (by exact_mod_cast hc.le) hcL).le
  by_contra hx
  push Not at hx
  -- a real `c` with `x⁻¹ < c < L.toENNReal` contradicts the bound `x ≤ c⁻¹`
  obtain ⟨c, -, hxc, hcL⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.inv_lt_iff_inv_lt.1 hx)
  have hc : 0 < c := ENNReal.ofReal_pos.1 (zero_le.trans_lt hxc)
  have hL : 0 ≤ L := by
    by_contra hL
    rw [toENNReal_of_nonpos (not_le.1 hL).le] at hcL
    exact not_lt_zero hcL
  have hcL' : (c : EReal) < L := by
    have h' := EReal.coe_ennreal_lt_coe_ennreal_iff.2 hcL
    rwa [coe_toENNReal hL, EReal.coe_ennreal_ofReal, max_eq_left hc.le] at h'
  refine (h c hc hcL').not_gt ?_
  rw [ENNReal.ofReal_inv_of_pos hc]
  exact ENNReal.inv_lt_iff_inv_lt.1 hxc

/-- An element `x` of `ℝ≥0∞` is at least the inverse of `L.toENNReal`, for an extended real `L`, if
and only if it is at least `c⁻¹` for every real `c > 0` with `L < c`. For `L = ⊤` both sides hold
for every `x`, and for `L ≤ 0` they say that `x = ∞`. -/
lemma inv_toENNReal_le_iff {x : ℝ≥0∞} {L : EReal} :
    L.toENNReal⁻¹ ≤ x ↔ ∀ c : ℝ, 0 < c → L < c → ENNReal.ofReal c⁻¹ ≤ x := by
  refine ⟨fun h c hc hLc ↦ le_trans ?_ h, fun h ↦ ?_⟩
  · rw [ENNReal.ofReal_inv_of_pos hc, ENNReal.inv_le_inv]
    simpa using toENNReal_le_toENNReal hLc.le
  by_contra hx
  push Not at hx
  -- a real `c` with `L.toENNReal < c < x⁻¹` contradicts the bound `c⁻¹ ≤ x`
  obtain ⟨c, -, hLc, hcx⟩ := ENNReal.lt_iff_exists_real_btwn.1 (ENNReal.lt_inv_iff_lt_inv.1 hx)
  have hc : 0 < c := ENNReal.ofReal_pos.1 (zero_le.trans_lt hLc)
  have hLc' : L < c := by
    by_contra hcL
    simpa using hLc.trans_le (toENNReal_le_toENNReal (not_lt.1 hcL))
  refine (h c hc hLc').not_gt ?_
  rw [ENNReal.ofReal_inv_of_pos hc]
  exact ENNReal.lt_inv_iff_lt_inv.1 hcx

/-- A bound `ENNReal.ofReal c < x⁻¹` in `ℝ≥0∞`, for a real `c` and `x : ℝ≥0∞`, gives `c x < 1` in
`EReal`. The converse fails for `c ≤ 0` and `x = ∞`. -/
theorem coe_mul_coe_ennreal_lt_one_of_ofReal_lt_inv {c : ℝ} {x : ℝ≥0∞}
    (h : ENNReal.ofReal c < x⁻¹) : (c : EReal) * x < 1 := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_iff.2 (.inr ⟨EReal.coe_nonpos.2 hc, coe_ennreal_nonneg x⟩)).trans_lt
      zero_lt_one
  have h1 : ENNReal.ofReal c * x < 1 := by
    rwa [← ENNReal.lt_div_iff_mul_lt (.inr ENNReal.ofReal_ne_top) (.inr (by simp [hc])), one_div]
  rw [← max_eq_left hc.le, ← coe_ennreal_ofReal, ← coe_ennreal_mul, ← coe_ennreal_one]
  exact coe_ennreal_lt_coe_ennreal_iff.2 h1

/-- A value `t : ℝ≥0∞` is below the positive part of an extended real `x` if and only if it is
below `x`. -/
lemma lt_toENNReal_iff {t : ℝ≥0∞} {x : EReal} : t < x.toENNReal ↔ (t : EReal) < x := by
  rw [← coe_ennreal_lt_coe_ennreal_iff, coe_toENNReal_eq_max, lt_max_iff,
    or_iff_right (coe_ennreal_nonneg t).not_gt]

/-- The minimum of an extended real `x ≠ ⊥` and of a real `c` is a real. -/
lemma coe_toReal_min_coe {x : EReal} (hx : x ≠ ⊥) (c : ℝ) :
    ((min x c).toReal : EReal) = min x c :=
  coe_toReal ((min_le_right _ _).trans_lt (coe_lt_top c)).ne
    (lt_min (bot_lt_iff_ne_bot.2 hx) (bot_lt_coe c)).ne'

/-- The image in `EReal` of an order-connected set of reals is order-connected. -/
theorem ordConnected_image_coe {s : Set ℝ} (hs : s.OrdConnected) :
    ((↑) '' s : Set EReal).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u ⟨hau, hub⟩
  lift u to ℝ using ⟨ne_top_of_le_ne_top (coe_ne_top b) hub, ne_bot_of_le_ne_bot (coe_ne_bot a) hau⟩
  exact ⟨u, hs.out ha hb ⟨EReal.coe_le_coe_iff.1 hau, EReal.coe_le_coe_iff.1 hub⟩, rfl⟩

end EReal
