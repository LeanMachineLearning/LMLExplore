/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Powers of extended nonnegative reals

A complement to `Mathlib/Analysis/SpecialFunctions/Pow/NNReal.lean`.

## Main statements

* `ENNReal.rpow_add_one`: `x ^ (y + 1) = x ^ y * x` for `x ≠ 0, ∞`, the `ℝ≥0∞` counterpart of
  Mathlib's `NNReal.rpow_add_one`.
* `ENNReal.prod_rpow_of_ne_zero`: `∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r` for nonzero factors, the
  counterpart of Mathlib's `ENNReal.prod_rpow_of_ne_top` for finite ones.
* `ENNReal.exists_seq_tsum_rpow_ne_top_of_frequently`: a property that holds for arbitrarily small
  positive numbers holds along a sequence `x` with `∑ k, x k ^ ε < ∞` for every `ε > 0`.
* `ENNReal.le_one_of_forall_pow_le_mul_pow`: `r ≤ 1` when `r ^ n ≤ C * (1 + n) ^ k` for all `n`,
  with `C ≠ ∞`, the `ℝ≥0∞` counterpart of Tau Ceti's `Real.le_one_of_forall_pow_le_mul_rpow`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- `x ^ (y + 1) = x ^ y * x` for `x ≠ 0, ∞`. -/
theorem rpow_add_one {x : ℝ≥0∞} (hx : x ≠ 0) (hx' : x ≠ ∞) (y : ℝ) : x ^ (y + 1) = x ^ y * x := by
  rw [rpow_add _ _ hx hx', rpow_one]

/-- The product of the powers of nonzero factors is the power of their product. For `r < 0` this
fails for the factors `0` and `∞`. -/
theorem prod_rpow_of_ne_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} (hf : ∀ i ∈ s, f i ≠ 0)
    (r : ℝ) : ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih hs,
      ← mul_rpow_of_ne_zero (hf i (Finset.mem_insert_self ..)) (Finset.prod_ne_zero_iff.2 hs)]

/-- If a property holds for arbitrarily small `x > 0`, it holds along a sequence of positive numbers
that tends to `0` so fast that `∑ k, x k ^ ε < ∞` for every `ε > 0`. -/
lemma exists_seq_tsum_rpow_ne_top_of_frequently {p : ℝ≥0∞ → Prop}
    (h : ∃ᶠ x in 𝓝[>] 0, p x) :
    ∃ x : ℕ → ℝ≥0∞, (∀ k, x k ≠ 0) ∧ (∀ ε : ℝ, 0 < ε → ∑' k, x k ^ ε ≠ ∞) ∧ ∀ k, p (x k) := by
  have h' (k : ℕ) : ∃ x : ℝ≥0∞, p x ∧ x ∈ Set.Ioo 0 (2⁻¹ ^ k) :=
    (h.and_eventually (Ioo_mem_nhdsGT (ENNReal.pow_pos (by simp) k))).exists
  choose x hpx hx using h'
  refine ⟨x, fun k ↦ (hx k).1.ne', fun ε hε ↦ ?_, hpx⟩
  have h2 : (2⁻¹ : ℝ≥0∞) ^ ε < 1 := ENNReal.rpow_lt_one (by simp) hε
  refine ne_top_of_le_ne_top (b := ∑' k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ ε) ^ k) ?_
    (tsum_le_tsum fun k ↦ ?_)
  · rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt h2).ne'
  · calc x k ^ ε ≤ (2⁻¹ ^ k) ^ ε := ENNReal.rpow_le_rpow (hx k).2.le hε.le
    _ = (2⁻¹ ^ ε) ^ k := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_comm]

/-- An extended nonnegative real whose powers grow at most polynomially is at most `1`. -/
lemma le_one_of_forall_pow_le_mul_pow {r C : ℝ≥0∞} (hC : C ≠ ∞) {k : ℕ}
    (h : ∀ n : ℕ, r ^ n ≤ C * (1 + n) ^ k) : r ≤ 1 := by
  lift C to ℝ≥0 using hC
  lift r to ℝ≥0 using ne_top_of_le_ne_top (by finiteness) ((pow_one r).symm.trans_le (h 1))
  refine mod_cast Real.le_one_of_forall_pow_le_mul_rpow (r := r) (C := C) (s := k) fun n ↦ ?_
  rw [Real.rpow_natCast]
  exact mod_cast h n

end ENNReal
