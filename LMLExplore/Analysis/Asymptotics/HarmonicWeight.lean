/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Harmonic weights, and averages of averages

Let `x` be a sequence in a real normed space, with partial sums `M s = ∑ r < s, x r`. The sum
`∑ s < t, (1 / s) M s` of the averages of its first terms gives to `x r` the *harmonic weight*
`∑ r < s < t, 1 / s`. This file defines these weights, and computes the limits of the averages of
`x` weighted by their powers: if the averages `(1 / t) ∑ r < t, x r` tend to `w`, then
`(1 / t) ∑ r < t, h t r ^ k • x r` tends to `k! • w`, where `h t r` is the harmonic weight.

## Main definitions

* `LMLExplore.harmonicWeight t r`: the weight `∑ r < s < t, 1 / s`.

## Main statements

* `LMLExplore.sum_harmonicWeight_smul`: the sum with the harmonic weights is the sum of the averages
  of the first terms, `∑ r < t, h t r • x r = ∑ s < t, (1 / s) • ∑ r < s, x r`.
* `LMLExplore.harmonicWeight_le_one_add_log`: the weights are at most `1 + log t`.
* `LMLExplore.tendsto_average_harmonicWeight_pow_smul`: the limits of the averages with the powers
  of the harmonic weights, for a sequence whose averages converge.
* `LMLExplore.tendsto_average_sq_add_mul_harmonicWeight_smul`: for such a sequence, the averages
  with the weights `(p + q h t r) ^ 2` tend to `(p ^ 2 + 2 p q + 2 q ^ 2) • w`.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PlugInAverage.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the sequences are real and the powers are
at most two.
-/

public section

open Filter Finset
open scoped Nat Topology

namespace LMLExplore

variable {t r : ℕ}

/-- The *harmonic weight* `∑ r < s < t, 1 / s` of the term `x r` in the sum
`∑ s < t, (1 / s) ∑ r < s, x r` of the averages of the first terms of a sequence `x`. It is `0` for
`t ≤ r + 1`. -/
noncomputable def harmonicWeight (t r : ℕ) : ℝ := ∑ s ∈ Ioo r t, (s : ℝ)⁻¹

lemma harmonicWeight_def (t r : ℕ) : harmonicWeight t r = ∑ s ∈ Ioo r t, (s : ℝ)⁻¹ := (rfl)

lemma harmonicWeight_nonneg (t r : ℕ) : 0 ≤ harmonicWeight t r :=
  sum_nonneg fun _ _ ↦ by positivity

/-- The last term of a sequence, and the terms after it, have the weight `0`. -/
lemma harmonicWeight_eq_zero (h : t ≤ r + 1) : harmonicWeight t r = 0 := by
  refine sum_eq_zero fun s hs ↦ ?_
  rw [mem_Ioo] at hs
  lia

@[simp]
lemma harmonicWeight_add_one_self (t : ℕ) : harmonicWeight (t + 1) t = 0 :=
  harmonicWeight_eq_zero le_rfl

/-- One more average adds `1 / t` to the weights of the terms before `t`. -/
lemma harmonicWeight_add_one (h : r < t) :
    harmonicWeight (t + 1) r = harmonicWeight t r + (t : ℝ)⁻¹ := by
  have hI : Ioo r (t + 1) = insert t (Ioo r t) := by
    rw [← Order.succ_eq_add_one, Ioo_succ_right_eq_Ioc, insert_right_Ioo h]
  rw [harmonicWeight, harmonicWeight, hI, sum_insert (by simp)]
  ring

/-- The harmonic weights are at most `1 + log t`. -/
lemma harmonicWeight_le_one_add_log (t r : ℕ) : harmonicWeight t r ≤ 1 + Real.log t := by
  refine le_trans ?_ (harmonic_le_one_add_log t)
  rw [harmonic_eq_sum_Icc]
  push_cast
  refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun _ _ _ ↦ by positivity
  rw [mem_Ioo] at hs
  exact mem_Icc.2 ⟨by lia, hs.2.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℕ → E} {w : E}

/-- The sum of the terms of a sequence with positive powers of the harmonic weights, as a sum over
the number of terms: the step from `s` terms to `s + 1` terms is a combination of the sums with the
smaller powers. -/
private lemma sum_harmonicWeight_pow_smul (x : ℕ → E) (k t : ℕ) :
    ∑ r ∈ range t, harmonicWeight t r ^ (k + 1) • x r =
      ∑ s ∈ range t, ∑ j ∈ range (k + 1), ((k + 1).choose j * ((s : ℝ)⁻¹) ^ (k - j)) •
        ((s : ℝ)⁻¹ • ∑ r ∈ range s, harmonicWeight s r ^ j • x r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, harmonicWeight_add_one_self, zero_pow k.succ_ne_zero, zero_smul, add_zero,
      sum_range_succ, ← ih]
    simp_rw [smul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    simp_rw [harmonicWeight_add_one (mem_range.1 hr), smul_smul, ← sum_smul, ← add_smul]
    rw [add_pow, sum_range_succ]
    congr 1
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.1 (mem_range.1 hj)), pow_succ]
    ring

/-- The sum of the terms of a sequence with the harmonic weights is the sum of the averages of its
first terms. -/
lemma sum_harmonicWeight_smul (x : ℕ → E) (t : ℕ) :
    ∑ r ∈ range t, harmonicWeight t r • x r =
      ∑ s ∈ range t, (s : ℝ)⁻¹ • ∑ r ∈ range s, x r := by
  simpa using sum_harmonicWeight_pow_smul x 0 t

/-- **Averages with powers of the harmonic weights.** If the averages `(1 / t) ∑ r < t, x r` of a
sequence in a real normed space tend to `w`, the averages of `x` weighted by the powers `k` of the
harmonic weights tend to `k! • w`. -/
theorem tendsto_average_harmonicWeight_pow_smul
    (hx : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ r ∈ range t, x r) atTop (𝓝 w)) (k : ℕ) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ r ∈ range t, harmonicWeight t r ^ k • x r) atTop
      (𝓝 ((k ! : ℝ) • w)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => simpa using hx
  | succ k =>
    simp_rw [sum_harmonicWeight_pow_smul]
    refine Tendsto.cesaro_smul ?_
    have hlim : Tendsto (fun s : ℕ ↦ ∑ j ∈ range (k + 1),
        ((k + 1).choose j * ((s : ℝ)⁻¹) ^ (k - j)) •
          ((s : ℝ)⁻¹ • ∑ r ∈ range s, harmonicWeight s r ^ j • x r)) atTop
        (𝓝 (∑ j ∈ range (k + 1), ((k + 1).choose j * (0 : ℝ) ^ (k - j)) • (j ! : ℝ) • w)) :=
      tendsto_finsetSum _ fun j hj ↦ (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow _).const_mul
        _).smul (ih j (mem_range.1 hj))
    convert hlim using 2
    -- only the power `k` has a limit that is not `0`
    rw [sum_range_succ, sum_eq_zero fun j hj ↦ ?_]
    · simp [smul_smul, Nat.factorial_succ]
    · rw [zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hj)), mul_zero, zero_smul]

/-- **Averages with the squares of affine functions of the harmonic weights.** If the averages
`(1 / t) ∑ r < t, x r` of a sequence in a real normed space tend to `w`, the averages of `x` with
the weights `(p + q * harmonicWeight t r) ^ 2` tend to `(p ^ 2 + 2 p q + 2 q ^ 2) • w`. -/
theorem tendsto_average_sq_add_mul_harmonicWeight_smul
    (hx : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ • ∑ r ∈ range t, x r) atTop (𝓝 w)) (p q : ℝ) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ)⁻¹ • ∑ r ∈ range t, (p + q * harmonicWeight t r) ^ 2 • x r) atTop
      (𝓝 ((p ^ 2 + 2 * p * q + 2 * q ^ 2) • w)) := by
  have h (k : ℕ) := tendsto_average_harmonicWeight_pow_smul hx k
  convert ((h 0).const_smul (p ^ 2)).add
    (((h 1).const_smul (2 * p * q)).add ((h 2).const_smul (q ^ 2))) using 2 with t
  · simp only [smul_sum, smul_smul, ← sum_add_distrib, ← add_smul]
    refine sum_congr rfl fun r _ ↦ ?_
    congr 1
    ring
  · simp only [smul_smul, ← add_smul, Nat.factorial]
    congr 1
    push_cast
    ring

end LMLExplore
