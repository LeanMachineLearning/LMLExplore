/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
import LMLExplore.Order.Filter.AtTopBot.Basic
import LMLExplore.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Real.Sqrt

/-!
# Geometric-type series

Mathlib computes the sum of the series `∑ n, n * r ^ n` for `‖r‖ < 1`
(`hasSum_coe_mul_geometric_of_norm_lt_one`). We record the resulting bound on its partial sums
for a nonnegative real ratio. We also sum the series `∑ n, r ^ (n / m)`, in which each power of
`r` is repeated `m` times: it bounds sums of quantities that decay geometrically along blocks of
length `m`, such as the Dobrushin coefficients `δ(κ ^ n) ≤ δ(κ ^ m) ^ (n / m)`, or a nonincreasing
sequence in `ℝ≥0∞` that is multiplied by at most `r` from each multiple of `m` to the next. For
`r > 1` and `m ≥ 2`, a polynomial times `r ^ (n / m)` is negligible compared to `r ^ n`.

## Main statements

* `LMLExplore.sum_range_natCast_mul_pow_le`: for `0 ≤ r < 1`,
  `∑ j ∈ range n, j * r ^ j ≤ r / (1 - r) ^ 2`.
* `LMLExplore.hasSum_pow_succ_of_lt_one`: for `0 ≤ r < 1`, `∑ n, r ^ (n + 1) = r / (1 - r)`.
* `LMLExplore.hasSum_pow_div_of_lt_one`: for `0 ≤ r < 1` and `m ≠ 0`,
  `∑ n, r ^ (n / m) = m / (1 - r)`.
* `LMLExplore.isLittleO_pow_mul_pow_div_const_pow`: for `r > 1` and `m ≥ 2`,
  `n ^ k * r ^ (n / m) = o(r ^ n)`.
* `LMLExplore.summable_pow_of_tendsto_pow_atTop_nhds_zero`: in a complete normed ring, the
  geometric series `∑ n, a ^ n` converges when the powers of `a` tend to `0`.
* `LMLExplore.hasSum_neg_pow_smul_pow_succ`, `LMLExplore.tsum_neg_pow_smul_pow_succ`: in a normed
  algebra with summable geometric series, `∑ n, (-u) ^ n • a ^ (n + 1) = a * (1 + u • a)⁻¹` for
  `‖u‖ * ‖a‖ < 1`.
* `ENNReal.tsum_coe_mul_geometric`: `∑ n, n * r ^ n = r / (1 - r) ^ 2` in `ℝ≥0∞`, for every `r`.
* `ENNReal.tendsto_natCast_mul_pow_atTop_nhds_zero_of_lt_one`: `n * r ^ n` tends to `0` in
  `ℝ≥0∞`, for `r < 1`.
* `ENNReal.exists_seq_forall_lt_natCast_mul_one_sub_pow_le`: for nonzero `F i n` and `ε i` in
  `ℝ≥0∞`, some sequence `T : ℕ → ℕ`, above any given one, satisfies
  `t * (1 - F i (T i)) ^ t ≤ ε i` for all `i < j` and `t ≥ T j`.
* `Antitone.tsum_le_mul_div_one_sub`: for `p` nonincreasing with values in `ℝ≥0∞` and `m ≠ 0`, if
  `p ((k + 1) * m) ≤ q * p (k * m)` for every `k`, then `∑ i, p i ≤ m * p 0 / (1 - q)`.

## Implementation notes

`ENNReal.tsum_coe_mul_geometric` is adapted, for `r < 1`, from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`.
`Antitone.tsum_le_mul_div_one_sub` is adapted from
`EValuesResearch/ForLMLExplore/Topology/Algebra/InfiniteSum/ENNReal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and
`ENNReal.exists_seq_forall_lt_natCast_mul_one_sub_pow_le` from
`EValuesResearch/Results/Atlas/RareLetters/Constants.lean` in the same project at the same commit.
-/

public section

open Filter Finset Topology
open scoped Ring

namespace LMLExplore

/-- The partial sums of the series `∑ j, j * r ^ j` are at most `r / (1 - r) ^ 2` for
`0 ≤ r < 1`. -/
lemma sum_range_natCast_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ range n, (j * r ^ j : ℝ) ≤ r / (1 - r) ^ 2 :=
  sum_le_hasSum (range n) (fun j _ ↦ by positivity)
    (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hr0]))

/-- The geometric series without its first term: `∑ n, r ^ (n + 1) = r / (1 - r)` for
`0 ≤ r < 1`. -/
theorem hasSum_pow_succ_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r / (1 - r)) := by
  simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r

/-- `∑ n, r ^ (n / m) = m / (1 - r)` for `0 ≤ r < 1` and `m ≠ 0`: each power `r ^ k` appears `m`
times. -/
theorem hasSum_pow_div_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {m : ℕ} [NeZero m] :
    HasSum (fun n ↦ r ^ (n / m)) (m / (1 - r)) := by
  simpa [nsmul_eq_mul, div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one hr0 hr1).comp_nat_div (NeZero.ne m)

/-- A polynomial times the powers `r ^ (n / m)` along blocks of length `m ≥ 2` is negligible
compared to the powers `r ^ n` of a ratio `r > 1`. -/
theorem isLittleO_pow_mul_pow_div_const_pow {r : ℝ} (hr : 1 < r) (k : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (fun n : ℕ ↦ (n : ℝ) ^ k * r ^ (n / m)) =o[atTop] fun n ↦ r ^ n := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  -- `n ^ k = o(√r ^ n)` and `r ^ (n / m) ≤ √r ^ n`
  have hpow : (fun n : ℕ ↦ r ^ (n / m)) =O[atTop] fun n ↦ √r ^ n := by
    refine .of_norm_le fun n ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    calc r ^ (n / m) = √r ^ (2 * (n / m)) := by rw [pow_mul, Real.sq_sqrt hr0]
    _ ≤ √r ^ n := pow_le_pow_right₀ (Real.one_le_sqrt.2 hr.le)
        ((Nat.mul_le_mul_right _ hm).trans (Nat.mul_div_le n m))
  refine ((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (Real.lt_sqrt_of_sq_lt (by simpa using hr))).mul_isBigO hpow).congr_right fun n ↦ ?_
  rw [← mul_pow, Real.mul_self_sqrt hr0]

/-- In a complete normed ring, the geometric series `∑ n, a ^ n` converges as soon as the powers
of `a` tend to `0`, even if `‖a‖ ≥ 1`. -/
theorem summable_pow_of_tendsto_pow_atTop_nhds_zero {R : Type*} [NormedRing R] [CompleteSpace R]
    {a : R} (h : Tendsto (fun n ↦ a ^ n) atTop (𝓝 0)) : Summable fun n ↦ a ^ n := by
  -- some power `a ^ m` has norm `ρ < 1`, and then `‖a ^ n‖ ≤ ρ ^ (n / m) * ∑ r < m, ‖a ^ r‖`
  obtain ⟨m, hm, hm₁⟩ := ((tendsto_norm_zero.comp h).eventually
    (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop 1) |>.exists
  have : NeZero m := ⟨by omega⟩
  refine .of_norm_bounded (((hasSum_pow_div_of_lt_one (m := m) (norm_nonneg _) hm).summable
    ).mul_right (∑ r ∈ range m, ‖a ^ r‖)) fun n ↦ ?_
  have hr : ‖a ^ (n % m)‖ ≤ ∑ r ∈ range m, ‖a ^ r‖ :=
    single_le_sum (fun r _ ↦ norm_nonneg (a ^ r)) (mem_range.2 (Nat.mod_lt n (by omega)))
  conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul]
  rcases (n / m).eq_zero_or_pos with h0 | h0
  · rw [h0, pow_zero, pow_zero, one_mul, one_mul]
    exact hr
  · exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_pow_le' _ h0) hr (norm_nonneg _) (by positivity))

/-- In a normed algebra with summable geometric series, the series `∑ n, (-u) ^ n • a ^ (n + 1)`,
which is `a` times the Neumann series of `(1 + u • a)⁻¹`, converges to `a * (1 + u • a)⁻¹` for
`‖u‖ * ‖a‖ < 1`. -/
theorem hasSum_neg_pow_smul_pow_succ {𝕜 R : Type*} [NormedField 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R] {a : R} {u : 𝕜} (h : ‖u‖ * ‖a‖ < 1) :
    HasSum (fun n : ℕ ↦ (-u) ^ n • a ^ (n + 1)) (a * (1 + u • a)⁻¹ʳ) := by
  have hx : ‖-(u • a)‖ < 1 := by
    rw [norm_neg]
    exact (norm_smul_le u a).trans_lt h
  rw [← sub_neg_eq_add]
  refine ((hasSum_geom_series_inverse _ hx).mul_left a).congr_fun fun n ↦ ?_
  rw [← neg_smul, smul_pow, mul_smul_comm, pow_succ']

/-- In a normed algebra with summable geometric series, `a` times the Neumann series of
`(1 + u • a)⁻¹` is `∑ n, (-u) ^ n • a ^ (n + 1) = a * (1 + u • a)⁻¹` for `‖u‖ * ‖a‖ < 1`. -/
theorem tsum_neg_pow_smul_pow_succ {𝕜 R : Type*} [NormedField 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R] {a : R} {u : 𝕜} (h : ‖u‖ * ‖a‖ < 1) :
    ∑' n : ℕ, (-u) ^ n • a ^ (n + 1) = a * (1 + u • a)⁻¹ʳ :=
  (hasSum_neg_pow_smul_pow_succ h).tsum_eq

end LMLExplore

namespace ENNReal

open scoped ENNReal

/-- `∑ n, n * r ^ n = r / (1 - r) ^ 2` in `ℝ≥0∞`, for every `r`: for `r ≥ 1` both sides are `∞`.
This is `tsum_coe_mul_geometric_of_norm_lt_one` in `ℝ≥0∞`. -/
theorem tsum_coe_mul_geometric (r : ℝ≥0∞) : ∑' n : ℕ, (n : ℝ≥0∞) * r ^ n = r / (1 - r) ^ 2 := by
  rcases lt_or_ge r 1 with hr | hr
  · -- the real series
    have hr' : r.toReal < 1 := toReal_lt_of_lt_ofReal (by simpa using hr)
    have hnorm : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg toReal_nonneg]
    have hrr : r = ENNReal.ofReal r.toReal := (ofReal_toReal (hr.trans one_lt_top).ne).symm
    have h (n : ℕ) : (n : ℝ≥0∞) * r ^ n = ENNReal.ofReal (n * r.toReal ^ n) := by
      rw [ofReal_mul (by positivity), ofReal_natCast, ofReal_pow toReal_nonneg, ← hrr]
    simp_rw [h]
    rw [← ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable,
      tsum_coe_mul_geometric_of_norm_lt_one hnorm]
    -- the real identity, transferred by `toReal`
    rw [← toReal_eq_toReal_iff' ofReal_ne_top
      (div_ne_top (hr.trans one_lt_top).ne (pow_ne_zero _ (tsub_pos_of_lt hr).ne'))]
    simp [toReal_ofReal (by positivity : 0 ≤ r.toReal / (1 - r.toReal) ^ 2),
      toReal_sub_of_le hr.le one_ne_top]
  · -- for `r ≥ 1`, the terms of index `n + 1` are at least `1`
    rw [tsub_eq_zero_of_le hr, zero_pow two_ne_zero, div_zero (zero_lt_one.trans_le hr).ne',
      eq_top_iff]
    calc ∞ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * r ^ (n + 1) :=
      tsum_le_tsum fun n ↦ one_le_mul (by simp) (one_le_pow₀ hr)
    _ ≤ ∑' n : ℕ, (n : ℝ≥0∞) * r ^ n :=
      tsum_comp_le_tsum_of_injective (add_left_injective 1) (fun n : ℕ ↦ (n : ℝ≥0∞) * r ^ n)

/-- `n * r ^ n` tends to `0` in `ℝ≥0∞` as `n` tends to infinity, for `r < 1`. This is
`tendsto_self_mul_const_pow_of_lt_one` in `ℝ≥0∞`. -/
theorem tendsto_natCast_mul_pow_atTop_nhds_zero_of_lt_one {r : ℝ≥0∞} (hr : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * r ^ n) atTop (𝓝 0) := by
  refine tendsto_atTop_zero_of_tsum_ne_top ?_
  rw [tsum_coe_mul_geometric]
  exact div_ne_top (hr.trans one_lt_top).ne (pow_ne_zero _ (tsub_pos_of_lt hr).ne')

/-- Let `F i n` and `ε i` be nonzero in `ℝ≥0∞`, and let `g i` be natural numbers. There are natural
numbers `T i ≥ g i` such that `t * (1 - F i (T i)) ^ t ≤ ε i` for all `i < j` and all `t ≥ T j`. If
the `F i (T i)` are the masses of letters, then `(1 - F i (T i)) ^ t` is the probability that the
letter `i` is absent from `t` independent letters. -/
theorem exists_seq_forall_lt_natCast_mul_one_sub_pow_le {F : ℕ → ℕ → ℝ≥0∞}
    (hF : ∀ i n, F i n ≠ 0) {ε : ℕ → ℝ≥0∞} (hε : ∀ i, ε i ≠ 0) (g : ℕ → ℕ) :
    ∃ T : ℕ → ℕ, (∀ i, g i ≤ T i) ∧
      ∀ i j, i < j → ∀ t ≥ T j, (t : ℝ≥0∞) * (1 - F i (T i)) ^ t ≤ ε i := by
  refine exists_seq_forall_lt_of_forall_eventually (l := atTop)
    (P := fun i (n m : ℕ) ↦ ∀ t ≥ m, (t : ℝ≥0∞) * (1 - F i n) ^ t ≤ ε i)
    (fun i ↦ eventually_ge_atTop (g i)) fun i n ↦ eventually_forall_ge_atTop.2 ?_
  have h : 1 - F i n < 1 := ENNReal.sub_lt_self (by simp) (by simp) (hF i n)
  exact (tendsto_natCast_mul_pow_atTop_nhds_zero_of_lt_one h).eventually_le_const
    (pos_iff_ne_zero.2 (hε i))

end ENNReal

open scoped ENNReal in
/-- **The sum of a sequence that decreases geometrically along blocks.** Let `p` be a nonincreasing
sequence with values in `ℝ≥0∞` and `m ≠ 0`. If `p ((k + 1) * m) ≤ q * p (k * m)` for every `k`, then
the sum of `p` is at most `m * p 0 / (1 - q)`. -/
theorem Antitone.tsum_le_mul_div_one_sub {p : ℕ → ℝ≥0∞} (hp : Antitone p) {m : ℕ} (hm : m ≠ 0)
    {q : ℝ≥0∞} (hq : ∀ k, p ((k + 1) * m) ≤ q * p (k * m)) :
    ∑' i, p i ≤ m * p 0 / (1 - q) := by
  have hpow (k : ℕ) : p (k * m) ≤ q ^ k * p 0 := by
    induction k with
    | zero => simp
    | succ k ih => exact (hq k).trans ((mul_le_mul_right ih q).trans_eq (by ring))
  -- each multiple of `m` bounds the `m` terms of its block
  have hsum : ∑' i, q ^ (i / m) * p 0 = m • ∑' k, q ^ k * p 0 :=
    (CompleteLattice.summable (f := fun k ↦ q ^ k * p 0)).hasSum.comp_nat_div hm |>.tsum_eq
  calc ∑' i, p i
  _ ≤ ∑' i, q ^ (i / m) * p 0 :=
    tsum_le_tsum fun i ↦ (hp (Nat.div_mul_le_self i m)).trans (hpow _)
  _ = m * p 0 / (1 - q) := by
    rw [hsum, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, nsmul_eq_mul, div_eq_mul_inv]
    ring
