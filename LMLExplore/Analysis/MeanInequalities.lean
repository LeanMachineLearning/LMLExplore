/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# AM-GM in product form, two-term Hölder, and power means of exponent at most one

Mathlib states the AM-GM inequality with real powers, as
`(∏ i ∈ s, z i ^ w i) ^ (∑ i ∈ s, w i)⁻¹ ≤ (∑ i ∈ s, w i * z i) / ∑ i ∈ s, w i`
(`Real.geom_mean_le_arith_mean`). We record its unweighted form with natural powers, as a bound
on a product by a power of the average.

We also record Hölder's inequality for two terms in the form of the superadditivity of the
weighted geometric mean `(a, b) ↦ a ^ p * b ^ q`, `p + q = 1`, on the nonnegative quadrant. Being
also positively homogeneous, this mean is concave, which is what makes products of powers of
nonnegative concave functions concave.

For an exponent `p ∈ [0, 1]`, the function `x ↦ x ^ p` is concave on `[0, ∞)`, so the mean of the
`p`-th powers of finitely many nonnegative numbers is at most the `p`-th power of their mean
(Mathlib proves the reverse inequality for `p ≥ 1`, `Real.rpow_arith_mean_le_arith_mean_rpow`).
We record its unweighted form, which bounds a sum of `p`-th powers of numbers of given sum.

The weighted AM-GM inequality also gives the maximum of the likelihood `∏ i, u i ^ x i` of counts
`x` under the probability vectors `u`, attained at the empirical frequencies `x i / ∑ j, x j`
[Ora, Lemma 10.3]: this is the bound of the method of types on the probability of a sequence by
that of its type.

## Main statements

* `Real.prod_le_sum_div_card_pow`: for `z ≥ 0` on `s`,
  `∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / #s) ^ #s`.
* `Real.prod_rpow_le_prod_div_sum_rpow`: for `x, u ≥ 0` on `s` with `∑ i ∈ s, u i ≤ 1`,
  `∏ i ∈ s, u i ^ x i ≤ ∏ i ∈ s, (x i / ∑ j ∈ s, x j) ^ x i` [Ora, Lemma 10.3].
* `Real.sum_rpow_le_card_rpow_mul_rpow_sum`: the power mean inequality for an exponent
  `p ∈ [0, 1]`, `∑ i ∈ s, f i ^ p ≤ #s ^ (1 - p) * (∑ i ∈ s, f i) ^ p` for `f ≥ 0` on `s`.
* `Real.rpow_mul_rpow_add_rpow_mul_rpow_le`: for nonnegative `a₁, a₂, b₁, b₂` and `p, q ≥ 0` with
  `p + q = 1`, `a₁ ^ p * b₁ ^ q + a₂ ^ p * b₂ ^ q ≤ (a₁ + a₂) ^ p * (b₁ + b₂) ^ q`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset

namespace Real

/-- **AM-GM inequality**, product form: for `z ≥ 0` on `s`,
`∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / #s) ^ #s`. -/
theorem prod_le_sum_div_card_pow {ι : Type*} (s : Finset ι) {z : ι → ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / #s) ^ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean s (fun _ ↦ 1) z (fun _ _ ↦ zero_le_one)
    (by simpa using hcard) hz
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have hprod : 0 ≤ ∏ i ∈ s, z i := prod_nonneg hz
  calc ∏ i ∈ s, z i = ((∏ i ∈ s, z i) ^ ((#s : ℝ)⁻¹)) ^ #s :=
        (Real.rpow_inv_natCast_pow hprod hs.card_pos.ne').symm
    _ ≤ ((∑ i ∈ s, z i) / #s) ^ #s := by gcongr

/-- **Hölder's inequality for two terms**, with exponents `p, q ≥ 0` summing to `1`: the weighted
geometric mean `(a, b) ↦ a ^ p * b ^ q` is superadditive on the nonnegative quadrant,
`a₁ ^ p * b₁ ^ q + a₂ ^ p * b₂ ^ q ≤ (a₁ + a₂) ^ p * (b₁ + b₂) ^ q`. -/
theorem rpow_mul_rpow_add_rpow_mul_rpow_le {a₁ a₂ b₁ b₂ p q : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    a₁ ^ p * b₁ ^ q + a₂ ^ p * b₂ ^ q ≤ (a₁ + a₂) ^ p * (b₁ + b₂) ^ q := by
  rcases hp.eq_or_lt with rfl | hp
  · obtain rfl : q = 1 := by linarith
    simp
  rcases hq.eq_or_lt with rfl | hq
  · obtain rfl : p = 1 := by linarith
    simp
  -- Hölder's inequality for the exponents `p⁻¹` and `q⁻¹` and the families `aᵢ ^ p`, `bᵢ ^ q`
  have h := inner_le_Lp_mul_Lq_of_nonneg (s := univ) (f := ![a₁ ^ p, a₂ ^ p])
    (g := ![b₁ ^ q, b₂ ^ q]) (HolderConjugate.inv_inv hp hq hpq)
    (by simp [Fin.forall_fin_two, rpow_nonneg, ha₁, ha₂])
    (by simp [Fin.forall_fin_two, rpow_nonneg, hb₁, hb₂])
  simpa [Fin.sum_univ_two, rpow_rpow_inv, ha₁, ha₂, hb₁, hb₂, hp.ne', hq.ne'] using h

/-- **The power mean inequality** for an exponent `p ∈ [0, 1]`, unweighted: for `f ≥ 0` on `s`,
`∑ i ∈ s, f i ^ p ≤ #s ^ (1 - p) * (∑ i ∈ s, f i) ^ p`. -/
theorem sum_rpow_le_card_rpow_mul_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑ i ∈ s, f i ^ p ≤ (#s : ℝ) ^ (1 - p) * (∑ i ∈ s, f i) ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [sum_empty]
    positivity
  have hK : (0 : ℝ) < #s := mod_cast hs.card_pos
  -- Jensen's inequality for the concave function `x ↦ x ^ p` and the uniform weights `1 / #s`
  have h := (concaveOn_rpow hp₀ hp₁).le_map_sum (t := s) (w := fun _ ↦ (#s : ℝ)⁻¹) (p := f)
    (fun _ _ ↦ by positivity) (by simp [hK.ne']) fun i hi ↦ Set.mem_Ici.mpr (hf i hi)
  simp only [smul_eq_mul, ← mul_sum] at h
  rw [mul_rpow (by positivity) (sum_nonneg hf), inv_rpow hK.le, inv_mul_le_iff₀ hK] at h
  refine h.trans_eq ?_
  rw [rpow_sub hK, rpow_one, div_eq_mul_inv, mul_assoc]

/-- **The maximum likelihood of counts** [Ora, Lemma 10.3]: for nonnegative `x i` and nonnegative
`u i` with `∑ i ∈ s, u i ≤ 1`, `∏ i ∈ s, u i ^ x i ≤ ∏ i ∈ s, (x i / ∑ j ∈ s, x j) ^ x i`, with
`0 ^ 0 = 1`. -/
theorem prod_rpow_le_prod_div_sum_rpow {ι : Type*} (s : Finset ι) {x u : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hu : ∀ i ∈ s, 0 ≤ u i) (hsum : ∑ i ∈ s, u i ≤ 1) :
    ∏ i ∈ s, u i ^ x i ≤ ∏ i ∈ s, (x i / ∑ j ∈ s, x j) ^ x i := by
  obtain ⟨T, hTx⟩ : ∃ T, ∑ j ∈ s, x j = T := ⟨_, rfl⟩
  rw [hTx]
  rcases (hTx ▸ sum_nonneg hx : 0 ≤ T).eq_or_lt with hT₀ | hT₀
  · -- all the exponents vanish
    have h0 : ∀ i ∈ s, x i = 0 := (sum_eq_zero_iff_of_nonneg hx).1 (hTx.trans hT₀.symm)
    rw [prod_eq_one fun i hi ↦ by rw [h0 i hi, rpow_zero],
      prod_eq_one fun i hi ↦ by rw [h0 i hi, rpow_zero]]
  have hT : T ≠ 0 := hT₀.ne'
  -- the weighted AM-GM inequality for the weights `x i / T` and the values `z i = T u i / x i`
  set z : ι → ℝ := fun i ↦ T * u i / x i with hz_def
  have hz : ∀ i ∈ s, 0 ≤ z i := fun i hi ↦ div_nonneg (mul_nonneg hT₀.le (hu i hi)) (hx i hi)
  have hAM := geom_mean_le_arith_mean_weighted s (fun i ↦ x i / T) z
    (fun i hi ↦ div_nonneg (hx i hi) hT₀.le) (by rw [← sum_div, hTx, div_self hT₀.ne']) hz
  have hle : ∑ i ∈ s, x i / T * z i ≤ 1 := by
    refine le_trans (sum_le_sum fun i hi ↦ ?_) hsum
    rcases (hx i hi).eq_or_lt with h | h
    · simp [← h, hu i hi]
    · exact le_of_eq (by rw [hz_def]; field_simp)
  have hprod : ∏ i ∈ s, z i ^ x i ≤ 1 := by
    have h := rpow_le_one (prod_nonneg fun i hi ↦ rpow_nonneg (hz i hi) _) (hAM.trans hle)
      hT₀.le
    rwa [← finsetProd_rpow s _ (fun i hi ↦ rpow_nonneg (hz i hi) _),
      prod_congr rfl fun i hi ↦ by rw [← rpow_mul (hz i hi), div_mul_cancel₀ _ hT₀.ne']] at h
  -- `u i ^ x i = z i ^ x i * (x i / T) ^ x i`
  calc ∏ i ∈ s, u i ^ x i = (∏ i ∈ s, z i ^ x i) * ∏ i ∈ s, (x i / T) ^ x i := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun i hi ↦ ?_
        rcases (hx i hi).eq_or_lt with h | h
        · simp [← h]
        · rw [← mul_rpow (hz i hi) (div_nonneg (hx i hi) hT₀.le), hz_def]
          congr 1
          field_simp
    _ ≤ 1 * ∏ i ∈ s, (x i / T) ^ x i :=
        mul_le_mul_of_nonneg_right hprod
          (prod_nonneg fun i hi ↦ rpow_nonneg (div_nonneg (hx i hi) hT₀.le) _)
    _ = ∏ i ∈ s, (x i / T) ^ x i := one_mul _

end Real
