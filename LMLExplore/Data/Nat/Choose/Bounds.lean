/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Bounds on binomial and multinomial coefficients

Two classical upper bounds on the number of words with prescribed letter counts, and their
consequences for binomial coefficients, ascending factorials and maximum likelihoods.

* `Nat.choose_le_exp_one_mul_div_pow`: `n.choose k ≤ (e n / k) ^ k`, from Mathlib's
  `Nat.choose_le_pow_div` and `k ^ k / k! ≤ e ^ k`.
* `Nat.choose_add_le_exp_one_mul_one_add_div_pow`: `binom(n + k, k) ≤ (e (1 + n / k)) ^ k`.
* `Nat.ascFactorial_div_factorial_le`: `(m + 1)^{(n)} / n! = binom(m + n, m) ≤ (e (1 + n / m)) ^ m`,
  where `(m + 1)^{(n)} = (m + 1) (m + 2) ⋯ (m + n)` is the ascending factorial.
* `Nat.multinomial_mul_prod_pow_le_one`: for `p` nonnegative on `s` with sum at most `1`, the term
  `multinomial s f * ∏ i ∈ s, p i ^ f i` of the multinomial expansion of `(∑ i ∈ s, p i) ^ n` is at
  most `1`. For a probability vector `p`, it is the probability of the counts `f` in `n` independent
  draws from `p`.
* `Nat.prod_pow_le_prod_factorial_div`: for such a `p`, the likelihood `∏ i ∈ s, p i ^ f i` of a
  word with counts `f` is at most `∏ i ∈ s, (f i)! / n!`, and
  `Nat.prod_div_pow_le_prod_factorial_div`: so is the maximum likelihood
  `∏ i ∈ s, (f i / n) ^ f i`.
* `Nat.prod_pow_le_choose_mul_prod_factorial_div_ascFactorial`: for such a `p` on a set of `m`
  letters, this likelihood is at most `binom(m + n - 1, n)` times `∏ i ∈ s, (f i)! / m^{(n)}`, the
  probability of the word under Laplace's rule of succession.

These bounds control the likelihood ratios of universal (mixture) predictors against the maximum
likelihood, as in the analysis of Laplace's rule of succession.
-/

public section

open Finset Real
open scoped Nat

namespace Nat

/-- **Binomial coefficients are at most `(e n / k) ^ k`.** -/
theorem choose_le_exp_one_mul_div_pow (n k : ℕ) :
    (n.choose k : ℝ) ≤ (exp 1 * n / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- `k ^ k / k! ≤ e ^ k`
  have hfact : (k : ℝ) ^ k / k ! ≤ exp 1 ^ k := by
    rw [← exp_natCast_mul, mul_one]
    exact pow_div_factorial_le_exp _ hkR.le k
  calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := choose_le_pow_div k n
    _ = ((n : ℝ) / k) ^ k * ((k : ℝ) ^ k / k !) := by
        rw [div_pow]
        field_simp
    _ ≤ ((n : ℝ) / k) ^ k * exp 1 ^ k := by gcongr
    _ = (exp 1 * n / k) ^ k := by rw [← mul_pow, mul_comm, mul_div_assoc]

/-- **Binomial coefficients `binom(n + k, k)` are at most `(e (1 + n / k)) ^ k`.** -/
theorem choose_add_le_exp_one_mul_one_add_div_pow (n k : ℕ) :
    ((n + k).choose k : ℝ) ≤ (exp 1 * (1 + n / k)) ^ k := by
  refine (choose_le_exp_one_mul_div_pow _ _).trans_eq ?_
  rcases eq_zero_or_pos k with rfl | hk
  · simp
  · have : (0 : ℝ) < k := by exact_mod_cast hk
    push_cast
    field_simp
    ring

/-- **Ascending factorials over factorials**: `(m + 1)^{(n)} / n! ≤ (e (1 + n / m)) ^ m`, where
`(m + 1)^{(n)} = (m + 1) (m + 2) ⋯ (m + n)`. The left-hand side is `binom(m + n, m)`. -/
theorem ascFactorial_div_factorial_le (m n : ℕ) :
    ((m + 1).ascFactorial n : ℝ) / n ! ≤ (exp 1 * (1 + n / m)) ^ m := by
  rw [ascFactorial_eq_factorial_mul_choose, cast_mul,
    mul_div_cancel_left₀ _ (cast_ne_zero.2 n.factorial_ne_zero), add_comm m n, choose_symm_add]
  exact choose_add_le_exp_one_mul_one_add_div_pow n m

/-- **A multinomial probability is at most one**: for `p` nonnegative on `s` with
`∑ i ∈ s, p i ≤ 1`, `multinomial s f * ∏ i ∈ s, p i ^ f i ≤ 1`. This term of the multinomial
expansion of `(∑ i ∈ s, p i) ^ (∑ i ∈ s, f i)` is, if `p` has sum `1`, the probability of the counts
`f` under independent draws from `p`. -/
theorem multinomial_mul_prod_pow_le_one {R ι : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (s : Finset ι) (f : ι → ℕ) {p : ι → R} (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i ≤ 1) :
    (multinomial s f : R) * ∏ i ∈ s, p i ^ f i ≤ 1 := by
  classical
  -- the counts `f`, set to `0` outside `s`, are a term of the multinomial expansion
  set g : ι → ℕ := fun i ↦ if i ∈ s then f i else 0 with hg
  have hgf : ∀ i ∈ s, g i = f i := fun i hi ↦ by simp [hg, hi]
  have hg_mem : g ∈ piAntidiag s (∑ i ∈ s, f i) := by
    rw [mem_piAntidiag]
    refine ⟨sum_congr rfl hgf, fun i hi ↦ ?_⟩
    by_contra his
    simp [hg, his] at hi
  refine le_trans ?_ (pow_le_one₀ (n := ∑ i ∈ s, f i) (sum_nonneg hp0) hp1)
  rw [multinomial_congr (fun i hi ↦ (hgf i hi).symm),
    prod_congr rfl fun i hi ↦ by rw [← hgf i hi], sum_pow_eq_sum_piAntidiag]
  exact single_le_sum (f := fun k ↦ (multinomial s k : R) * ∏ i ∈ s, p i ^ k i)
    (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i hi ↦ pow_nonneg (hp0 i hi) _))
    hg_mem

/-- **The likelihood of a word is at most its multinomial probability bound**: for counts `f` on
`s` with sum `n` and `p` nonnegative on `s` with `∑ i ∈ s, p i ≤ 1`,
`∏ i ∈ s, p i ^ f i ≤ ∏ i ∈ s, (f i)! / n!`. -/
theorem prod_pow_le_prod_factorial_div {R ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) (f : ι → ℕ) {p : ι → R} (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hp1 : ∑ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, p i ^ f i ≤ (∏ i ∈ s, ((f i)! : R)) / (∑ i ∈ s, f i)! := by
  have h_spec : (∏ i ∈ s, ((f i)! : R)) * multinomial s f = (∑ i ∈ s, f i)! := by
    exact_mod_cast multinomial_spec s f
  have h_fact : (0 : R) ≤ ∏ i ∈ s, ((f i)! : R) := prod_nonneg fun _ _ ↦ cast_nonneg _
  rw [le_div_iff₀ (by positivity), ← h_spec]
  calc (∏ i ∈ s, p i ^ f i) * ((∏ i ∈ s, ((f i)! : R)) * multinomial s f)
      = (∏ i ∈ s, ((f i)! : R)) * (multinomial s f * ∏ i ∈ s, p i ^ f i) := by ring
    _ ≤ ∏ i ∈ s, ((f i)! : R) :=
        mul_le_of_le_one_right h_fact (multinomial_mul_prod_pow_le_one s f hp0 hp1)

/-- **The maximum likelihood of a word is at most its multinomial probability bound**: for counts
`f` on `s` with sum `n`, `∏ i ∈ s, (f i / n) ^ f i ≤ ∏ i ∈ s, (f i)! / n!`. -/
theorem prod_div_pow_le_prod_factorial_div {R ι : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, ((f i : R) / ∑ j ∈ s, f j) ^ f i ≤
      (∏ i ∈ s, ((f i)! : R)) / (∑ i ∈ s, f i)! := by
  refine prod_pow_le_prod_factorial_div s f (fun i _ ↦ by positivity) ?_
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← cast_sum, ← div_eq_mul_inv]
  exact div_self_le_one _

/-- **The loss of Laplace's rule of succession, through the counts**: for counts `f` on a set `s` of
`m` letters with sum `n` and `p` nonnegative on `s` with `∑ i ∈ s, p i ≤ 1`, the likelihood
`∏ i ∈ s, p i ^ f i` is at most `binom(m + n - 1, n)` times `∏ i ∈ s, (f i)! / (m ⋯ (m + n - 1))`,
the probability that Laplace's rule gives to a word with these counts. -/
theorem prod_pow_le_choose_mul_prod_factorial_div_ascFactorial {R ι : Type*} [Field R]
    [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι) (f : ι → ℕ) {p : ι → R}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i ≤ 1) :
    ∏ i ∈ s, p i ^ f i ≤ ((#s + ∑ i ∈ s, f i - 1).choose (∑ i ∈ s, f i) : R) *
      ((∏ i ∈ s, ((f i)! : R)) / (#s).ascFactorial (∑ i ∈ s, f i)) := by
  refine (prod_pow_le_prod_factorial_div s f hp0 hp1).trans_eq ?_
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h_choose : ((#s + ∑ i ∈ s, f i - 1).choose (∑ i ∈ s, f i) : R) ≠ 0 :=
    cast_ne_zero.2 (choose_pos (by have := hs.card_pos; omega)).ne'
  rw [ascFactorial_eq_factorial_mul_choose', cast_mul]
  field_simp

end Nat
