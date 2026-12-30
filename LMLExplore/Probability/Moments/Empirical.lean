/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.EmpiricalMeasure
import LMLExplore.Algebra.Order.BigOperators.Expect
import LMLExplore.MeasureTheory.Function.L1Space.Integrable
import LMLExplore.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.StrongLaw

/-!
# The empirical mean and the empirical central moments of a real sequence

For a sequence `x` of real numbers, `ProbabilityTheory.empiricalMean x n` is the mean of the first
`n` terms, and `ProbabilityTheory.empiricalCentralMoment x k n` is the mean of the powers
`(x i - m) ^ k` of these terms, where `m = empiricalMean x n`. The empirical variance is the case
`k = 2`. These are the mean and the central moments of the empirical measure of the first `n` terms
(Tau Ceti's `TauCeti.Probability.empiricalFiniteMeasure`).

Along pairwise independent random variables with the same law, they converge almost surely to the
mean and to the central moments of this law, as soon as the law has a finite absolute moment of the
order in question. This covers the bounded random variables, which are in all the `L^k` spaces
(`MeasureTheory.memLp_of_bounded`).

## Main definitions

* `ProbabilityTheory.empiricalMean x n`: the mean of `x 0, …, x (n - 1)`.
* `ProbabilityTheory.empiricalCentralMoment x k n`: the central moment of order `k` of
  `x 0, …, x (n - 1)`.

## Main statements

* `ProbabilityTheory.empiricalMean_comp_eq_integral`,
  `ProbabilityTheory.empiricalCentralMoment_comp_eq_centralMoment`: the empirical mean and the
  empirical central moments are an integral and a central moment for the empirical measure.
* `ProbabilityTheory.sum_sub_eq_mul_empiricalMean_sub`: the sum of the differences `x i - θ` of the
  first `n` terms is `n` times the difference between the empirical mean and `θ`.
* `ProbabilityTheory.empiricalMean_sub_pow`: the change of the center `c` in the means of the powers
  `(x i - c) ^ k`.
* `ProbabilityTheory.sum_sub_pow_eq_mul_sum_empiricalCentralMoment`: the sum of the powers
  `(x i - θ) ^ k` of the first `n` terms, from the empirical central moments of order at most `k`.
* `ProbabilityTheory.sum_sub_sq_eq_mul_empiricalCentralMoment_add`: the sum of the squares
  `(x i - θ) ^ 2` of the first `n` terms is `n` times the sum of the empirical variance and of the
  square of the difference between the empirical mean and `θ`.
* `ProbabilityTheory.sum_sub_pow_three_eq_mul_empiricalCentralMoment_add`: the sum of the cubes
  `(x i - θ) ^ 3` of the first `n` terms.
* `ProbabilityTheory.empiricalCentralMoment_succ_le_mul`: for an even `k` and terms at most `b` with
  empirical mean `m`, the empirical central moment of order `k + 1` is at most `b - m` times the one
  of order `k`.
* `ProbabilityTheory.empiricalCentralMoment_succ_le_self`: for an even `k` and terms in `[0, 1]`,
  the empirical central moment of order `k + 1` is at most the one of order `k`.
* `ProbabilityTheory.empiricalCentralMoment_two_le_sub_mul_sub`: for `n ≠ 0` terms in `[a, b]` with
  empirical mean `m`, the empirical variance is at most `(b - m) (m - a)`.
* `ProbabilityTheory.empiricalCentralMoment_two_le_sq`: the empirical variance of terms in `[a, b]`
  is at most `((b - a) / 2) ^ 2`.
* `ProbabilityTheory.empiricalCentralMoment_three_le_one_sub`: the third empirical central moment of
  terms in `[0, 1]` is at most `1 - m`, where `m` is the empirical mean.
* `ProbabilityTheory.eventually_mem_Ioo_of_tendsto_sub_empiricalMean`: if the empirical variances of
  a sequence in `[a, b]` tend to a positive limit, then the numbers whose difference with the
  empirical mean tends to `0` are eventually in `(a, b)`.
* `ProbabilityTheory.tendsto_empiricalCentralMoment`: if the empirical means of the powers of a
  sequence converge to the moments of a law, up to the order `k`, then the empirical central moment
  of order `k` converges to that of this law.
* `ProbabilityTheory.ae_tendsto_empiricalMean`,
  `ProbabilityTheory.ae_tendsto_empiricalCentralMoment`: the strong laws, for pairwise independent
  random variables with the same law, integrable and in `L^k` respectively.
* `ProbabilityTheory.ae_tendsto_empiricalMean_infinitePi`,
  `ProbabilityTheory.ae_tendsto_empiricalCentralMoment_infinitePi`: the strong laws for a function
  of the coordinates under a product measure `Measure.infinitePi fun _ : ℕ ↦ Q`.

## Implementation notes

The empirical mean is Mathlib's average `𝔼 i ∈ Finset.range n, x i` (`Finset.expect`), and
`ProbabilityTheory.empiricalMean_def` gives it as a quotient, the form of the strong law. The
empirical mean and the empirical central moments are `0` for `n = 0`. The process
`ProbabilityTheory.sampleMean` of the file `LMLExplore.Probability.Martingale.SampleMean` is the
empirical mean with a shift of the time: `sampleMean n x = empiricalMean x (n + 1)`.

The strong law for the empirical mean is Mathlib's `ProbabilityTheory.strong_law_ae_real`. The one
for the central moments applies it to the powers of the random variables, and then expands the
central moments with the binomial formula.

The definitions and the strong laws are adapted from
`EValuesResearch/ForLMLExplore/Probability/Moments/Empirical.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`, where the random variables are bounded. The sum of the cubes and the bound on
the central moments of odd order are adapted from
`EValuesResearch/Results/MixtureMeanEstimator/CubicBias.lean` in the same repository, at the same
commit.
`ProbabilityTheory.eventually_mem_Ioo_of_tendsto_sub_empiricalMean` is adapted from
`EValuesResearch/Results/MixtureMeanEstimator/LocalLimit.lean` in the same repository, at the same
commit.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators Function Topology

namespace ProbabilityTheory

variable {x y : ℕ → ℝ} {a b : ℝ} {k n : ℕ}

/-! ### The empirical mean -/

/-- The **empirical mean** `(x 0 + ⋯ + x (n - 1)) / n` of the first `n` terms of a real sequence
`x`. It is `0` for `n = 0`. -/
noncomputable def empiricalMean (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  𝔼 i ∈ range n, x i

/-- The empirical mean as Mathlib's average over `Finset.range n`. -/
lemma empiricalMean_eq_expect (x : ℕ → ℝ) (n : ℕ) : empiricalMean x n = 𝔼 i ∈ range n, x i :=
  (rfl)

/-- The empirical mean as a quotient. -/
lemma empiricalMean_def (x : ℕ → ℝ) (n : ℕ) : empiricalMean x n = (∑ i ∈ range n, x i) / n := by
  rw [empiricalMean_eq_expect, expect_eq_sum_div_card, card_range]

/-- The empirical mean of no term is `0`. -/
@[simp]
lemma empiricalMean_zero (x : ℕ → ℝ) : empiricalMean x 0 = 0 := by simp [empiricalMean_eq_expect]

/-- `n` times the empirical mean of the first `n` terms is their sum. -/
lemma mul_empiricalMean (x : ℕ → ℝ) (n : ℕ) : n * empiricalMean x n = ∑ i ∈ range n, x i := by
  simpa [empiricalMean_eq_expect] using card_mul_expect (range n) x

/-- The sum of the differences of the first `n` terms with `θ` is `n` times the difference of the
empirical mean with `θ`. -/
lemma sum_sub_eq_mul_empiricalMean_sub (x : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (x i - θ) = n * (empiricalMean x n - θ) := by
  rw [sum_sub_distrib, ← mul_empiricalMean, mul_sub]
  simp

/-- The empirical mean of the first `n + 1` terms, from the empirical mean of the first `n`. -/
lemma empiricalMean_succ (x : ℕ → ℝ) (n : ℕ) :
    empiricalMean x (n + 1) = (n * empiricalMean x n + x n) / (n + 1) := by
  rw [mul_empiricalMean, empiricalMean_def, sum_range_succ, Nat.cast_add_one]

/-- The empirical mean of the values of a real function `f` at the first `n` terms of a sequence is
the integral of `f` for the empirical measure of these terms. -/
lemma empiricalMean_comp_eq_integral {α : Type*} {mα : MeasurableSpace α}
    [MeasurableSingletonClass α] (x : ℕ → α) (f : α → ℝ) (n : ℕ) :
    empiricalMean (fun i ↦ f (x i)) n =
      ∫ z, f z ∂(TauCeti.Probability.empiricalFiniteMeasure fun i : Fin n ↦ x i : Measure α) := by
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i ↦ f (x i)), empiricalMean_def]
  simp [div_eq_inv_mul]

/-- The empirical mean is a measurable function of the sequence. -/
@[fun_prop]
lemma measurable_empiricalMean (n : ℕ) : Measurable fun x : ℕ → ℝ ↦ empiricalMean x n := by
  simp_rw [empiricalMean_def]
  fun_prop

/-- The empirical mean of the first `n` random variables of an a.e. measurable sequence is a.e.
measurable. -/
lemma aemeasurable_empiricalMean {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (fun ω ↦ empiricalMean (X · ω) n) P :=
  (measurable_empiricalMean n).comp_aemeasurable (.of_eval hX)

/-- The empirical mean of the first `n` terms is monotone in these terms. -/
@[gcongr]
lemma empiricalMean_le_empiricalMean (h : ∀ i < n, x i ≤ y i) :
    empiricalMean x n ≤ empiricalMean y n := by
  simp_rw [empiricalMean_eq_expect]
  exact expect_le_expect fun i hi ↦ h i (mem_range.1 hi)

/-- For `n ≠ 0`, the empirical mean of `n` terms in `[a, b]` is in `[a, b]`. -/
lemma empiricalMean_mem_Icc (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Set.Icc a b) :
    empiricalMean x n ∈ Set.Icc a b := by
  rw [empiricalMean_eq_expect]
  exact ⟨le_expect (nonempty_range_iff.2 hn) fun i hi ↦ (hx i (mem_range.1 hi)).1,
    expect_le (nonempty_range_iff.2 hn) fun i hi ↦ (hx i (mem_range.1 hi)).2⟩

/-- For `n ≠ 0`, the empirical mean of an affine image of a sequence is the image of its empirical
mean. -/
lemma empiricalMean_affine (x : ℕ → ℝ) (a b : ℝ) (hn : n ≠ 0) :
    empiricalMean (fun i ↦ a + b * x i) n = a + b * empiricalMean x n := by
  simp [empiricalMean_eq_expect, expect_add_distrib, ← mul_expect,
    expect_const (nonempty_range_iff.2 hn)]

/-- **Change of the center of the powers**: the mean of the powers `(x i - θ) ^ k` of the first `n`
terms is a combination of the means of the powers `(x i - c) ^ j` with `j ≤ k`, for any two centers
`c` and `θ`. -/
lemma empiricalMean_sub_pow (x : ℕ → ℝ) (c θ : ℝ) (k n : ℕ) :
    empiricalMean (fun i ↦ (x i - θ) ^ k) n = ∑ j ∈ range (k + 1),
      empiricalMean (fun i ↦ (x i - c) ^ j) n * (c - θ) ^ (k - j) * k.choose j := by
  have h (i : ℕ) : x i - θ = (x i - c) + (c - θ) := by ring
  simp_rw [empiricalMean_eq_expect, h, add_pow, expect_sum_comm, expect_mul]

/-! ### The empirical central moments -/

/-- The **empirical central moment** of order `k` of the first `n` terms of a real sequence `x`: the
empirical mean of the powers `(x i - m) ^ k`, where `m` is the empirical mean of these `n` terms.
The empirical variance is the case `k = 2`. It is `0` for `n = 0`. -/
noncomputable def empiricalCentralMoment (x : ℕ → ℝ) (k n : ℕ) : ℝ :=
  empiricalMean (fun i ↦ (x i - empiricalMean x n) ^ k) n

/-- The defining formula of the empirical central moments. -/
lemma empiricalCentralMoment_def (x : ℕ → ℝ) (k n : ℕ) :
    empiricalCentralMoment x k n = empiricalMean (fun i ↦ (x i - empiricalMean x n) ^ k) n :=
  (rfl)

/-- The empirical central moments of no term are `0`. -/
@[simp]
lemma empiricalCentralMoment_zero_right (x : ℕ → ℝ) (k : ℕ) :
    empiricalCentralMoment x k 0 = 0 := by
  rw [empiricalCentralMoment_def, empiricalMean_zero]

/-- For `n ≠ 0`, the empirical central moment of order `0` is `1`. -/
@[simp]
lemma empiricalCentralMoment_zero_left (x : ℕ → ℝ) (hn : n ≠ 0) :
    empiricalCentralMoment x 0 n = 1 := by
  simp [empiricalCentralMoment_def, empiricalMean_eq_expect _ n, hn]

/-- The empirical central moment of order `1` is `0`: the deviations from the empirical mean sum to
`0`. -/
@[simp]
lemma empiricalCentralMoment_one (x : ℕ → ℝ) (n : ℕ) : empiricalCentralMoment x 1 n = 0 := by
  simp only [empiricalCentralMoment_def, pow_one]
  rw [empiricalMean_def, empiricalMean_eq_expect, sum_sub_expect, zero_div]

/-- The empirical central moment of order `k` of the values of a real function `f` at the first `n`
terms of a sequence is the central moment of order `k` of `f` for the empirical measure of these
terms. -/
lemma empiricalCentralMoment_comp_eq_centralMoment {α : Type*} {mα : MeasurableSpace α}
    [MeasurableSingletonClass α] (x : ℕ → α) (f : α → ℝ) (k n : ℕ) :
    empiricalCentralMoment (fun i ↦ f (x i)) k n = centralMoment f k
      (TauCeti.Probability.empiricalFiniteMeasure fun i : Fin n ↦ x i : Measure α) := by
  simp only [empiricalCentralMoment_def, centralMoment, Pi.pow_apply, Pi.sub_apply,
    ← empiricalMean_comp_eq_integral]

/-- The empirical central moments are measurable functions of the sequence. -/
@[fun_prop]
lemma measurable_empiricalCentralMoment (k n : ℕ) :
    Measurable fun x : ℕ → ℝ ↦ empiricalCentralMoment x k n := by
  simp_rw [empiricalCentralMoment_def, empiricalMean_def _ n]
  fun_prop

/-- The empirical central moments of even order are nonnegative. -/
lemma empiricalCentralMoment_nonneg (hk : Even k) (x : ℕ → ℝ) (n : ℕ) :
    0 ≤ empiricalCentralMoment x k n := by
  rw [empiricalCentralMoment_def, empiricalMean_eq_expect]
  exact expect_nonneg fun _ _ ↦ hk.pow_nonneg _

/-- The empirical central moments of an affine image of a sequence. -/
lemma empiricalCentralMoment_affine (x : ℕ → ℝ) (a b : ℝ) (k n : ℕ) :
    empiricalCentralMoment (fun i ↦ a + b * x i) k n = b ^ k * empiricalCentralMoment x k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [empiricalCentralMoment_def, empiricalMean_affine x a b hn, add_sub_add_left_eq_sub,
    ← mul_sub, mul_pow]
  simp_rw [empiricalMean_eq_expect _ n, mul_expect]

/-- **Powers of the differences and central moments**: the sum of the powers `(x i - θ) ^ k` of the
first `n` terms is `n` times a combination of the empirical central moments of order `j ≤ k`, whose
coefficients are the binomial coefficients `k.choose j` times the powers `(m - θ) ^ (k - j)`, where
`m` is the empirical mean. -/
lemma sum_sub_pow_eq_mul_sum_empiricalCentralMoment (x : ℕ → ℝ) (θ : ℝ) (k n : ℕ) :
    ∑ i ∈ range n, (x i - θ) ^ k = n * ∑ j ∈ range (k + 1),
      empiricalCentralMoment x j n * (empiricalMean x n - θ) ^ (k - j) * k.choose j := by
  rw [← mul_empiricalMean, empiricalMean_sub_pow x (empiricalMean x n) θ]
  simp only [empiricalCentralMoment_def]

/-- **Bias and variance**: the sum of the squares of the differences of the first `n` terms with
`θ` is `n` times the sum of the empirical variance and of the square of the difference of the
empirical mean with `θ`. -/
lemma sum_sub_sq_eq_mul_empiricalCentralMoment_add (x : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (x i - θ) ^ 2 =
      n * (empiricalCentralMoment x 2 n + (empiricalMean x n - θ) ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- in the binomial formula, the term of order `1` is `0` and the one of order `0` is the square
  simp only [sum_sub_pow_eq_mul_sum_empiricalCentralMoment, sum_range_succ, sum_range_zero]
  rw [empiricalCentralMoment_zero_left x hn, empiricalCentralMoment_one, Nat.choose_zero_right,
    Nat.choose_self]
  ring

/-- The sum of the cubes of the differences of the first `n` terms with `θ` is
`n * (m₃ + 3 * δ * m₂ + δ ^ 3)`, where `m₂` and `m₃` are the empirical variance and the third
empirical central moment, and `δ` is the difference of the empirical mean with `θ`. -/
lemma sum_sub_pow_three_eq_mul_empiricalCentralMoment_add (x : ℕ → ℝ) (θ : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (x i - θ) ^ 3 = n * (empiricalCentralMoment x 3 n +
      3 * (empiricalMean x n - θ) * empiricalCentralMoment x 2 n +
        (empiricalMean x n - θ) ^ 3) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h : Nat.choose 3 2 = 3 := by decide
  -- in the binomial formula, the term of order `1` is `0` and the one of order `0` is the cube
  simp only [sum_sub_pow_eq_mul_sum_empiricalCentralMoment, sum_range_succ, sum_range_zero, h]
  rw [empiricalCentralMoment_zero_left x hn, empiricalCentralMoment_one, Nat.choose_zero_right,
    Nat.choose_self]
  push_cast
  ring

/-- For an even `k` and terms at most `b` with empirical mean `m`, the empirical central moment of
order `k + 1` is at most `b - m` times the empirical central moment of order `k`. -/
lemma empiricalCentralMoment_succ_le_mul (hk : Even k) (hx : ∀ i < n, x i ≤ b) :
    empiricalCentralMoment x (k + 1) n ≤
      (b - empiricalMean x n) * empiricalCentralMoment x k n := by
  simp only [empiricalCentralMoment_def, empiricalMean_eq_expect _ n, mul_expect]
  refine expect_le_expect fun i hi ↦ ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hx i (mem_range.1 hi)) _) (hk.pow_nonneg _)

/-- For an even `k` and terms in `[0, 1]`, the empirical central moment of order `k + 1` is at most
the one of order `k`. -/
lemma empiricalCentralMoment_succ_le_self (hk : Even k) (hx : ∀ i < n, x i ∈ Set.Icc 0 1) :
    empiricalCentralMoment x (k + 1) n ≤ empiricalCentralMoment x k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (empiricalCentralMoment_succ_le_mul hk fun i hi ↦ (hx i hi).2).trans
      (mul_le_of_le_one_left (empiricalCentralMoment_nonneg hk x n)
        (by linarith [(empiricalMean_mem_Icc hn hx).1]))

/-- For `n ≠ 0` terms in `[a, b]` with empirical mean `m`, the empirical variance is at most
`(b - m) (m - a)`: the **inequality of Bhatia and Davis** for the empirical measure. -/
lemma empiricalCentralMoment_two_le_sub_mul_sub (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Set.Icc a b) :
    empiricalCentralMoment x 2 n ≤ (b - empiricalMean x n) * (empiricalMean x n - a) := by
  have : NeZero n := ⟨hn⟩
  rw [empiricalCentralMoment_comp_eq_centralMoment x fun z ↦ z,
    centralMoment_two_eq_variance (by fun_prop), empiricalMean_comp_eq_integral x fun z ↦ z]
  refine variance_le_sub_mul_sub ?_ (by fun_prop)
  rw [TauCeti.Probability.empiricalFiniteMeasure_toMeasure, ae_finsetSum_measure_iff]
  exact fun i _ ↦ Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Icc).2 (hx i i.isLt)) _

/-- The empirical variance of terms in `[a, b]` is at most `((b - a) / 2) ^ 2`: the **inequality of
Popoviciu** for the empirical measure. -/
lemma empiricalCentralMoment_two_le_sq (hx : ∀ i < n, x i ∈ Set.Icc a b) :
    empiricalCentralMoment x 2 n ≤ ((b - a) / 2) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using sq_nonneg ((b - a) / 2)
  · linarith [empiricalCentralMoment_two_le_sub_mul_sub hn hx,
      sq_nonneg (empiricalMean x n - (a + b) / 2)]

/-- The third empirical central moment of terms in `[0, 1]` is at most `1` minus their empirical
mean. -/
lemma empiricalCentralMoment_three_le_one_sub (hx : ∀ i < n, x i ∈ Set.Icc 0 1) :
    empiricalCentralMoment x 3 n ≤ 1 - empiricalMean x n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (empiricalCentralMoment_succ_le_mul even_two fun i hi ↦ (hx i hi).2).trans <|
      mul_le_of_le_one_right (sub_nonneg.2 (empiricalMean_mem_Icc hn hx).2)
        ((empiricalCentralMoment_two_le_sq hx).trans (by norm_num))

/-- If the empirical variance of a sequence in `[a, b]` tends to `V > 0`, then every sequence `t`
whose difference with the empirical mean tends to `0` is eventually in `(a, b)`. -/
lemma eventually_mem_Ioo_of_tendsto_sub_empiricalMean {V : ℝ} {t : ℕ → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (hV : 0 < V)
    (hxV : Tendsto (empiricalCentralMoment x 2) atTop (𝓝 V))
    (ht : Tendsto (fun n ↦ t n - empiricalMean x n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, t n ∈ Set.Ioo a b := by
  have hd : Tendsto (fun n ↦ (b - a) * |t n - empiricalMean x n|) atTop (𝓝 0) := by
    simpa using ht.abs.const_mul (b - a)
  filter_upwards [hd.eventually_lt hxV hV, eventually_ne_atTop 0] with n hdn hn
  have hv := empiricalCentralMoment_two_le_sub_mul_sub hn fun i _ ↦ hx i
  obtain ⟨h1, h2⟩ := empiricalMean_mem_Icc hn fun i _ ↦ hx i
  have hab : 0 ≤ b - a := by linarith
  have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (t n - empiricalMean x n)) hab
  have h4 := mul_le_mul_of_nonneg_left (le_abs_self (t n - empiricalMean x n)) hab
  -- `(b - a) (t n - a)` and `(b - a) (b - t n)` are positive
  constructor
  · refine sub_pos.1 (pos_of_mul_pos_right (a := b - a) ?_ hab)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]
  · refine sub_pos.1 (pos_of_mul_pos_right (a := b - a) ?_ hab)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)]

/-! ### Strong laws -/

section StrongLaw

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **From moments to central moments**: let `X` be a real random variable in `L^k` under a finite
measure. If for every `j ≤ k` the empirical means of the powers `x i ^ j` of a sequence `x` converge
to the moment of order `j` of `X`, then the empirical central moments of order `k` of `x` converge
to the central moment of order `k` of `X`. -/
theorem tendsto_empiricalCentralMoment [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X k P)
    (h : ∀ j ≤ k, Tendsto (empiricalMean fun i ↦ x i ^ j) atTop (𝓝 (moment X j P))) :
    Tendsto (empiricalCentralMoment x k) atTop (𝓝 (centralMoment X k P)) := by
  rw [centralMoment_eq_sum_moment hX]
  have hsum (n : ℕ) : empiricalCentralMoment x k n = ∑ j ∈ range (k + 1),
      empiricalMean (fun i ↦ x i ^ j) n * (-empiricalMean x n) ^ (k - j) * k.choose j := by
    simpa [empiricalCentralMoment_def] using empiricalMean_sub_pow x 0 (empiricalMean x n) k n
  rw [funext hsum]
  refine tendsto_finsetSum _ fun j hj ↦ ((h j (mem_range_succ_iff.1 hj)).mul ?_).mul_const _
  -- the empirical mean converges if `1 ≤ k`, and only its power `0` appears if `k = 0`
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · have hmean : Tendsto (empiricalMean x) atTop (𝓝 P[X]) := by simpa [moment_one] using h 1 hk
    exact hmean.neg.pow _

/-- **Strong law of large numbers for the empirical mean**: for pairwise independent, identically
distributed, integrable real random variables, the empirical mean converges almost surely to the
mean. This is Mathlib's `ProbabilityTheory.strong_law_ae_real`. -/
theorem ae_tendsto_empiricalMean {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) P)
    (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X)) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (empiricalMean fun i ↦ X i ω) atTop (𝓝 P[X 0]) := by
  simpa only [funext (empiricalMean_def _)] using strong_law_ae_real X hint hindep hident

/-- **Strong law of large numbers for the empirical central moments**: under a finite measure, for
pairwise independent, identically distributed real random variables in `L^k`, the empirical central
moment of order `k` converges almost surely to the central moment of order `k` of the common law. -/
theorem ae_tendsto_empiricalCentralMoment [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : MemLp (X 0) k P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (empiricalCentralMoment (fun i ↦ X i ω) k) atTop
      (𝓝 (centralMoment (X 0) k P)) := by
  have hpow (j : ℕ) : Measurable fun y : ℝ ↦ y ^ j := measurable_id.pow_const j
  have h : ∀ᵐ ω ∂P, ∀ j ≤ k,
      Tendsto (empiricalMean fun i ↦ X i ω ^ j) atTop (𝓝 (moment (X 0) j P)) :=
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun hj ↦
      ae_tendsto_empiricalMean (X := fun i ω ↦ X i ω ^ j) (hX.integrable_pow_of_le hj)
        (fun _ _ hii' ↦ (hindep hii').comp (hpow j) (hpow j)) fun i ↦ (hident i).comp (hpow j)
  filter_upwards [h] with ω hω using tendsto_empiricalCentralMoment hX hω

end StrongLaw

section InfinitePi

variable {α : Type*} {mα : MeasurableSpace α} {Q : Measure α} [IsProbabilityMeasure Q] {f : α → ℝ}

/-- **Strong law of large numbers for the empirical mean on a product space**: if `f` is integrable
for a probability measure `Q`, then for almost every sequence `ω` of independent draws from `Q`, the
empirical mean of the `f (ω i)` converges to the mean of `f`. This is Tau Ceti's
`TauCeti.Probability.strong_law_ae_infinitePi`. -/
theorem ae_tendsto_empiricalMean_infinitePi (hf : Integrable f Q) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Q,
      Tendsto (empiricalMean fun i ↦ f (ω i)) atTop (𝓝 Q[f]) := by
  simpa [funext (empiricalMean_def _), div_eq_inv_mul] using
    TauCeti.Probability.strong_law_ae_infinitePi Q hf

/-- **Strong law of large numbers for the empirical central moments on a product space**: if `f` is
in `L^k` for a probability measure `Q`, then for almost every sequence `ω` of independent draws from
`Q`, the empirical central moment of order `k` of the `f (ω i)` converges to the central moment of
order `k` of `f`. -/
theorem ae_tendsto_empiricalCentralMoment_infinitePi (hf : MemLp f k Q) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Q,
      Tendsto (empiricalCentralMoment (fun i ↦ f (ω i)) k) atTop (𝓝 (centralMoment f k Q)) := by
  have h : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ ↦ Q, ∀ j ≤ k,
      Tendsto (empiricalMean fun i ↦ f (ω i) ^ j) atTop (𝓝 (moment f j Q)) :=
    ae_all_iff.2 fun j ↦ ae_all_iff.2 fun hj ↦
      ae_tendsto_empiricalMean_infinitePi (hf.integrable_pow_of_le hj)
  filter_upwards [h] with ω hω using tendsto_empiricalCentralMoment hf hω

end InfinitePi

end ProbabilityTheory
