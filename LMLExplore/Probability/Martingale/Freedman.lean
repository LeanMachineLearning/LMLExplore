/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.SpecialFunctions.Exp
public import LMLExplore.MeasureTheory.Function.ConditionalExpectation.Sum
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Martingale.Ville.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.CondVar
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Freedman's inequality

Let `ℱ` be a filtration and `X` a real process with `X n` `ℱ (n + 1)`-measurable, square
integrable, with conditional mean `E[X n | ℱ n] ≤ 0` and bounded above by `b > 0`. Write
`S n = ∑ k < n, X k` for its partial sums and `W n = ∑ k < n, E[X k ^ 2 | ℱ k]` for its
predictable quadratic variation. Freedman's inequality bounds the probability that `S` ever
reaches a level `a` while `W` stays below `σ²` by `exp (-(σ² / b ^ 2) h (b a / σ²))`, with
Bennett's function `h u = (1 + u) log (1 + u) - u`, and hence by
`exp (-a ^ 2 / (2 (σ² + a b / 3)))`: the Bennett and Bernstein exponents with the variance replaced
by `W`. These are the variance-aware deviation bounds of martingales with bounded increments:
unlike the Azuma–Hoeffding bound they scale with the conditional variances rather than with the
range.

The argument rests on Bennett's bound `exp (l x) ≤ 1 + l x + ψ_b(l) x ^ 2` for `x ≤ b`, with
`ψ_b(l) = (exp (l b) - 1 - l b) / b ^ 2` (`Real.exp_mul_le_one_add_mul_add_mul_sq`). Integrated
conditionally, it gives `E[exp (l X n - c E[X n ^ 2 | ℱ n]) | ℱ n] ≤ 1` for `l ≥ 0` and every
`c ≥ ψ_b(l)`, so that the bet `exp (l X n - c v n)` is a conditional e-variable given `ℱ n` for
every `ℱ n`-measurable bound `v n` on `E[X n ^ 2 | ℱ n]`. The product of these bets,
`exp (l S n - c ∑ k < n, v k)`, is then an `ℝ≥0∞`-valued supermartingale. With
`v n = E[X n ^ 2 | ℱ n]`, `exp (l S n - c W n)` is a nonnegative supermartingale started at `1`, and
Ville's inequality bounds the probability that it ever exceeds `exp x` by `exp (-x)`, for all
times simultaneously; in the terms of [HRMS20], `S` is sub-Poisson with scale `b` and variance
process `W`. Choosing `c = ψ_b(l)` and `l = log (1 + b a / σ²) / b`, at which
`l a - ψ_b(l) σ² = (σ² / b ^ 2) h (b a / σ²)`
(`Real.exists_nonneg_mul_sub_mul_exp_sub_one_sub_eq_mul_log`), gives Freedman's inequality in
Bennett's form. Since
`h u ≥ u ^ 2 / (2 (1 + u / 3))`
(`Real.sq_div_two_mul_one_add_div_three_le_one_add_mul_log_one_add_sub`), it implies the
Bernstein form for `σ² > 0`, and for `σ² = 0` by letting `σ²` decrease to `0`. With `l = η` and
`c = η ^ 2`, which dominates `ψ_{1/η}(η) = (e - 2) η ^ 2`, the time-uniform bound gives the
fixed-`η` form: if `η X n ≤ 1`, then with probability at least `1 - δ`,
`S n < η W n + log (1 / δ) / η` for every `n`. For `|X n| ≤ b`, applying the fixed-`η` form
along the grid `η = 2 ^ (-j) / b`, `j < K`, with `K = ⌈log₄ N⌉ + 1`, and a union bound give the
peeled form: with probability at least `1 - δ`, `S n ≤ 3 √(W n ℓ) + 2 b ℓ` for every `n ≤ N`,
where `ℓ = max 1 (log (K / δ))`. It adapts to the unknown size of `W n` at the price of the
logarithmic factor `K`.

## Main statements

* `LMLExplore.condExp_exp_mul_le`: Bennett's bound under a conditional expectation,
  `E[exp (l X) | m] ≤ 1 + l E[X | m] + ψ_b(l) E[X ^ 2 | m]` for `X ≤ b` and `l ≥ 0`.
* `LMLExplore.condExp_exp_mul_sub_mul_condExp_sq_le_one`: the one-step bound
  `E[exp (l X - c E[X ^ 2 | m]) | m] ≤ 1` for `X ≤ b`, `E[X | m] ≤ 0`, `l ≥ 0` and `c ≥ ψ_b(l)`.
* `LMLExplore.isCondEVar_exp_mul_sub_mul_of_condExp_sq_le`: under the same hypotheses, the bet
  `exp (l X - c w)` is a conditional e-variable given `m` for every `m`-measurable bound `w` on
  `E[X ^ 2 | m]`.
* `LMLExplore.isENNSupermartingale_exp_mul_sum_sub_mul_sum_of_condExp_sq_le`:
  `exp (l S n - c ∑ k < n, v k)` is an `ℝ≥0∞`-valued supermartingale for `l ≥ 0`, `c ≥ ψ_b(l)` and
  predictable bounds `v k` on the conditional second moments.
* `LMLExplore.supermartingale_exp_mul_sum_sub_mul_sum_condExp_sq`: `exp (l S n - c W n)` is a
  supermartingale.
* `LMLExplore.measure_exists_le_mul_sum_sub_mul_sum_condExp_sq_le`: the time-uniform bound
  `P(∃ n, x ≤ l S n - c W n) ≤ exp (-x)`.
* `LMLExplore.measure_exists_le_sum_and_sum_condExp_sq_le_le_exp_neg_mul_log`: **Freedman's
  inequality in Bennett's form**
  `P(∃ n, a ≤ S n ∧ W n ≤ σ²) ≤ exp (-(σ² / b ^ 2) h (b a / σ²))` for `a, σ² ≥ 0`.
* `LMLExplore.measure_exists_le_sum_and_sum_condExp_sq_le_le`: **Freedman's inequality**
  `P(∃ n, a ≤ S n ∧ W n ≤ σ²) ≤ exp (-a ^ 2 / (2 (σ² + a b / 3)))` for `a, σ² ≥ 0`.
* `LMLExplore.measure_exists_sqrt_add_le_sum_and_sum_condExp_sq_le_le`: the high-probability form
  `P(∃ n, √(2 v L) + b L / 3 ≤ S n ∧ W n ≤ v) ≤ exp (-L)`.
* `LMLExplore.measure_exists_add_sqrt_add_le_sum_and_sum_condExp_le_le`: for increments
  `Z n ∈ [0, b]`, `P(∃ n, v + √(2 b v L) + b L / 3 ≤ ∑ k < n, Z k ∧ ∑ k < n, E[Z k | ℱ k] ≤ v)` is
  at most `exp (-L)`.
* `LMLExplore.measure_exists_sqrt_add_le_sum_mul_and_sum_sq_le_le`: the high-probability form for
  the increments `N n * c n`, with predictable weights `c n` and conditional second moments of `N n`
  at most `σ²`.
* `LMLExplore.measure_exists_mul_sum_condExp_sq_add_log_div_le_sum_le`: the fixed-`η` form
  `P(∃ n, η W n + log (1 / δ) / η ≤ S n) ≤ δ` for `η X n ≤ 1`.
* `LMLExplore.measure_exists_three_mul_sqrt_add_lt_sum_le`: the peeled form
  `P(∃ n ≤ N, 3 √(W n ℓ) + 2 b ℓ < S n) ≤ δ` for `|X n| ≤ b`.
* `LMLExplore.measure_three_mul_sqrt_add_lt_sum_sum_mul_le`: the peeled form at a fixed time for
  deterministic combinations `X k = ∑ i, v k i N k i` of bounded martingale differences, with the
  quadratic variation bounded through the Cauchy–Schwarz inequality
  `LMLExplore.condExp_sq_sum_mul_le` by
  `∑ k, (∑ i, |v k i|) ∑ i, |v k i| E[N k i ^ 2 | ℱ k]`.

## Implementation notes

The increments are indexed as in Mathlib's Azuma–Hoeffding inequality: `X n` is
`ℱ (n + 1)`-measurable and its conditional moments are taken given `ℱ n`. The statements need no
assumption on the measurable space, since the one-step bound is proved with the conditional
expectation rather than a conditional distribution. The upper bound `X n ≤ b` and the conditional
mean are only required almost surely.

## References

* [Fre75] D. A. Freedman, *On tail probabilities for martingales*, Annals of Probability 3 (1975),
  100–118.
* [BLM13] S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford
  University Press, 2013, Theorems 2.9 and 2.10.
* [LS] T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Exercises 5.14 and 5.15.
* [HRMS20] S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform Chernoff bounds via
  nonnegative supermartingales*, Probability Surveys 17 (2020), 257–317.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal

namespace LMLExplore

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Bennett's bound under a conditional expectation.** If `X ≤ b` almost surely with `b > 0` and
`X ^ 2` is integrable, then for `l ≥ 0`,
`E[exp (l X) | m] ≤ 1 + l E[X | m] + ψ_b(l) E[X ^ 2 | m]` almost surely, with
`ψ_b(l) = (exp (l b) - 1 - l b) / b ^ 2`. -/
theorem condExp_exp_mul_le [IsFiniteMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ} {b l : ℝ} (hb : 0 < b)
    (hl : 0 ≤ l) (hX : AEStronglyMeasurable X μ) (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ)
    (h_bdd : ∀ᵐ ω ∂μ, X ω ≤ b) :
    μ[fun ω ↦ exp (l * X ω) | m] ≤ᵐ[μ] fun ω ↦
      1 + l * μ[X | m] ω + (exp (l * b) - 1 - l * b) / b ^ 2 * μ[fun ω ↦ X ω ^ 2 | m] ω := by
  set ψ := (exp (l * b) - 1 - l * b) / b ^ 2 with hψ_def
  have hXint : Integrable X μ := ((memLp_two_iff_integrable_sq hX).2 hX2).integrable one_le_two
  have hQ₁ : Integrable ((fun _ ↦ (1 : ℝ)) + l • X) μ := (integrable_const 1).add (hXint.smul l)
  -- integrate `exp (l X) ≤ 1 + l X + ψ X ^ 2` conditionally, term by term
  have hle : μ[fun ω ↦ exp (l * X ω) | m] ≤ᵐ[μ]
      μ[(fun _ ↦ (1 : ℝ)) + l • X + ψ • fun ω ↦ X ω ^ 2 | m] := by
    refine condExp_mono (integrable_exp_mul_of_le l b hl hX.aemeasurable h_bdd)
      (hQ₁.add (hX2.smul ψ)) ?_
    filter_upwards [h_bdd] with ω hω
    simpa [hψ_def] using exp_mul_le_one_add_mul_add_mul_sq hb hl hω
  filter_upwards [hle, condExp_add hQ₁ (hX2.smul ψ) m,
    condExp_add (integrable_const (1 : ℝ)) (hXint.smul l) m, condExp_smul l X m,
    condExp_smul ψ (fun ω ↦ X ω ^ 2) m] with ω h h₁ h₂ h₃ h₄
  simpa only [h₁, Pi.add_apply, h₂, condExp_const hm, h₃, h₄, Pi.smul_apply, smul_eq_mul]
    using h

/-- If `X ≤ b` almost surely, then for `l, c ≥ 0` the exponent `l X - c E[X ^ 2 | m]` is at most
`l b` almost surely, so its exponential is integrable. -/
theorem integrable_exp_mul_sub_mul_condExp_sq [IsFiniteMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ}
    {b l c : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hX : AEStronglyMeasurable X μ)
    (h_bdd : ∀ᵐ ω ∂μ, X ω ≤ b) :
    Integrable (fun ω ↦ exp (l * X ω - c * μ[fun ω ↦ X ω ^ 2 | m] ω)) μ := by
  simpa using integrable_exp_mul_of_le 1 (l * b) zero_le_one
    ((hX.const_mul l).sub ((stronglyMeasurable_condExp.mono hm).aestronglyMeasurable.const_mul
      c)).aemeasurable (by
      filter_upwards [h_bdd, condExp_nonneg (μ := μ) (m := m)
        (ae_of_all _ fun ω ↦ sq_nonneg (X ω))] with ω hω hW
      simp only [Pi.sub_apply, Pi.zero_apply] at hW ⊢
      nlinarith [mul_le_mul_of_nonneg_left hω hl, mul_nonneg hc hW])

/-- **The one-step bound behind Freedman's inequality.** If `X ≤ b` almost surely with `b > 0`,
`X ^ 2` is integrable and `E[X | m] ≤ 0`, then for `l ≥ 0` and
`c ≥ ψ_b(l) = (exp (l b) - 1 - l b) / b ^ 2`,
`E[exp (l X - c E[X ^ 2 | m]) | m] ≤ 1` almost surely. -/
theorem condExp_exp_mul_sub_mul_condExp_sq_le_one [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {X : Ω → ℝ} {b l c : ℝ} (hb : 0 < b) (hl : 0 ≤ l)
    (hc : (exp (l * b) - 1 - l * b) / b ^ 2 ≤ c) (hX : AEStronglyMeasurable X μ)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) (h_mean : μ[X | m] ≤ᵐ[μ] 0)
    (h_bdd : ∀ᵐ ω ∂μ, X ω ≤ b) :
    μ[fun ω ↦ exp (l * X ω - c * μ[fun ω ↦ X ω ^ 2 | m] ω) | m] ≤ᵐ[μ] 1 := by
  set W := μ[fun ω ↦ X ω ^ 2 | m]
  have hc0 : 0 ≤ c := (exp_sub_one_sub_id_div_sq_nonneg (l * b) b).trans hc
  have hW0 : 0 ≤ᵐ[μ] W := condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (X ω))
  -- `exp (l X - c W)` is the `m`-measurable factor `exp (-c W)` times `exp (l X)`
  have h_eq : (fun ω ↦ exp (l * X ω - c * W ω)) =
      (fun ω ↦ exp (-(c * W ω))) * fun ω ↦ exp (l * X ω) := by
    ext ω
    rw [Pi.mul_apply, ← exp_add, neg_add_eq_sub]
  have hprod : Integrable ((fun ω ↦ exp (-(c * W ω))) * fun ω ↦ exp (l * X ω)) μ := by
    rw [← h_eq]
    exact integrable_exp_mul_sub_mul_condExp_sq hm hl hc0 hX h_bdd
  have hE : StronglyMeasurable[m] fun ω ↦ exp (-(c * W ω)) :=
    (stronglyMeasurable_condExp.measurable.const_mul c).neg.exp.stronglyMeasurable
  rw [h_eq]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hE hprod
      (integrable_exp_mul_of_le l b hl hX.aemeasurable h_bdd),
    condExp_exp_mul_le hm hb hl hX hX2 h_bdd, h_mean, hW0] with ω h₁ h₂ h₃ h₄
  rw [h₁, Pi.mul_apply, Pi.one_apply]
  -- `exp (-c W) (1 + l E[X | m] + ψ W) ≤ exp (-c W) (1 + c W) ≤ exp (-c W) exp (c W) = 1`
  calc exp (-(c * W ω)) * μ[fun ω ↦ exp (l * X ω) | m] ω
      ≤ exp (-(c * W ω)) * (1 + c * W ω) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_right hc h₄, mul_nonpos_of_nonneg_of_nonpos hl h₃]
    _ ≤ exp (-(c * W ω)) * exp (c * W ω) := by
        gcongr
        linarith [add_one_le_exp (c * W ω)]
    _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]

/-- **Freedman's bet is a conditional e-variable** [Fre75; HRMS20, Fact 1(c)]. Let `X` be
measurable with `X ^ 2` integrable, `E[X | m] ≤ 0` and `X ≤ b` almost surely, with `b > 0`, and let
`w` be an `m`-measurable bound on the conditional second moment `E[X ^ 2 | m]`. For `l ≥ 0` and
`c ≥ ψ_b(l) = (exp (l b) - 1 - l b) / b ^ 2`, the bet `exp (l X - c w)` is a conditional e-variable
given `m` under the finite measure `μ`. -/
theorem isCondEVar_exp_mul_sub_mul_of_condExp_sq_le [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X w : Ω → ℝ} {b l c : ℝ} (hb : 0 < b) (hl : 0 ≤ l)
    (hc : (exp (l * b) - 1 - l * b) / b ^ 2 ≤ c) (hX : Measurable X) (hw : Measurable[m] w)
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) μ) (h_mean : μ[X | m] ≤ᵐ[μ] 0)
    (h_bdd : ∀ᵐ ω ∂μ, X ω ≤ b) (h_var : μ[fun ω ↦ X ω ^ 2 | m] ≤ᵐ[μ] w) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (l * X ω - c * w ω))) m {μ} := by
  have hc0 : 0 ≤ c := (exp_sub_one_sub_id_div_sq_nonneg (l * b) b).trans hc
  -- the bet with the conditional second moment in place of `w` has conditional mean at most `1`
  have hZ := isCondEVar_ofReal_of_condExp_le
    (Z := fun ω ↦ exp (l * X ω - c * μ[fun ω ↦ X ω ^ 2 | m] ω)) hm
    ((hX.const_mul l).sub ((stronglyMeasurable_condExp.measurable.mono hm le_rfl).const_mul c)).exp
    (integrable_exp_mul_sub_mul_condExp_sq hm hl hc0 hX.aestronglyMeasurable h_bdd)
    (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (condExp_exp_mul_sub_mul_condExp_sq_le_one hm hb hl hc hX.aestronglyMeasurable hX2 h_mean h_bdd)
  -- a larger bound `w` makes a smaller bet
  refine hZ.mono_ae (((hX.const_mul l).sub ((hw.mono hm le_rfl).const_mul c)).exp.ennreal_ofReal)
    ?_
  rw [quasiSure_singleton]
  filter_upwards [h_var] with ω hω
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith))

section Process

variable {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {b l c : ℝ}

/-- **The exponential supermartingale of Freedman's inequality, with a predictable variance
bound.** Let `X n` be `ℱ (n + 1)`-measurable, with `X n ^ 2` integrable, `E[X n | ℱ n] ≤ 0` and
`X n ≤ b` almost surely, with `b > 0`, and let `v n` be an `ℱ n`-measurable bound on
`E[X n ^ 2 | ℱ n]`. For `l ≥ 0` and `c ≥ (exp (l b) - 1 - l b) / b ^ 2`, the process
`exp (l ∑ k < n, X k - c ∑ k < n, v k)` is an `ℝ≥0∞`-valued supermartingale under the finite
measure `μ`. -/
theorem isENNSupermartingale_exp_mul_sum_sub_mul_sum_of_condExp_sq_le [IsFiniteMeasure μ]
    {v : ℕ → Ω → ℝ} (hb : 0 < b) (hl : 0 ≤ l) (hc : (exp (l * b) - 1 - l * b) / b ^ 2 ≤ c)
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hv : ∀ n, Measurable[ℱ n] (v n))
    (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0)
    (h_bdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ b) (h_var : ∀ n, μ[fun ω ↦ X n ω ^ 2 | ℱ n] ≤ᵐ[μ] v n) :
    IsENNSupermartingale (fun n ω ↦ ENNReal.ofReal (exp (l * ∑ k ∈ range n, X k ω
      - c * ∑ k ∈ range n, v k ω))) ℱ {μ} := by
  -- the process is the product of the bets `exp (l X k - c v k)`
  have h := isENNSupermartingale_exp_sum (Z := fun k ω ↦ l * X k ω - c * v k ω)
    (fun n ↦ ((hX n).const_mul l).sub (((hv n).mono (ℱ.mono n.le_succ) le_rfl).const_mul c))
    fun n ↦ isCondEVar_exp_mul_sub_mul_of_condExp_sq_le (ℱ.le n) hb hl hc
      ((hX n).mono (ℱ.le _) le_rfl) (hv n) (hX2 n) (h_mean n) (h_bdd n) (h_var n)
  simpa only [sum_sub_distrib, mul_sum] using h

/-- **The exponential supermartingale of Freedman's inequality.** Let `X n` be
`ℱ (n + 1)`-measurable, with `X n ^ 2` integrable, `E[X n | ℱ n] ≤ 0` and `X n ≤ b` almost surely,
with `b > 0`. For `l ≥ 0` and `c ≥ (exp (l b) - 1 - l b) / b ^ 2`, the process
`exp (l ∑ k < n, X k - c ∑ k < n, E[X k ^ 2 | ℱ k])` is a supermartingale. -/
theorem supermartingale_exp_mul_sum_sub_mul_sum_condExp_sq [IsFiniteMeasure μ] (hb : 0 < b)
    (hl : 0 ≤ l) (hc : (exp (l * b) - 1 - l * b) / b ^ 2 ≤ c)
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ)
    (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0) (h_bdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ b) :
    Supermartingale (fun n ω ↦ exp (l * ∑ k ∈ range n, X k ω
      - c * ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω)) ℱ μ := by
  have h := isENNSupermartingale_exp_mul_sum_sub_mul_sum_of_condExp_sq_le hb hl hc hX
    (fun _ ↦ stronglyMeasurable_condExp.measurable) hX2 h_mean h_bdd fun _ ↦ .rfl
  simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using
    h.supermartingale_toReal (Set.mem_singleton μ) (by simp)

/-- **Time-uniform exponential bound.** Under the hypotheses of
`supermartingale_exp_mul_sum_sub_mul_sum_condExp_sq`, for every `x : ℝ`, the probability that
`x ≤ l ∑ k < n, X k - c ∑ k < n, E[X k ^ 2 | ℱ k]` for some `n` is at most `exp (-x)`. -/
theorem measure_exists_le_mul_sum_sub_mul_sum_condExp_sq_le [IsProbabilityMeasure μ]
    (hb : 0 < b) (hl : 0 ≤ l) (hc : (exp (l * b) - 1 - l * b) / b ^ 2 ≤ c)
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ)
    (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0) (h_bdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ b) (x : ℝ) :
    μ {ω | ∃ n, x ≤ l * ∑ k ∈ range n, X k ω
      - c * ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω} ≤ ENNReal.ofReal (exp (-x)) := by
  have h := (supermartingale_exp_mul_sum_sub_mul_sum_condExp_sq hb hl hc hX hX2 h_mean
    h_bdd).measure_exists_le_le (fun n ↦ ae_of_all _ fun ω ↦ (exp_pos _).le) (exp_pos x)
  simpa [← exp_neg] using h

/-- **Freedman's inequality in Bennett's form** [Fre75, Theorem 1.6; HRMS20, Corollary 1(b)], the
martingale analogue of Bennett's inequality [BLM13, Theorem 2.9]. Let `X n` be
`ℱ (n + 1)`-measurable, with `X n ^ 2` integrable, `E[X n | ℱ n] ≤ 0` and `X n ≤ b` almost surely,
with `b > 0`. For `a ≥ 0` and `σ² ≥ 0`, the probability that, for some `n`, `a ≤ ∑ k < n, X k`
while `∑ k < n, E[X k ^ 2 | ℱ k] ≤ σ²`, is at most `exp (-(σ² / b ^ 2) h (b a / σ²))`, with
Bennett's function `h u = (1 + u) log (1 + u) - u`. For `σ² = 0` the right-hand side is `1`. -/
theorem measure_exists_le_sum_and_sum_condExp_sq_le_le_exp_neg_mul_log [IsProbabilityMeasure μ]
    {a σ2 : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hσ2 : 0 ≤ σ2)
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ)
    (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0) (h_bdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ b) :
    μ {ω | ∃ n, a ≤ ∑ k ∈ range n, X k ω ∧
      ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ≤ σ2} ≤
      ENNReal.ofReal
        (exp (-(σ2 / b ^ 2 * ((1 + b * a / σ2) * log (1 + b * a / σ2) - b * a / σ2)))) := by
  -- the parameter `l` at which `l a - ψ_b(l) σ²` is Bennett's exponent, and `c = ψ_b(l)`
  obtain ⟨l, hl, hla⟩ := exists_nonneg_mul_sub_mul_exp_sub_one_sub_eq_mul_log hb hσ2 ha
  rw [← hla]
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_le_mul_sum_sub_mul_sum_condExp_sq_le hb hl le_rfl hX hX2 h_mean h_bdd _)
  -- `l a - c σ² ≤ l S n - c W n` when `a ≤ S n` and `W n ≤ σ²`
  obtain ⟨n, hS, hW⟩ := hω
  refine ⟨n, sub_le_sub (mul_le_mul_of_nonneg_left hS hl) ?_⟩
  rw [mul_comm σ2]
  exact mul_le_mul_of_nonneg_left hW (exp_sub_one_sub_id_div_sq_nonneg _ _)

/-- **Freedman's inequality** [Fre75], the martingale analogue of Bernstein's inequality
[BLM13, Theorem 2.10]. Let `X n` be
`ℱ (n + 1)`-measurable, with `X n ^ 2` integrable, `E[X n | ℱ n] ≤ 0` and `X n ≤ b` almost surely,
with `b > 0`. For `a ≥ 0` and `σ² ≥ 0`, the probability that, for some `n`,
`a ≤ ∑ k < n, X k` while `∑ k < n, E[X k ^ 2 | ℱ k] ≤ σ²`, is at most
`exp (-a ^ 2 / (2 (σ² + a b / 3)))`. -/
theorem measure_exists_le_sum_and_sum_condExp_sq_le_le [IsProbabilityMeasure μ] {a σ2 : ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hσ2 : 0 ≤ σ2)
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ)
    (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0) (h_bdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ b) :
    μ {ω | ∃ n, a ≤ ∑ k ∈ range n, X k ω ∧
      ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ≤ σ2} ≤
      ENNReal.ofReal (exp (-(a ^ 2 / (2 * (σ2 + a * b / 3))))) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using prob_le_one
  -- for `s > 0`, Bennett's form and `h u ≥ u ^ 2 / (2 (1 + u / 3))` at `u = b a / s`
  have hpos (s : ℝ) (hs : 0 < s) : μ {ω | ∃ n, a ≤ ∑ k ∈ range n, X k ω ∧
      ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ≤ s} ≤
      ENNReal.ofReal (exp (-(a ^ 2 / (2 * (s + a * b / 3))))) := by
    refine (measure_exists_le_sum_and_sum_condExp_sq_le_le_exp_neg_mul_log hb ha.le hs.le hX hX2
      h_mean h_bdd).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg ?_)))
    calc a ^ 2 / (2 * (s + a * b / 3))
        = s / b ^ 2 * ((b * a / s) ^ 2 / (2 * (1 + b * a / s / 3))) := by
          field_simp
      _ ≤ _ := by
          gcongr
          exact sq_div_two_mul_one_add_div_three_le_one_add_mul_log_one_add_sub (by positivity)
  rcases hσ2.eq_or_lt with rfl | hσ2
  · -- for `σ² = 0`, let `s → 0` in the bounds at `s > 0`, whose events contain the event at `0`
    refine ge_of_tendsto (x := nhdsWithin 0 (Set.Ioi 0)) (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (measure_mono fun ω hω ↦ ?_).trans (hpos s hs))
    · have hf : ContinuousAt (fun s ↦ exp (-(a ^ 2 / (2 * (s + a * b / 3))))) 0 := by
        fun_prop (disch := positivity)
      exact (ENNReal.continuous_ofReal.tendsto _).comp hf.tendsto
    · obtain ⟨n, hS, hW⟩ := hω
      exact ⟨n, hS, hW.trans (Set.mem_Ioi.1 hs).le⟩
  · exact hpos σ2 hσ2

/-- **Freedman's inequality, high-probability form** [Fre75], the martingale analogue of
[BLM13, Theorem 2.10]. Let `X n` be `ℱ (n + 1)`-measurable, with `X n ^ 2` integrable,
`E[X n | ℱ n] ≤ 0` and `X n ≤ b` almost surely, with `b > 0`. For all real `v` and `L`, the
probability that, for some `n`, `√(2 v L) + b L / 3 ≤ ∑ k < n, X k` while
`∑ k < n, E[X k ^ 2 | ℱ k] ≤ v`, is at most `exp (-L)`. -/
theorem measure_exists_sqrt_add_le_sum_and_sum_condExp_sq_le_le [IsProbabilityMeasure μ] {v L : ℝ}
    (hb : 0 < b) (hX : ∀ n, Measurable[ℱ (n + 1)] (X n))
    (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ) (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0)
    (h_bdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ b) :
    μ {ω | ∃ n, √(2 * v * L) + b * L / 3 ≤ ∑ k ∈ range n, X k ω ∧
      ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ≤ v} ≤ ENNReal.ofReal (exp (-L)) := by
  rcases le_or_gt L 0 with hL | hL
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (one_le_exp (neg_nonneg.2 hL)))
  -- a parameter `l` with `L ≤ l (√(2 v L) + b L / 3) - ψ_b(l) v`
  obtain ⟨l, hl, hlL⟩ : ∃ l, 0 < l ∧
      L ≤ l * (√(2 * v * L) + b * L / 3) - v * ((exp (l * b) - 1 - l * b) / b ^ 2) := by
    rcases lt_or_ge 0 v with hv | hv
    · exact exists_pos_le_mul_sqrt_add_sub_mul_exp_sub_one_sub hb hv hL
    · refine ⟨3 / b, by positivity, ?_⟩
      have h₁ : 3 / b * (b * L / 3) = L := by field_simp
      have h₂ := mul_nonneg (div_pos three_pos hb).le (sqrt_nonneg (2 * v * L))
      nlinarith [mul_nonneg (neg_nonneg.2 hv) (exp_sub_one_sub_id_div_sq_nonneg (3 / b * b) b)]
  refine (measure_mono fun ω hω ↦ ?_).trans
    (measure_exists_le_mul_sum_sub_mul_sum_condExp_sq_le hb hl.le le_rfl hX hX2 h_mean h_bdd L)
  obtain ⟨n, hS, hW⟩ := hω
  refine ⟨n, hlL.trans (sub_le_sub ?_ ?_)⟩
  · exact mul_le_mul_of_nonneg_left hS hl.le
  · rw [mul_comm v]
    exact mul_le_mul_of_nonneg_left hW (exp_sub_one_sub_id_div_sq_nonneg _ _)

/-- **Freedman's inequality for nonnegative increments.** Let `Z n` be `ℱ (n + 1)`-measurable with
`0 ≤ Z n ≤ b` almost surely, `b > 0`. For all real `v` and `L`, the probability that, for some
`n`, `v + √(2 b v L) + b L / 3 ≤ ∑ k < n, Z k` while `∑ k < n, E[Z k | ℱ k] ≤ v`, is at most
`exp (-L)`. -/
theorem measure_exists_add_sqrt_add_le_sum_and_sum_condExp_le_le [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℝ} {v L : ℝ} (hb : 0 < b) (hZ : ∀ n, Measurable[ℱ (n + 1)] (Z n))
    (hZ0 : ∀ n, 0 ≤ᵐ[μ] Z n) (hZb : ∀ n, ∀ᵐ ω ∂μ, Z n ω ≤ b) :
    μ {ω | ∃ n, v + √(2 * (b * v) * L) + b * L / 3 ≤ ∑ k ∈ range n, Z k ω ∧
      ∑ k ∈ range n, μ[Z k | ℱ k] ω ≤ v} ≤ ENNReal.ofReal (exp (-L)) := by
  have hZL (n : ℕ) : MemLp (Z n) 2 μ :=
    memLp_of_bounded ((hZ0 n).and (hZb n)) ((hZ n).mono (ℱ.le _) le_rfl).aestronglyMeasurable 2
  have hcond0 (n : ℕ) : 0 ≤ᵐ[μ] μ[Z n | ℱ n] := condExp_nonneg (hZ0 n)
  -- the centered increments, whose conditional second moments are at most `b E[Z n | ℱ n]`
  set X : ℕ → Ω → ℝ := fun n ↦ Z n - μ[Z n | ℱ n]
  have hXL (n : ℕ) : MemLp (X n) 2 μ := (hZL n).sub ((hZL n).condExp one_le_two)
  have hXmean (n : ℕ) : μ[X n | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub ((hZL n).integrable one_le_two)
      (integrable_condExp (μ := μ) (m := ℱ n) (f := Z n)) (ℱ n)] with ω hω
    rw [hω, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp
      integrable_condExp, sub_self, Pi.zero_apply]
  have hXvar (n : ℕ) : μ[fun ω ↦ X n ω ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ b * μ[Z n | ℱ n] ω := by
    have hsq : μ[Z n ^ 2 | ℱ n] ≤ᵐ[μ] μ[b • Z n | ℱ n] := by
      refine condExp_mono (hZL n).integrable_sq (((hZL n).integrable one_le_two).smul b) ?_
      filter_upwards [hZ0 n, hZb n] with ω h₀ h₁
      simpa [sq] using mul_le_mul_of_nonneg_right h₁ h₀
    -- the left-hand side is the conditional variance of `Z n`
    have hcondVar : μ[fun ω ↦ X n ω ^ 2 | ℱ n] = Var[Z n; μ | ℱ n] := by
      simp only [condVar, X, Pi.pow_def]
    rw [hcondVar]
    filter_upwards [condVar_ae_le_condExp_sq (ℱ.le n) (hZL n), hsq, condExp_smul b (Z n) (ℱ n)]
      with ω h₁ h₂ h₃
    rw [Pi.smul_apply, smul_eq_mul] at h₃
    exact h₁.trans (h₂.trans_eq h₃)
  refine (measure_mono_ae ?_).trans (measure_exists_sqrt_add_le_sum_and_sum_condExp_sq_le_le
    (v := b * v) (L := L) hb (fun n ↦ (hZ n).sub
      (stronglyMeasurable_condExp.measurable.mono (ℱ.mono n.le_succ) le_rfl))
    (fun n ↦ (hXL n).integrable_sq) (fun n ↦ (hXmean n).le) fun n ↦ ?_)
  · filter_upwards [ae_all_iff.2 hXvar] with ω hω ⟨n, hS, hW⟩
    refine ⟨n, ?_, ?_⟩
    · simp only [Pi.sub_apply, sum_sub_distrib]
      linarith
    · refine (sum_le_sum fun k _ ↦ hω k).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hW hb.le
  · filter_upwards [hcond0 n, hZb n] with ω h₀ h₁
    simp only [Pi.sub_apply, Pi.zero_apply] at h₀ ⊢
    linarith

/-- **Freedman's inequality for predictable weights.** Let `N n` be `ℱ (n + 1)`-measurable, with
`E[N n | ℱ n] = 0`, `E[N n ^ 2 | ℱ n] ≤ σ²` and `|N n| ≤ R` almost surely, and let the weights
`c n` be `ℱ n`-measurable with `|c n| ≤ B`, where `R B > 0`. For all real `v` and `L`, the
probability that, for some `n`, `√(2 σ² v L) + R B L / 3 ≤ ∑ k < n, N k * c k` while
`∑ k < n, c k ^ 2 ≤ v`, is at most `exp (-L)`. -/
theorem measure_exists_sqrt_add_le_sum_mul_and_sum_sq_le_le [IsProbabilityMeasure μ]
    {N c : ℕ → Ω → ℝ} {σ R B v L : ℝ} (hRB : 0 < R * B) (hN : ∀ n, Measurable[ℱ (n + 1)] (N n))
    (h_mean : ∀ n, μ[N n | ℱ n] =ᵐ[μ] 0)
    (h_var : ∀ n, μ[fun ω ↦ N n ω ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (h_bdd : ∀ n, ∀ᵐ ω ∂μ, |N n ω| ≤ R) (hc : ∀ n, Measurable[ℱ n] (c n))
    (hcB : ∀ n, ∀ᵐ ω ∂μ, |c n ω| ≤ B) :
    μ {ω | ∃ n, √(2 * (σ ^ 2 * v) * L) + R * B * L / 3 ≤ ∑ k ∈ range n, N k ω * c k ω ∧
      ∑ k ∈ range n, c k ω ^ 2 ≤ v} ≤ ENNReal.ofReal (exp (-L)) := by
  have hNL (n : ℕ) : MemLp (N n) 2 μ :=
    memLp_of_bounded ((h_bdd n).mono fun ω hω ↦ abs_le.1 hω)
      ((hN n).mono (ℱ.le _) le_rfl).aestronglyMeasurable 2
  have hm (n : ℕ) : Measurable[ℱ (n + 1)] (N n * c n) :=
    (hN n).mul ((hc n).mono (ℱ.mono n.le_succ) le_rfl)
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, |(N n * c n) ω| ≤ R * B := by
    filter_upwards [h_bdd n, hcB n] with ω h₁ h₂
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have hL2 (n : ℕ) : MemLp (N n * c n) 2 μ :=
    memLp_of_bounded ((hb n).mono fun ω hω ↦ abs_le.1 hω)
      ((hm n).mono (ℱ.le _) le_rfl).aestronglyMeasurable 2
  have hmean (n : ℕ) : μ[N n * c n | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (hc n).stronglyMeasurable
      ((hL2 n).integrable one_le_two) ((hNL n).integrable one_le_two), h_mean n] with ω h₁ h₂
    simp [h₁, h₂]
  have hvar (n : ℕ) : μ[fun ω ↦ (N n * c n) ω ^ 2 | ℱ n] ≤ᵐ[μ] fun ω ↦ σ ^ 2 * c n ω ^ 2 := by
    have heq : (fun ω ↦ (N n * c n) ω ^ 2) = (fun ω ↦ N n ω ^ 2) * fun ω ↦ c n ω ^ 2 := by
      ext ω
      simp [mul_pow]
    have hint := (hL2 n).integrable_sq
    rw [heq] at hint ⊢
    exact condExp_mul_le_mul_of_condExp_le
      ((hc n).pow_const 2).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ sq_nonneg (c n ω)) hint (hNL n).integrable_sq (h_var n)
  refine (measure_mono_ae ?_).trans (measure_exists_sqrt_add_le_sum_and_sum_condExp_sq_le_le
    (v := σ ^ 2 * v) (L := L) hRB hm (fun n ↦ (hL2 n).integrable_sq) (fun n ↦ (hmean n).le)
    fun n ↦ (hb n).mono fun ω hω ↦ (le_abs_self _).trans hω)
  filter_upwards [ae_all_iff.2 hvar] with ω hω ⟨n, hS, hW⟩
  refine ⟨n, hS, (sum_le_sum fun k _ ↦ hω k).trans ?_⟩
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hW (sq_nonneg _)

/-- **Freedman's inequality, fixed-`η` form.** Let `X n` be `ℱ (n + 1)`-measurable, with `X n ^ 2`
integrable, `E[X n | ℱ n] ≤ 0` and `η X n ≤ 1` almost surely, with `η > 0`. For `δ > 0`, the
probability that `η ∑ k < n, E[X k ^ 2 | ℱ k] + log (1 / δ) / η ≤ ∑ k < n, X k` for some `n` is at
most `δ`. -/
theorem measure_exists_mul_sum_condExp_sq_add_log_div_le_sum_le [IsProbabilityMeasure μ]
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ)
    (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0) (h_bdd : ∀ n, ∀ᵐ ω ∂μ, η * X n ω ≤ 1) :
    μ {ω | ∃ n, η * ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω + log (1 / δ) / η ≤
      ∑ k ∈ range n, X k ω} ≤ ENNReal.ofReal δ := by
  -- `b = 1 / η`, `l = η` and `c = η ^ 2 ≥ ψ_{1/η}(η) = (e - 2) η ^ 2`
  have hbdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ 1 / η := fun n ↦ (h_bdd n).mono fun ω hω ↦ by
    rwa [le_div_iff₀ hη, mul_comm]
  have hc : (exp (η * (1 / η)) - 1 - η * (1 / η)) / (1 / η) ^ 2 ≤ η ^ 2 := by
    field_simp
    have := exp_one_lt_d9
    nlinarith [sq_nonneg η]
  refine (measure_mono fun ω hω ↦ ?_).trans
    ((measure_exists_le_mul_sum_sub_mul_sum_condExp_sq_le (one_div_pos.2 hη) hη.le hc hX hX2
      h_mean hbdd (log (1 / δ))).trans_eq ?_)
  · obtain ⟨n, hn⟩ := hω
    refine ⟨n, ?_⟩
    have h := mul_le_mul_of_nonneg_left hn hη.le
    rw [mul_add, mul_div_cancel₀ _ hη.ne'] at h
    nlinarith
  · rw [one_div, log_inv, neg_neg, exp_log hδ]

/-- The deterministic step of the peeling argument: if `S < W / (2 ^ j b) + ℓ 2 ^ j b` for every
`j ≤ J`, where `0 ≤ W ≤ N b ^ 2`, `N ≤ 4 ^ J` and `ℓ ≥ 1`, then `S ≤ 3 √(W ℓ) + 2 b ℓ`. -/
private theorem le_three_mul_sqrt_add_of_forall_lt {S W b ℓ : ℝ} {N J : ℕ} (hb : 0 < b)
    (hℓ : 1 ≤ ℓ) (hW0 : 0 ≤ W) (hWN : W ≤ N * b ^ 2) (hJ : (N : ℝ) ≤ 4 ^ J)
    (h : ∀ j ≤ J, S < W / (2 ^ j * b) + ℓ * (2 ^ j * b)) :
    S ≤ 3 * √(W * ℓ) + 2 * b * ℓ := by
  have hr := sqrt_nonneg (W * ℓ)
  rcases le_or_gt W (b ^ 2 * ℓ) with hWℓ | hWℓ
  · -- small variance: the grid point `j = 0`
    have h0 := h 0 (Nat.zero_le _)
    simp only [pow_zero, one_mul] at h0
    have : W / b ≤ b * ℓ := by rw [div_le_iff₀ hb]; nlinarith
    nlinarith
  -- large variance: the first `j` with `W ≤ 4 ^ j b ^ 2 ℓ`, so that `4 W > 4 ^ j b ^ 2 ℓ`
  have hWJ : W ≤ 4 ^ J * b ^ 2 * ℓ := by
    have h4 : (0 : ℝ) < 4 ^ J * b ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hJ (sq_nonneg b)]
  have hex : ∃ j, W ≤ 4 ^ j * b ^ 2 * ℓ := ⟨J, hWJ⟩
  classical
  set j := Nat.find hex
  have hj : W ≤ 4 ^ j * b ^ 2 * ℓ := Nat.find_spec hex
  have hjJ : j ≤ J := Nat.find_min' hex hWJ
  have hj0 : j ≠ 0 := fun h0 ↦ by
    have := h0 ▸ hj
    simp only [pow_zero, one_mul] at this
    linarith
  have hjmin : 4 ^ (j - 1) * b ^ 2 * ℓ < W := not_le.1 (Nat.find_min hex (Nat.sub_lt
    (Nat.pos_of_ne_zero hj0) one_pos))
  -- with `q = 2 ^ j b`: `W ≤ q ^ 2 ℓ < 4 W`, hence `W / q + ℓ q ≤ 3 √(W ℓ)`
  have hS := h j hjJ
  have hq2 : (2 ^ j * b) ^ 2 = 4 ^ j * b ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
    norm_num
  have hq : (0 : ℝ) < 2 ^ j * b := by positivity
  generalize 2 ^ j * b = q at hS hq2 hq
  have h4 : (4 : ℝ) ^ j = 4 * 4 ^ (j - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
  have hsq : √(W * ℓ) ^ 2 = W * ℓ := sq_sqrt (by positivity)
  have h₁ : W / q ≤ √(W * ℓ) := by
    rw [div_le_iff₀ hq]
    refine (pow_le_pow_iff_left₀ hW0 (by positivity) two_ne_zero).1 ?_
    calc W ^ 2 ≤ W * (4 ^ j * b ^ 2 * ℓ) := by rw [sq]; gcongr
      _ = (√(W * ℓ) * q) ^ 2 := by rw [mul_pow, hsq, hq2]; ring
  have h₂ : ℓ * q ≤ 2 * √(W * ℓ) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    calc (ℓ * q) ^ 2 = ℓ * (4 * (4 ^ (j - 1) * b ^ 2 * ℓ)) := by rw [mul_pow, hq2, h4]; ring
      _ ≤ ℓ * (4 * W) := by gcongr
      _ = (2 * √(W * ℓ)) ^ 2 := by rw [mul_pow, hsq]; ring
  linarith [mul_pos hb (by linarith : (0 : ℝ) < ℓ)]

/-- **Freedman's inequality, peeled form.** Let `X n` be `ℱ (n + 1)`-measurable, with
`E[X n | ℱ n] ≤ 0` and `|X n| ≤ b` almost surely, with `b > 0`. Let `N : ℕ`, `δ > 0`,
`K = ⌈log₄ N⌉ + 1` and `ℓ = max 1 (log (K / δ))`. With probability at least `1 - δ`, for every
`n ≤ N`, `∑ k < n, X k ≤ 3 √(ℓ ∑ k < n, E[X k ^ 2 | ℱ k]) + 2 b ℓ`. -/
theorem measure_exists_three_mul_sqrt_add_lt_sum_le [IsProbabilityMeasure μ] {δ : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) (N : ℕ) (hX : ∀ n, Measurable[ℱ (n + 1)] (X n))
    (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0) (h_bdd : ∀ n, ∀ᵐ ω ∂μ, |X n ω| ≤ b) :
    μ {ω | ∃ n ≤ N,
      3 * √((∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω) *
        max 1 (log ((⌈logb 4 N⌉₊ + 1 : ℝ) / δ))) +
        2 * b * max 1 (log ((⌈logb 4 N⌉₊ + 1 : ℝ) / δ)) < ∑ k ∈ range n, X k ω} ≤
      ENNReal.ofReal δ := by
  set J := ⌈logb 4 N⌉₊ with hJ_def
  set ℓ := max 1 (log ((J + 1 : ℝ) / δ)) with hℓ_def
  have hK : (0 : ℝ) < J + 1 := by positivity
  have hJ : (N : ℝ) ≤ 4 ^ J := by
    rcases (Nat.cast_nonneg N : (0 : ℝ) ≤ N).eq_or_lt with h0 | hN
    · rw [← h0]; positivity
    rw [← rpow_natCast, ← logb_le_iff_le_rpow (by norm_num) hN]
    exact Nat.le_ceil _
  have hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ := fun n ↦
    Integrable.of_bound (((hX n).mono (ℱ.le _) le_rfl).pow_const 2).aestronglyMeasurable (b ^ 2)
      ((h_bdd n).mono fun ω hω ↦ by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
  -- almost surely, `0 ≤ E[X k ^ 2 | ℱ k] ≤ b ^ 2` for every `k`
  have hW : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ∧
      μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ≤ b ^ 2 := by
    refine ae_all_iff.2 fun k ↦ ?_
    have hle : μ[fun ω ↦ X k ω ^ 2 | ℱ k] ≤ᵐ[μ] μ[fun _ ↦ b ^ 2 | ℱ k] :=
      condExp_mono (hX2 k) (integrable_const _) ((h_bdd k).mono fun ω hω ↦
        calc X k ω ^ 2 = |X k ω| ^ 2 := (sq_abs _).symm
          _ ≤ b ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hω 2)
    rw [condExp_const (ℱ.le k)] at hle
    filter_upwards [hle, condExp_nonneg (μ := μ) (m := ℱ k)
      (ae_of_all _ fun ω ↦ sq_nonneg (X k ω))] with ω h₁ h₂ using ⟨h₂, h₁⟩
  -- the fixed-`η` events for `η = 1 / (2 ^ j b)`, `j ≤ J`, each of probability at most `δ / K`
  set E : ℕ → Set Ω := fun j ↦ {ω | ∃ n, 1 / (2 ^ j * b) *
    ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω + log (1 / (δ / (J + 1))) / (1 / (2 ^ j * b)) ≤
      ∑ k ∈ range n, X k ω} with hE_def
  have hE : ∀ j, μ (E j) ≤ ENNReal.ofReal (δ / (J + 1)) := fun j ↦
    measure_exists_mul_sum_condExp_sq_add_log_div_le_sum_le (by positivity) (by positivity) hX
      hX2 h_mean fun n ↦ (h_bdd n).mono fun ω hω ↦ by
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        calc X n ω ≤ |X n ω| := le_abs_self _
          _ ≤ b := hω
          _ ≤ 2 ^ j * b := le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
  calc μ _ ≤ μ (⋃ j ∈ range (J + 1), E j) := by
        refine measure_mono_ae ?_
        filter_upwards [hW] with ω hω hbad
        obtain ⟨n, hnN, hn⟩ := hbad
        by_contra hnot
        simp only [Set.mem_iUnion, mem_range, not_exists] at hnot
        refine hn.not_ge (le_three_mul_sqrt_add_of_forall_lt hb (le_max_left _ _)
          (sum_nonneg fun k _ ↦ (hω k).1) ?_ hJ fun j hj ↦ ?_)
        · calc ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ≤ ∑ k ∈ range n, b ^ 2 :=
                sum_le_sum fun k _ ↦ (hω k).2
            _ ≤ N * b ^ 2 := by
                rw [sum_const, card_range, nsmul_eq_mul]
                gcongr
        · have hj' : ω ∉ E j := hnot j (Nat.lt_succ_of_le hj)
          simp only [hE_def, Set.mem_ofPred_eq, not_exists, not_le] at hj'
          refine (hj' n).trans_le ?_
          field_simp
          gcongr
          exact le_max_right _ _
    _ ≤ ∑ j ∈ range (J + 1), μ (E j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ range (J + 1), ENNReal.ofReal (δ / (J + 1)) := sum_le_sum fun j _ ↦ hE j
    _ = ENNReal.ofReal δ := by
        rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp

/-- **Freedman's inequality for deterministic combinations of martingale differences.** Let
`N k i` be `ℱ (k + 1)`-measurable, with `E[N k i | ℱ k] = 0` and `|N k i| ≤ B` almost surely,
for `i` in a finite type, and let `v k i` be deterministic weights with
`(∑ i, |v k i|) B ≤ b` for every `k < t`, where `b > 0`. Let `δ > 0`, `K = ⌈log₄ t⌉ + 1` and
`ℓ = max 1 (log (K / δ))`. With probability at least `1 - δ`,
`∑_{k < t} ∑ i, v k i N k i ≤ 3 √(W ℓ) + 2 b ℓ`, where
`W = ∑_{k < t} (∑ i, |v k i|) ∑ i, |v k i| E[N k i ^ 2 | ℱ k]`. -/
theorem measure_three_mul_sqrt_add_lt_sum_sum_mul_le [IsProbabilityMeasure μ] {ι : Type*}
    [Fintype ι] {N : ℕ → ι → Ω → ℝ} {B δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) (t : ℕ)
    (v : ℕ → ι → ℝ) (hN : ∀ k i, Measurable[ℱ (k + 1)] (N k i))
    (h_mean : ∀ k i, μ[N k i | ℱ k] =ᵐ[μ] 0) (h_bdd : ∀ k i, ∀ᵐ ω ∂μ, |N k i ω| ≤ B)
    (hvb : ∀ k < t, (∑ i, |v k i|) * B ≤ b) :
    μ {ω | 3 * √((∑ k ∈ range t, (∑ i, |v k i|) * ∑ i, |v k i| *
          μ[fun ω ↦ N k i ω ^ 2 | ℱ k] ω) * max 1 (log ((⌈logb 4 t⌉₊ + 1 : ℝ) / δ))) +
        2 * b * max 1 (log ((⌈logb 4 t⌉₊ + 1 : ℝ) / δ)) <
      ∑ k ∈ range t, ∑ i, v k i * N k i ω} ≤ ENNReal.ofReal δ := by
  have hNint (k : ℕ) (i : ι) : Integrable (N k i) μ :=
    .of_bound ((hN k i).mono (ℱ.le _) le_rfl).aestronglyMeasurable B
      ((h_bdd k i).mono fun ω hω ↦ (Real.norm_eq_abs _).trans_le hω)
  have hNint₂ (k : ℕ) (i : ι) : Integrable (fun ω ↦ N k i ω ^ 2) μ :=
    (memLp_of_bounded ((h_bdd k i).mono fun ω hω ↦ abs_le.1 hω)
      ((hN k i).mono (ℱ.le _) le_rfl).aestronglyMeasurable 2).integrable_sq
  -- the increments `X k = ∑ i, v k i N k i` for `k < t`, and `0` afterwards
  set X : ℕ → Ω → ℝ := fun k ω ↦ if k < t then ∑ i, v k i * N k i ω else 0 with hX_def
  have hXm (k : ℕ) : Measurable[ℱ (k + 1)] (X k) := by
    by_cases hk : k < t
    · simp only [hX_def, hk, ite_true]
      exact Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hN k i)
    · simp only [hX_def, hk, ite_false]
      exact measurable_const
  have hXmean (k : ℕ) : μ[X k | ℱ k] ≤ᵐ[μ] 0 := by
    by_cases hk : k < t
    · simp only [hX_def, hk, ite_true]
      filter_upwards [condExp_sum_const_mul (m := ℱ k) (v k) (hNint k),
        ae_all_iff.2 (h_mean k)] with ω h₁ h₂
      simp [h₁, h₂]
    · simp only [hX_def, hk, ite_false]
      rw [← Pi.zero_def, condExp_zero]
  have hXB (k : ℕ) : ∀ᵐ ω ∂μ, |X k ω| ≤ b := by
    filter_upwards [ae_all_iff.2 (h_bdd k)] with ω hω
    by_cases hk : k < t
    · simp only [hX_def, hk, ite_true]
      calc |∑ i, v k i * N k i ω| ≤ ∑ i, |v k i| * B := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hω i) (abs_nonneg _)
        _ = (∑ i, |v k i|) * B := by rw [sum_mul]
        _ ≤ b := hvb k hk
    · simp [hX_def, hk, hb.le]
  -- the conditional second moments of the increments
  have hW : ∀ᵐ ω ∂μ, ∀ k < t, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω ≤
      (∑ i, |v k i|) * ∑ i, |v k i| * μ[fun ω ↦ N k i ω ^ 2 | ℱ k] ω := by
    refine ae_all_iff.2 fun k ↦ ?_
    by_cases hk : k < t
    · simp only [hX_def, hk, ite_true]
      refine (condExp_sq_sum_mul_le (v k) (hNint₂ k) ?_).mono fun ω h _ ↦ h
      have hS : Measurable fun ω ↦ ∑ i, v k i * N k i ω :=
        Finset.measurable_sum _ fun i _ ↦ measurable_const.mul ((hN k i).mono (ℱ.le _) le_rfl)
      refine (memLp_of_bounded ((hXB k).mono fun ω hω ↦ abs_le.1 (?_ : |_| ≤ b))
        hS.aestronglyMeasurable 2).integrable_sq
      simpa only [hX_def, hk, ite_true] using hω
    · exact .of_forall fun ω h ↦ absurd h hk
  -- the peeled form of Freedman's inequality at time `t`
  refine (measure_mono_ae ?_).trans (measure_exists_three_mul_sqrt_add_lt_sum_le (ℱ := ℱ)
    (μ := μ) hb hδ t hXm hXmean hXB)
  filter_upwards [hW] with ω hω hbad
  refine ⟨t, le_rfl, ?_⟩
  have hsum : ∑ k ∈ range t, X k ω = ∑ k ∈ range t, ∑ i, v k i * N k i ω :=
    sum_congr rfl fun k hk ↦ by simp [hX_def, mem_range.1 hk]
  rw [hsum]
  refine lt_of_le_of_lt ?_ hbad
  gcongr with k hk
  exact hω k (mem_range.1 hk)

end Process

end LMLExplore
