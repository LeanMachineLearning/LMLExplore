/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegrable
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.Asymptotics.SpecificAsymptotics
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.MeasureTheory.Function.L1Space.Integrable
import LMLExplore.MeasureTheory.Integral.DominatedConvergence
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Layercake
import LMLExplore.Order.Filter.CountableInter
import LMLExplore.Probability.BorelCantelli
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.StrongLaw

/-!
# Strong laws: infinite means, the converse, sums, and products of i.i.d. factors

Under `Measure.infinitePi (fun _ : ℕ ↦ μ)`, the coordinates are i.i.d. of law `μ`, so Tau Ceti's
strong laws `TauCeti.Probability.strong_law_ae_infinitePi` (finite mean) and
`TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top` (infinite mean) apply to functions of
them. Combined, they give that the averages of `ψ + χ` along the coordinates tend to `+∞` when `ψ`
is integrable and `χ` has a positive part of infinite mean and a negative part of finite mean.

**The converse of the strong law.** Independent, identically distributed random variables in a
real normed space whose common law is not integrable have averages that diverge almost surely:
since `∫⁻ ‖X 0‖ ≤ ∑' n, P (n < ‖X 0‖)` (`MeasureTheory.lintegral_enorm_le_tsum_measure_lt`), the
independent events `{n < ‖X n‖}` have probabilities that are not summable, so infinitely many of
them occur (the second Borel–Cantelli lemma), while convergent averages force `(1/n) • X n → 0`.

**Normalized sums over finite sets.** For pairwise independent, square integrable real random
variables `X i`, finite sets `s k` of indices and real numbers `b k`, the centered sums
`∑ i ∈ s k, (X i - E[X i])` divided by `b k` tend to `0` almost surely if their variances
`(∑ i ∈ s k, Var[X i]) / b k ^ 2` are summable. The variables need not be identically distributed.

**Sums of identically distributed variables.** For pairwise independent, identically distributed
random variables `X k`, the mean distance between `∑ k < n, X k` and `n • E[X 0]` is `o(n)` when
they are integrable, with values in a Banach space, and the sums of real variables with
`E[X⁺] < E[X⁻] ≤ ∞` tend almost surely to `-∞`.

**Products of i.i.d. factors.** For pairwise independent, identically distributed factors
`X k : Ω → ℝ≥0∞`, the strong law for their logarithms gives the almost sure growth rate of the
product `∏ k < n, X k`: `(1/n) log (∏ k < n, X k)` tends to the mean `∫ᵉ log (X 0)` of the
logarithm, Statlib's extended integral, whenever that mean is defined (`EIntegrable`), also when
it is infinite. The lower bound needs no integrability at all. When the factors are i.i.d.
e-variables, the product is the wealth of a bettor who reinvests everything at each round, and the
mean `∫ᵉ log (X 0)` is the e-power of `X 0` [RW, Definition 3.11]. A positive e-power makes the
product tend to `∞` almost surely, so that the tests `{c < ∏ k < n, X k}` have power tending to
one, and, when the logarithm of `X 0` is `EIntegrable`, a negative e-power makes it tend to `0`,
with power tending to zero [RW, Proposition 3.12].

The file also complements Mathlib's truncations `ProbabilityTheory.truncation f A`, which zero
out the values of `f` outside `(-A, A]` in the proof of the strong law: an integrable function is
the limit of its truncations in `L¹`, at the rate `1 / A` when it is square-integrable.

## Main statements

* `ProbabilityTheory.ae_not_tendsto_average_of_not_integrable`: **the converse of the strong law**:
  for independent, identically distributed random variables in a real normed space that are not
  integrable, the averages diverge almost surely.
* `ProbabilityTheory.ae_tendsto_average_add_atTop_infinitePi`: if `ψ` is integrable and `χ` is
  measurable, with a negative part of finite mean and a positive part of infinite mean, then
  almost surely the averages of `ψ (x i) + χ (x i)` tend to `+∞`.
* `ProbabilityTheory.ae_tendsto_inv_mul_sum_sub_of_summable_variance`: for pairwise independent,
  square integrable `X i`, if `∑ k, (∑ i ∈ s k, Var[X i]) / b k ^ 2` converges, then almost surely
  `(1 / b k) ∑ i ∈ s k, (X i - E[X i]) → 0`.
* `ProbabilityTheory.tendsto_integral_norm_sum_sub_div`: for pairwise independent, identically
  distributed and integrable `X k` in a Banach space, `E ‖∑ k < n, X k - n • E[X 0]‖ / n → 0`.
* `ProbabilityTheory.ae_tendsto_sum_atBot`: for pairwise independent, identically distributed real
  `X k` with `E[X⁺] < E[X⁻] ≤ ∞`, almost surely `∑ k < n, X k → -∞`.
* `ProbabilityTheory.ae_eintegral_log_le_liminf_log_prod_div`: almost surely,
  `∫ᵉ log (X 0) ≤ liminf (1/n) log (∏ k < n, X k)`, with no integrability assumption.
* `ProbabilityTheory.ae_limsup_log_prod_div_le_eintegral_log`: almost surely,
  `limsup (1/n) log (∏ k < n, X k) ≤ ∫ᵉ log (X 0)` when the logarithm of `X 0` is `EIntegrable`.
* `ProbabilityTheory.ae_tendsto_log_prod_div_eintegral_log`: when the logarithm of `X 0` is
  `EIntegrable`, almost surely `(1/n) log (∏ k < n, X k) → ∫ᵉ log (X 0)`.
* `ProbabilityTheory.ae_tendsto_log_prod_div_infinitePi`,
  `ProbabilityTheory.ae_forall_tendsto_log_prod_add_div_infinitePi`: the same for the factors
  `f (x k)` along the coordinates of `μ ^ ℕ`, and, almost surely for every `s`, for the factors
  `f (x (s + k))` that follow time `s`.
* `ProbabilityTheory.ae_tendsto_prod_top_of_eintegral_log_pos`,
  `ProbabilityTheory.tendsto_measure_lt_prod_of_eintegral_log_pos`: if `0 < ∫ᵉ log (X 0)`, the
  product tends to `∞` almost surely, and `P (c < ∏ k < n, X k) → 1` for every finite `c`
  [RW, Proposition 3.12].
* `ProbabilityTheory.ae_tendsto_prod_zero_of_eintegral_log_neg`,
  `ProbabilityTheory.tendsto_measure_lt_prod_of_eintegral_log_neg`: if `∫ᵉ log (X 0) < 0` and the
  logarithm of `X 0` is `EIntegrable`, the product tends to `0` almost surely, and
  `P (c < ∏ k < n, X k) → 0` for every `c ≠ 0` [RW, Proposition 3.12].
* `ProbabilityTheory.tendsto_integral_abs_sub_truncation`: for an integrable `f`,
  `∫ |f - truncation f A| → 0` as `A → ∞`.
* `ProbabilityTheory.integral_abs_sub_truncation_le`: for a square-integrable `f` and `A > 0`,
  `∫ |f - truncation f A| ≤ (∫ f ^ 2) / A`.

## Implementation notes

The lower bound applies the strong law of large numbers to the logarithm truncated above,
`ENNReal.truncLog c`, at a level `c` where its mean is close to `∫ᵉ log (X 0)`
(`MeasureTheory.exists_integrable_truncLog_lt_integral`), which needs no moment beyond the
finiteness of the mean of the negative part of the logarithm. The upper bound is the lower bound
for the inverses `(X k)⁻¹`, whose logarithms are `-log (X k)`. Independence is only used through
the strong law, so pairwise independence suffices, and no measurability of the factors is
assumed beyond the almost everywhere measurability that their identical distribution carries.

`ProbabilityTheory.ae_tendsto_inv_mul_sum_sub_of_summable_variance` generalizes a step of the proof
in `EValuesResearch/ForLMLExplore/Probability/Independence/IteratedLogarithm.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the variables are i.i.d. and the sets are
initial segments of `ℕ`. `ProbabilityTheory.tendsto_integral_norm_sum_sub_div` and
`ProbabilityTheory.ae_tendsto_sum_atBot` generalize two lemmas of
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Sums.lean` in the same repository, for
real functions of the coordinates of a product measure.
`ProbabilityTheory.ae_tendsto_log_prod_div_infinitePi` and
`ProbabilityTheory.ae_forall_tendsto_log_prod_add_div_infinitePi` are adapted from a private lemma
of `EValuesResearch/ForLMLExplore/EValues/TestSupermartingale/BetAfterVisits.lean` in the same
repository, at the same commit.

## References

* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, Definition 3.11 and Proposition 3.12.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-- **The strong law of large numbers with an infinite mean along the coordinates of `μ^ℕ`.** If
`ψ` is integrable, and `χ` has a negative part of finite mean and a positive part of infinite mean,
the averages of `ψ + χ` along the coordinates tend to `+∞` almost surely. -/
theorem ae_tendsto_average_add_atTop_infinitePi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {ψ χ : α → ℝ} (hψ : Integrable ψ μ) (hχ : Measurable χ)
    (hneg : ∫⁻ e, ENNReal.ofReal (-χ e) ∂μ ≠ ⊤) (hpos : ∫⁻ e, ENNReal.ofReal (χ e) ∂μ = ⊤) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ μ),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (ψ (x i) + χ (x i))) atTop
        atTop := by
  have h0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi μ hψ,
    TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top
      (fun i (x : ℕ → α) ↦ χ (x i))
      (fun i j hij ↦ (iIndepFun_comp_eval_infinitePi fun _ ↦ hχ.aemeasurable).indepFun hij)
      (fun i ↦ (μ.identDistrib_eval_infinitePi i 0).comp hχ)
      (by simpa only [h0.lintegral_comp (f := fun e ↦ ENNReal.ofReal (-χ e)) (by fun_prop)]
        using hneg)
      (by simpa only [h0.lintegral_comp (f := fun e ↦ ENNReal.ofReal (χ e)) (by fun_prop)]
        using hpos)] with x hψx hχx
  simp_rw [smul_eq_mul] at hψx
  simp_rw [Finset.sum_add_distrib, mul_add]
  exact hψx.add_atTop (by simpa only [div_eq_inv_mul] using hχx)

/-- **The converse of the strong law of large numbers.** For independent, identically distributed
random variables `X n` in a real normed space that are not integrable, almost surely their averages
`(1/n) ∑ i < n, X i` do not converge. -/
theorem ae_not_tendsto_average_of_not_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X : ℕ → Ω → E} (hX : AEStronglyMeasurable (X 0) μ)
    (hindep : iIndepFun X μ) (hident : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (hint : ¬ Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, ¬ ∃ c : E,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 c) := by
  -- the independent events `{n < ‖X n‖}`, of probabilities `μ {n < ‖X 0‖}` that are not summable
  have hlt (n : ℕ) : MeasurableSet {y : E | (n : ℝ) < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  have hsum : ∑' n : ℕ, μ (X n ⁻¹' {y | (n : ℝ) < ‖y‖}) = ∞ := by
    rw [tsum_congr fun n ↦ (hident n).measure_mem_eq (hlt n)]
    exact not_lt_top_iff.1 fun hlt_top ↦
      hint ⟨hX, (lintegral_enorm_le_tsum_measure_lt hX).trans_lt hlt_top⟩
  -- by the second Borel–Cantelli lemma, almost surely `n < ‖X n‖` for infinitely many `n`
  filter_upwards [hindep.ae_frequently_mem_of_tsum_eq_top
    (fun n ↦ (hident n).aemeasurable_fst) hlt hsum] with ω hω
  rintro ⟨c, hc⟩
  -- convergent averages force `‖X n ω‖ < n` eventually
  have h0 := LMLExplore.tendsto_inv_natCast_smul_of_tendsto_average hc
  obtain ⟨n, hn, hn0, hnY⟩ := (hω.and_eventually ((eventually_ne_atTop 0).and
    (h0.norm.eventually (gt_mem_nhds (by simp : ‖(0 : E)‖ < 1))))).exists
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_one₀ hpos] at hnY
  exact lt_asymm hn hnY

/-- For pairwise independent, square integrable real random variables `X i`, finite sets `s k` of
indices and real numbers `b k`, almost surely `(1 / b k) ∑ i ∈ s k, (X i - E[X i])` tends to `0`
as `k → ∞`, if the variances `(∑ i ∈ s k, Var[X i]) / b k ^ 2` of these sums are summable. -/
theorem ae_tendsto_inv_mul_sum_sub_of_summable_variance {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ) {s : ℕ → Finset ι} {b : ℕ → ℝ}
    (hvar : Summable fun k ↦ (∑ i ∈ s k, Var[X i; μ]) / b k ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ (b k)⁻¹ * ∑ i ∈ s k, (X i ω - μ[X i])) atTop (𝓝 0) := by
  have hY (k : ℕ) : MemLp (fun ω ↦ (b k)⁻¹ * ∑ i ∈ s k, X i ω) 2 μ :=
    (memLp_finsetSum _ fun i _ ↦ hX i).const_mul _
  have hYv (k : ℕ) :
      Var[fun ω ↦ (b k)⁻¹ * ∑ i ∈ s k, X i ω; μ] = (∑ i ∈ s k, Var[X i; μ]) / b k ^ 2 := by
    rw [variance_const_mul, ← Finset.sum_fn, IndepFun.variance_sum (fun i _ ↦ hX i)
      fun i _ j _ hij ↦ hindep hij, inv_pow, inv_mul_eq_div]
  filter_upwards [TauCeti.Probability.ae_tendsto_sub_integral_of_summable_variance hY
    (by simpa only [hYv] using hvar)] with ω hω
  refine hω.congr fun k ↦ ?_
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hX i).integrable one_le_two,
    Finset.sum_sub_distrib, mul_sub]

/-- The truncations of an integrable function tend to it in `L¹`: `∫ |f - truncation f A| → 0`
as `A → ∞`, by dominated convergence (compare `tendsto_integral_truncation`). -/
theorem tendsto_integral_abs_sub_truncation {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun A ↦ ∫ x, |f x - truncation f A x| ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := μ)
    (F := fun A x ↦ |f x - truncation f A x|) (f := fun _ ↦ 0) (fun x ↦ 2 * |f x|)
    (Eventually.of_forall fun A ↦ (hf.aestronglyMeasurable.sub
      hf.aestronglyMeasurable.truncation).norm)
    (Eventually.of_forall fun A ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add_right (abs_truncation_le_abs_self f A x) _))
    (hf.abs.const_mul 2) (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
      ((eventually_gt_atTop |f x|).mono fun A hA ↦ by simp [truncation_eq_self hA]))
  simpa using h

/-- The error of the truncation at a level `A > 0` is at most `f x ^ 2 / A`: it vanishes on
`(-A, A]`, and elsewhere it is `|f x|`, with `A ≤ |f x|`. -/
theorem abs_sub_truncation_le_sq_div {α : Type*} (f : α → ℝ) {A : ℝ} (hA : 0 < A) (x : α) :
    |f x - truncation f A x| ≤ f x ^ 2 / A := by
  by_cases hx : f x ∈ Set.Ioc (-A) A
  · rw [truncation, Function.comp_apply, Set.indicator_of_mem hx, id_eq, sub_self, abs_zero]
    positivity
  · have hle : A ≤ |f x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        exact hx.le
    rw [truncation, Function.comp_apply, Set.indicator_of_notMem hx, sub_zero, le_div_iff₀ hA,
      ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

/-- For a square-integrable `f` and a level `A > 0`, `∫ |f - truncation f A| ≤ (∫ f ^ 2) / A`. -/
theorem integral_abs_sub_truncation_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {A : ℝ} (hA : 0 < A) :
    ∫ x, |f x - truncation f A x| ∂μ ≤ (∫ x, f x ^ 2 ∂μ) / A := by
  rw [← integral_div]
  exact integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _) (hf.integrable_sq.div_const A)
    (ae_of_all _ fun x ↦ abs_sub_truncation_le_sq_div f hA x)

/-! ### Sums of identically distributed variables: mean deviation, negative drift -/

section Sum

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The law of large numbers in `L¹`, for the sums**: for pairwise independent, identically
distributed and integrable random variables `X k` in a Banach space, the mean distance between
`∑ k < n, X k` and `n • E[X 0]` is negligible with respect to `n`. -/
theorem tendsto_integral_norm_sum_sub_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}
    (hint : Integrable (X 0) μ) (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Tendsto (fun n : ℕ ↦ (∫ ω, ‖∑ k ∈ Finset.range n, X k ω - (n : ℝ) • μ[X 0]‖ ∂μ) / n)
      atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (strong_law_Lp le_rfl ENNReal.one_ne_top X (memLp_one_iff_integrable.2 hint) hindep hident)
  refine (h.congr' ?_).trans_eq (by simp)
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hsum : Integrable (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) μ :=
    integrable_finsetSum _ fun k _ ↦ (hident k).integrable_iff.2 hint
  have hm : AEStronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω - μ[X 0]) μ :=
    (hsum.smul _).aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm,
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have h (x y : E) : (n : ℝ)⁻¹ • x - y = (n : ℝ)⁻¹ • (x - (n : ℝ) • y) := by
    rw [smul_sub, inv_smul_smul₀ (by positivity)]
  simp only
  rw [h, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]

/-- **The random walks with a negative drift tend to `-∞`**: for pairwise independent, identically
distributed real random variables with `E[X⁺] < E[X⁻] ≤ ∞`, the partial sums tend almost surely to
`-∞`. The negative part may have an infinite mean. -/
theorem ae_tendsto_sum_atBot [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hdrift : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂μ < ∫⁻ ω, ENNReal.ofReal (-X 0 ω) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, X k ω) atTop atBot := by
  have hpos : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂μ ≠ ∞ := hdrift.ne_top
  by_cases hneg : ∫⁻ ω, ENNReal.ofReal (-X 0 ω) ∂μ = ∞
  · -- the averages of `-X k` tend to `∞`
    have h := TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top (fun k ω ↦ -X k ω)
      (fun i j hij ↦ (hindep hij).comp measurable_neg measurable_neg)
      (fun i ↦ (hident i).comp measurable_neg) (by simpa using hpos) hneg
    filter_upwards [h] with ω hω
    rw [← tendsto_neg_atTop_iff]
    refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hω).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [field, Finset.sum_neg_distrib]
  · -- the averages tend to the mean, which is negative
    have hint : Integrable (X 0) μ :=
      integrable_of_lintegral_ofReal_ne_top (hident 0).aemeasurable_fst.aestronglyMeasurable
        hpos hneg
    have hmean : μ[X 0] < 0 := (integral_neg_iff_lintegral_ofReal_lt hint).2 hdrift
    filter_upwards [strong_law_ae_real X hint hindep hident] with ω hω
    refine (tendsto_natCast_atTop_atTop.atTop_mul_neg hmean hω).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    field_simp

end Sum

/-! ### The growth rate of products of i.i.d. factors -/

section Product

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ≥0∞}

/-- Almost surely, `liminf (1/n) log (∏ k < n, X k)` is at least a real `a` below the mean
`∫ᵉ log (X 0)`. -/
private lemma ae_coe_le_liminf_log_prod_div (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) {a : ℝ}
    (ha : (a : EReal) < ∫ᵉ x, ENNReal.log (X 0 x) ∂μ) :
    ∀ᵐ ω ∂μ, (a : EReal) ≤
      liminf (fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, X k ω) / (n : EReal)) atTop := by
  have hX0 : AEMeasurable (X 0) μ := (hident 0).aemeasurable_fst
  have hneg : ∫⁻ x, (-ENNReal.log (X 0 x)).toENNReal ∂μ ≠ ∞ :=
    lintegral_toENNReal_neg_ne_top_of_eintegral_ne_bot (ne_bot_of_gt ha)
  -- truncate the logarithm on the law `ν` of `X 0`, where the identity is measurable
  set ν := μ.map (X 0)
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hX0).2 inferInstance
  have hnegν : ∫⁻ x, (-ENNReal.log x).toENNReal ∂ν ≠ ∞ := by
    rwa [lintegral_map' (by fun_prop) hX0]
  have haν : (a : EReal) < ∫ᵉ x, ENNReal.log x ∂ν := by
    rwa [eintegral_map' (by fun_prop) hX0]
  obtain ⟨c, hci, hlt⟩ := exists_integrable_truncLog_lt_integral measurable_id hnegν haν
  have hgm := ENNReal.measurable_truncLog c
  simp only [id_eq] at hci hlt
  rw [integral_map hX0 hgm.aestronglyMeasurable] at hlt
  -- the strong law for the truncated logarithms of the factors
  have hslln := strong_law_ae_real (fun k ω ↦ ENNReal.truncLog c (X k ω))
    ((integrable_map_measure hgm.aestronglyMeasurable hX0).1 hci)
    (fun i j hij ↦ (hindep hij).comp hgm hgm) (fun i ↦ (hident i).comp hgm)
  -- the factors are almost surely nonzero, since the mean of the logarithm is not `⊥`
  have hne : ∀ᵐ ω ∂μ, ∀ k, X k ω ≠ 0 := ae_all_iff.2 fun k ↦ (hident k).symm.ae_snd
    (measurableSet_singleton 0).compl
    ((ae_ne_bot_of_eintegral_ne_bot (by fun_prop) (ne_bot_of_gt ha)).mono fun x hx ↦ by
      simpa using hx)
  filter_upwards [hslln, hne] with ω hω hω0
  exact (EReal.coe_le_coe_iff.2 hlt.le).trans (EReal.le_liminf_div_natCast_of_le hω
    (.of_forall fun n ↦ ENNReal.sum_truncLog_le_log_prod _ c fun k _ ↦ hω0 k))

/-- **The growth rate of a product of i.i.d. factors is at least the mean of their logarithm.**
For pairwise independent, identically distributed `X k : Ω → ℝ≥0∞`, almost surely
`∫ᵉ log (X 0) ≤ liminf (1/n) log (∏ k < n, X k)`, with Statlib's extended integral on the left.
No integrability is assumed: when the positive and negative parts of `log (X 0)` both have
infinite means, the left side is `⊥`. -/
theorem ae_eintegral_log_le_liminf_log_prod_div
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∫ᵉ x, ENNReal.log (X 0 x) ∂μ ≤
      liminf (fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, X k ω) / (n : EReal)) atTop :=
  EReal.eventually_le_of_forall_coe_lt fun _ ha ↦ ae_coe_le_liminf_log_prod_div hindep hident ha

/-- **The growth rate of a product of i.i.d. factors is at most the mean of their logarithm.**
For pairwise independent, identically distributed `X k : Ω → ℝ≥0∞` whose logarithm is
`EIntegrable` (its positive or its negative part has a finite mean), almost surely
`limsup (1/n) log (∏ k < n, X k) ≤ ∫ᵉ log (X 0)`. -/
theorem ae_limsup_log_prod_div_le_eintegral_log
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX : EIntegrable (fun x ↦ ENNReal.log (X 0 x)) μ) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, X k ω) / (n : EReal))
      atTop ≤ ∫ᵉ x, ENNReal.log (X 0 x) ∂μ := by
  -- if the positive part of the logarithm has an infinite mean, the mean is `⊤`
  by_cases hpos : ∫⁻ x, (ENNReal.log (X 0 x)).toENNReal ∂μ = ∞
  · have hneg : ∫⁻ x, (-ENNReal.log (X 0 x)).toENNReal ∂μ ≠ ∞ := hX.resolve_left (not_not.2 hpos)
    have htop : ∫ᵉ x, ENNReal.log (X 0 x) ∂μ = ⊤ := by
      rw [eintegral, hpos, ← ENNReal.coe_toNNReal hneg]
      exact EReal.top_sub_coe _
    rw [htop]
    exact ae_of_all _ fun _ ↦ le_top
  -- otherwise the factors are almost surely finite
  have hne : ∀ᵐ ω ∂μ, ∀ k, X k ω ≠ ∞ := ae_all_iff.2 fun k ↦ (hident k).symm.ae_snd
    (measurableSet_singleton ∞).compl
    (ae_ne_top_of_lintegral_toENNReal_log_ne_top (hident 0).aemeasurable_fst hpos)
  -- and the lower bound for the inverses `(X k)⁻¹`, of logarithms `-log (X k)`, concludes
  have hinv := ae_eintegral_log_le_liminf_log_prod_div (X := fun k ω ↦ (X k ω)⁻¹)
    (fun i j hij ↦ (hindep hij).comp measurable_inv measurable_inv)
    (fun i ↦ (hident i).comp measurable_inv)
  have hmean : ∫ᵉ x, ENNReal.log (X 0 x)⁻¹ ∂μ = -∫ᵉ x, ENNReal.log (X 0 x) ∂μ := by
    simp_rw [ENNReal.log_inv]
    exact eintegral_neg hX
  filter_upwards [hinv, hne] with ω hω hω'
  have hseq : (fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, (X k ω)⁻¹) / (n : EReal)) =
      -fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, X k ω) / (n : EReal) := by
    ext n
    rw [← ENNReal.prod_inv_distrib fun i _ j _ _ ↦ .inr (hω' j), ENNReal.log_inv, Pi.neg_apply,
      EReal.neg_div]
  rwa [hmean, hseq, EReal.liminf_neg, EReal.neg_le_neg_iff] at hω

/-- **The strong law for products of i.i.d. factors.** For pairwise independent, identically
distributed `X k : Ω → ℝ≥0∞` whose logarithm is `EIntegrable`, almost surely
`(1/n) log (∏ k < n, X k)` tends to `∫ᵉ log (X 0)`, also when this mean is `⊤` or `⊥`. For i.i.d.
e-variables, this is the growth rate of the product as the e-power of `X 0` [RW, Definition 3.11
and the remark that precedes Proposition 3.12]. -/
theorem ae_tendsto_log_prod_div_eintegral_log
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX : EIntegrable (fun x ↦ ENNReal.log (X 0 x)) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, X k ω) / (n : EReal)) atTop
      (𝓝 (∫ᵉ x, ENNReal.log (X 0 x) ∂μ)) := by
  filter_upwards [ae_eintegral_log_le_liminf_log_prod_div hindep hident,
    ae_limsup_log_prod_div_le_eintegral_log hindep hident hX] with ω h1 h2
  exact tendsto_of_le_liminf_of_limsup_le h1 h2

/-- **The strong law for products along the coordinates of `ν^ℕ`.** For an almost everywhere
measurable `f : α → ℝ≥0∞` whose logarithm is `EIntegrable` for a probability measure `ν`, almost
surely `(1/n) log (∏ k < n, f (x k))` tends to `∫ᵉ log f ∂ν`. -/
theorem ae_tendsto_log_prod_div_infinitePi {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : AEMeasurable f ν)
    (hfν : EIntegrable (fun a ↦ ENNReal.log (f a)) ν) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ ν),
      Tendsto (fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, f (x k)) / (n : EReal)) atTop
        (𝓝 (∫ᵉ a, ENNReal.log (f a) ∂ν)) := by
  have hmap (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).map_eq
  have heval (i : ℕ) : AEMeasurable (fun x : ℕ → α ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (measurable_pi_apply i).aemeasurable
  have hf' (i : ℕ) : AEMeasurable f ((Measure.infinitePi fun _ : ℕ ↦ ν).map fun x ↦ x i) := by
    rwa [hmap i]
  have hlog : AEMeasurable (fun a ↦ ENNReal.log (f a))
      ((Measure.infinitePi fun _ : ℕ ↦ ν).map fun x ↦ x 0) :=
    ENNReal.measurable_log.comp_aemeasurable (hf' 0)
  have hint : EIntegrable (fun x : ℕ → α ↦ ENNReal.log (f (x 0)))
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    (eintegrable_map (heval 0) hlog).1 (by rwa [hmap 0])
  have h := ae_tendsto_log_prod_div_eintegral_log (X := fun i (x : ℕ → α) ↦ f (x i))
    (fun i j hij ↦ (iIndepFun_comp_eval_infinitePi fun _ ↦ hf).indepFun hij)
    (fun i ↦ (ν.identDistrib_eval_infinitePi i 0).comp_of_aemeasurable (hf' i)) hint
  rwa [← eintegral_map' hlog (heval 0), hmap 0] at h

/-- **The strong law for products after any time.** For an almost everywhere measurable
`f : α → ℝ≥0∞` whose logarithm is `EIntegrable` for a probability measure `ν`, almost surely, for
every `s`, `(1/n) log (∏ k < n, f (x (s + k)))` tends to `∫ᵉ log f ∂ν` as `n → ∞`, along the
coordinates `x k` of `ν^ℕ`. -/
theorem ae_forall_tendsto_log_prod_add_div_infinitePi {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ≥0∞} (hf : AEMeasurable f ν)
    (hfν : EIntegrable (fun a ↦ ENNReal.log (f a)) ν) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∀ s : ℕ,
      Tendsto (fun n : ℕ ↦ ENNReal.log (∏ k ∈ Finset.range n, f (x (s + k))) / (n : EReal)) atTop
        (𝓝 (∫ᵉ a, ENNReal.log (f a) ∂ν)) := by
  refine ae_all_iff.2 fun s ↦ ?_
  -- the shifts preserve the law of the sequence
  filter_upwards [(measurePreserving_shift_iterate ν s).quasiMeasurePreserving.ae
    (ae_tendsto_log_prod_div_infinitePi hf hfν)] with x hx
  simpa [TauCeti.Probability.shift_iterate_apply, add_comm] using hx

/-- **A positive e-power makes the product tend to `∞`** [RW, Proposition 3.12]. For pairwise
independent, identically distributed `X k : Ω → ℝ≥0∞` with `0 < ∫ᵉ log (X 0)`, almost surely
`∏ k < n, X k → ∞`. -/
theorem ae_tendsto_prod_top_of_eintegral_log_pos
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hpos : 0 < ∫ᵉ x, ENNReal.log (X 0 x) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, X k ω) atTop (𝓝 ∞) := by
  filter_upwards [ae_eintegral_log_le_liminf_log_prod_div hindep hident] with ω hω
  exact ENNReal.tendsto_nhds_top_of_liminf_log_div_pos (hpos.trans_le hω)

/-- **A negative e-power makes the product tend to `0`** [RW, Proposition 3.12]. For pairwise
independent, identically distributed `X k : Ω → ℝ≥0∞` whose logarithm is `EIntegrable`, with
`∫ᵉ log (X 0) < 0`, almost surely `∏ k < n, X k → 0`. -/
theorem ae_tendsto_prod_zero_of_eintegral_log_neg
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX : EIntegrable (fun x ↦ ENNReal.log (X 0 x)) μ)
    (hneg : ∫ᵉ x, ENNReal.log (X 0 x) ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  filter_upwards [ae_limsup_log_prod_div_le_eintegral_log hindep hident hX] with ω hω
  exact ENNReal.tendsto_nhds_zero_of_limsup_log_div_neg (hω.trans_lt hneg)

/-- The probabilities of the events `{c < ∏ k < n, X k}` tend to the probability of a measurable
set `A` when, almost surely, these events eventually contain `ω` exactly when `A` does. The factors
need only be almost everywhere measurable. -/
private lemma tendsto_measure_lt_prod_of_ae_eventually (hX : ∀ k, AEMeasurable (X k) μ)
    {c : ℝ≥0∞} {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, c < ∏ k ∈ Finset.range n, X k ω ↔ ω ∈ A) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < ∏ k ∈ Finset.range n, X k ω}) atTop (𝓝 (μ A)) := by
  -- replace the factors by measurable versions
  have hY : ∀ᵐ ω ∂μ, ∀ k, X k ω = (hX k).mk (X k) ω := ae_all_iff.2 fun k ↦ (hX k).ae_eq_mk
  have hset (n : ℕ) : μ {ω | c < ∏ k ∈ Finset.range n, X k ω} =
      μ {ω | c < ∏ k ∈ Finset.range n, (hX k).mk (X k) ω} := by
    refine measure_congr (eventuallyEqSet_iff.2 (hY.mono fun ω hω ↦ ?_))
    simp only [Set.mem_ofPred_eq, hω]
  simp_rw [hset]
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA
    (fun n ↦ measurableSet_lt measurable_const
      (Finset.measurable_prod _ fun k _ ↦ (hX k).measurable_mk)) ?_
  filter_upwards [h, hY] with ω hω hωY
  simpa only [← hωY] using hω

/-- **Consistency of the tests of a product with a positive e-power** [RW, Proposition 3.12]. For
pairwise independent, identically distributed `X k : Ω → ℝ≥0∞` with `0 < ∫ᵉ log (X 0)`, the
probability that `∏ k < n, X k` exceeds a finite level `c` tends to `1`. -/
theorem tendsto_measure_lt_prod_of_eintegral_log_pos
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hpos : 0 < ∫ᵉ x, ENNReal.log (X 0 x) ∂μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < ∏ k ∈ Finset.range n, X k ω}) atTop (𝓝 1) := by
  rw [← measure_univ (μ := μ)]
  refine tendsto_measure_lt_prod_of_ae_eventually (fun k ↦ (hident k).aemeasurable_fst)
    MeasurableSet.univ ?_
  filter_upwards [ae_tendsto_prod_top_of_eintegral_log_pos hindep hident hpos] with ω hω
  filter_upwards [hω.eventually (lt_mem_nhds hc.lt_top)] with n hn
  simpa using hn

/-- **The tests of a product with a negative e-power have power tending to `0`** [RW,
Proposition 3.12]. For pairwise independent, identically distributed `X k : Ω → ℝ≥0∞` whose
logarithm is `EIntegrable`, with `∫ᵉ log (X 0) < 0`, the probability that `∏ k < n, X k` exceeds
a level `c ≠ 0` tends to `0`. -/
theorem tendsto_measure_lt_prod_of_eintegral_log_neg
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX : EIntegrable (fun x ↦ ENNReal.log (X 0 x)) μ)
    (hneg : ∫ᵉ x, ENNReal.log (X 0 x) ∂μ < 0) {c : ℝ≥0∞} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ μ {ω | c < ∏ k ∈ Finset.range n, X k ω}) atTop (𝓝 0) := by
  rw [← measure_empty (μ := μ)]
  refine tendsto_measure_lt_prod_of_ae_eventually (fun k ↦ (hident k).aemeasurable_fst)
    MeasurableSet.empty ?_
  filter_upwards [ae_tendsto_prod_zero_of_eintegral_log_neg hindep hident hX hneg] with ω hω
  filter_upwards [hω.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hc))] with n hn
  simpa using hn.le

end Product

end ProbabilityTheory
