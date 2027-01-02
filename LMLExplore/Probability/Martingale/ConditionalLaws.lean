/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Process.ConditionalLaws
import LMLExplore.Algebra.Order.BigOperators.Expect
import LMLExplore.Algebra.Order.Group.Indicator
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Probability.Martingale.ExactVille
import LMLExplore.Probability.Martingale.LikelihoodRatio.Predictor
import LMLExplore.Probability.Moments.KLChernoff

/-!
# Inequalities of Ville and Freedman after a time, through the conditional laws

Let `X` be a sequence of observations adapted to a filtration `ℱ`, with conditional laws `G`
(`ProbabilityTheory.HasCondLaws`): `G k` is the law of `X k` given the past `ℱ k`. For `k ≥ m`, let
`f k` be a function of the past `ℱ k` and of an observation, with values in `[0, ∞]` and
`∫⁻ x, f k ω x ∂(G k ω) ≤ 1` almost surely. The products `∏ k ∈ [m, n), f k (X k)` are a test
supermartingale, and Ville's inequality bounds the probability that they ever reach a level,
*conditionally on the past at the time `m`*: for every level `c` known at the time `m` and every
event `s` of `ℱ m`, `P (s ∩ {∃ n ≥ m, c ≤ ∏ k ∈ [m, n), f k (X k)}) ≤ ∫⁻ ω in s, (c ω)⁻¹ ∂P`. As `s`
ranges over `ℱ m`, this bounds the conditional probability given `ℱ m` by `c⁻¹`.

For functions `f k` with `f k (X k) ∈ [0, 1]` and conditional means `p k`, the choice
`exp (t f k - log (1 - p k + p k exp t))` gives an exponential inequality for the sum
`N = ∑ k ∈ [m, n), f k (X k)`, simultaneously for all `n ≥ m`. It implies two forms of Freedman's
inequality for `N - A`, where `A = ∑ k ∈ [m, n), p k`: one with the sum of the conditional Bernoulli
variances `p k (1 - p k)`, and one with the *observed variance* `N (1 - N / T)`, where `T = n - m`
is the number of observations. It also implies the inequality of the Poisson laws, for
`t N - (exp t - 1) A`, and with it a bound on `|N - A|` that depends on the *observed sum* `N` only,
and the two tail bounds of the Poisson laws: for `a > 0` and `x > 0`, the probability that `N ≥ x`
and `A ≤ a`, if `a ≤ x`, or that `N ≤ x` and `A ≥ a`, if `x ≤ a`, is at most
`exp (-(x log (x / a) - x + a))`.
The case of the indicator functions of random sets `B k`, known at the time `k`, is stated
separately: `N` is the number of observations with `X k ∈ B k`, and `p k = G k (B k)`. A random set
known at the time `m` is the case of a constant sequence `B`.

## Main statements

In the namespace `ProbabilityTheory.HasCondLaws`:

* `isTestSupermartingale_prod_Ico`: the products `∏ k ∈ [m, n), f k (X k)` form a test
  supermartingale.
* `measure_inter_exists_le_prod_le`: Ville's inequality for these products, conditionally on the
  past at the time `m`.
* `measure_inter_exists_le_sum_mul_sub_log_le`: the exponential inequality for the sums of the
  `f k (X k) ∈ [0, 1]`, at any real parameter `t`.
* `measure_inter_exists_add_sum_le_mul_sum_le`: the same inequality with any upper bounds `c k` in
  place of `log (1 - p k + p k exp t)`.
* `measure_inter_exists_add_mul_sum_le_mul_sub_le`: Freedman's inequality with the sum of the
  conditional Bernoulli variances.
* `measure_inter_exists_mul_mul_one_sub_div_add_le_mul_abs_sub_le`: Freedman's inequality with the
  observed variance.
* `measure_inter_exists_add_mul_sum_le_mul_sum_le`: the inequality of the Poisson laws, the case
  `c k = (exp t - 1) p k`.
* `measure_inter_exists_mul_sum_add_le_mul_add_abs_sub_le`: the two-sided bound on `|N - A|` in
  terms of `N`, at a parameter `lam ≥ 0`.
* `measure_inter_exists_le_sum_and_sum_le_le`, `measure_inter_exists_sum_le_and_le_sum_le`: the
  upper tail bound of the Poisson laws, for `0 < a ≤ x`, and the lower one, for `0 < x ≤ a`.
* `measure_inter_exists_le_sum_mul_indicator_sub_log_le`,
  `measure_inter_exists_add_mul_sum_le_mul_indicator_sub_le`,
  `measure_inter_exists_mul_mul_one_sub_div_add_le_mul_abs_indicator_sub_le`,
  `measure_inter_exists_add_mul_sum_le_mul_sum_indicator_le`,
  `measure_inter_exists_mul_sum_indicator_add_le_mul_add_abs_sub_le`,
  `measure_inter_exists_le_sum_indicator_and_sum_le_le`,
  `measure_inter_exists_sum_indicator_le_and_le_sum_le`: the exponential inequality at a parameter
  `t`, the two forms of Freedman's inequality, the inequality of the Poisson laws, the two-sided
  bound and the two tail bounds of the Poisson laws, for the number of observations in predictable
  random sets.

## Implementation notes

* The conditional means `p k` of the `f k (X k)` are arguments of the inequalities for functions,
  with the hypothesis `∫ x, f k ω x ∂(G k ω) = p k ω` almost surely, so that any version of these
  means can be used.
* The probabilities of the events `s ∩ {∃ n ≥ m, …}` are bounded for the level `ℓ : Ω → ℝ` known
  at the time `m` by `∫⁻ ω in s, exp (-ℓ ω) ∂P`. For a constant level, this is `exp (-ℓ) P s`.
* `LMLExplore.measure_exists_le_mul_sum_sub_mul_sum_condExp_sq_le`, in
  `LMLExplore/Probability/Martingale/Freedman.lean`, is Freedman's inequality for real variables
  bounded above, with their conditional second moments, from the time `0`.
* The statements are adapted from
  `EValuesResearch/ForLMLExplore/Probability/Process/ConditionalVille.lean`,
  `EValuesResearch/ForLMLExplore/Probability/Process/ConditionalFreedman.lean` and
  `EValuesResearch/Results/DistributionBands/Chaining.lean` in `RemyDegenne/evalues_research` at
  commit `6db2ef6`. The two tail bounds of the Poisson laws replace, in a general form, two
  exponential inequalities of `EValuesResearch/Results/DistributionBands/Balanced.lean`, in the same
  repository at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 66.
* [Fre75] D. A. Freedman, *On tail probabilities for martingales*, Annals of Probability 3 (1975),
  100-118.
-/

public section

open MeasureTheory Set Real
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧} {P : Measure Ω}
  {X : ℕ → Ω → 𝓧} {G : ℕ → Ω → Measure 𝓧} {ℱ : Filtration ℕ mΩ} {m : ℕ} {s : Set Ω}

/-! ### Products of functions of the observations -/

section Product

variable {f : ℕ → Ω → 𝓧 → ℝ≥0∞}

/-- **Products along an adapted sequence are test supermartingales.** Let `X` be an adapted sequence
with conditional laws `G`. For every `k ≥ m`, let `f k` be a function of the past `ℱ k` and of an
observation, with values in `[0, ∞]` and `∫⁻ x, f k ω x ∂(G k ω) ≤ 1` for almost every `ω`. Then the
products `∏ k ∈ [m, n), f k (X k)` form a test supermartingale, equal to `1` up to the time `m`. -/
theorem HasCondLaws.isTestSupermartingale_prod_Ico (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hfG : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫⁻ x, f k ω x ∂(G k ω) ≤ 1) :
    IsTestSupermartingale (fun n ω ↦ ∏ k ∈ Finset.Ico m n, f k ω (X k ω)) ℱ {P} := by
  have := h.isProbabilityMeasure
  have hIco (n : ℕ) : {k ∈ Finset.range n | m ≤ k} = Finset.Ico m n := by
    ext k
    simp [and_comm]
  simpa only [hIco] using isTestSupermartingale_prod_filter (ℱ := ℱ) (S := {P}) (p := (m ≤ ·))
    (E := fun k ω ↦ f k ω (X k ω)) (by simp)
    (fun k hk ↦ (hf k hk).comp_prodMk_of_le (ℱ.mono k.le_succ) (h.measurable k))
    fun k hk ↦ (h.hasCondLaw k).isCondEVar_comp (ℱ.le k) (h.measurable' k) (hf k hk) (hfG k hk)

/-- **Ville's inequality after the time `m`, conditionally on the past.** For `k ≥ m`, let `f k` be
a function of the past `ℱ k` and of an observation, with values in `[0, ∞]` and integral at most `1`
under almost every conditional law `G k ω`. For every level `c` that is known at the time `m` and
every event `s` of the past `ℱ m`, the probability of `s` and of `c ≤ ∏ k ∈ [m, n), f k (X k)` for
some `n ≥ m` is at most `∫⁻ ω in s, (c ω)⁻¹ ∂P`: the conditional probability given `ℱ m` that the
products reach the level `c` is at most `c⁻¹`. -/
theorem HasCondLaws.measure_inter_exists_le_prod_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hfG : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫⁻ x, f k ω x ∂(G k ω) ≤ 1) {c : Ω → ℝ≥0∞} (hc : Measurable[ℱ m] c)
    (hs : MeasurableSet[ℱ m] s) :
    P (s ∩ {ω | ∃ n ≥ m, c ω ≤ ∏ k ∈ Finset.Ico m n, f k ω (X k ω)}) ≤
      ∫⁻ ω in s, (c ω)⁻¹ ∂P := by
  have := h.isProbabilityMeasure
  have hM := h.isTestSupermartingale_prod_Ico hf hfG
  refine (measure_mono_ae ?_).trans
    ((hM.toIsENNSupermartingale.measure_inter_exists_one_le_mul_le rfl hc.inv hs).trans
      (lintegral_mono fun ω ↦ (min_le_left _ _).trans (by simp)))
  filter_upwards [hM.ae_lt_top rfl] with ω hω ⟨hωs, n, hn, hcn⟩
  rcases eq_or_ne (c ω) 0 with h0 | h0
  · -- the level `0` is reached at the time `m`
    exact ⟨hωs, m, le_rfl, by simp [h0]⟩
  · refine ⟨hωs, n, hn, ?_⟩
    rw [← ENNReal.inv_mul_cancel h0 (hcn.trans_lt (hω n)).ne, Pi.inv_apply]
    gcongr

end Product

/-! ### Sums of `[0, 1]`-valued functions of the observations -/

section Sum

variable {f : ℕ → Ω → 𝓧 → ℝ} {p : ℕ → Ω → ℝ} {ℓ : Ω → ℝ}

/-- **Exponential inequality for sums of `[0, 1]`-valued functions of the observations.** For
`k ≥ m`, let `f k` be a function of the past `ℱ k` and of an observation, with `f k (X k) ∈ [0, 1]`
almost surely, and let `p k` be almost surely equal to its conditional mean `∫ x, f k ω x ∂(G k ω)`.
For every real `t`, every level `ℓ` known at the time `m` and every event `s` of the past `ℱ m`, the
probability of `s` and of `ℓ ≤ ∑ k ∈ [m, n), (t f k (X k) - log (1 - p k + p k exp t))` for some
`n ≥ m` is at most `∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_le_sum_mul_sub_log_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hℓ : Measurable[ℱ m] ℓ)
    (hs : MeasurableSet[ℱ m] s) (t : ℝ) :
    P (s ∩ {ω | ∃ n ≥ m, ℓ ω ≤ ∑ k ∈ Finset.Ico m n, (t * f k ω (X k ω) -
      log (1 - p k ω + p k ω * exp t))}) ≤
      ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P := by
  -- kernels `κ k` from `(Ω, ℱ k)` almost surely equal to the conditional laws, for measurability
  choose κ _ _ hκG using h.exists_isMarkovKernel_hasCondDistrib
  set ψ : ℝ → ℝ := fun q ↦ log (1 - q + q * exp t) with hψ
  set g : ℕ → Ω → 𝓧 → ℝ≥0∞ := fun k ω x ↦
    ENNReal.ofReal (exp (t * f k ω x - ψ (∫ y, f k ω y ∂(κ k ω)))) with hg
  have hgm (k : ℕ) (hk : k ≥ m) : Measurable[(ℱ k).prod m𝓧] (Function.uncurry (g k)) := by
    have hκm : Measurable[ℱ k] fun ω ↦ ∫ y, f k ω y ∂(κ k ω) :=
      ((hf k hk).stronglyMeasurable.integral_kernel_prod_right' (κ := κ k)).measurable
    have hψm : Measurable ψ := by fun_prop
    exact (((hf k hk).const_mul t).sub
      ((hψm.comp hκm).comp measurable_fst)).exp.ennreal_ofReal
  have hgG (k : ℕ) (hk : k ≥ m) : ∀ᵐ ω ∂P, ∫⁻ x, g k ω x ∂(G k ω) ≤ 1 := by
    filter_upwards [hκG k, h.ae_isProbabilityMeasure k, (h.ae_comp_iff
      (p := fun ω x ↦ f k ω x ∈ Icc (0 : ℝ) 1) (hf k hk measurableSet_Icc)).1 (hf01 k hk)]
      with ω hω _ hω01
    have hfω : Measurable (f k ω) := (hf k hk).comp (measurable_prodMk_left (m := ℱ k))
    simp only [hg, hω]
    exact (LMLExplore.hasMGFBound_iff_lintegral_exp_mul_sub_le_one hfω.aemeasurable).1
      (LMLExplore.hasMGFBound_log_one_sub_integral_add_integral_mul_exp hfω.aemeasurable hω01)
      t (mem_univ t)
  refine (measure_mono_ae ?_).trans ((h.measure_inter_exists_le_prod_le hgm hgG
    (c := fun ω ↦ ENNReal.ofReal (exp (ℓ ω))) hℓ.exp.ennreal_ofReal hs).trans_eq
      (lintegral_congr fun ω ↦ by rw [exp_neg, ENNReal.ofReal_inv_of_pos (exp_pos _)]))
  filter_upwards [ae_all_iff.2 hκG, ae_all_iff.2 fun k ↦ ae_all_iff.2 (hp k)]
    with ω hω hpω ⟨hωs, n, hn, hle⟩
  refine ⟨hωs, n, hn, ?_⟩
  simp only [hg, hω, ← ENNReal.ofReal_exp_sum]
  gcongr
  refine hle.trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [hψ, hpω k (Finset.mem_Ico.1 hk).1]

/-- The conditional means `p k` of `[0, 1]`-valued functions `f k` of the observations of index
`k ≥ m` are almost surely all in `[0, 1]`. -/
private theorem HasCondLaws.ae_forall_mem_Icc_of_integral_eq (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) :
    ∀ᵐ ω ∂P, ∀ k ≥ m, p k ω ∈ Icc 0 1 := by
  refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun hk ↦ ?_
  filter_upwards [h.ae_integral_mem_Icc (hf k hk) (hf01 k hk), hp k hk] with ω hω hpω
  rwa [← hpω]

/-- **Exponential inequality with a bound on the conditional moment generating functions.** For
`k ≥ m`, let `f k` be a function of the past `ℱ k` and of an observation, with `f k (X k) ∈ [0, 1]`
almost surely, and let `p k` be almost surely equal to its conditional mean `∫ x, f k ω x ∂(G k ω)`.
Let `t` be a real number, and let `c k` be such that the moment generating function at `t` of the
Bernoulli law of mean `p k`, which is `1 - p k + p k exp t`, is almost surely at most `exp (c k)`.
For every level `ℓ` known at the time `m` and every event `s` of the past `ℱ m`, the probability of
`s` and of `ℓ + ∑ k ∈ [m, n), c k ≤ t ∑ k ∈ [m, n), f k (X k)` for some `n ≥ m` is at most
`∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_add_sum_le_mul_sum_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hℓ : Measurable[ℱ m] ℓ)
    (hs : MeasurableSet[ℱ m] s) (t : ℝ) {c : ℕ → Ω → ℝ}
    (hc : ∀ k ≥ m, ∀ᵐ ω ∂P, 1 - p k ω + p k ω * exp t ≤ exp (c k ω)) :
    P (s ∩ {ω | ∃ n ≥ m, ℓ ω + ∑ k ∈ Finset.Ico m n, c k ω ≤
      t * ∑ k ∈ Finset.Ico m n, f k ω (X k ω)}) ≤
      ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P := by
  refine (measure_mono_ae ?_).trans
    (h.measure_inter_exists_le_sum_mul_sub_log_le hf hf01 hp hℓ hs t)
  filter_upwards [h.ae_forall_mem_Icc_of_integral_eq hf hf01 hp,
    ae_all_iff.2 fun k ↦ ae_all_iff.2 (hc k)] with ω hpω hcω ⟨hωs, n, hn, hle⟩
  refine ⟨hωs, n, hn, (le_sub_iff_add_le.2 hle).trans ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k hk ↦ sub_le_sub_left ?_ _
  have hk := (Finset.mem_Ico.1 hk).1
  exact (log_le_iff_le_exp (one_sub_add_mul_exp_pos (hpω k hk) t)).2 (hcω k hk)

/-- **Freedman's inequality with the sum of the conditional Bernoulli variances** [Fre75]. For
`k ≥ m`, let `f k` be a function of the past `ℱ k` and of an observation, with `f k (X k) ∈ [0, 1]`
almost surely, and let `p k` be almost surely equal to its conditional mean `∫ x, f k ω x ∂(G k ω)`.
For every real `t`, every level `ℓ` known at the time `m` and every event `s` of the past `ℱ m`, the
probability of `s` and of
`ℓ + (exp |t| - 1 - |t|) ∑ k ∈ [m, n), p k (1 - p k) ≤ t ∑ k ∈ [m, n), (f k (X k) - p k)` for some
`n ≥ m` is at most `∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_add_mul_sum_le_mul_sub_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hℓ : Measurable[ℱ m] ℓ)
    (hs : MeasurableSet[ℱ m] s) (t : ℝ) :
    P (s ∩ {ω | ∃ n ≥ m, ℓ ω + (exp |t| - 1 - |t|) *
        ∑ k ∈ Finset.Ico m n, p k ω * (1 - p k ω) ≤
      t * (∑ k ∈ Finset.Ico m n, f k ω (X k ω) - ∑ k ∈ Finset.Ico m n, p k ω)}) ≤
      ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P := by
  refine (measure_mono ?_).trans (h.measure_inter_exists_add_sum_le_mul_sum_le hf hf01 hp hℓ hs t
    (c := fun k ω ↦ t * p k ω + (exp |t| - 1 - |t|) * (p k ω * (1 - p k ω))) fun k hk ↦ ?_)
  · rintro ω ⟨hωs, n, hn, hle⟩
    refine ⟨hωs, n, hn, ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  · filter_upwards [h.ae_forall_mem_Icc_of_integral_eq hf hf01 hp] with ω hpω
    exact one_sub_add_mul_exp_le_exp_mul_add (hpω k hk) t

/-- **Freedman's inequality with the observed variance** [Fre75]. For `k ≥ m`, let `f k` be a
function of the past `ℱ k` and of an observation, with `f k (X k) ∈ [0, 1]` almost surely, and let
`p k` be almost surely equal to its conditional mean `∫ x, f k ω x ∂(G k ω)`. For the `T = n - m`
observations of index in `[m, n)`, let `N = ∑ k ∈ [m, n), f k (X k)`, with the observed variance
`N (1 - N / T)`, and let `A = ∑ k ∈ [m, n), p k`. For `lam ≥ 0` and `φ = exp lam - 1 - lam`, every
level `ℓ` known at the time `m` and every event `s` of `ℱ m`, the probability of `s` and of
`φ N (1 - N / T) + ℓ ≤ (lam - φ) |N - A|` for some `n ≥ m` is at most
`2 ∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_mul_mul_one_sub_div_add_le_mul_abs_sub_le
    (h : HasCondLaws X G ℱ P) (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hℓ : Measurable[ℱ m] ℓ)
    (hs : MeasurableSet[ℱ m] s) {lam : ℝ} (hlam : 0 ≤ lam) :
    P (s ∩ {ω | ∃ n ≥ m, (exp lam - 1 - lam) * ((∑ k ∈ Finset.Ico m n, f k ω (X k ω)) *
        (1 - (∑ k ∈ Finset.Ico m n, f k ω (X k ω)) / (n - m))) + ℓ ω ≤
      (lam - (exp lam - 1 - lam)) *
        |∑ k ∈ Finset.Ico m n, f k ω (X k ω) - ∑ k ∈ Finset.Ico m n, p k ω|}) ≤
      2 * ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P := by
  have hpos := h.measure_inter_exists_add_mul_sum_le_mul_sub_le hf hf01 hp hℓ hs lam
  have hneg := h.measure_inter_exists_add_mul_sum_le_mul_sub_le hf hf01 hp hℓ hs (-lam)
  rw [abs_of_nonneg hlam] at hpos
  rw [abs_neg, abs_of_nonneg hlam] at hneg
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hpos hneg).trans_eq (two_mul _).symm))
  filter_upwards [h.ae_forall_mem_Icc_of_integral_eq hf hf01 hp,
    ae_all_iff.2 fun k ↦ ae_all_iff.2 (hf01 k)] with ω hpω hN ⟨hωs, n, hn, hle⟩
  have hcard : ((Finset.Ico m n).card : ℝ) = n - m := by rw [Nat.card_Ico, Nat.cast_sub hn]
  have hmem {a : ℕ → ℝ} (ha : ∀ k ≥ m, a k ∈ Icc 0 1) :
      ∑ k ∈ Finset.Ico m n, a k ∈ Icc 0 ((Finset.Ico m n).card : ℝ) :=
    ⟨Finset.sum_nonneg fun k hk ↦ (ha k (Finset.mem_Ico.1 hk).1).1, by
      simpa using Finset.sum_le_card_nsmul _ a 1 fun k hk ↦ (ha k (Finset.mem_Ico.1 hk).1).2⟩
  have hV := mul_le_mul_of_nonneg_left (Finset.sum_mul_one_sub_le_add_abs_sub (hmem hpω) (hmem hN))
    (show 0 ≤ exp lam - 1 - lam by linarith [add_one_le_exp lam])
  rw [hcard, mul_add] at hV
  rcases abs_cases (∑ k ∈ Finset.Ico m n, f k ω (X k ω) - ∑ k ∈ Finset.Ico m n, p k ω)
    with ⟨habs, _⟩ | ⟨habs, _⟩
  · refine .inl ⟨hωs, n, hn, ?_⟩
    rw [habs] at hle hV
    linarith
  · refine .inr ⟨hωs, n, hn, ?_⟩
    rw [habs] at hle hV
    linarith

/-- **Poisson-type exponential inequality for sums of `[0, 1]`-valued functions of the
observations.** For `k ≥ m`, let `f k` be a function of the past `ℱ k` and of an observation, with
`f k (X k) ∈ [0, 1]` almost surely, and let `p k` be almost surely equal to its conditional mean
`∫ x, f k ω x ∂(G k ω)`. For every real `t`, every level `ℓ` known at the time `m` and every event
`s` of the past `ℱ m`, the probability of `s` and of
`ℓ + (exp t - 1) ∑ k ∈ [m, n), p k ≤ t ∑ k ∈ [m, n), f k (X k)` for some `n ≥ m` is at most
`∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_add_mul_sum_le_mul_sum_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hℓ : Measurable[ℱ m] ℓ)
    (hs : MeasurableSet[ℱ m] s) (t : ℝ) :
    P (s ∩ {ω | ∃ n ≥ m, ℓ ω + (exp t - 1) * ∑ k ∈ Finset.Ico m n, p k ω ≤
      t * ∑ k ∈ Finset.Ico m n, f k ω (X k ω)}) ≤
      ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P := by
  have hc (k : ℕ) (ω : Ω) : 1 - p k ω + p k ω * exp t ≤ exp ((exp t - 1) * p k ω) := by
    linarith [add_one_le_exp ((exp t - 1) * p k ω)]
  simpa only [← Finset.mul_sum] using h.measure_inter_exists_add_sum_le_mul_sum_le hf hf01 hp hℓ hs
    t fun k _ ↦ ae_of_all _ (hc k)

/-- **The sum of the conditional means is close to the observed sum.** For `k ≥ m`, let `f k` be a
function of the past `ℱ k` and of an observation, with `f k (X k) ∈ [0, 1]` almost surely, and let
`p k` be almost surely equal to its conditional mean `∫ x, f k ω x ∂(G k ω)`. Let
`N = ∑ k ∈ [m, n), f k (X k)` and `A = ∑ k ∈ [m, n), p k`. For `lam ≥ 0`, every level `ℓ` known at
the time `m` and every event `s` of `ℱ m`, the probability of `s` and of
`lam N + ℓ ≤ (1 - exp (-lam)) (N + |N - A|)` for some `n ≥ m` is at most
`2 ∫⁻ ω in s, exp (-ℓ ω) ∂P`. For `lam > 0`, this inequality is
`(lam N + ℓ) / (1 - exp (-lam)) - N ≤ |N - A|`. -/
theorem HasCondLaws.measure_inter_exists_mul_sum_add_le_mul_add_abs_sub_le
    (h : HasCondLaws X G ℱ P) (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hℓ : Measurable[ℱ m] ℓ)
    (hs : MeasurableSet[ℱ m] s) {lam : ℝ} (hlam : 0 ≤ lam) :
    P (s ∩ {ω | ∃ n ≥ m, lam * ∑ k ∈ Finset.Ico m n, f k ω (X k ω) + ℓ ω ≤
      (1 - exp (-lam)) * (∑ k ∈ Finset.Ico m n, f k ω (X k ω) +
        |∑ k ∈ Finset.Ico m n, f k ω (X k ω) - ∑ k ∈ Finset.Ico m n, p k ω|)}) ≤
      2 * ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P := by
  have hpos := h.measure_inter_exists_add_mul_sum_le_mul_sum_le hf hf01 hp hℓ hs lam
  have hneg := h.measure_inter_exists_add_mul_sum_le_mul_sum_le hf hf01 hp hℓ hs (-lam)
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    ((add_le_add hpos hneg).trans_eq (two_mul _).symm))
  filter_upwards [ae_all_iff.2 fun k ↦ ae_all_iff.2 (hf01 k)] with ω hN ⟨hωs, n, hn, hle⟩
  -- a level `ℓ ω ≤ 0` is reached at the time `m`, where both sums are `0`
  rcases le_or_gt (ℓ ω) 0 with hℓω | hℓω
  · exact .inl ⟨hωs, m, le_rfl, by simpa using hℓω⟩
  have hN0 : 0 ≤ ∑ k ∈ Finset.Ico m n, f k ω (X k ω) :=
    Finset.sum_nonneg fun k hk ↦ (hN k (Finset.mem_Ico.1 hk).1).1
  set N := ∑ k ∈ Finset.Ico m n, f k ω (X k ω)
  set A := ∑ k ∈ Finset.Ico m n, p k ω
  rcases abs_cases (N - A) with ⟨habs, _⟩ | ⟨habs, _⟩
  · refine .inl ⟨hωs, n, hn, ?_⟩
    rw [habs] at hle
    -- multiply by `exp lam`, and use `2 (exp lam - 1) ≤ lam (exp lam + 1)`
    have h1 : exp lam * (1 - exp (-lam)) = exp lam - 1 := by
      rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
    have h2 := mul_le_mul_of_nonneg_left hle (exp_pos lam).le
    rw [← mul_assoc, h1] at h2
    have h3 := mul_le_mul_of_nonneg_right (two_mul_exp_sub_one_le_mul_exp_add_one hlam) hN0
    have h4 := mul_nonneg (sub_nonneg.2 (one_le_exp hlam)) hℓω.le
    linarith
  · refine .inr ⟨hωs, n, hn, ?_⟩
    rw [habs] at hle
    linarith

/-- The common proof of the two tail bounds of the Poisson laws: the sum `N` of the `f k (X k)` and
the sum `A` of their conditional means are on the two sides of the numbers `x` and `a`, in the same
order as `x` and `a`. -/
private theorem HasCondLaws.measure_inter_exists_or_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hs : MeasurableSet[ℱ m] s) {a x : ℝ}
    (ha : 0 < a) (hx : 0 < x) :
    P (s ∩ {ω | ∃ n ≥ m,
      (a ≤ x ∧ x ≤ ∑ k ∈ Finset.Ico m n, f k ω (X k ω) ∧ ∑ k ∈ Finset.Ico m n, p k ω ≤ a) ∨
      (x ≤ a ∧ ∑ k ∈ Finset.Ico m n, f k ω (X k ω) ≤ x ∧ a ≤ ∑ k ∈ Finset.Ico m n, p k ω)}) ≤
      ENNReal.ofReal (exp (-(x * log (x / a) - x + a))) * P s := by
  have key := h.measure_inter_exists_add_mul_sum_le_mul_sum_le hf hf01 hp
    (ℓ := fun _ ↦ x * log (x / a) - x + a) measurable_const hs (log (x / a))
  rw [setLIntegral_const, exp_log (by positivity)] at key
  refine (measure_mono ?_).trans key
  rintro ω ⟨hωs, n, hn, hor⟩
  refine ⟨hωs, n, hn, ?_⟩
  have hxa : x / a * a = x := div_mul_cancel₀ x ha.ne'
  rcases hor with ⟨hax, hN, hA⟩ | ⟨hax, hN, hA⟩
  · have h1 : 0 ≤ log (x / a) := log_nonneg ((one_le_div ha).2 hax)
    have h2 : 0 ≤ x / a - 1 := sub_nonneg.2 ((one_le_div ha).2 hax)
    linarith [mul_le_mul_of_nonneg_left hN h1, mul_le_mul_of_nonneg_left hA h2]
  · have h1 : log (x / a) ≤ 0 := log_nonpos (by positivity) ((div_le_one ha).2 hax)
    have h2 : x / a - 1 ≤ 0 := sub_nonpos.2 ((div_le_one ha).2 hax)
    linarith [mul_le_mul_of_nonpos_left hN h1, mul_le_mul_of_nonpos_left hA h2]

/-- **The upper tail bound of the Poisson laws.** For `k ≥ m`, let `f k` be a function of the past
`ℱ k` and of an observation, with `f k (X k) ∈ [0, 1]` almost surely, and let `p k` be almost surely
equal to its conditional mean `∫ x, f k ω x ∂(G k ω)`. For `0 < a ≤ x` and every event `s` of the
past `ℱ m`, the probability of `s` and of `x ≤ ∑ k ∈ [m, n), f k (X k)` and
`∑ k ∈ [m, n), p k ≤ a` for some `n ≥ m` is at most `exp (-(x log (x / a) - x + a)) P s`. -/
theorem HasCondLaws.measure_inter_exists_le_sum_and_sum_le_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hs : MeasurableSet[ℱ m] s) {a x : ℝ}
    (ha : 0 < a) (hax : a ≤ x) :
    P (s ∩ {ω | ∃ n ≥ m,
      x ≤ ∑ k ∈ Finset.Ico m n, f k ω (X k ω) ∧ ∑ k ∈ Finset.Ico m n, p k ω ≤ a}) ≤
      ENNReal.ofReal (exp (-(x * log (x / a) - x + a))) * P s :=
  (h.measure_inter_exists_or_le hf hf01 hp hs ha (ha.trans_le hax)).trans' <| measure_mono
    fun _ ⟨hωs, n, hn, hω⟩ ↦ ⟨hωs, n, hn, .inl ⟨hax, hω⟩⟩

/-- **The lower tail bound of the Poisson laws.** For `k ≥ m`, let `f k` be a function of the past
`ℱ k` and of an observation, with `f k (X k) ∈ [0, 1]` almost surely, and let `p k` be almost surely
equal to its conditional mean `∫ x, f k ω x ∂(G k ω)`. For `0 < x ≤ a` and every event `s` of the
past `ℱ m`, the probability of `s` and of `∑ k ∈ [m, n), f k (X k) ≤ x` and
`a ≤ ∑ k ∈ [m, n), p k` for some `n ≥ m` is at most `exp (-(x log (x / a) - x + a)) P s`. -/
theorem HasCondLaws.measure_inter_exists_sum_le_and_le_sum_le (h : HasCondLaws X G ℱ P)
    (hf : ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧] (Function.uncurry (f k)))
    (hf01 : ∀ k ≥ m, ∀ᵐ ω ∂P, f k ω (X k ω) ∈ Icc 0 1)
    (hp : ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, f k ω x ∂(G k ω) = p k ω) (hs : MeasurableSet[ℱ m] s) {a x : ℝ}
    (hx : 0 < x) (hxa : x ≤ a) :
    P (s ∩ {ω | ∃ n ≥ m,
      ∑ k ∈ Finset.Ico m n, f k ω (X k ω) ≤ x ∧ a ≤ ∑ k ∈ Finset.Ico m n, p k ω}) ≤
      ENNReal.ofReal (exp (-(x * log (x / a) - x + a))) * P s :=
  (h.measure_inter_exists_or_le hf hf01 hp hs (hx.trans_le hxa) hx).trans' <| measure_mono
    fun _ ⟨hωs, n, hn, hω⟩ ↦ ⟨hωs, n, hn, .inr ⟨hxa, hω⟩⟩

end Sum

/-! ### Numbers of observations in predictable random sets -/

section Indicator

variable {B : ℕ → Ω → Set 𝓧} {ℓ : Ω → ℝ}

/-- The indicator function of a random set known at the time `k` is a measurable function of the
past and of an observation. -/
private theorem measurable_uncurry_indicator_one
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1}) :
    ∀ k ≥ m, Measurable[(ℱ k).prod m𝓧]
      (Function.uncurry fun ω ↦ (B k ω).indicator (1 : 𝓧 → ℝ)) :=
  fun k hk ↦ Measurable.indicator (m := (ℱ k).prod m𝓧) measurable_const (hB k hk)

/-- The conditional mean of the indicator function of a random set known at the time `k` is the
conditional probability of this set. -/
private theorem ae_integral_indicator_one_eq_measureReal
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1}) :
    ∀ k ≥ m, ∀ᵐ ω ∂P, ∫ x, (B k ω).indicator (1 : 𝓧 → ℝ) x ∂(G k ω) = (G k ω).real (B k ω) :=
  fun k hk ↦ ae_of_all _ fun _ ↦
    integral_indicator_one (measurable_prodMk_left (m := ℱ k) (hB k hk))

/-- **Exponential inequality for the number of observations in predictable random sets.** For
`k ≥ m`, let `B k` be a random set that is known at the time `k`, for example a set known at the
time `m`, and let `p k = G k (B k)` be the conditional probability of `X k ∈ B k`. For every real
`t`, every level `ℓ` known at the time `m` and every event `s` of the past `ℱ m`, the probability of
`s` and of `ℓ ≤ ∑ k ∈ [m, n), (t 1{X k ∈ B k} - log (1 - p k + p k exp t))` for some `n ≥ m` is at
most `∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_le_sum_mul_indicator_sub_log_le (h : HasCondLaws X G ℱ P)
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1})
    (hℓ : Measurable[ℱ m] ℓ) (hs : MeasurableSet[ℱ m] s) (t : ℝ) :
    P (s ∩ {ω | ∃ n ≥ m, ℓ ω ≤ ∑ k ∈ Finset.Ico m n, (t * (B k ω).indicator 1 (X k ω) -
      log (1 - (G k ω).real (B k ω) + (G k ω).real (B k ω) * exp t))}) ≤
      ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P :=
  h.measure_inter_exists_le_sum_mul_sub_log_le (measurable_uncurry_indicator_one hB)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ indicator_one_mem_Icc _ _)
    (ae_integral_indicator_one_eq_measureReal hB) hℓ hs t

/-- **Freedman's inequality for the number of observations in predictable random sets** [Fre75]. For
`k ≥ m`, let `B k` be a random set that is known at the time `k`, for example a set known at the
time `m`, and let `p k = G k (B k)` be the conditional probability of `X k ∈ B k`. Let `N` be the
number of the `k ∈ [m, n)` with `X k ∈ B k`. For every real `t`, every level `ℓ` known at the time
`m` and every event `s` of the past `ℱ m`, the probability of `s` and of
`ℓ + (exp |t| - 1 - |t|) ∑ k ∈ [m, n), p k (1 - p k) ≤ t (N - ∑ k ∈ [m, n), p k)` for some `n ≥ m`
is at most `∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_add_mul_sum_le_mul_indicator_sub_le
    (h : HasCondLaws X G ℱ P)
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1})
    (hℓ : Measurable[ℱ m] ℓ) (hs : MeasurableSet[ℱ m] s) (t : ℝ) :
    P (s ∩ {ω | ∃ n ≥ m, ℓ ω + (exp |t| - 1 - |t|) *
        ∑ k ∈ Finset.Ico m n, (G k ω).real (B k ω) * (1 - (G k ω).real (B k ω)) ≤
      t * (∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω) -
        ∑ k ∈ Finset.Ico m n, (G k ω).real (B k ω))}) ≤
      ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P :=
  h.measure_inter_exists_add_mul_sum_le_mul_sub_le (measurable_uncurry_indicator_one hB)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ indicator_one_mem_Icc _ _)
    (ae_integral_indicator_one_eq_measureReal hB) hℓ hs t

/-- **Freedman's inequality for the number of observations in predictable random sets, with the
observed variance** [Fre75]. For `k ≥ m`, let `B k` be a random set that is known at the time `k`,
for example a set known at the time `m`. Let `N` be the number of the `k ∈ [m, n)` with `X k ∈ B k`,
with the observed variance `N (1 - N / T)` for `T = n - m`, and let `A = ∑ k ∈ [m, n), G k (B k)` be
the sum of the conditional probabilities. For `lam ≥ 0` and `φ = exp lam - 1 - lam`, every level `ℓ`
known at the time `m` and every event `s` of the past `ℱ m`, the probability of `s` and of
`φ N (1 - N / T) + ℓ ≤ (lam - φ) |N - A|` for some `n ≥ m` is at most `2 ∫⁻ ω in s, exp (-ℓ ω) ∂P`.
-/
theorem HasCondLaws.measure_inter_exists_mul_mul_one_sub_div_add_le_mul_abs_indicator_sub_le
    (h : HasCondLaws X G ℱ P)
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1})
    (hℓ : Measurable[ℱ m] ℓ) (hs : MeasurableSet[ℱ m] s) {lam : ℝ} (hlam : 0 ≤ lam) :
    P (s ∩ {ω | ∃ n ≥ m, (exp lam - 1 - lam) *
        ((∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω)) *
          (1 - (∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω)) / (n - m))) + ℓ ω ≤
      (lam - (exp lam - 1 - lam)) * |∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω) -
        ∑ k ∈ Finset.Ico m n, (G k ω).real (B k ω)|}) ≤
      2 * ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P :=
  h.measure_inter_exists_mul_mul_one_sub_div_add_le_mul_abs_sub_le
    (measurable_uncurry_indicator_one hB)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ indicator_one_mem_Icc _ _)
    (ae_integral_indicator_one_eq_measureReal hB) hℓ hs hlam

/-- **Poisson-type exponential inequality for the number of observations in predictable random
sets.** For `k ≥ m`, let `B k` be a random set that is known at the time `k`, for example a set
known at the time `m`, and let `p k = G k (B k)` be the conditional probability of `X k ∈ B k`. Let
`N` be the number of the `k ∈ [m, n)` with `X k ∈ B k`. For every real `t`, every level `ℓ` known at
the time `m` and every event `s` of the past `ℱ m`, the probability of `s` and of
`ℓ + (exp t - 1) ∑ k ∈ [m, n), p k ≤ t N` for some `n ≥ m` is at most
`∫⁻ ω in s, exp (-ℓ ω) ∂P`. -/
theorem HasCondLaws.measure_inter_exists_add_mul_sum_le_mul_sum_indicator_le
    (h : HasCondLaws X G ℱ P)
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1})
    (hℓ : Measurable[ℱ m] ℓ) (hs : MeasurableSet[ℱ m] s) (t : ℝ) :
    P (s ∩ {ω | ∃ n ≥ m, ℓ ω + (exp t - 1) * ∑ k ∈ Finset.Ico m n, (G k ω).real (B k ω) ≤
      t * ∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω)}) ≤
      ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P :=
  h.measure_inter_exists_add_mul_sum_le_mul_sum_le (measurable_uncurry_indicator_one hB)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ indicator_one_mem_Icc _ _)
    (ae_integral_indicator_one_eq_measureReal hB) hℓ hs t

/-- **The sum of the conditional probabilities is close to the number of observations in predictable
random sets** [EVR26, Note 66, Lemma 1]. For `k ≥ m`, let `B k` be a random set that is known at the
time `k`, for example a set known at the time `m`. Let `N` be the number of the `k ∈ [m, n)` with
`X k ∈ B k`, and let `A = ∑ k ∈ [m, n), G k (B k)` be the sum of the conditional probabilities. For
`lam ≥ 0`, every level `ℓ` known at the time `m` and every event `s` of the past `ℱ m`, the
probability of `s` and of `lam N + ℓ ≤ (1 - exp (-lam)) (N + |N - A|)` for some `n ≥ m` is at most
`2 ∫⁻ ω in s, exp (-ℓ ω) ∂P`. For `lam > 0`, this inequality is
`(lam N + ℓ) / (1 - exp (-lam)) - N ≤ |N - A|`. -/
theorem HasCondLaws.measure_inter_exists_mul_sum_indicator_add_le_mul_add_abs_sub_le
    (h : HasCondLaws X G ℱ P)
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1})
    (hℓ : Measurable[ℱ m] ℓ) (hs : MeasurableSet[ℱ m] s) {lam : ℝ} (hlam : 0 ≤ lam) :
    P (s ∩ {ω | ∃ n ≥ m, lam * ∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω) + ℓ ω ≤
      (1 - exp (-lam)) * (∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω) +
        |∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω) -
          ∑ k ∈ Finset.Ico m n, (G k ω).real (B k ω)|)}) ≤
      2 * ∫⁻ ω in s, ENNReal.ofReal (exp (-ℓ ω)) ∂P :=
  h.measure_inter_exists_mul_sum_add_le_mul_add_abs_sub_le (measurable_uncurry_indicator_one hB)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ indicator_one_mem_Icc _ _)
    (ae_integral_indicator_one_eq_measureReal hB) hℓ hs hlam

/-- **The upper tail bound of the Poisson laws for the number of observations in predictable random
sets.** For `k ≥ m`, let `B k` be a random set that is known at the time `k`, for example a set
known at the time `m`. Let `N` be the number of the `k ∈ [m, n)` with `X k ∈ B k`, and let
`A = ∑ k ∈ [m, n), G k (B k)` be the sum of the conditional probabilities. For `0 < a ≤ x` and every
event `s` of the past `ℱ m`, the probability of `s` and of `x ≤ N` and `A ≤ a` for some `n ≥ m` is
at most `exp (-(x log (x / a) - x + a)) P s`. -/
theorem HasCondLaws.measure_inter_exists_le_sum_indicator_and_sum_le_le (h : HasCondLaws X G ℱ P)
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1})
    (hs : MeasurableSet[ℱ m] s) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    P (s ∩ {ω | ∃ n ≥ m, x ≤ ∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω) ∧
      ∑ k ∈ Finset.Ico m n, (G k ω).real (B k ω) ≤ a}) ≤
      ENNReal.ofReal (exp (-(x * log (x / a) - x + a))) * P s :=
  h.measure_inter_exists_le_sum_and_sum_le_le (measurable_uncurry_indicator_one hB)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ indicator_one_mem_Icc _ _)
    (ae_integral_indicator_one_eq_measureReal hB) hs ha hax

/-- **The lower tail bound of the Poisson laws for the number of observations in predictable random
sets.** For `k ≥ m`, let `B k` be a random set that is known at the time `k`, for example a set
known at the time `m`. Let `N` be the number of the `k ∈ [m, n)` with `X k ∈ B k`, and let
`A = ∑ k ∈ [m, n), G k (B k)` be the sum of the conditional probabilities. For `0 < x ≤ a` and every
event `s` of the past `ℱ m`, the probability of `s` and of `N ≤ x` and `a ≤ A` for some `n ≥ m` is
at most `exp (-(x log (x / a) - x + a)) P s`. -/
theorem HasCondLaws.measure_inter_exists_sum_indicator_le_and_le_sum_le (h : HasCondLaws X G ℱ P)
    (hB : ∀ k ≥ m, MeasurableSet[(ℱ k).prod m𝓧] {q : Ω × 𝓧 | q.2 ∈ B k q.1})
    (hs : MeasurableSet[ℱ m] s) {a x : ℝ} (hx : 0 < x) (hxa : x ≤ a) :
    P (s ∩ {ω | ∃ n ≥ m, ∑ k ∈ Finset.Ico m n, (B k ω).indicator 1 (X k ω) ≤ x ∧
      a ≤ ∑ k ∈ Finset.Ico m n, (G k ω).real (B k ω)}) ≤
      ENNReal.ofReal (exp (-(x * log (x / a) - x + a))) * P s :=
  h.measure_inter_exists_sum_le_and_le_sum_le (measurable_uncurry_indicator_one hB)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ indicator_one_mem_Icc _ _)
    (ae_integral_indicator_one_eq_measureReal hB) hs hx hxa

end Indicator

end ProbabilityTheory
