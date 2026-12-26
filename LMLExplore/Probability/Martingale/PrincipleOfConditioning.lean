/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Process.Stopping
import LMLExplore.Probability.Process.StoppedValue
import LMLExplore.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The principle of conditioning

Let `e k` be complex random variables of norm at most `1`, adapted in the sense that `e k` is
measurable for `ℱ (k + 1)`, and let `ψ k` be the conditional expectation of `e k` given `ℱ k`. If
the variables `e k` were independent of the past, the expectation of the product `∏ k < T, e k`
would be the product `∏ k < T, ψ k` of constants. In general, this product is random. The *principle
of conditioning* states that if it converges in probability to a constant `c ≠ 0`, then
the expectation of `∏ k < T, e k` converges to `c`, also when `T` is a stopping time.

For `e k = exp (i s X k)`, the products are the characteristic function of `∑ k < T, X k` at `s` and
the product of the conditional characteristic functions of the `X k`. The principle turns the
limit theorems for sums of independent random variables into limit theorems for dependent ones,
whenever the conditional characteristic functions can be computed.

## Main statements

* `ProbabilityTheory.tendsto_integral_prod_range_stoppingTime`: the principle of conditioning, for
  products up to almost surely finite stopping times, along any filter, for variables defined
  on probability spaces that may change along the filter.
* `ProbabilityTheory.norm_integral_prod_range_stoppingTime_sub_le`: a quantitative form on one
  probability space, which bounds the distance from the expectation of `∏ k < τ, e k` to `c` by the
  probability that `∏ k < τ, ψ k` is far from `c`.

## Implementation notes

The probability spaces, the filtrations, the variables and the stopping times all depend on the
index `i` of the filter, so that the statement applies to triangular arrays.

The proof divides `e k` by `ψ k` as long as the product of the `ψ j`, `j ≤ k`, has norm at least
`‖c‖ / 2`: the products of these ratios have expectation `1` and are bounded. The proof generalizes
an argument for functions of the feedbacks of a bandit, adapted from
`EValuesResearch/ForLMLExplore/SequentialLearning/BanditCentralLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* A. Jakubowski, *Principle of conditioning in limit theorems for sums of random variables*,
  Ann. Probab. 14 (1986).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace ProbabilityTheory

section OneSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {e : ℕ → Ω → ℂ}

/-- **Products of ratios are bounded.** Let `e k` be complex numbers of norm at most `1`, and let
`G` be a set of natural numbers, preserved by going down, such that `∏ j ≤ k, ψ j` has norm at least
`a` for `k` in `G`, with `0 < a ≤ 1`. Then the product over `k < n` of the ratios `e k / ψ k` with
`k` in `G` has norm at most `a⁻¹`, and so does its quotient by `ψ n` if `n` is in `G`. -/
private lemma norm_prod_range_ite_div_le {e ψ : ℕ → ℂ} (he : ∀ k, ‖e k‖ ≤ 1) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) {G : ℕ → Prop} [DecidablePred G] (hG : ∀ k, G (k + 1) → G k)
    (hGa : ∀ k, G k → a ≤ ‖∏ j ∈ range (k + 1), ψ j‖) (n : ℕ) :
    ‖∏ k ∈ range n, (if G k then e k / ψ k else 1)‖ ≤ a⁻¹ ∧
      (G n → ‖(∏ k ∈ range n, (if G k then e k / ψ k else 1)) / ψ n‖ ≤ a⁻¹) := by
  have hquot (n : ℕ) (hn : G n) :
      ‖(∏ k ∈ range n, (if G k then e k / ψ k else 1)) / ψ n‖ ≤ a⁻¹ := by
    have hGle (k : ℕ) (hk : k ≤ n) : G k := Nat.decreasingInduction (fun l _ ↦ hG l) hn hk
    rw [prod_congr rfl fun k hk ↦ ite_eq_left (hGle k (mem_range.1 hk).le), prod_div_distrib,
      div_div, ← prod_range_succ, norm_div, div_eq_mul_inv, norm_prod]
    exact (mul_le_mul (prod_le_one₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ he k)
      (inv_anti₀ ha (hGa n hn)) (by positivity) zero_le_one).trans_eq (one_mul _)
  refine ⟨?_, hquot n⟩
  induction n with
  | zero => simpa using (one_le_inv₀ ha).2 ha1
  | succ n ih =>
    rw [prod_range_succ]
    split_ifs with hn
    · rw [← mul_div_assoc, mul_div_right_comm, norm_mul]
      exact (mul_le_mul (hquot n hn) (he n) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    · rwa [mul_one]

/-- **Ratios of the variables to their conditional expectations have expectation one.** Let `e k` be
measurable for `ℱ (k + 1)`, of norm at most `1`, with conditional expectation `ψ k` given `ℱ k`, and
let `0 < a ≤ 1`. Let `G k` be events of `ℱ k`, nonincreasing in `k`, on which `∏ j ≤ k, ψ j` has
norm at least `a`. Then the product over `k < n` of the ratios `e k / ψ k` with `G k` has
expectation `1`. -/
private lemma integral_prod_range_ite_div_eq_one [IsProbabilityMeasure P]
    (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) (he1 : ∀ k, ∀ᵐ ω ∂P, ‖e k ω‖ ≤ 1) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) {G : ℕ → Ω → Prop} [∀ k, DecidablePred (G k)]
    (hGm : ∀ k, MeasurableSet[ℱ k] {ω | G k ω}) (hG : ∀ᵐ ω ∂P, ∀ k, G (k + 1) ω → G k ω)
    (hGa : ∀ k ω, G k ω → a ≤ ‖∏ j ∈ range (k + 1), P[e j | ℱ j] ω‖) (n : ℕ) :
    ∫ ω, ∏ k ∈ range n, (if G k ω then e k ω / P[e k | ℱ k] ω else 1) ∂P = 1 := by
  set W : ℕ → Ω → ℂ := fun n ω ↦
    ∏ k ∈ range n, (if G k ω then e k ω / P[e k | ℱ k] ω else 1) with hW
  have hWm (n : ℕ) : StronglyMeasurable[ℱ n] (W n) := by
    refine Finset.stronglyMeasurable_fun_prod _ fun k hk ↦ ?_
    have hkn : k + 1 ≤ n := mem_range.1 hk
    exact .ite (ℱ.mono (k.le_succ.trans hkn) _ (hGm k)) (((he k).mono (ℱ.mono hkn)).div
      (stronglyMeasurable_condExp.mono (ℱ.mono (k.le_succ.trans hkn)))) stronglyMeasurable_const
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖W n ω‖ ≤ a⁻¹ ∧ (G n ω → ‖W n ω / P[e n | ℱ n] ω‖ ≤ a⁻¹) := by
    filter_upwards [ae_all_iff.2 he1, hG] with ω h1 h2
    exact norm_prod_range_ite_div_le h1 ha ha1 h2 (fun k ↦ hGa k ω) n
  induction n with
  | zero => simp
  | succ n ih =>
    -- `W (n + 1) - W n = B * (e n - ψ n)`, where `B` is bounded and known at the time `n`
    set B : Ω → ℂ := fun ω ↦ if G n ω then W n ω / P[e n | ℱ n] ω else 0 with hB
    have hBm : StronglyMeasurable[ℱ n] B :=
      .ite (hGm n) ((hWm n).div stronglyMeasurable_condExp) stronglyMeasurable_const
    have hB1 : ∀ᵐ ω ∂P, ‖B ω‖ ≤ a⁻¹ := by
      filter_upwards [hbound n] with ω hω
      by_cases h : G n ω
      · simpa [hB, h] using hω.2 h
      · simp [hB, h, ha.le]
    have hen : Integrable (e n) P :=
      .of_bound ((he n).mono (ℱ.le _)).aestronglyMeasurable 1 (he1 n)
    have hBm' := (hBm.mono (ℱ.le n)).aestronglyMeasurable (μ := P)
    have hBe : ∫ ω, B ω * e n ω ∂P = ∫ ω, B ω * P[e n | ℱ n] ω ∂P := by
      rw [← integral_condExp (ℱ.le n)]
      refine integral_congr_ae ?_
      simpa using condExp_bilin_of_stronglyMeasurable_left (.mul ℝ ℂ) hBm
        (by simpa using hen.bdd_mul hBm' hB1) hen
    have hstep : W (n + 1) =ᵐ[P]
        fun ω ↦ W n ω + (B ω * e n ω - B ω * P[e n | ℱ n] ω) := by
      filter_upwards with ω
      by_cases h : G n ω
      · have h0 : P[e n | ℱ n] ω ≠ 0 := fun h0 ↦ by
          simpa [prod_range_succ, h0] using ha.trans_le (hGa n ω h)
        simp only [hW, hB, prod_range_succ, h, ite_true]
        field_simp
        ring
      · simp [hW, hB, prod_range_succ, h]
    have hWi : Integrable (W n) P := .of_bound ((hWm n).mono (ℱ.le n)).aestronglyMeasurable a⁻¹
      ((hbound n).mono fun _ h ↦ h.1)
    have hi := hen.bdd_mul hBm' hB1
    have hi' := (integrable_condExp (m := ℱ n) (f := e n)).bdd_mul hBm' hB1
    rw [integral_congr_ae hstep, integral_add hWi (by exact hi.sub hi'), integral_sub hi hi', hBe,
      sub_self, add_zero, ih]

/-- **Ratios up to a stopping time.** Let `e k` be measurable for `ℱ (k + 1)`, of norm at most `1`,
with conditional expectation `ψ k` given `ℱ k`, let `τ` be an almost surely finite stopping time and
let `0 < a ≤ 1`. There is a random variable `W` with expectation `1`, bounded by `a⁻¹`, which is
`∏ k < τ, e k / ∏ k < τ, ψ k` wherever the last product has norm at least `a`. -/
private lemma exists_integral_eq_one_and_eq_prod_div [IsProbabilityMeasure P]
    (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) (he1 : ∀ k, ∀ᵐ ω ∂P, ‖e k ω‖ ≤ 1)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {a : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ W : Ω → ℂ, AEStronglyMeasurable W P ∧ ∫ ω, W ω ∂P = 1 ∧ (∀ᵐ ω ∂P, ‖W ω‖ ≤ a⁻¹) ∧
      ∀ᵐ ω ∂P, a ≤ ‖∏ k ∈ range (ENat.toNat (τ ω)), P[e k | ℱ k] ω‖ →
        W ω = (∏ k ∈ range (ENat.toNat (τ ω)), e k ω) /
          ∏ k ∈ range (ENat.toNat (τ ω)), P[e k | ℱ k] ω := by
  classical
  -- Step 1: the norms of the products of the conditional expectations are nonincreasing
  have hψ1 (k : ℕ) : ∀ᵐ ω ∂P, ‖P[e k | ℱ k] ω‖ ≤ 1 :=
    ae_bdd_norm_condExp_of_ae_bdd_norm (he1 k)
  have hanti : ∀ᵐ ω ∂P, Antitone fun n ↦ ‖∏ k ∈ range n, P[e k | ℱ k] ω‖ := by
    filter_upwards [ae_all_iff.2 hψ1] with ω h1
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [prod_range_succ, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h1 n)
  -- Step 2: the rounds `k < τ` at which the product over `j ≤ k` has norm at least `a`
  set G : ℕ → Ω → Prop := fun k ω ↦
    (k : WithTop ℕ) < τ ω ∧ a ≤ ‖∏ j ∈ range (k + 1), P[e j | ℱ j] ω‖
  have hGm (k : ℕ) : MeasurableSet[ℱ k] {ω | G k ω} := by
    refine (hτ.measurableSet_natCast_lt k).inter (StronglyMeasurable.measurableSet_le
      stronglyMeasurable_const (Finset.stronglyMeasurable_fun_prod _ fun j hj ↦ ?_).norm)
    exact stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_lt_succ (mem_range.1 hj)))
  have hG : ∀ᵐ ω ∂P, ∀ k, G (k + 1) ω → G k ω := by
    filter_upwards [hanti] with ω h k hk
    exact ⟨lt_trans (by exact_mod_cast k.lt_succ_self) hk.1, hk.2.trans (h (k + 1).le_succ)⟩
  set W : ℕ → Ω → ℂ := fun n ω ↦
    ∏ k ∈ range n, (if G k ω then e k ω / P[e k | ℱ k] ω else 1) with hW
  have hWm (n : ℕ) : AEStronglyMeasurable (W n) P :=
    (Finset.stronglyMeasurable_fun_prod _ fun k _ ↦ .ite (ℱ.le k _ (hGm k))
      (((he k).mono (ℱ.le _)).div (stronglyMeasurable_condExp.mono (ℱ.le k)))
      stronglyMeasurable_const).aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂P, ∀ n, ‖W n ω‖ ≤ a⁻¹ := by
    filter_upwards [ae_all_iff.2 he1, hG] with ω h1 h2 n
    exact (norm_prod_range_ite_div_le h1 ha ha1 h2 (fun k hk ↦ hk.2) n).1
  -- Step 3: the products of the ratios are constant from `τ` on
  have hlim : ∀ᵐ ω ∂P, Tendsto (W · ω) atTop (𝓝 (W (ENat.toNat (τ ω)) ω)) := by
    filter_upwards [hτ_top] with ω hω
    obtain ⟨N, hN⟩ := WithTop.exists_eq_natCast_of_ne_top hω
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    rw [hN, ENat.toNat_withTop_natCast]
    refine (prod_subset (range_mono hn) fun k _ hk ↦ ite_eq_right fun h ↦ hk ?_).symm
    simpa [hN] using h.1
  refine ⟨fun ω ↦ W (ENat.toNat (τ ω)) ω, aestronglyMeasurable_of_tendsto_ae atTop hWm hlim, ?_,
    hbound.mono fun ω h ↦ h _, ?_⟩
  · refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ ↦ a⁻¹) hWm
      (integrable_const _) (fun n ↦ hbound.mono fun ω h ↦ h n) hlim) ?_
    simp_rw [hW, integral_prod_range_ite_div_eq_one he he1 ha ha1 hGm hG fun _ _ h ↦ h.2]
    exact tendsto_const_nhds
  · filter_upwards [hτ_top, hanti] with ω hω h1 h2
    obtain ⟨N, hN⟩ := WithTop.exists_eq_natCast_of_ne_top hω
    simp only [hN, ENat.toNat_withTop_natCast] at h2 ⊢
    rw [← prod_div_distrib]
    refine prod_congr rfl fun k hk ↦ ite_eq_left ⟨?_, h2.trans (h1 (mem_range.1 hk))⟩
    rw [hN]
    exact_mod_cast mem_range.1 hk

/-- For a stopping time `τ` and measurable `u k`, the product `∏ k < τ, u k` is measurable. -/
private lemma measurable_prod_range_toNat {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {u : ℕ → Ω → ℂ} (hu : ∀ k, Measurable (u k)) :
    Measurable fun ω ↦ ∏ k ∈ range (ENat.toNat (τ ω)), u k ω :=
  measurable_apply_of_countable (u := fun n ω ↦ ∏ k ∈ range n, u k ω)
    (fun _ ↦ Finset.measurable_fun_prod _ fun k _ ↦ hu k)
    hτ.measurable_toNat

/-- For complex numbers `S` of norm at most `1` and `M` at distance less than `δ` of `c`, the
numbers `S` and `c * (S / M)` are at distance at most `δ / a`, if `0 < a ≤ ‖c‖ - δ`. -/
private lemma norm_sub_mul_div_le {S M c : ℂ} {a δ : ℝ} (hS : ‖S‖ ≤ 1) (ha : 0 < a)
    (haδ : a + δ ≤ ‖c‖) (hMc : ‖M - c‖ < δ) : a ≤ ‖M‖ ∧ ‖S - c * (S / M)‖ ≤ δ / a := by
  have hMa : a ≤ ‖M‖ := by linarith [norm_sub_norm_le c M, norm_sub_rev c M]
  have hM0 : M ≠ 0 := norm_pos_iff.1 (ha.trans_le hMa)
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hMc.le
  have h_eq : S - c * (S / M) = S / M * (M - c) := by
    field_simp
  refine ⟨hMa, ?_⟩
  rw [h_eq, norm_mul, norm_div, div_eq_inv_mul δ, ← one_div a]
  gcongr

/-- **The principle of conditioning, a bound on one probability space.** Let `e k` be measurable for
`ℱ (k + 1)`, of norm at most `1`, with conditional expectation `ψ k` given `ℱ k`, and let `τ` be an
almost surely finite stopping time. For `0 < a ≤ 1` and `δ` with `a + δ ≤ ‖c‖`, the expectation of
`S = ∏ k < τ, e k` is close to `c` if `M = ∏ k < τ, ψ k` is close to `c` with high probability:
`‖E[S] - c‖ ≤ δ / a + (1 + ‖c‖ / a) P(δ ≤ ‖M - c‖)`. -/
theorem norm_integral_prod_range_stoppingTime_sub_le [IsProbabilityMeasure P]
    (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) (he1 : ∀ k, ∀ᵐ ω ∂P, ‖e k ω‖ ≤ 1)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {c : ℂ} {a δ : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hδ : 0 ≤ δ) (haδ : a + δ ≤ ‖c‖) :
    ‖∫ ω, ∏ k ∈ range (ENat.toNat (τ ω)), e k ω ∂P - c‖ ≤ δ / a + (1 + ‖c‖ / a) *
      P.real {ω | δ ≤ ‖∏ k ∈ range (ENat.toNat (τ ω)), P[e k | ℱ k] ω - c‖} := by
  obtain ⟨W, hWm, hW1, hWa, hWeq⟩ :=
    exists_integral_eq_one_and_eq_prod_div he he1 hτ hτ_top ha ha1
  set S : Ω → ℂ := fun ω ↦ ∏ k ∈ range (ENat.toNat (τ ω)), e k ω
  set M : Ω → ℂ := fun ω ↦ ∏ k ∈ range (ENat.toNat (τ ω)), P[e k | ℱ k] ω
  have hS1 : ∀ᵐ ω ∂P, ‖S ω‖ ≤ 1 := by
    filter_upwards [ae_all_iff.2 he1] with ω h
    rw [norm_prod]
    exact prod_le_one₀ (fun k _ ↦ norm_nonneg _) fun k _ ↦ h k
  have hSi : Integrable S P :=
    .of_bound (measurable_prod_range_toNat hτ fun k ↦
      ((he k).mono (ℱ.le _)).measurable).aestronglyMeasurable 1 hS1
  have hWi : Integrable W P := .of_bound hWm a⁻¹ hWa
  set B : Set Ω := {ω | δ ≤ ‖M ω - c‖}
  have hB : MeasurableSet B := measurableSet_le measurable_const
    ((measurable_prod_range_toNat hτ fun k ↦
      (stronglyMeasurable_condExp.mono (ℱ.le k)).measurable).sub_const c).norm
  -- `S - c W` is small where `M` is close to `c`, and bounded elsewhere
  have hle : ∀ᵐ ω ∂P, ‖S ω - c * W ω‖ ≤ δ / a + B.indicator (fun _ ↦ 1 + ‖c‖ / a) ω := by
    filter_upwards [hS1, hWa, hWeq] with ω h1 h2 h3
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      calc ‖S ω - c * W ω‖ ≤ ‖S ω‖ + ‖c‖ * ‖W ω‖ := (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ 1 + ‖c‖ * a⁻¹ := by gcongr
        _ ≤ δ / a + (1 + ‖c‖ / a) := by
          rw [← div_eq_mul_inv]
          exact le_add_of_nonneg_left (by positivity)
    · obtain ⟨hMa, hMδ⟩ := norm_sub_mul_div_le h1 ha haδ (not_le.1 hω)
      rwa [Set.indicator_of_notMem hω, add_zero, h3 hMa]
  calc ‖∫ ω, S ω ∂P - c‖ = ‖∫ ω, (S ω - c * W ω) ∂P‖ := by
        rw [integral_sub hSi (hWi.const_mul c), integral_const_mul, hW1, mul_one]
    _ ≤ ∫ ω, (δ / a + B.indicator (fun _ ↦ 1 + ‖c‖ / a) ω) ∂P :=
        norm_integral_le_of_norm_le ((integrable_const _).add
          ((integrable_const _).indicator hB)) hle
    _ = δ / a + (1 + ‖c‖ / a) * P.real B := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
          integral_indicator_const _ hB]
        simp [mul_comm]

end OneSpace

/-- **The principle of conditioning.** For each index `i`, let `e i k` be complex random variables
of norm at most `1` on a probability space, measurable for `ℱ i (k + 1)`, with conditional
expectation `ψ i k` given `ℱ i k`, and let `τ i` be an almost surely finite stopping time of `ℱ i`.
If the products `∏ k < τ i, ψ i k` converge in probability to a constant `c ≠ 0` along a filter `l`,
then the expectation of `∏ k < τ i, e i k` converges to `c` along `l`. -/
theorem tendsto_integral_prod_range_stoppingTime {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {ℱ : ∀ i, Filtration ℕ (mΩ i)} {e ψ : ∀ i, ℕ → Ω i → ℂ}
    (he : ∀ i k, StronglyMeasurable[ℱ i (k + 1)] (e i k))
    (he1 : ∀ i k, ∀ᵐ ω ∂(P i), ‖e i k ω‖ ≤ 1)
    (hψ : ∀ i k, (P i)[e i k | ℱ i k] =ᵐ[P i] ψ i k) {τ : ∀ i, Ω i → WithTop ℕ}
    (hτ : ∀ i, IsStoppingTime (ℱ i) (τ i)) (hτ_top : ∀ i, ∀ᵐ ω ∂(P i), τ i ω ≠ ⊤) {c : ℂ}
    (hc : c ≠ 0) (hlim : ∀ δ > 0, Tendsto (fun i ↦
      P i {ω | δ ≤ ‖∏ k ∈ range (ENat.toNat (τ i ω)), ψ i k ω - c‖}) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ ω, ∏ k ∈ range (ENat.toNat (τ i ω)), e i k ω ∂(P i)) l (𝓝 c) := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  set a : ℝ := min 1 (‖c‖ / 2)
  have ha : 0 < a := by positivity
  have hac : a ≤ ‖c‖ / 2 := min_le_right _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- the bound on one space, with `δ ≤ ‖c‖ / 2` and `δ / a ≤ ε / 2`
  set δ : ℝ := min (‖c‖ / 2) (ε / 2 * a)
  have hδ : 0 < δ := by positivity
  have hδa : δ / a ≤ ε / 2 := (div_le_iff₀ ha).2 (min_le_right _ _)
  have hP : Tendsto (fun i ↦ (1 + ‖c‖ / a) *
      (P i).real {ω | δ ≤ ‖∏ k ∈ range (ENat.toNat (τ i ω)), ψ i k ω - c‖}) l (𝓝 0) := by
    simpa [measureReal_def] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim δ hδ)).const_mul (1 + ‖c‖ / a)
  filter_upwards [hP.eventually_lt_const (half_pos hε)] with i hi
  have h_eq : (P i).real {ω | δ ≤ ‖∏ k ∈ range (ENat.toNat (τ i ω)), ψ i k ω - c‖} =
      (P i).real {ω | δ ≤ ‖∏ k ∈ range (ENat.toNat (τ i ω)), (P i)[e i k | ℱ i k] ω - c‖} := by
    refine measureReal_congr ?_
    filter_upwards [ae_all_iff.2 (hψ i)] with ω hω
    simp only [hω]
  rw [h_eq] at hi
  rw [dist_eq_norm]
  refine (norm_integral_prod_range_stoppingTime_sub_le (he i) (he1 i) (hτ i) (hτ_top i) ha
    (min_le_left _ _) hδ.le (by linarith [min_le_left (‖c‖ / 2) (ε / 2 * a)])).trans_lt ?_
  linarith

end ProbabilityTheory
