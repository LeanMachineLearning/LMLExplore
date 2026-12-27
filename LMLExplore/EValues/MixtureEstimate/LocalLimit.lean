/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Measure
public import LMLExplore.EValues.MixtureEstimate.Basic
public import LMLExplore.EValues.MixtureEstimate.WealthLimit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LMLExplore.Analysis.SpecialFunctions.Gaussian.Integral
import LMLExplore.Analysis.SpecialFunctions.Log.ProdOneAdd
import LMLExplore.MeasureTheory.Function.LocallyIntegrable
import LMLExplore.MeasureTheory.Integral.Asymptotics

/-!
# The local limit of the wealth of a mixture of bets

Let `M x n θ = ∫ ∏ i < n, (1 + l * (x i - θ)) ∂π(l)` be the wealth of a mixture of constant bets
against the mean `θ`. Suppose that the finite mixing measure `π`, carried by a bounded set, is
regularly varying at `0`: for a function `R` that is regularly varying of index `β > 0` at `0⁺`, the
masses of `(0, ε]` and `[-ε, 0)` are equivalent to `p R(ε)` and `(1 - p) R(ε)`. When the number of
bounded gains `x i - θ` grows, but their sum stays of the order of the square root of the sum of
their squares, only the bets close to `0` matter in the limit.

This file proves a limit of the wealth along any filter, for gains `x k i - θ k`, `i < N k`, that
depend on the index `k` of the filter, and for scales `r k → 0⁺`. If `r k` times the sum of the
gains tends to `-z` and `(r k)²` times the sum of their squares tends to `1`, then
`(M (x k) (N k) (θ k) - π {0}) / R (r k) → β Ψ(z)`, where `Ψ` is the function
`ProbabilityTheory.mixtureWealthLimit p β`.

The motivation is the local limit of the wealth around the empirical means `m n` of a sequence in
`[0, 1]` whose empirical variances tend to `V > 0` [EVR26, Note 65, proof of Theorem 3.2]. It is the
case `N n = n`, `r n = 1 / √(V n)` and `θ n = m n + z √(V / n)`.

## Main statements

* `ProbabilityTheory.tendstoLocallyUniformly_constBetWealth_mul`: the limit of the wealth of the
  bets `s * r k`, locally uniformly in `s`, for uniformly bounded gains.
* `ProbabilityTheory.tendsto_mixtureBetWealth_sub_div_of_tendsto_sum`: the limit of the wealth of
  the mixture along a filter, for a finite mixing measure carried by a bounded set and regularly
  varying at `0` with a positive index, and for uniformly bounded gains with nonnegative factors.

## Implementation notes

The logarithm of the wealth of the bet `s * r k` is `s ∑ gains * r k - s² ∑ gains² * (r k)² / 2`, up
to an error that is uniform for `|s| ≤ T`. For `|s| > T`, the wealth is at most a Gaussian function
of `s`. So the error made by replacing the wealth by its limit in the integral is at most `ε` times
the integral of a Gaussian function of `l / r k`, for every `ε > 0`. The integrals of the Gaussian
functions converge by the Abelian theorem
`MeasureTheory.Measure.IsRegularlyVaryingAtZero.tendsto_setIntegral_exp_div`.

The limit `1` of the sum of the squares is a normalization: if it is `V > 0` for the scale `r k`,
then it is `1` for the scale `r k / √V`.

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/LocalLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open Filter MeasureTheory Set
open Finset (range)
open scoped Topology

namespace ProbabilityTheory

variable {π : Measure ℝ} {R : ℝ → ℝ} {β p z : ℝ}
  {ι : Type*} {L : Filter ι} {x : ι → ℕ → ℝ} {N : ι → ℕ} {θ r : ι → ℝ} {a B K : ℝ}

/-- **The wealth of small bets.** For each `k`, let `x k i - θ k`, `i < N k`, be gains, with a
common bound `B` eventually along the filter `L`, and let `r k → 0` be scales such that
`r k * ∑ i < N k, (x k i - θ k)` tends to `a` and `r k ^ 2 * ∑ i < N k, (x k i - θ k) ^ 2` tends to
`V`. Then the wealth of the bet `s * r k` tends to `exp (a * s - V / 2 * s ^ 2)`, locally uniformly
in `s`. -/
theorem tendstoLocallyUniformly_constBetWealth_mul {V : ℝ}
    (hx : ∀ᶠ k in L, ∀ i < N k, |x k i - θ k| ≤ B) (hr : Tendsto r L (𝓝 0))
    (h1 : Tendsto (fun k ↦ r k * ∑ i ∈ range (N k), (x k i - θ k)) L (𝓝 a))
    (h2 : Tendsto (fun k ↦ r k ^ 2 * ∑ i ∈ range (N k), (x k i - θ k) ^ 2) L (𝓝 V)) :
    TendstoLocallyUniformly (fun k s ↦ constBetWealth (x k) (N k) (s * r k) (θ k))
      (fun s ↦ Real.exp (a * s - V / 2 * s ^ 2)) L := by
  simp only [Finset.mul_sum, ← mul_pow] at h1 h2
  simp only [constBetWealth_def, mul_assoc]
  refine Real.tendstoLocallyUniformly_prod_one_add_mul (fun ε hε ↦ ?_) h1 h2
  have hrB : Tendsto (fun k ↦ |r k| * B) L (𝓝 0) := by simpa using hr.abs.mul_const B
  filter_upwards [hx, hrB.eventually_le_const hε] with k hk hrk i hi
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hk i (Finset.mem_range.1 hi)) (abs_nonneg _)).trans hrk

/-- At the scale `ρ`, the wealth of the bet `s * ρ` and `exp (a * s - s ^ 2 / 2)` are both at most
`exp ((|a| + 1) * |s| - s ^ 2 / (4 * (1 + Y)))`, and so is their difference. -/
private lemma abs_constBetWealth_mul_sub_exp_le {x : ℕ → ℝ} {n : ℕ} {s θ ρ Y : ℝ} (hY : 0 ≤ Y)
    (h : ∀ i < n, s * ρ * (x i - θ) ∈ Icc (-1) Y)
    (h1 : |ρ * ∑ i ∈ range n, (x i - θ)| ≤ |a| + 1)
    (h2 : 1 / 2 ≤ ρ ^ 2 * ∑ i ∈ range n, (x i - θ) ^ 2) :
    |constBetWealth x n (s * ρ) θ - Real.exp (a * s - 1 / 2 * s ^ 2)| ≤
      Real.exp ((|a| + 1) * |s| - s ^ 2 / (4 * (1 + Y))) := by
  have hle {u v : ℝ} (huv : |u| ≤ v) : u * s ≤ v * |s| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
  have hs {q : ℝ} (hq : 1 / 2 ≤ q) : s ^ 2 / (4 * (1 + Y)) ≤ s ^ 2 * q / (2 * (1 + Y)) := by
    calc s ^ 2 / (4 * (1 + Y)) = s ^ 2 * (1 / 2) / (2 * (1 + Y)) := by
          field_simp
          norm_num
      _ ≤ s ^ 2 * q / (2 * (1 + Y)) := by gcongr
  refine abs_sub_le_of_nonneg_of_le ?_ ?_ (Real.exp_pos _).le
    (Real.exp_le_exp.2 (sub_le_sub (hle (lt_add_one _).le) ?_))
  · rw [constBetWealth_def]
    exact Finset.prod_nonneg fun i hi ↦ by linarith [(h i (Finset.mem_range.1 hi)).1]
  · rw [constBetWealth_def]
    refine (Real.prod_one_add_le_exp_sum_sub_sum_sq_div hY
      fun i hi ↦ h i (Finset.mem_range.1 hi)).trans (Real.exp_le_exp.2 (sub_le_sub ?_ ?_))
    · rw [← Finset.mul_sum, mul_assoc, mul_comm s]
      exact hle h1
    · simp only [mul_pow, ← Finset.mul_sum, mul_assoc (s ^ 2)]
      exact hs h2
  · calc s ^ 2 / (4 * (1 + Y)) ≤ s ^ 2 / (4 * (1 + 0)) := by gcongr
      _ ≤ 1 / 2 * s ^ 2 := by linarith [sq_nonneg s]

/-- The comparison of the wealth with its limit, for all the bets at once: up to a factor `ε`, the
error is at most a Gaussian function of the rescaled bet `l / r k`. -/
private lemma exists_forall_eventually_abs_constBetWealth_sub_exp_le
    (hK : ∀ᵐ l ∂π, |l| ≤ K) (hx : ∀ᶠ k in L, ∀ i < N k, |x k i - θ k| ≤ B)
    (h0 : ∀ᶠ k in L, ∀ᵐ l ∂π, ∀ i < N k, 0 ≤ 1 + l * (x k i - θ k))
    (hr : Tendsto r L (𝓝[>] 0))
    (h1 : Tendsto (fun k ↦ r k * ∑ i ∈ range (N k), (x k i - θ k)) L (𝓝 a))
    (h2 : Tendsto (fun k ↦ r k ^ 2 * ∑ i ∈ range (N k), (x k i - θ k) ^ 2) L (𝓝 1)) :
    ∃ c > 0, ∀ ε > 0, ∀ᶠ k in L, ∀ᵐ l ∂π, |constBetWealth (x k) (N k) l (θ k) -
      Real.exp (a * (l / r k) - 1 / 2 * (l / r k) ^ 2)| ≤
        ε * Real.exp ((|a| + 1) * |l / r k| - c * (l / r k) ^ 2) := by
  obtain ⟨hr0, hrpos⟩ := tendsto_nhdsWithin_iff.1 hr
  set Y := |K| * |B|
  have hY : 0 ≤ Y := by positivity
  set c := 1 / (8 * (1 + Y))
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun ε hε ↦ ?_⟩
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧ Real.exp (-(c * T ^ 2)) ≤ ε := by
    refine ⟨√(|Real.log ε| / c), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hc.ne', ← Real.le_log_iff_exp_le hε]
    exact neg_abs_le _
  have hunif := Metric.tendstoUniformlyOn_iff.1 (tendstoLocallyUniformly_iff_forall_isCompact.1
    (tendstoLocallyUniformly_constBetWealth_mul hx hr0 h1 h2) (Metric.closedBall 0 T)
    (isCompact_closedBall 0 T)) (ε * Real.exp (-(c * T ^ 2))) (by positivity)
  filter_upwards [hunif, hrpos, hx, h0, h1.abs.eventually_le_const (lt_add_one |a|),
    h2.eventually_const_le one_half_lt_one] with k hk hrk hxk h0k h1k h2k
  filter_upwards [hK, h0k] with l hlK hl0
  obtain ⟨s, rfl⟩ : ∃ s, l = s * r k := ⟨l / r k, (div_mul_cancel₀ l (ne_of_gt hrk)).symm⟩
  rw [mul_div_cancel_right₀ s (ne_of_gt hrk)]
  rcases le_or_gt |s| T with hsT | hsT
  · -- the bets `s * r k` with `|s| ≤ T`: uniform convergence
    have h := hk s (mem_closedBall_zero_iff.2 hsT)
    rw [dist_comm, Real.dist_eq] at h
    refine h.le.trans ?_
    gcongr
    have h3 : c * s ^ 2 ≤ c * T ^ 2 := by
      rw [← sq_abs s]
      gcongr
    linarith [mul_nonneg (add_nonneg (abs_nonneg a) zero_le_one) (abs_nonneg s)]
  · -- the bets `s * r k` with `|s| > T`: the wealth and its limit are both small
    refine (abs_constBetWealth_mul_sub_exp_le hY (fun i hi ↦ ⟨by linarith [hl0 i hi], ?_⟩)
      h1k h2k).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le))
    · refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hlK.trans (le_abs_self K)) ((hxk i hi).trans (le_abs_self B))
        (abs_nonneg _) (abs_nonneg K)
    · rw [← Real.exp_add, Real.exp_le_exp]
      have h3 : c * T ^ 2 ≤ c * s ^ 2 := by
        rw [← sq_abs s]
        gcongr
      have h4 : s ^ 2 / (4 * (1 + Y)) = 2 * (c * s ^ 2) := by
        simp only [c]
        field_simp
        ring
      linarith

/-- The wealth of a mixture without the contribution of the bet `0`, whose wealth is `1`. -/
private lemma mixtureBetWealth_sub_measureReal_zero {x : ℕ → ℝ} {n : ℕ} {θ : ℝ}
    (hint : Integrable (fun l ↦ constBetWealth x n l θ) π) :
    mixtureBetWealth π x n θ - π.real {0} = ∫ l in {0}ᶜ, constBetWealth x n l θ ∂π := by
  rw [mixtureBetWealth_def, ← integral_add_compl (measurableSet_singleton 0) hint,
    integral_singleton, constBetWealth_zero_bet]
  simp only [smul_eq_mul, mul_one, add_sub_cancel_left]

/-- **The local limit of the wealth of a mixture, along a filter.** Let `π` be a finite mixing
measure carried by `[-K, K]`, regularly varying at `0` with the scale function `R`, the index
`β > 0` and the proportion `p` on the positive side. For each `k`, let `x k i - θ k`, `i < N k`, be
gains such that, eventually along the filter `L`, they are bounded by `B` and the factors
`1 + l * (x k i - θ k)` are nonnegative for `π`-almost every bet `l`. Let `r k → 0⁺` be scales such
that `r k * ∑ i < N k, (x k i - θ k)` tends to `-z` and `r k ^ 2 * ∑ i < N k, (x k i - θ k) ^ 2`
tends to `1`. Then the wealth of the mixture against `θ k`, minus the mass of `{0}` and divided by
`R (r k)`, tends to `β * mixtureWealthLimit p β z`. -/
theorem tendsto_mixtureBetWealth_sub_div_of_tendsto_sum [IsFiniteMeasure π]
    (h : π.IsRegularlyVaryingAtZero R β p) (hβ : 0 < β) (hK : ∀ᵐ l ∂π, |l| ≤ K)
    (hx : ∀ᶠ k in L, ∀ i < N k, |x k i - θ k| ≤ B)
    (h0 : ∀ᶠ k in L, ∀ᵐ l ∂π, ∀ i < N k, 0 ≤ 1 + l * (x k i - θ k))
    (hr : Tendsto r L (𝓝[>] 0))
    (h1 : Tendsto (fun k ↦ r k * ∑ i ∈ range (N k), (x k i - θ k)) L (𝓝 (-z)))
    (h2 : Tendsto (fun k ↦ r k ^ 2 * ∑ i ∈ range (N k), (x k i - θ k) ^ 2) L (𝓝 1)) :
    Tendsto (fun k ↦ (mixtureBetWealth π (x k) (N k) (θ k) - π.real {0}) / R (r k)) L
      (𝓝 (β * mixtureWealthLimit p β z)) := by
  obtain ⟨c, hc, hW⟩ := exists_forall_eventually_abs_constBetWealth_sub_exp_le hK hx h0 hr h1 h2
  set b := |-z| + 1
  -- the wealth without the bet `0`, the functions of its limit, and their dominating functions
  set W : ι → ℝ → ℝ := fun k l ↦ constBetWealth (x k) (N k) l (θ k)
  set G : ℝ → ℝ → ℝ → ℝ := fun a c s ↦ Real.exp (a * s - c * s ^ 2)
  have hWint (k : ι) : Integrable (W k) π := by
    have hW : Continuous (W k) := by fun_prop
    exact hW.continuousOn.integrable_of_ae_mem isCompact_Icc (hK.mono fun l hl ↦ abs_le.1 hl)
  have hGint (a : ℝ) {c : ℝ} (hc : 0 < c) (k : ι) : Integrable (fun l ↦ G a c (l / r k)) π :=
    Real.integrable_exp_mul_sub_mul_sq (X := fun l ↦ l / r k) (by fun_prop) a hc
  have hlim (a : ℝ) {c : ℝ} (hc : 0 < c) := (h.tendsto_setIntegral_exp_div hβ a hc).comp hr
  -- the difference of the integrals is negligible
  have hlittle : (fun k ↦ ∫ l in {0}ᶜ, (W k l - G (-z) (1 / 2) (l / r k)) ∂π) =o[L]
      fun k ↦ ∫ l in {0}ᶜ, (G b c (l / r k) + G (-b) c (l / r k)) ∂π := by
    refine isLittleO_integral_of_forall_norm_le
      (.of_forall fun k ↦ ((hGint b hc k).add (hGint (-b) hc k)).integrableOn) fun ε hε ↦ ?_
    filter_upwards [hW ε hε] with k hk
    filter_upwards [ae_restrict_of_ae hk] with l hl
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rcases abs_cases (l / r k) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hbig : (fun k ↦ ∫ l in {0}ᶜ, (G b c (l / r k) + G (-b) c (l / r k)) ∂π) =O[L]
      fun k ↦ R (r k) := by
    refine Asymptotics.isBigO_of_div_tendsto_nhds ((hr.eventually
      h.isRegularlyVarying.eventually_pos).mono fun k hk hk0 ↦ absurd hk0 hk.ne') _
      (((hlim b hc).add (hlim (-b) hc)).congr fun k ↦ ?_)
    rw [Pi.div_apply, integral_add (hGint b hc k).integrableOn (hGint (-b) hc k).integrableOn]
    simp only [G, Function.comp_apply, add_div]
  have hsum := (hlim (-z) one_half_pos).add (hlittle.trans_isBigO hbig).tendsto_div_nhds_zero
  convert hsum using 2 with k
  · rw [mixtureBetWealth_sub_measureReal_zero (hWint k), Function.comp_apply, ← add_div,
      integral_sub (hWint k).integrableOn (hGint (-z) one_half_pos k).integrableOn]
    simp only [W, G, add_sub_cancel]
  · rw [mixtureWealthLimit_eq_add p hβ]
    simp only [neg_mul, neg_neg, one_div_mul_eq_div, add_zero]

end ProbabilityTheory
