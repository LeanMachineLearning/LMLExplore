/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Finite products of factors close to `1`

The logarithm of a finite product `∏ i ∈ s, (1 + f i)` of positive factors is close to
`∑ f i - (∑ f i ^ 2) / 2` when the `f i` are small. For a family of finite sets of real numbers
`y k i`, `i ∈ t k`, that become uniformly small along a filter, whose sums tend to `a` and whose
sums of squares tend to `V`, the products `∏ i ∈ t k, (1 + s * y k i)` tend to
`exp (a * s - V / 2 * s ^ 2)`, locally uniformly in `s`.

## Main statements

* `Real.abs_log_prod_one_add_sub_le`: for `|f i| ≤ 1 / 2`, the logarithm of `∏ i ∈ s, (1 + f i)`
  differs from `∑ f i - (∑ f i ^ 2) / 2` by at most `2 ∑ |f i| ^ 3`.
* `Real.prod_one_add_le_exp_sum_sub_sum_sq_div`: for `f i ∈ [-1, Y]` and `0 ≤ Y`, the product
  `∏ i ∈ s, (1 + f i)` is at most `exp (∑ f i - (∑ f i ^ 2) / (2 (1 + Y)))`.
* `Real.tendstoLocallyUniformly_prod_one_add_mul`: the locally uniform limit.

## Implementation notes

The expansion and its limit are adapted from
`EValuesResearch/Results/MixtureMeanEstimator/LocalLimit.lean`, and the upper bound from
`EValuesResearch/Results/MixtureMeanEstimator/Basic.lean`, in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

variable {ι κ : Type*} {s : Finset κ} {f : κ → ℝ}

/-- For `|f i| ≤ 1 / 2`, the logarithm of the product `∏ i ∈ s, (1 + f i)` differs from
`∑ f i - (∑ f i ^ 2) / 2` by at most `2 ∑ |f i| ^ 3`. -/
theorem abs_log_prod_one_add_sub_le (hf : ∀ i ∈ s, |f i| ≤ 1 / 2) :
    |log (∏ i ∈ s, (1 + f i)) - (∑ i ∈ s, f i - (∑ i ∈ s, f i ^ 2) / 2)| ≤
      2 * ∑ i ∈ s, |f i| ^ 3 := by
  rw [log_prod fun i hi ↦ by linarith [neg_le_of_abs_le (hf i hi)], Finset.sum_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  -- the expansion of order two of `-log (1 - x)` at `x = -f i`
  have h := abs_neg_log_one_sub_sub_sum_Icc_le ((abs_neg (f i)).trans_le (hf i hi)) 2
  rw [abs_neg, ← abs_neg] at h
  convert h using 2
  simp only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _), Finset.Icc_self, Finset.sum_singleton,
    sub_neg_eq_add]
  push_cast
  ring

/-- For `f i ∈ [-1, Y]` and `0 ≤ Y`, the product `∏ i ∈ s, (1 + f i)` is at most
`exp (∑ f i - (∑ f i ^ 2) / (2 (1 + Y)))`. -/
theorem prod_one_add_le_exp_sum_sub_sum_sq_div {Y : ℝ} (hY : 0 ≤ Y)
    (hf : ∀ i ∈ s, f i ∈ Icc (-1) Y) :
    ∏ i ∈ s, (1 + f i) ≤ exp (∑ i ∈ s, f i - (∑ i ∈ s, f i ^ 2) / (2 * (1 + Y))) := by
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi ↦ by linarith [(hf i hi).1]) fun i hi ↦
    one_add_le_exp_sub_sq_div_two_mul_one_add hY (hf i hi).2

variable {l : Filter ι} {t : ι → Finset κ} {y : ι → κ → ℝ} {a V : ℝ}

/-- The logarithms of the products `∏ i ∈ t k, (1 + s * y k i)` converge uniformly for
`|s| ≤ T`. -/
private lemma tendstoUniformlyOn_log_prod_one_add_mul {T : ℝ} (hT : 0 < T)
    (h0 : ∀ ε > 0, ∀ᶠ k in l, ∀ i ∈ t k, |y k i| ≤ ε)
    (h1 : Tendsto (fun k ↦ ∑ i ∈ t k, y k i) l (𝓝 a))
    (h2 : Tendsto (fun k ↦ ∑ i ∈ t k, y k i ^ 2) l (𝓝 V)) :
    TendstoUniformlyOn (fun k s ↦ log (∏ i ∈ t k, (1 + s * y k i)))
      (fun s ↦ a * s - V / 2 * s ^ 2) l {s | |s| ≤ T} := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun k ↦ T * |∑ i ∈ t k, y k i - a| +
      T ^ 2 / 2 * |∑ i ∈ t k, y k i ^ 2 - V|) l (𝓝 0) := by
    simpa using ((h1.sub_const a).abs.const_mul T).add ((h2.sub_const V).abs.const_mul (T ^ 2 / 2))
  -- the bound `η` of the `y k i` makes the remainder smaller than `ε / 2`
  set η := min (1 / (2 * T)) (ε / (4 * T ^ 3 * (|V| + 1)))
  have hη : 0 < η := by positivity
  filter_upwards [h0 η hη, hlim.eventually_lt_const (half_pos hε),
    h2.eventually_le_const ((le_abs_self V).trans_lt (lt_add_one |V|))] with k hk hS hQ s hs
  have hsy (i : κ) (hi : i ∈ t k) : |s * y k i| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |s| * |y k i| ≤ T * (1 / (2 * T)) := by
          gcongr
          exact (hk i hi).trans (min_le_left _ _)
      _ = 1 / 2 := by field_simp
  have hcube : 2 * ∑ i ∈ t k, |s * y k i| ^ 3 ≤ ε / 2 := by
    calc 2 * ∑ i ∈ t k, |s * y k i| ^ 3
      _ ≤ 2 * ∑ i ∈ t k, T ^ 3 * η * y k i ^ 2 := by
          gcongr with i hi
          rw [abs_mul, mul_pow, pow_succ |y k i|, sq_abs, mul_assoc, mul_comm η]
          gcongr
          exact hk i hi
      _ ≤ 2 * (T ^ 3 * η * (|V| + 1)) := by
          rw [← Finset.mul_sum]
          gcongr
      _ ≤ 2 * (T ^ 3 * (ε / (4 * T ^ 3 * (|V| + 1))) * (|V| + 1)) := by
          gcongr
          exact min_le_right _ _
      _ = ε / 2 := by field_simp; ring
  have h := abs_log_prod_one_add_sub_le hsy
  simp only [mul_pow, ← Finset.mul_sum] at h
  rw [dist_comm, dist_eq]
  calc |log (∏ i ∈ t k, (1 + s * y k i)) - (a * s - V / 2 * s ^ 2)|
    _ = |(log (∏ i ∈ t k, (1 + s * y k i)) -
          (s * ∑ i ∈ t k, y k i - s ^ 2 * (∑ i ∈ t k, y k i ^ 2) / 2)) +
          (s * (∑ i ∈ t k, y k i - a) + -(s ^ 2 / 2 * (∑ i ∈ t k, y k i ^ 2 - V)))| := by
        congr 1
        ring
    _ ≤ ε / 2 + (|s| * |∑ i ∈ t k, y k i - a| + s ^ 2 / 2 * |∑ i ∈ t k, y k i ^ 2 - V|) := by
        refine (abs_add_le _ _).trans (add_le_add (h.trans hcube) ((abs_add_le _ _).trans_eq ?_))
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 2 / 2)]
    _ ≤ ε / 2 + (T * |∑ i ∈ t k, y k i - a| + T ^ 2 / 2 * |∑ i ∈ t k, y k i ^ 2 - V|) := by
        rw [← sq_abs s]
        gcongr
    _ < ε := by linarith

/-- **The limit of products of factors close to `1`.** Let `y k i`, `i ∈ t k`, be finite families of
real numbers that become uniformly small along a filter, whose sums tend to `a` and whose sums of
squares tend to `V`. Then `∏ i ∈ t k, (1 + s * y k i)` tends to `exp (a * s - V / 2 * s ^ 2)`,
locally uniformly in `s`. -/
theorem tendstoLocallyUniformly_prod_one_add_mul
    (h0 : ∀ ε > 0, ∀ᶠ k in l, ∀ i ∈ t k, |y k i| ≤ ε)
    (h1 : Tendsto (fun k ↦ ∑ i ∈ t k, y k i) l (𝓝 a))
    (h2 : Tendsto (fun k ↦ ∑ i ∈ t k, y k i ^ 2) l (𝓝 V)) :
    TendstoLocallyUniformly (fun k s ↦ ∏ i ∈ t k, (1 + s * y k i))
      (fun s ↦ exp (a * s - V / 2 * s ^ 2)) l := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK ↦ ?_
  obtain ⟨T, hT, hKT⟩ := hK.isBounded.exists_pos_norm_le
  have hlog := (tendstoUniformlyOn_log_prod_one_add_mul hT h0 h1 h2).mono (s' := K) hKT
  -- the limit of the logarithms is bounded on `K`, and `exp` is uniformly continuous on a ball
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun s ↦ a * s - V / 2 * s ^ 2)
    (by fun_prop)
  have hexp := (isCompact_closedBall (0 : ℝ) (M + 1)).uniformContinuousOn_of_continuous
    continuous_exp.continuousOn
  refine (hexp.comp_tendstoUniformlyOn_eventually ?_ (fun s hs ↦ ?_) hlog).congr ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlog 1 one_pos] with k hk s hs
    rw [mem_closedBall_zero_iff]
    have h := norm_sub_norm_le (log (∏ i ∈ t k, (1 + s * y k i))) (a * s - V / 2 * s ^ 2)
    have h' := hk s hs
    rw [dist_comm, dist_eq_norm] at h'
    linarith [hM s hs]
  · rw [mem_closedBall_zero_iff]
    exact (hM s hs).trans (lt_add_one M).le
  · filter_upwards [h0 (1 / (2 * T)) (by positivity)] with k hk s hs
    refine exp_log (Finset.prod_pos fun i hi ↦ ?_)
    have h : |s * y k i| ≤ T * (1 / (2 * T)) := by
      rw [abs_mul]
      gcongr
      exacts [hKT s hs, hk i hi]
    have hT2 : T * (1 / (2 * T)) = 1 / 2 := by field_simp
    linarith [neg_le_of_abs_le h]

end Real
