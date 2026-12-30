/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import LMLExplore.Data.Nat.Sqrt
import TauCeti.Analysis.SpecificLimits.ReciprocalSeries

/-!
# Limits of ratios, and the weights `1 / ((n + 1) (n + 2))` and `2⁻¹ ^ (n + 1)`

A real sequence `u` that stays within a fixed distance `c` of the linear sequence `n ↦ n w`
satisfies `u n / n → w`. Numbers of pulls of bandit algorithms that track static proportions `w`
up to a bounded error have this form, and so does the number `n / m` of complete blocks of `m`
terms among the first `n`. The largest perfect square `Nat.sqrt k ^ 2` below `k` satisfies
`Nat.sqrt k ^ 2 / k → 1` too, though its distance to `k` is unbounded. In a linearly ordered field,
the inverses of `x - a` and of `x` are equivalent as `x → ∞`.

## Main statements

* `LMLExplore.tendsto_div_natCast_of_abs_sub_mul_le`: if `|u n - n w| ≤ c` for every `n`, then
  `u n / n → w`.
* `LMLExplore.tendsto_nat_div_div_atTop`: the number `n / m` of complete blocks of `m` among the
  first `n` natural numbers satisfies `(n / m) / n → 1 / m` (both sides are `0` when `m = 0`).
* `LMLExplore.tendsto_sqrt_sq_div_atTop`: `Nat.sqrt k ^ 2 / k → 1`.
* `LMLExplore.tendsto_inv_sub_div_inv_atTop`: `(x - a)⁻¹ / x⁻¹ → 1` as `x → ∞`, in a linearly
  ordered field with the order topology.
* `LMLExplore.hasSum_inv_add_one_mul_add_two`: the weights `1 / ((n + 1) (n + 2))` sum to `1`.
* `ENNReal.tendsto_natCast_div_natCast_add_atTop`: `n / (n + m) → 1` in `ℝ≥0∞`, for a natural
  number `m`.
* `ENNReal.tsum_geometric_two_add_one`: the weights `2⁻¹ ^ (n + 1)` sum to `1` in `ℝ≥0∞`, so
  they weight a countable mixture, for instance of e-variables.
* `ENNReal.tsum_indicator_Ici_one_sub_mul_pow`: the tail `∑_{t ≥ s} (1 - r) r ^ t` of the
  geometric weights `(1 - r) r ^ t` is `r ^ s` in `ℝ≥0∞`, for `r < 1`.

## Implementation notes

`ENNReal.tsum_indicator_Ici_one_sub_mul_pow` is adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`, and `tendsto_inv_sub_div_inv_atTop` from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation/Abelian.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open Filter Topology
open scoped ENNReal

namespace LMLExplore

/-- If `|u n - n w| ≤ c` for every `n`, then `u n / n → w`. -/
theorem tendsto_div_natCast_of_abs_sub_mul_le {u : ℕ → ℝ} {w c : ℝ}
    (h : ∀ n : ℕ, |u n - n * w| ≤ c) : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 w) := by
  have h0 : Tendsto (fun n : ℕ ↦ (u n - n * w) / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_const_div_atTop_nhds_zero_nat c)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (h n) n.cast_nonneg
  have h1 : Tendsto (fun n : ℕ ↦ (u n - n * w) / n + w) atTop (𝓝 w) := by
    simpa using h0.add_const w
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [sub_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn), sub_add_cancel]

/-- The number of complete blocks of `m` terms among the first `n`, divided by `n`, tends to
`1 / m`: for `m ≠ 0`, `n / m` is within distance `1` of `n / m` computed in `ℝ`, and for `m = 0`
both sides are `0` (as `n / 0 = 0` and `0⁻¹ = 0`). -/
theorem tendsto_nat_div_div_atTop {m : ℕ} :
    Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (m : ℝ)⁻¹) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  refine tendsto_div_natCast_of_abs_sub_mul_le (c := 1) fun n ↦ ?_
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  -- `(n / m) * m ≤ n < (n / m) * m + m`
  have h1 : ((n / m : ℕ) : ℝ) ≤ n * (m : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hm']
    exact_mod_cast Nat.div_mul_le_self n m
  have h2 : (n : ℝ) * (m : ℝ)⁻¹ < (n / m : ℕ) + 1 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hm', add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add (Nat.pos_of_ne_zero hm)
  rw [abs_le]
  constructor <;> linarith

/-- The square `Nat.sqrt k ^ 2` of the integer square root of `k`, divided by `k`, tends to `1`:
`k` lies between `Nat.sqrt k ^ 2` and `(Nat.sqrt k + 1) ^ 2`. -/
theorem tendsto_sqrt_sq_div_atTop :
    Tendsto (fun k : ℕ ↦ ((Nat.sqrt k ^ 2 : ℕ) : ℝ) / k) atTop (𝓝 1) := by
  have hlow : Tendsto (fun k : ℕ ↦ ((Nat.sqrt k : ℝ) / (Nat.sqrt k + 1)) ^ 2) atTop (𝓝 1) := by
    simpa using ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp Nat.tendsto_sqrt_atTop).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hlt : (k : ℝ) < ((Nat.sqrt k : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' k
    rw [div_pow, div_le_div_iff₀ (by positivity) hk']
    push_cast
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with k hk
    rw [div_le_one (by exact_mod_cast hk)]
    exact_mod_cast Nat.sqrt_le' k

/-- The weights `1 / ((n + 1) (n + 2))` sum to `1`. Their partial sums are computed by
`LMLExplore.sum_range_inv_add_one_mul_add_two`. -/
theorem hasSum_inv_add_one_mul_add_two :
    HasSum (fun n : ℕ ↦ (((n : ℝ) + 1) * (n + 2))⁻¹) 1 := by
  refine TauCeti.hasSum_inv_add_one_sub_inv_add_two.congr_fun fun n ↦ ?_
  field_simp
  ring

/-- In a linearly ordered field with the order topology, `(x - a)⁻¹ / x⁻¹ → 1` as `x → ∞`. -/
theorem tendsto_inv_sub_div_inv_atTop {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [TopologicalSpace 𝕜] [OrderTopology 𝕜] (a : 𝕜) :
    Tendsto (fun x ↦ (x - a)⁻¹ / x⁻¹) atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (-a) tendsto_id)).const_mul a).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop a] with x hx
  have : x - a ≠ 0 := (sub_pos.2 hx).ne'
  simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg]
  field_simp
  ring

end LMLExplore

namespace ENNReal

/-- For a natural number `m`, `n / (n + m) → 1` in `ℝ≥0∞` as `n → ∞`. -/
theorem tendsto_natCast_div_natCast_add_atTop (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / (n + m : ℕ)) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := ENNReal.tendsto_ofReal
    ((tendsto_natCast_div_add_atTop (m : ℝ)).comp (tendsto_add_atTop_nat 1))
  rw [ENNReal.ofReal_one] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, ENNReal.ofReal_div_of_pos (by positivity)]
  norm_cast

/-- The geometric weights `2⁻¹ ^ (n + 1)` sum to `1` in `ℝ≥0∞`. -/
theorem tsum_geometric_two_add_one : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
  simp [ENNReal.tsum_geometric_add_one, ENNReal.inv_mul_cancel]

/-- The tail `∑_{t ≥ s} (1 - r) r ^ t` of the geometric weights `(1 - r) r ^ t` is `r ^ s`, for
`r < 1`. -/
theorem tsum_indicator_Ici_one_sub_mul_pow {r : ℝ≥0∞} (hr : r < 1) (s : ℕ) :
    ∑' t, (Set.Ici s).indicator (fun t ↦ (1 - r) * r ^ t) t = r ^ s := by
  rw [← (CompleteLattice.summable (f := fun t ↦ (Set.Ici s).indicator
    (fun t ↦ (1 - r) * r ^ t) (t + s))).sum_add_tsum_nat_add']
  have h1 : ∑ i ∈ Finset.range s, (Set.Ici s).indicator (fun t ↦ (1 - r) * r ^ t) i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (by simpa using hi) _
  have h2 (i : ℕ) : (Set.Ici s).indicator (fun t ↦ (1 - r) * r ^ t) (i + s) =
      (1 - r) * r ^ s * r ^ i := by
    rw [Set.indicator_of_mem (by simp)]
    ring
  simp_rw [h1, h2, zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [mul_right_comm, ENNReal.mul_inv_cancel (tsub_pos_of_lt hr).ne' (by simp), one_mul]

end ENNReal
