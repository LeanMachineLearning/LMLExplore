/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LMLExplore.Algebra.Order.BigOperators.Group.Finset
import LMLExplore.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries

/-!
# Partial sums of `O(g)` sequences, and Cesàro averages

If `f = O(g)` along `ℕ` for a nonnegative sequence `g ≠ 0`, the partial sums of `f` are `O` of those
of `g`. Mathlib's `Asymptotics.IsLittleO.sum_range` is the same statement for `o`, where the partial
sums of `g` must diverge. For `g n = n ^ r` with `r > -1`, the partial sums of `g` are
`O(n ^ (r + 1))` and diverge, so the partial sums of a sequence `O(n ^ r)` are `O(n ^ (r + 1))`, and
those of a sequence `o(n ^ r)` are `o(n ^ (r + 1))`.

Averages `(1/n) ∑ i < n, y i` ignore finitely many terms (`Filter.Tendsto.cesaro`), so an
eventual inequality `z i ≤ y i` between two real sequences passes to their averages up to a
sequence tending to `0`. This gives lower and upper bounds on the averages of `y` from the limits
of the averages of `z`. In the other direction, convergent averages force each term to be
negligible against its index: `(1/n) • x n → 0`, the deterministic step of the converse of the
strong law of large numbers.

In `ℝ≥0∞`, the averages of a sequence of finite terms that converges have the same limit, `∞`
included, and the averages of an antitone sequence are antitone.

## Main statements

* `Asymptotics.IsBigO.sum_range`: if `f = O(g)` with `0 ≤ g` and `g ≠ 0`, then
  `∑ i < n, f i = O(∑ i < n, g i)`.
* `Real.isBigO_sum_range_rpow`: `∑ i < n, i ^ r = O(n ^ (r + 1))` for `r > -1`.
* `Asymptotics.IsBigO.sum_range_rpow`, `Asymptotics.IsLittleO.sum_range_rpow`: for `r > -1`, if
  `f n` is `O(n ^ r)` (respectively `o(n ^ r)`), then `∑ i < n, f i` is `O(n ^ (r + 1))`
  (respectively `o(n ^ (r + 1))`).
* `LMLExplore.exists_tendsto_zero_add_average_le`: if `z i ≤ y i` eventually, the average of `y`
  is at least the average of `z` plus a sequence tending to `0`.
* `LMLExplore.eventually_lt_average_of_eventually_le`,
  `LMLExplore.eventually_average_lt_of_eventually_le`: if `z i ≤ y i` (respectively `y i ≤ z i`)
  eventually and the averages of `z` tend to `V > c` (respectively `U < c`), the averages of `y`
  are eventually larger (respectively smaller) than `c`.
* `LMLExplore.tendsto_average_atTop_of_eventually_le`: if `z i ≤ y i` eventually and the averages
  of `z` tend to `+∞`, so do the averages of `y`.
* `LMLExplore.tendsto_inv_natCast_smul_of_tendsto_average`: if the averages of a sequence `x` in a
  real normed space converge, then `(1/n) • x n → 0`.
* `ENNReal.tendsto_sum_range_div`: if finite `u n` tend to `l` in `ℝ≥0∞`, so do their averages
  `(∑ i < n, u i) / n`.
* `ENNReal.antitoneOn_sum_range_div`: if `u : ℕ → ℝ≥0∞` is antitone, so are its averages
  `(∑ i < n, u i) / n` over `n ≥ 1`.

## Implementation notes

`Asymptotics.IsBigO.sum_range_rpow` is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/SumRpow.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`.
-/

public section

open Filter Topology
open scoped ENNReal

/-! ### Partial sums -/

/-- If `f = O(g)` along `ℕ`, for a sequence `g ≥ 0` that is not identically `0`, then
`∑ i < n, f i = O(∑ i < n, g i)`. The partial sums of `g` may converge. -/
theorem Asymptotics.IsBigO.sum_range {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E} {g : ℕ → ℝ}
    (h : f =O[atTop] g) (hg : 0 ≤ g) (hg' : g ≠ 0) :
    (fun n ↦ ∑ i ∈ Finset.range n, f i) =O[atTop] fun n ↦ ∑ i ∈ Finset.range n, g i := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC.bound
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hg'
  have hm : 0 < g m := (hg m).lt_of_ne' hm
  refine IsBigO.of_bound ((∑ i ∈ Finset.range N, ‖f i‖) / g m + C) ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop m] with n hNn hmn
  have hmS : g m ≤ ∑ i ∈ Finset.range n, g i :=
    Finset.single_le_sum (fun i _ ↦ hg i) (Finset.mem_range.2 hmn)
  rw [Real.norm_of_nonneg (hm.le.trans hmS), ← Finset.sum_range_add_sum_Ico _ hNn, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  -- the terms before `N` are finitely many, and `g m` is at most the partial sum of `g`
  · calc ‖∑ i ∈ Finset.range N, f i‖
        ≤ ∑ i ∈ Finset.range N, ‖f i‖ := norm_sum_le _ _
      _ = (∑ i ∈ Finset.range N, ‖f i‖) / g m * g m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := by gcongr
  -- the terms from `N` on are bounded one by one
  · rw [Finset.mul_sum]
    calc ‖∑ i ∈ Finset.Ico N n, f i‖ ≤ ∑ i ∈ Finset.Ico N n, C * g i := by
          refine norm_sum_le_of_le _ fun i hi ↦ (hN i (Finset.mem_Ico.1 hi).1).trans_eq ?_
          rw [Real.norm_of_nonneg (hg i)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i _ _ ↦ mul_nonneg hC0 (hg i)

/-- For `r > -1`, `∑ i < n, i ^ r = O(n ^ (r + 1))`. -/
theorem Real.isBigO_sum_range_rpow {r : ℝ} (hr : -1 < r) :
    (fun n : ℕ ↦ ∑ i ∈ Finset.range n, (i : ℝ) ^ r) =O[atTop] fun n ↦ (n : ℝ) ^ (r + 1) := by
  refine .of_bound (r + 1)⁻¹ (.of_forall fun n ↦ ?_)
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact sum_range_rpow_le hr n

/-- If `f n = O(n ^ r)` with `r > -1`, then `∑ i < n, f i = O(n ^ (r + 1))`. -/
theorem Asymptotics.IsBigO.sum_range_rpow {E : Type*} [SeminormedAddCommGroup E] {f : ℕ → E}
    {r : ℝ} (h : f =O[atTop] fun n ↦ (n : ℝ) ^ r) (hr : -1 < r) :
    (fun n ↦ ∑ i ∈ Finset.range n, f i) =O[atTop] fun n ↦ (n : ℝ) ^ (r + 1) :=
  (h.sum_range (fun n ↦ by positivity) fun h1 ↦ by simpa using congrFun h1 1).trans
    (Real.isBigO_sum_range_rpow hr)

/-- If `f n = o(n ^ r)` with `r > -1`, then `∑ i < n, f i = o(n ^ (r + 1))`. -/
theorem Asymptotics.IsLittleO.sum_range_rpow {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    {r : ℝ} (h : f =o[atTop] fun n ↦ (n : ℝ) ^ r) (hr : -1 < r) :
    (fun n ↦ ∑ i ∈ Finset.range n, f i) =o[atTop] fun n ↦ (n : ℝ) ^ (r + 1) := by
  have h0 (n : ℕ) : 0 ≤ (n : ℝ) ^ r := by positivity
  refine (h.sum_range h0 ?_).trans_isBigO (Real.isBigO_sum_range_rpow hr)
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).1
    (mt Real.summable_nat_rpow.1 hr.not_gt)

/-! ### Cesàro averages -/

namespace LMLExplore

/-- Averages ignore finitely many terms: if `z i ≤ y i` eventually, the average of `y` is at least
the average of `z` plus a sequence tending to `0`. -/
theorem exists_tendsto_zero_add_average_le {y z : ℕ → ℝ} (h : ∀ᶠ i in atTop, z i ≤ y i) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n : ℕ,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i + r n ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i := by
  refine ⟨fun n ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, min (y i - z i) 0,
    Tendsto.cesaro (tendsto_const_nhds.congr' ?_), fun n ↦ ?_⟩
  · filter_upwards [h] with i hi
    exact (min_eq_right (sub_nonneg.2 hi)).symm
  · rw [← mul_add, ← Finset.sum_add_distrib]
    gcongr with i
    linarith [min_le_left (y i - z i) 0]

/-- If `z i ≤ y i` eventually and the averages of `z` tend to `V > c`, the averages of `y` are
eventually larger than `c`. -/
theorem eventually_lt_average_of_eventually_le {y z : ℕ → ℝ} (h : ∀ᶠ i in atTop, z i ≤ y i)
    {V c : ℝ} (hz : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i) atTop (𝓝 V))
    (hc : c < V) : ∀ᶠ n : ℕ in atTop, c < (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i := by
  obtain ⟨r, hr, hle⟩ := exists_tendsto_zero_add_average_le h
  have hlim := hz.add hr
  rw [add_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hc)] with n hn
  exact hn.trans_le (hle n)

/-- If `y i ≤ z i` eventually and the averages of `z` tend to `U < c`, the averages of `y` are
eventually smaller than `c`. -/
theorem eventually_average_lt_of_eventually_le {y z : ℕ → ℝ} (h : ∀ᶠ i in atTop, y i ≤ z i)
    {U c : ℝ} (hz : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i) atTop (𝓝 U))
    (hc : U < c) : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i < c := by
  obtain ⟨r, hr, hle⟩ := exists_tendsto_zero_add_average_le h
  have hlim := hz.sub hr
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hc)] with n hn
  linarith [hle n]

/-- If `z i ≤ y i` eventually and the averages of `z` tend to `+∞`, so do the averages of `y`. -/
theorem tendsto_average_atTop_of_eventually_le {y z : ℕ → ℝ} (h : ∀ᶠ i in atTop, z i ≤ y i)
    (hz : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, z i) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i) atTop atTop := by
  obtain ⟨r, hr, hle⟩ := exists_tendsto_zero_add_average_le h
  exact tendsto_atTop_mono hle (hz.atTop_add hr)

/-- If the averages of a sequence `x` in a real normed space converge, then `(1/n) • x n → 0`:
the `n`-th term is negligible against `n`. -/
theorem tendsto_inv_natCast_smul_of_tendsto_average {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℕ → E} {c : E}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, x i) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • x n) atTop (𝓝 0) := by
  -- `(1/n) • x n` is the average of the first `n + 1` terms times `(n + 1) / n`, minus the average
  -- of the first `n` terms
  have h₁ := (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat : Tendsto
      (fun n : ℕ ↦ 1 + 1 / (n : ℝ)) atTop (𝓝 (1 + 0))).smul (h.comp (tendsto_add_atTop_nat 1))
  have h₂ := h₁.sub h
  rw [add_zero, one_smul, sub_self] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hcoef : (1 + 1 / (n : ℝ)) * ((n + 1 : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
  simp only [Function.comp_apply, smul_smul, hcoef, Finset.sum_range_succ, smul_add,
    add_sub_cancel_left]

end LMLExplore

/-! ### Averages in `ℝ≥0∞` -/

namespace ENNReal

/-- **Cesàro averages in `ℝ≥0∞`**: if a sequence of finite terms tends to `l`, which may be `∞`, so
do the averages `(∑ i < n, u i) / n`. -/
theorem tendsto_sum_range_div {u : ℕ → ℝ≥0∞} {l : ℝ≥0∞} (hu : ∀ n, u n ≠ ∞)
    (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, u i) / n) atTop (𝓝 l) := by
  -- the case of a finite limit is that of real sequences
  have key {v : ℕ → ℝ≥0∞} {a : ℝ≥0∞} (hv : ∀ n, v n ≠ ∞) (ha : a ≠ ∞)
      (hva : Tendsto v atTop (𝓝 a)) :
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, v i) / n) atTop (𝓝 a) := by
    have h1 := tendsto_ofReal (((ENNReal.tendsto_toReal ha).comp hva).cesaro)
    rw [ENNReal.ofReal_toReal ha] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [inv_mul_eq_div, ENNReal.ofReal_div_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast]
    simp only [Function.comp_apply]
    rw [← ENNReal.toReal_sum fun i _ ↦ hv i,
      ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 fun i _ ↦ hv i)]
  rcases eq_or_ne l ∞ with rfl | hl
  · -- compare with the sequence truncated at a level above `c`
    refine tendsto_nhds_top_iff_nnreal.2 fun c ↦ ?_
    have h1 : Tendsto (fun n ↦ min (u n) (c + 1)) atTop (𝓝 (c + 1)) := by
      simpa using h.min (tendsto_const_nhds (x := (c + 1 : ℝ≥0∞)))
    filter_upwards [(key (fun n ↦ (min_lt_of_right_lt (by finiteness)).ne) (by finiteness)
      h1).eventually (lt_mem_nhds (ENNReal.lt_add_right coe_ne_top one_ne_zero))] with n hn
    refine hn.trans_le ?_
    gcongr
    exact min_le_left _ _
  · exact key hu hl h

/-- The averages `(∑ i < n, u i) / n` of an antitone sequence are antitone over `n ≥ 1`. -/
theorem antitoneOn_sum_range_div {u : ℕ → ℝ≥0∞} (hu : Antitone u) :
    AntitoneOn (fun n : ℕ ↦ (∑ i ∈ Finset.range n, u i) / n) (Set.Ici 1) := by
  intro m hm n _ hmn
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hm)
  refine ENNReal.div_le_of_le_mul' ?_
  rw [← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl hm0) (.inl (natCast_ne_top m))]
  exact (mul_comm _ _).trans_le (by simpa using hu.nsmul_sum_range_le hmn)

end ENNReal
