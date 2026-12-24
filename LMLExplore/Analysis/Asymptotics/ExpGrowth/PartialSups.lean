/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Order.PartialSups

/-!
# Exponential growth of running maxima and of subsequences

The exponential rate of a sequence `u : ℕ → ℝ≥0∞` is the limit of `log (u n) / n` in `EReal`, finite
or infinite, when it exists. Mathlib's `ExpGrowth.expGrowthInf u` and `ExpGrowth.expGrowthSup u` are
the lower and the upper limits of `log (u n) / n`. This file gives the rate of the running maximum
`partialSups u n = ⨆ k ≤ n, u k`, taken with `1`, and the rate of a sequence read at the times `v n`
of a sequence of integers.

## Main statements

* `ExpGrowth.expGrowthSup_max_one_partialSups`: the upper growth of `max 1 (partialSups u n)` is
  `max 0 (expGrowthSup u)`, if an infinite value of `u` forces `expGrowthSup u = ⊤`.
* `ExpGrowth.tendsto_log_max_one_partialSups_div`: if `log (u n) / n` tends to `a` and an infinite
  value of `u` forces `a = ⊤`, then `log (max 1 (partialSups u n)) / n` tends to `max 0 a`. So the
  running maximum keeps every rate `a ≥ 0`.
* `ExpGrowth.tendsto_log_comp_div`: if `log (u n) / n` tends to `a` and `v n / n` to `b ≠ 0`, then
  `log (u (v n)) / n` tends to `b * a`, for `b ≠ ⊤` or `a ≠ 0`. Mathlib's
  `Monotone.expGrowthInf_comp` and `Monotone.expGrowthSup_comp` are the statements on the lower and
  the upper growth of a monotone `u`.

## Implementation notes

The condition on the infinite values of `u` holds when `u` has none, and when they are absorbing. It
cannot be removed: the sequence `∞, 1, 1, …` has the rate `0`, and its running maximum, `∞` at all
times, has the rate `⊤`.

Adapted from `EValuesResearch/ForLMLExplore/EValues/EProcess/LogSqAdjuster.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and restated on top of Mathlib's `expGrowthInf`
and `expGrowthSup`.
-/

public section

open ENNReal EReal Filter LinearGrowth
open scoped Topology

namespace ExpGrowth

variable {u : ℕ → ℝ≥0∞} {a b : EReal}

/-! ### The running maximum -/

/-- **The upper exponential growth of a running maximum.** If `u` has an infinite value only when
its upper exponential growth is `⊤`, then the running maximum of `u`, taken with `1`, has the upper
exponential growth of `u`, or `0` if this is larger. -/
theorem expGrowthSup_max_one_partialSups (htop : ∀ k, u k = ∞ → expGrowthSup u = ⊤) :
    expGrowthSup (fun n ↦ max 1 (partialSups u n)) = max 0 (expGrowthSup u) := by
  refine le_antisymm (expGrowthSup_le_iff.2 fun b hb ↦ ?_) ?_
  · obtain ⟨hb0, hub⟩ := max_lt_iff.1 hb
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_exp hub)
    -- the maximum of the first terms is finite, hence below `exp (b n)` for large `n`
    have hfin : max 1 (partialSups u N) ≠ ∞ := by
      refine (max_lt one_lt_top ((partialSups_iff_forall (· < ∞) max_lt_iff).2 fun k _ ↦ ?_)).ne
      exact lt_top_iff_ne_top.2 fun hk ↦ (htop k hk ▸ hub).not_ge le_top
    have hconst : expGrowthSup (fun _ ↦ max 1 (partialSups u N)) < b := by
      rwa [expGrowthSup_const (by positivity) hfin]
    filter_upwards [eventually_le_exp hconst] with n hn
    refine max_le ((le_max_left _ _).trans hn) (partialSups_le _ _ _ fun k hk ↦ ?_)
    rcases le_total k N with hkN | hkN
    · exact ((le_partialSups_of_le u hkN).trans (le_max_right _ _)).trans hn
    · exact (hN k hkN).trans (by gcongr)
  · calc max 0 (expGrowthSup u)
        = expGrowthSup ((fun _ ↦ 1) ⊔ u) := by
          rw [expGrowthSup_sup, expGrowthSup_const one_ne_zero one_ne_top]
      _ ≤ expGrowthSup (fun n ↦ max 1 (partialSups u n)) :=
          expGrowthSup_monotone fun n ↦ sup_le_sup_left (le_partialSups u n) _

/-- **The running maximum keeps the exponential rate.** If `log (u n) / n` tends to `a` and `u` has
an infinite value only when `a = ⊤`, then the running maximum of `u`, taken with `1`, has the rate
`max 0 a`, which is `a` for `a ≥ 0`. -/
theorem tendsto_log_max_one_partialSups_div (htop : ∀ k, u k = ∞ → a = ⊤)
    (h : Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ log (max 1 (partialSups u n)) / n) atTop (𝓝 (max 0 a)) := by
  have hinf : expGrowthInf u = a := h.liminf_eq
  have hsup : expGrowthSup u = a := h.limsup_eq
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · calc max 0 a
        = max (expGrowthInf fun _ ↦ 1) (expGrowthInf u) := by
          rw [expGrowthInf_const one_ne_zero one_ne_top, hinf]
      _ ≤ expGrowthInf (fun n ↦ max 1 (partialSups u n)) :=
          max_le (expGrowthInf_monotone fun n ↦ le_max_left _ _)
            (expGrowthInf_monotone fun n ↦ (le_partialSups u n).trans (le_max_right _ _))
  · exact hsup ▸ (expGrowthSup_max_one_partialSups fun k hk ↦ hsup.trans (htop k hk)).le

/-! ### Subsequences -/

/-- **The exponential rate along a sequence of times.** If `log (u n) / n` tends to `a` and
`v n / n` tends to `b ≠ 0`, with `b ≠ ⊤` or `a ≠ 0`, then `log (u (v n)) / n` tends to `b * a`. -/
theorem tendsto_log_comp_div {v : ℕ → ℕ} (h : Tendsto (fun n : ℕ ↦ log (u n) / n) atTop (𝓝 a))
    (hv : Tendsto (fun n ↦ (v n : EReal) / n) atTop (𝓝 b)) (hb : b ≠ 0)
    (hb' : b ≠ ⊤ ∨ a ≠ 0) :
    Tendsto (fun n : ℕ ↦ log (u (v n)) / n) atTop (𝓝 (b * a)) := by
  have hv' : Tendsto v atTop atTop :=
    tendsto_atTop_of_linearGrowthInf_natCast_pos (hv.liminf_eq.trans_ne hb)
  have hb0 : b ≠ ⊥ := fun h0 ↦
    (h0 ▸ ge_of_tendsto' hv fun n ↦ EReal.div_nonneg (by positivity) (by positivity)).not_gt
      bot_lt_zero
  refine (EReal.Tendsto.mul hv (h.comp hv') (.inl hb) (.inl hb) (.inl hb0) hb').congr' ?_
  filter_upwards [hv'.eventually_ne_atTop 0] with n hn
  rw [Function.comp_apply, mul_comm, EReal.div_mul_div_cancel (natCast_ne_bot _) (natCast_ne_top _)
    (by exact_mod_cast hn)]

end ExpGrowth
