/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Continuity of functions on the extended reals, limits of sums, and growth rates

A function on the extended real line `EReal` is continuous as soon as its restriction to the reals
is continuous and has limits at `+∞` and `-∞` equal to its values at `⊤` and `⊥`.

The limit of a sum of extended reals is the sum of the limits, unless the limits are `⊤` and `⊥`.

A growth rate `liminf (f n / n)` of extended real numbers is at least the limit `L` of `r n / n`
for real numbers `r n` that eventually bound `f n` from below. If the terms of `u` shifted by a
fixed number of indices have a growth rate, then `u` has the same growth rate.

## Main statements

* `EReal.continuous_of_continuous_coe_of_tendsto`: the continuity criterion above.
* `EReal.Tendsto.add`: the limit of a sum is the sum of the limits, unless they are `⊤` and `⊥`.
* `EReal.tendsto_add_coe_div_natCast`: adding a real constant to `u i` does not change the limit of
  `u i / n i` when `n i → ∞`.
* `EReal.le_liminf_div_natCast_of_le`: the lower bound on growth rates above.
* `EReal.tendsto_div_natCast_of_tendsto_add`: if `u (m + s) / m → L`, then `u n / n → L`.

## References

* The criterion is adapted from the Lean proof in
  `EValuesResearch/Results/SubGaussianCompleteClass.lean` and
  `EValuesResearch/Results/SubGaussianCompleteClassAux.lean` (commit `dd4072f`) of the paper
  project `RemyDegenne/evalues_research`.
* `EReal.tendsto_div_natCast_of_tendsto_add` is adapted from a step of
  `EValuesResearch/ForLMLExplore/EValues/TestSupermartingale/BetAfterVisits.lean` (commit
  `6db2ef6`) of the same project.
-/

public section

open Filter Topology

namespace EReal

/-- A function on the extended real line is continuous when its restriction to the reals is
continuous, with limits at `+∞` and `-∞` equal to its values at `⊤` and `⊥`. -/
theorem continuous_of_continuous_coe_of_tendsto {Y : Type*} [TopologicalSpace Y] {G : EReal → Y}
    (hG : Continuous fun t : ℝ ↦ G t) (htop : Tendsto (fun t : ℝ ↦ G t) atTop (𝓝 (G ⊤)))
    (hbot : Tendsto (fun t : ℝ ↦ G t) atBot (𝓝 (G ⊥))) : Continuous G := by
  refine continuous_iff_continuousAt.2 fun l ↦ ?_
  induction l using EReal.rec with
  | bot =>
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, EReal.nhdsWithin_bot]
    exact tendsto_map'_iff.2 hbot
  | coe t => exact EReal.isOpenEmbedding_coe.continuousAt_iff.1 hG.continuousAt
  | top =>
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, EReal.nhdsWithin_top]
    exact tendsto_map'_iff.2 htop

/-- If `f → a` and `g → b` in `EReal`, and `(a, b)` is neither `(⊤, ⊥)` nor `(⊥, ⊤)`, then
`f + g → a + b`. -/
protected theorem Tendsto.add {α : Type*} {l : Filter α} {f g : α → EReal} {a b : EReal}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (h₁ : a ≠ ⊤ ∨ b ≠ ⊥)
    (h₂ : a ≠ ⊥ ∨ b ≠ ⊤) : Tendsto (fun x ↦ f x + g x) l (𝓝 (a + b)) :=
  (continuousAt_add h₁ h₂).tendsto.comp (hf.prodMk_nhds hg)

/-- Adding a real constant `c` to extended reals `u i` does not change the limit of the quotients
`u i / n i`, along a filter for which the natural numbers `n i` tend to infinity. -/
theorem tendsto_add_coe_div_natCast {ι : Type*} {l : Filter ι} {u : ι → EReal} {n : ι → ℕ}
    {L : EReal} (hn : Tendsto n l atTop) (h : Tendsto (fun i ↦ u i / n i) l (𝓝 L)) (c : ℝ) :
    Tendsto (fun i ↦ (u i + c) / n i) l (𝓝 L) := by
  have h0 : Tendsto (fun i ↦ (c : EReal) / n i) l (𝓝 0) :=
    EReal.tendsto_coe.2 (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
  have h1 := EReal.Tendsto.add h h0 (.inr zero_ne_bot) (.inr zero_ne_top)
  rw [add_zero] at h1
  exact h1.congr fun i ↦ (add_div_of_nonneg_right (Nat.cast_nonneg' _)).symm

/-- If `r n / n → L` for real numbers `r n` that are eventually at most `f n`, then
`L ≤ liminf (f n / n)`. -/
theorem le_liminf_div_natCast_of_le {r : ℕ → ℝ} {f : ℕ → EReal} {L : ℝ}
    (hr : Tendsto (fun n : ℕ ↦ r n / n) atTop (𝓝 L)) (hf : ∀ᶠ n in atTop, (r n : EReal) ≤ f n) :
    (L : EReal) ≤ liminf (fun n : ℕ ↦ f n / (n : EReal)) atTop :=
  calc (L : EReal)
  _ = liminf (fun n : ℕ ↦ ((r n / n : ℝ) : EReal)) atTop :=
      ((continuous_coe_real_ereal.tendsto _).comp hr).liminf_eq.symm
  _ ≤ liminf (fun n : ℕ ↦ f n / (n : EReal)) atTop :=
      liminf_le_liminf (hf.mono fun n hn ↦ by
        rw [coe_div, EReal.coe_natCast]
        exact div_le_div_right_of_nonneg (Nat.cast_nonneg' n) hn)

/-- If `u (m + s) / m → L` as `m → ∞`, for a fixed shift `s`, then `u n / n → L`. -/
theorem tendsto_div_natCast_of_tendsto_add {u : ℕ → EReal} {L : EReal} (s : ℕ)
    (h : Tendsto (fun m : ℕ ↦ u (m + s) / (m : EReal)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ u n / (n : EReal)) atTop (𝓝 L) := by
  rw [← tendsto_add_atTop_iff_nat s]
  have h1 : Tendsto (fun m : ℕ ↦ (m : EReal) / ((m + s : ℕ) : EReal)) atTop (𝓝 1) := by
    have := (continuous_coe_real_ereal.tendsto _).comp (tendsto_natCast_div_add_atTop (s : ℝ))
    refine this.congr fun m ↦ ?_
    rw [Function.comp_apply, EReal.coe_div, EReal.coe_natCast, ← Nat.cast_add, EReal.coe_natCast]
  have h2 := EReal.Tendsto.mul h h1 (.inr (EReal.coe_ne_bot 1)) (.inr (EReal.coe_ne_top 1))
    (.inr one_ne_zero) (.inr one_ne_zero)
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  -- cancel the factor `m` of `(u (m + s) / m) * (m / (m + s))`
  exact div_mul_div_cancel (natCast_ne_bot m) (natCast_ne_top m) (by exact_mod_cast hm)

end EReal
