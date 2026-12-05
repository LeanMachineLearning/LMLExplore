/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Continuity of functions on the extended reals, and growth rates

A function on the extended real line `EReal` is continuous as soon as its restriction to the reals
is continuous and has limits at `+∞` and `-∞` equal to its values at `⊤` and `⊥`.

A growth rate `liminf (f n / n)` of extended real numbers is at least the limit `L` of `r n / n`
for real numbers `r n` that eventually bound `f n` from below.

## Main statements

* `EReal.continuous_of_continuous_coe_of_tendsto`: the continuity criterion above.
* `EReal.le_liminf_div_natCast_of_le`: the lower bound on growth rates above.

## References

* The criterion is adapted from the Lean proof in
  `EValuesResearch/Results/SubGaussianCompleteClass.lean` and
  `EValuesResearch/Results/SubGaussianCompleteClassAux.lean` (commit `dd4072f`) of the paper
  project `RemyDegenne/evalues_research`.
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

end EReal
