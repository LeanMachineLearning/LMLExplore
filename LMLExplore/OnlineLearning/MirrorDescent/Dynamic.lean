/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Bregman.Basic
public import LMLExplore.OnlineLearning.MirrorDescent.Basic
public import LMLExplore.OnlineLearning.Regret

/-!
# Dynamic regret of mirror descent

Online linear optimization on a convex set `K` of a real normed space `E`, with losses
`y t : E →L[ℝ] ℝ`, as in `LMLExplore.OnlineLearning.MirrorDescent.Basic`. The **dynamic regret**
compares the plays `a t` with a sequence of comparators `u t` rather than with one comparator:
`∑ t < n, y t (a t - u t)` [Ora, Definition 14.1]. Mirror descent with a constant learning rate
needs no change to control it [Ora, §14.1.1]: the one-step inequality of round `t` holds against
`u t`, and the Bregman divergences `D_F(u t, a t) - D_F(u t, a (t + 1))` no longer telescope, but
summed by parts (`LMLExplore.sum_bregDiv_sub_bregDiv_succ`) they leave the drift
`∑ t < n - 1, (F' (t + 1) - F' 0) (u t - u (t + 1))` of the comparators, where `F' t` is the
derivative of the potential at `a t`. When the dual norms `‖F' t - F' 0‖` are at most `Q`, the
drift is at most `Q` times the path length `∑ t < n - 1, ‖u (t + 1) - u t‖` of the comparators
(`sum_sub_apply_sub_le_mul_pathLength`).
Projected online subgradient descent is the case of the Euclidean potential `‖b‖ ^ 2 / 2`, with
`‖F' t - F' 0‖ = ‖a t - a 0‖` (`onlineSubgradientDescent_dynRegret_le` in
`LMLExplore.OnlineLearning.SubgradientDescent`).

Tracking the best expert, the case of the negative entropy on the simplex, is in
`LMLExplore.OnlineLearning.Simplex`.

## Main statements

* `mirrorDescent_dynRegret_le_bregDiv_div`: for any potential and a constant learning rate `η > 0`,
  the dynamic regret is at most
  `(D_F(u (n - 1), a 0) - D_F(u (n - 1), a n) + drift) / η
    + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η)`.
* `mirrorDescent_dynRegret_le_of_strongConvexOn`: [Ora, Theorem 14.2] for an `m`-strongly convex
  potential with `‖F' t - F' 0‖ ≤ Q`, the dynamic regret is at most
  `(D_F(u (n - 1), a 0) + Q * pathLength u n) / η + η / (2 m) * ∑ t < n, ‖y t‖ ^ 2
    - D_F(u (n - 1), a n) / η`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset

namespace LMLExplore.OnlineLearning

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {F : E → ℝ} {η : ℝ}
  {n : ℕ}

/-- **Dynamic regret of mirror descent, for any potential.** Let `K` be convex and
`η > 0`. Let each `a (t + 1)`, for `t < n`, be a mirror descent step on `K` from `a t` with
derivative `F' t` and learning rate `η`, for the loss `y t`, where `F` has derivative `F' (t + 1)`
within `K` at `a (t + 1)`. Then for comparators `u t ∈ K`, `t < n`, with `D_F` the Bregman
divergence,
`∑ t < n, y t (a t - u t) ≤ (D_F(u (n - 1), a 0) - D_F(u (n - 1), a n)
    + ∑ t < n - 1, (F' (t + 1) - F' 0) (u t - u (t + 1))) / η
  + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η)`.
For a constant comparator the middle sum vanishes. -/
theorem mirrorDescent_dynRegret_le_bregDiv_div (hK : Convex ℝ K) (hη : 0 < η)
    (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E) (F' : ℕ → E →L[ℝ] ℝ)
    (ha : ∀ t < n, IsMirrorDescentStep K F η (y t) (a t) (F' t) (a (t + 1)))
    (hF' : ∀ t < n, HasFDerivWithinAt F (F' (t + 1)) K (a (t + 1))) {u : ℕ → E}
    (hu : ∀ t < n, u t ∈ K) :
    ∑ t ∈ range n, y t (a t - u t) ≤
      (bregDiv F (u (n - 1)) (a 0) (F' 0) - bregDiv F (u (n - 1)) (a n) (F' n) +
          ∑ t ∈ range (n - 1), (F' (t + 1) - F' 0) (u t - u (t + 1))) / η +
        ∑ t ∈ range n, (y t (a t - a (t + 1)) - bregDiv F (a (t + 1)) (a t) (F' t) / η) := by
  -- the one-step inequality of round `t` against `u t`
  have h_step (t : ℕ) (ht : t ∈ range n) : y t (a t - u t) ≤
      (y t (a t - a (t + 1)) - bregDiv F (a (t + 1)) (a t) (F' t) / η) +
        (bregDiv F (u t) (a t) (F' t) - bregDiv F (u t) (a (t + 1)) (F' (t + 1))) / η :=
    (ha t (mem_range.mp ht)).apply_sub_le_sub_bregDiv_div_add hK hη (hF' t (mem_range.mp ht))
      (hu t (mem_range.mp ht))
  refine (sum_le_sum h_step).trans_eq ?_
  rw [sum_add_distrib, ← sum_div, sum_bregDiv_sub_bregDiv_succ, add_comm]

/-- **Dynamic regret of mirror descent** [Ora, Theorem 14.2]. Let `F` be `m`-strongly convex on
`K`, with `m > 0`, and `η > 0`. Let `a 0 ∈ K` and let each `a (t + 1)`, for `t < n`, be a mirror
descent step on `K` from `a t` with derivative `F' t` and learning rate `η`, for the loss `y t`,
where `F` has derivative `F' t` within `K` at `a t` for `t ≤ n`, with `‖F' t - F' 0‖ ≤ Q` for
`t < n`. Then for comparators `u t ∈ K`, `t < n`, with `D_F` the Bregman divergence,
`∑ t < n, y t (a t - u t) ≤ (D_F(u (n - 1), a 0) + Q * pathLength u n) / η
  + η / (2 m) * ∑ t < n, ‖y t‖ ^ 2 - D_F(u (n - 1), a n) / η`,
where `‖y t‖` is the dual norm. -/
theorem mirrorDescent_dynRegret_le_of_strongConvexOn {m Q : ℝ} (hF : StrongConvexOn K m F)
    (hm : 0 < m) (hη : 0 < η) (y : ℕ → E →L[ℝ] ℝ) (a : ℕ → E) (F' : ℕ → E →L[ℝ] ℝ)
    (ha0K : a 0 ∈ K) (ha : ∀ t < n, IsMirrorDescentStep K F η (y t) (a t) (F' t) (a (t + 1)))
    (hF' : ∀ t ≤ n, HasFDerivWithinAt F (F' t) K (a t)) (hQ : ∀ t < n, ‖F' t - F' 0‖ ≤ Q)
    {u : ℕ → E} (hu : ∀ t < n, u t ∈ K) :
    ∑ t ∈ range n, y t (a t - u t) ≤
      (bregDiv F (u (n - 1)) (a 0) (F' 0) + Q * pathLength u n) / η +
        η / (2 * m) * ∑ t ∈ range n, ‖y t‖ ^ 2 - bregDiv F (u (n - 1)) (a n) (F' n) / η := by
  have h := mirrorDescent_dynRegret_le_bregDiv_div hF.1 hη y a F' ha
    (fun t ht ↦ hF' (t + 1) ht) hu
  have h_stab := sum_apply_sub_sub_bregDiv_le_of_strongConvexOn hF hm hη y a
    (mem_of_isMirrorDescentStep ha0K ha) F' fun t ht ↦ hF' t ht.le
  have h_drift : (bregDiv F (u (n - 1)) (a 0) (F' 0) - bregDiv F (u (n - 1)) (a n) (F' n) +
      ∑ t ∈ range (n - 1), (F' (t + 1) - F' 0) (u t - u (t + 1))) / η ≤
        (bregDiv F (u (n - 1)) (a 0) (F' 0) - bregDiv F (u (n - 1)) (a n) (F' n) +
          Q * pathLength u n) / η := by
    gcongr
    exact sum_sub_apply_sub_le_mul_pathLength hQ u
  have h_eq : (bregDiv F (u (n - 1)) (a 0) (F' 0) - bregDiv F (u (n - 1)) (a n) (F' n) +
      Q * pathLength u n) / η = (bregDiv F (u (n - 1)) (a 0) (F' 0) + Q * pathLength u n) / η -
        bregDiv F (u (n - 1)) (a n) (F' n) / η := by
    ring
  rw [sum_sub_distrib, ← sum_div] at h
  linarith

end NormedSpace

end LMLExplore.OnlineLearning
