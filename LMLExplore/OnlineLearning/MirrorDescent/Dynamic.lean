/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Bregman.Basic
public import LMLExplore.Analysis.Convex.NegEntropy
public import LMLExplore.Analysis.Normed.Lp.PiLp
public import LMLExplore.Analysis.SpecialFunctions.Log.Basic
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

On the simplex of `PiLp 1 (fun _ : α ↦ ℝ)`, with the negative entropy, the derivative
`∑ i, log (a t i) • proj i` is unbounded near the boundary. Restricting the plays to the truncated
simplex of level `γ / card α`, with `γ ∈ (0, 1]`, bounds it, and the comparators of the simplex are
replaced by their mixtures `(1 - γ) • u t + γ • uniform` with the uniform distribution, at a cost
of `2 γ ‖y t‖` per round. This tracks the best expert with a tracking regret logarithmic in the
number of experts and linear in the number of switches [Ora, Example 14.14].

## Main statements

* `mirrorDescent_dynRegret_le_bregDiv_div`: for any potential and a constant learning rate `η > 0`,
  the dynamic regret is at most
  `(D_F(u (n - 1), a 0) - D_F(u (n - 1), a n) + drift) / η
    + ∑ t < n, (y t (a t - a (t + 1)) - D_F(a (t + 1), a t) / η)`.
* `mirrorDescent_dynRegret_le_of_strongConvexOn`: [Ora, Theorem 14.2] for an `m`-strongly convex
  potential with `‖F' t - F' 0‖ ≤ Q`, the dynamic regret is at most
  `(D_F(u (n - 1), a 0) + Q * pathLength u n) / η + η / (2 m) * ∑ t < n, ‖y t‖ ^ 2
    - D_F(u (n - 1), a n) / η`.
* `mirrorDescent_negEntropy_dynRegret_le`: [Ora, Example 14.14] mirror descent with the negative
  entropy on the truncated simplex, from the uniform distribution, has dynamic regret at most
  `(log k + (1 - γ) * log (k / γ) * pathLength u n) / η + η / 2 * ∑ t < n, ‖y t‖ ^ 2
    + 2 γ ∑ t < n, ‖y t‖` against comparators of the simplex, with `k = card α`.
* `mirrorDescent_negEntropy_trackingRegret_le`: [Ora, Example 14.14] its tracking regret against
  the sequences of the simplex with at most `m` switches is at most
  `(log k + 2 m * log (k / γ)) / η + η / 2 * ∑ t < n, ‖y t‖ ^ 2 + 2 γ ∑ t < n, ‖y t‖`.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Finset Real WithLp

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
        (bregDiv F (u t) (a t) (F' t) - bregDiv F (u t) (a (t + 1)) (F' (t + 1))) / η := by
    have ht' := mem_range.mp ht
    have h_one := (ha t ht').apply_sub_le hK hη (hF' t ht') (hu t ht')
    rw [sub_div, sub_div] at h_one
    rw [sub_div]
    linarith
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

section Experts

variable {α : Type*} [Fintype α] {η : ℝ} {n : ℕ}

/-- **Dynamic regret of tracking the best expert** [Ora, Example 14.14]. Let `γ ∈ (0, 1]` and
`η > 0`, and let `k = card α`. Let `a 0` be the uniform distribution and let each `a (t + 1)`, for
`t < n`, be a mirror descent step with learning rate `η` for the loss `y t`, on the truncated
simplex of level `γ / k` of `PiLp 1 (fun _ : α ↦ ℝ)`, with the negative entropy and its derivative
`∑ i, log (a t i) • proj i` at `a t`. Then for comparators `u t` of the simplex, `t < n`,
`∑ t < n, y t (a t - u t) ≤ (log k + (1 - γ) * log (k / γ) * pathLength u n) / η
  + η / 2 * ∑ t < n, ‖y t‖ ^ 2 + 2 γ * ∑ t < n, ‖y t‖`,
where `‖y t‖` is the dual norm of the `ℓ¹` norm and the path length is measured in the `ℓ¹`
norm. -/
theorem mirrorDescent_negEntropy_dynRegret_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η)
    (y : ℕ → PiLp 1 (fun _ : α ↦ ℝ) →L[ℝ] ℝ) (a : ℕ → PiLp 1 fun _ : α ↦ ℝ)
    (ha0 : ∀ i, a 0 i = (Fintype.card α : ℝ)⁻¹)
    (ha : ∀ t < n, IsMirrorDescentStep (ofLp ⁻¹' truncatedSimplex α (γ / Fintype.card α))
      (fun x ↦ negEntropy (ofLp x)) η (y t) (a t)
      (∑ i, log (a t i) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) i) (a (t + 1)))
    {u : ℕ → PiLp 1 fun _ : α ↦ ℝ} (hu : ∀ t < n, ofLp (u t) ∈ simplex α) :
    ∑ t ∈ range n, y t (a t - u t) ≤
      (log (Fintype.card α) + (1 - γ) * log (Fintype.card α / γ) * pathLength u n) / η +
        η / 2 * ∑ t ∈ range n, ‖y t‖ ^ 2 + 2 * γ * ∑ t ∈ range n, ‖y t‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using div_nonneg (log_natCast_nonneg _) hη.le
  have : Nonempty α := nonempty_of_mem_simplex (hu 0 hn)
  set k : ℝ := (Fintype.card α : ℝ) with hk_def
  have hk : 1 ≤ k := Nat.one_le_cast.mpr Fintype.card_pos
  have hγk : 0 < γ / k := div_pos hγ0 (by linarith)
  set K := ofLp ⁻¹' truncatedSimplex α (γ / k) with hK_def
  set F' : ℕ → PiLp 1 (fun _ : α ↦ ℝ) →L[ℝ] ℝ :=
    fun t ↦ ∑ i, log (a t i) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) i with hF'_def
  have hK : Convex ℝ K :=
    (convex_truncatedSimplex α _).linear_preimage (WithLp.linearEquiv 1 ℝ (α → ℝ)).toLinearMap
  have hF : StrongConvexOn K 1 fun x ↦ negEntropy (ofLp x) := strongConvexOn_negEntropy.subset
    (Set.preimage_mono (truncatedSimplex_subset_simplex α _)) hK
  -- the plays stay in the truncated simplex, where their entries lie in `[γ / k, 1]`
  have ha0_eq : ofLp (a 0) = fun _ ↦ k⁻¹ := funext fun i ↦ by simpa using ha0 i
  have ha0K : a 0 ∈ K := by
    rw [hK_def, Set.mem_preimage, ha0_eq]
    refine uniform_mem_truncatedSimplex α ?_
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hγ1
  have h_mem := mem_of_isMirrorDescentStep ha0K ha
  have h_low (t : ℕ) (ht : t ≤ n) (i : α) : γ / k ≤ a t i :=
    (mem_truncatedSimplex_iff.mp (h_mem t ht)).2 i
  have h_le_one (t : ℕ) (ht : t ≤ n) (i : α) : a t i ≤ 1 :=
    (simplex_subset_Icc (mem_truncatedSimplex_iff.mp (h_mem t ht)).1).2 i
  have hF' (t : ℕ) (ht : t ≤ n) :
      HasFDerivWithinAt (fun x ↦ negEntropy (ofLp x)) (F' t) K (a t) :=
    (hasFDerivAt_negEntropy fun i ↦ (hγk.trans_le (h_low t ht i)).ne').hasFDerivWithinAt
  -- the derivatives at the plays differ by at most `log (k / γ)` in dual norm
  have h_log (x z : ℝ) (hx : γ / k ≤ x) (hx1 : x ≤ 1) (hz : γ / k ≤ z) :
      log x - log z ≤ log (k / γ) := by
    refine log_sub_log_le_log_of_le_mul (hγk.trans_le hx) (by positivity) (hx1.trans ?_)
    calc (1 : ℝ) = k / γ * (γ / k) := by field_simp
      _ ≤ k / γ * z := by gcongr
  have hQ (t : ℕ) (ht : t < n) : ‖F' t - F' 0‖ ≤ log (k / γ) := by
    have h_sub : F' t - F' 0 =
        ∑ i, (log (a t i) - log (a 0 i)) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) i := by
      simp only [hF'_def, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    rw [h_sub]
    refine PiLp.norm_sum_smul_proj_le (log_nonneg ((one_le_div hγ0).mpr (hγ1.trans hk)))
      fun i ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · exact h_log _ _ (h_low t ht.le i) (h_le_one t ht.le i) (h_low 0 n.zero_le i)
    · exact h_log _ _ (h_low 0 n.zero_le i) (h_le_one 0 n.zero_le i) (h_low t ht.le i)
  -- the comparators mixed with the uniform distribution lie in the truncated simplex
  set c : PiLp 1 (fun _ : α ↦ ℝ) := toLp 1 (fun _ ↦ k⁻¹) with hc_def
  have hc : ofLp c ∈ simplex α := by
    rw [hc_def, ofLp_toLp]
    exact uniform_mem_simplex α
  set v : ℕ → PiLp 1 (fun _ : α ↦ ℝ) := fun t ↦ (1 - γ) • u t + γ • c with hv_def
  have hv (t : ℕ) (ht : t < n) : v t ∈ K := by
    have h := one_sub_smul_add_smul_uniform_mem_truncatedSimplex (hu t ht) hγ0.le hγ1
    simpa [hK_def, hv_def, hc_def] using h
  have h := mirrorDescent_dynRegret_le_of_strongConvexOn hF one_pos hη y a F' ha0K ha hF' hQ hv
  -- the divergence of the last mixture from the uniform distribution is at most `log k`
  have h_init : bregDiv (fun x ↦ negEntropy (ofLp x)) (v (n - 1)) (a 0) (F' 0) ≤ log k := by
    have hv1 := (mem_truncatedSimplex_iff.mp (hv (n - 1) (by omega))).1
    have h_lin : F' 0 (v (n - 1) - a 0) = 0 := by
      have h_apply (w : PiLp 1 fun _ : α ↦ ℝ) : F' 0 w = log k⁻¹ * ∑ i, w i := by
        simp [hF'_def, ha0, mul_sum]
      have ha_sum : ∑ i, a 0 i = 1 := by
        rw [ha0_eq]
        exact (mem_simplex_iff.1 (uniform_mem_simplex α)).2
      rw [h_apply]
      simp only [ofLp_sub, Pi.sub_apply, sum_sub_distrib, (mem_simplex_iff.1 hv1).2, ha_sum,
        sub_self, mul_zero]
    rw [bregDiv, h_lin, sub_zero, ha0_eq]
    have h1 := negEntropy_le_neg_one hv1
    have h2 := neg_log_card_sub_one_le_negEntropy (uniform_mem_simplex α)
    linarith
  -- the path length of the mixtures is `1 - γ` times that of the comparators
  have h_path : pathLength v n = (1 - γ) * pathLength u n := by
    simp only [pathLength_def, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [show v (t + 1) - v t = (1 - γ) • (u (t + 1) - u t) by simp only [hv_def]; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hγ1)]
  -- the last divergence is nonnegative
  have h_last : 0 ≤ bregDiv (fun x ↦ negEntropy (ofLp x)) (v (n - 1)) (a n) (F' n) / η :=
    div_nonneg ((hF' n le_rfl).hasSubgradientWithinAt (strongConvexOn_zero.mp
      (hF.mono zero_le_one)) (h_mem n le_rfl) _ (hv (n - 1) (by omega))) hη.le
  -- replacing `u t` by the mixture `v t` costs at most `2 γ ‖y t‖`
  have h_mix (t : ℕ) (ht : t ∈ range n) : y t (a t - u t) ≤ y t (a t - v t) + 2 * γ * ‖y t‖ := by
    have ht' := mem_range.mp ht
    have h_split : a t - u t = (a t - v t) + γ • (c - u t) := by
      simp only [hv_def]
      module
    have h_norm : ‖c - u t‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_eq_one_of_ofLp_mem_simplex hc, norm_eq_one_of_ofLp_mem_simplex (hu t ht')]
      norm_num)
    have h1 : y t (c - u t) ≤ ‖y t‖ * 2 := ((le_abs_self _).trans ((y t).le_opNorm _)).trans
      (mul_le_mul_of_nonneg_left h_norm (norm_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 hγ0.le
    rw [h_split, map_add, map_smul, smul_eq_mul]
    linarith
  have h_num : (bregDiv (fun x ↦ negEntropy (ofLp x)) (v (n - 1)) (a 0) (F' 0) +
      log (k / γ) * pathLength v n) / η ≤
        (log k + (1 - γ) * log (k / γ) * pathLength u n) / η := by
    refine div_le_div_of_nonneg_right ?_ hη.le
    rw [h_path, show log (k / γ) * ((1 - γ) * pathLength u n) =
      (1 - γ) * log (k / γ) * pathLength u n by ring]
    linarith
  rw [mul_one] at h
  have h_sum := sum_le_sum h_mix
  rw [sum_add_distrib, ← mul_sum] at h_sum
  linarith

/-- **Tracking the best expert** [Ora, Example 14.14]. Under the assumptions of
`mirrorDescent_negEntropy_dynRegret_le`, the tracking regret of the plays for the linear losses
`y t`, against the sequences of the simplex with at most `m` switches, is at most
`(log k + 2 m * log (k / γ)) / η + η / 2 * ∑ t < n, ‖y t‖ ^ 2 + 2 γ * ∑ t < n, ‖y t‖`,
with `k = card α`. -/
theorem mirrorDescent_negEntropy_trackingRegret_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 < η) (y : ℕ → PiLp 1 (fun _ : α ↦ ℝ) →L[ℝ] ℝ) (a : ℕ → PiLp 1 fun _ : α ↦ ℝ)
    (ha0 : ∀ i, a 0 i = (Fintype.card α : ℝ)⁻¹)
    (ha : ∀ t < n, IsMirrorDescentStep (ofLp ⁻¹' truncatedSimplex α (γ / Fintype.card α))
      (fun x ↦ negEntropy (ofLp x)) η (y t) (a t)
      (∑ i, log (a t i) • PiLp.proj (𝕜 := ℝ) 1 (fun _ : α ↦ ℝ) i) (a (t + 1)))
    (m : ℕ) :
    trackingRegret (fun t x ↦ y t x) a (ofLp ⁻¹' simplex α) m n ≤
      (((log (Fintype.card α) + 2 * m * log (Fintype.card α / γ)) / η +
        η / 2 * ∑ t ∈ range n, ‖y t‖ ^ 2 + 2 * γ * ∑ t ∈ range n, ‖y t‖ : ℝ) : EReal) := by
  have h_log : 0 ≤ log (Fintype.card α / γ) := by
    rcases isEmpty_or_nonempty α with hα | hα
    · simp
    · exact log_nonneg ((one_le_div hγ0).mpr (hγ1.trans (Nat.one_le_cast.mpr Fintype.card_pos)))
  refine trackingRegret_le_iff.mpr fun u hu hum ↦ EReal.coe_le_coe_iff.mpr ?_
  -- a sequence of the simplex moves by at most `2` in `ℓ¹` norm at each switch
  have h_path : pathLength u n ≤ m * 2 := by
    refine (pathLength_le_numSwitches_mul fun t ht ↦ (norm_sub_le _ _).trans ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hum) zero_le_two)
    rw [norm_eq_one_of_ofLp_mem_simplex (hu _ ht),
      norm_eq_one_of_ofLp_mem_simplex (hu t (by omega))]
    norm_num
  have h_mul : (1 - γ) * log (Fintype.card α / γ) * pathLength u n ≤
      2 * m * log (Fintype.card α / γ) := by
    calc (1 - γ) * log (Fintype.card α / γ) * pathLength u n
        ≤ 1 * log (Fintype.card α / γ) * (m * 2) := by
          gcongr
          · exact pathLength_nonneg u n
          · linarith
      _ = 2 * m * log (Fintype.card α / γ) := by ring
  have h := mirrorDescent_negEntropy_dynRegret_le hγ0 hγ1 hη y a ha0 ha hu
  rw [dynRegret_def]
  simp_rw [← map_sub]
  refine h.trans ?_
  gcongr

end Experts

end LMLExplore.OnlineLearning
