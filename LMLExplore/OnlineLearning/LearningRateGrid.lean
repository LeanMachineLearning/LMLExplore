/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.MultiScaleExperts
public import LMLExplore.OnlineLearning.Reduction.Combination
public import LMLExplore.OnlineLearning.SubgradientDescent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LMLExplore.Analysis.SpecialFunctions.Log.Base
import LMLExplore.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Subgradient descent on a grid of learning rates

For losses with subgradients of norm at most `L`, online subgradient descent from `0` with the
constant learning rate `d / (L √n)` has a regret of at most `d L √n` after `n` rounds against the
comparators `u` with `‖u‖ ≤ d`. The best value of `d` is the unknown norm `‖u‖`. The algorithm of
this file [Ora, Section 6.10, Algorithm 6.5] runs one descent for each radius `d j` of a finite
family, and combines them with the multi-scale experts algorithm
(`LMLExplore.OnlineLearning.OnlineLearner.multiScaleExperts`).

The descent `j` is projected onto the points of the feasible set `V` of norm at most `d j`, so its
losses `⟪g t, x j t⟫` lie in `[-L * d j, L * d j]`: the learners are experts with the scales
`L * d j`. By the regret identity of combinations
(`LMLExplore.OnlineLearning.OnlineLearner.regret_run_combination`), the regret against `u` is, for
each `j`, the regret of the experts algorithm against the expert `j` plus the regret of the descent
`j` against `u`. For `‖u‖ ≤ d j`, both are of the order of `d j L √n`, up to a factor logarithmic in
the ratio of the sum of the radii to the smallest one. An experts algorithm whose regret is of the
order of the largest scale would not adapt to `‖u‖`.

With the radii `R * 2 ^ j` for `j ≤ ⌈log₂ √n⌉`, some radius lies between `‖u‖` and `max (2 ‖u‖) R`
for every `u` with `‖u‖ ≤ R √n`, and the regret against `u` is at most
`max (2 ‖u‖) R * L * (√n * (1 + √(10 + 2 log n)) + 5 + log n)`: the price of not knowing `‖u‖` is a
factor of the order of `√(log n)`.

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.multiScaleSubgradientDescent V L d i n`: projected online
  subgradient descents on the points of `V` of norm at most `d j`, with the learning rates
  `d j / (L √n)`, combined by the multi-scale experts algorithm. The index `i` is that of the
  smallest radius.

## Main statements

* `LMLExplore.OnlineLearning.OnlineLearner.regret_run_multiScaleSubgradientDescent_le`: the regret
  against `u` for any finite family of positive radii, in terms of any radius `d j ≥ ‖u‖`.
* `LMLExplore.OnlineLearning.OnlineLearner.regret_run_multiScaleSubgradientDescent_le_max`
  [Ora, Theorem 6.37]: the regret for the grid of radii `R * 2 ^ j`.

## Implementation notes

The descents are indexed from `0`: the radius `R * 2 ^ j` is that of the descent `j + 1` of
[Ora, Algorithm 6.5]. The book takes `V` to be the whole space `ℝ ^ d`; here `V` is any complete
convex set containing `0`, in any real inner product space. The bound of [Ora, Theorem 6.37] is
`max (2 ‖u‖) R * L * (√n * (1 + 2 √(3 + log n)) + 15 + 5 log n)`. The constants here are smaller,
because the regret bound `regret_run_multiScaleExperts_le_sqrt` of the experts algorithm has a
better second-order term than that of [Ora, Section 6.9], for a slightly different learning rate,
and because `1 + log (2 ^ N - 1) ≤ (5 + log n) / 2` for the number `N = ⌈log₂ √n⌉ + 1` of descents.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Section 6.10.
-/

public section

open Finset Metric Real
open scoped RealInnerProductSpace

namespace LMLExplore.OnlineLearning

namespace OnlineLearner

variable {C E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
  [DecidableEq ι] {V : Set E} {L R : ℝ} {d : ι → ℝ} {i : ι} {n : ℕ}

/-- **Online subgradient descents of several radii, combined by the multi-scale experts algorithm**
[Ora, Algorithm 6.5], for the horizon `n` and subgradients of norm at most `L`. The descent `j` is
projected online subgradient descent from `0` on the points of `V` of norm at most `d j`, with the
learning rate `d j / (L √n)`. All the descents receive the feedback `g` of the combination, a
subgradient of the loss at its play. The combination is that of the multi-scale experts learner
with the scales `L * d j`, for the losses `⟪g, x j⟫` of the plays `x j` of the descents, with the
initial weights and the learning rate of `regret_run_multiScaleExperts_le_sqrt`. The index `i` is
intended to be that of the smallest radius. -/
noncomputable def multiScaleSubgradientDescent (V : Set E) (L : ℝ) (d : ι → ℝ) (i : ι) (n : ℕ) :
    OnlineLearner C E E :=
  (multiScaleExperts (fun j ↦ L * d j)
    (1 / (2 + √(n / (1 + log ((∑ j, L * d j) / (L * d i))))))
    (multiScalePrior (fun j ↦ L * d j) i)).combination (fun g ↦ innerₛₗ ℝ g)
    fun j ↦ onlineSubgradientDescent (V ∩ closedBall 0 (d j)) (fun _ ↦ d j / (L * √n)) 0

lemma multiScaleSubgradientDescent_def (V : Set E) (L : ℝ) (d : ι → ℝ) (i : ι) (n : ℕ) :
    multiScaleSubgradientDescent (C := C) V L d i n =
      (multiScaleExperts (fun j ↦ L * d j)
        (1 / (2 + √(n / (1 + log ((∑ j, L * d j) / (L * d i))))))
        (multiScalePrior (fun j ↦ L * d j) i)).combination (fun g ↦ innerₛₗ ℝ g)
        fun j ↦ onlineSubgradientDescent (V ∩ closedBall 0 (d j)) (fun _ ↦ d j / (L * √n)) 0 :=
  (rfl)

/-- The plays of the combination lie in `V`, if `V` is convex and contains `0`. -/
lemma run_multiScaleSubgradientDescent_mem (hV : Convex ℝ V) (hV0 : 0 ∈ V) (hL : 0 < L)
    (hd : ∀ j, 0 < d j) (hi : ∀ j, d i ≤ d j) (c : ℕ → C) (g : ℕ → E) (t : ℕ) :
    (multiScaleSubgradientDescent V L d i n).run c g t ∈ V := by
  rw [multiScaleSubgradientDescent_def, run_combination]
  have hp := mem_simplex_iff.1 <| run_multiScaleExperts_mem (c := fun j ↦ L * d j)
    (η := 1 / (2 + √(n / (1 + log ((∑ j, L * d j) / (L * d i))))))
    (multiScalePrior_mem_simplex (fun j ↦ mul_pos hL (hd j))
      fun j ↦ mul_le_mul_of_nonneg_left (hi j) hL.le) c
    (fun s k ↦ innerₛₗ ℝ (g s) ((onlineSubgradientDescent (V ∩ closedBall 0 (d k))
      (fun _ ↦ d k / (L * √n)) 0).run c g s)) t
  refine hV.sum_mem (fun j _ ↦ hp.1 j) hp.2 fun j _ ↦ ?_
  have h0 : (0 : E) ∈ V ∩ closedBall 0 (d j) := ⟨hV0, mem_closedBall_self (hd j).le⟩
  exact (run_onlineSubgradientDescent_mem h0 c g t).1

/-- **Regret of combined online subgradient descents of several radii.** Let `V` be a complete
convex set containing `0`, let the radii `d j` be positive with smallest value `d i`, and let
`M = 1 + log ((∑ k, d k) / d i)`. Let `g t` be a subgradient of the loss `ℓ t` within `V` at the
play of round `t` with `‖g t‖ ≤ L`, for `t < n`. Then for every `u ∈ V` and every radius
`d j ≥ ‖u‖`, the regret of the combination against `u` after `n` rounds is at most
`d j * L * (√n * (1 + 2 √M) + 2 M)`. -/
theorem regret_run_multiScaleSubgradientDescent_le (hVc : IsComplete V) (hV : Convex ℝ V)
    (hV0 : 0 ∈ V) (hL : 0 ≤ L) (hd : ∀ j, 0 < d j) (hi : ∀ j, d i ≤ d j) (c : ℕ → C) {g : ℕ → E}
    (hgL : ∀ t < n, ‖g t‖ ≤ L) {ℓ : ℕ → E → ℝ}
    (hg : ∀ t < n, HasSubgradientWithinAt (ℓ t) (innerSL ℝ (g t)) V
      ((multiScaleSubgradientDescent V L d i n).run c g t)) {u : E} (hu : u ∈ V) {j : ι}
    (huj : ‖u‖ ≤ d j) :
    regret ℓ ((multiScaleSubgradientDescent V L d i n).run c g) u n ≤
      d j * L * (√n * (1 + 2 * √(1 + log ((∑ k, d k) / d i))) +
        2 * (1 + log ((∑ k, d k) / d i))) := by
  -- Step 1: linearize the losses at the plays of the combination
  have h_lin := sum_sub_le_sum_apply_sub_of_hasSubgradientWithinAt ℓ _ _ hg hu
  rw [regret_def]
  refine h_lin.trans ?_
  rcases hL.eq_or_lt with rfl | hL0
  · rw [mul_zero, zero_mul]
    exact (sum_eq_zero fun t ht ↦ by simp [norm_le_zero_iff.1 (hgL t (mem_range.1 ht))]).le
  let A (k : ι) : OnlineLearner C E E :=
    onlineSubgradientDescent (V ∩ closedBall 0 (d k)) (fun _ ↦ d k / (L * √n)) 0
  have hA0 (k : ι) : (0 : E) ∈ V ∩ closedBall 0 (d k) := ⟨hV0, mem_closedBall_self (hd k).le⟩
  have hA (k : ι) (t : ℕ) : (A k).run c g t ∈ V ∩ closedBall 0 (d k) :=
    run_onlineSubgradientDescent_mem (hA0 k) c g t
  -- Step 2: the regret of the experts algorithm against the expert `j`, of scale `L * d j`
  have h_meta := regret_run_multiScaleExperts_le_sqrt (c := fun k ↦ L * d k) (i := i)
    (fun k ↦ mul_pos hL0 (hd k)) (fun k ↦ mul_le_mul_of_nonneg_left (hi k) hL) (n := n) c
    (ℓ := fun t k ↦ innerₛₗ ℝ (g t) ((A k).run c g t))
    (fun t ht k ↦ (abs_real_inner_le_norm _ _).trans <|
      mul_le_mul (hgL t ht) (mem_closedBall_zero_iff.1 (hA k t).2) (norm_nonneg _) hL)
    (single_mem_simplex j)
  -- Step 3: the regret of the descent `j`
  have h_base := onlineSubgradientDescent_regret_le_mul_sqrt (n := n)
    (hV.inter (convex_closedBall 0 (d j))) (hd j) hL (fun t ↦ innerSL ℝ (g t)) g ((A j).run c g)
    (fun _ _ ↦ hasSubgradientWithinAt_linear _) hgL
    (fun t _ ↦ ⟨hA j (t + 1),
      isMinOn_run_onlineSubgradientDescent_of_complete_convex ⟨0, hA0 j⟩
        (hVc.inter_isClosed isClosed_closedBall) (hV.inter (convex_closedBall 0 (d j))) c g t⟩)
    ⟨hu, mem_closedBall_zero_iff.2 huj⟩ (by simpa [A] using huj)
  -- Step 4: add the two regrets
  have h_split := regret_run_combination (multiScaleExperts (fun k ↦ L * d k)
    (1 / (2 + √(n / (1 + log ((∑ k, L * d k) / (L * d i))))))
    (multiScalePrior (fun k ↦ L * d k) i)) (fun g ↦ innerₛₗ ℝ g) A c g u n j
  have h_ratio : (∑ k, L * d k) / (L * d i) = (∑ k, d k) / d i := by
    rw [← mul_sum, mul_div_mul_left _ _ hL0.ne']
  have h_scale : ∑ k, (Pi.single j 1 : ι → ℝ) k * (L * d k) = L * d j := by simp [Pi.single_apply]
  rw [← multiScaleSubgradientDescent_def] at h_split
  rw [h_scale] at h_meta
  simp only [regret_def, innerₛₗ_apply_apply, innerSL_apply_apply, ← inner_sub_right]
    at h_split h_meta h_base ⊢
  rw [h_ratio, sqrt_mul n.cast_nonneg] at h_meta
  rw [h_split, h_ratio]
  linarith

/-- For a grid of radii `R * 2 ^ j`, `j ≤ ⌈log₂ √n⌉`, and `r ≤ R √n`, some radius lies between `r`
and `max (2 r) R`. -/
private lemma exists_le_mul_two_pow_le_max (hR : 0 < R) {r : ℝ} (hr : r ≤ R * √n) :
    ∃ j : Fin (⌈logb 2 √n⌉₊ + 1), r ≤ R * 2 ^ (j : ℕ) ∧ R * 2 ^ (j : ℕ) ≤ max (2 * r) R := by
  rcases le_total r R with hrR | hrR
  · exact ⟨0, by simpa using hrR, by simp⟩
  have hx : 1 ≤ r / R := (one_le_div hR).2 hrR
  have hx0 : 0 < r / R := one_pos.trans_le hx
  have hxn : r / R ≤ √n := (div_le_iff₀' hR).2 hr
  refine ⟨⟨⌈logb 2 (r / R)⌉₊, Nat.lt_succ_of_le <| Nat.ceil_mono <|
    logb_le_logb_of_le one_lt_two hx0 hxn⟩, ?_, le_max_of_le_left ?_⟩
  · exact (div_le_iff₀' hR).1 (le_pow_natCeil_logb one_lt_two _)
  · calc R * 2 ^ ⌈logb 2 (r / R)⌉₊ ≤ R * (2 * (r / R)) := by
          gcongr
          exact (pow_natCeil_logb_lt_mul one_lt_two hx).le
      _ = 2 * r := by field_simp

/-- For the grid of radii `R * 2 ^ j`, `j ≤ ⌈log₂ √n⌉`, the logarithmic factor of the multi-scale
experts algorithm is at most `(5 + log n) / 2`. -/
private lemma one_add_log_sum_mul_two_pow_div_le (hR : 0 < R) (hn : 0 < n) :
    1 + log ((∑ j : Fin (⌈logb 2 √n⌉₊ + 1), R * 2 ^ (j : ℕ)) / R) ≤ (5 + log n) / 2 := by
  have hs : 1 ≤ √(n : ℝ) := one_le_sqrt.2 (by exact_mod_cast hn)
  have h_sum : (∑ j : Fin (⌈logb 2 √n⌉₊ + 1), R * 2 ^ (j : ℕ)) / R =
      2 ^ (⌈logb 2 √n⌉₊ + 1) - 1 := by
    rw [← mul_sum, mul_div_cancel_left₀ _ hR.ne', Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℝ) ^ j),
      geom_sum_eq (by norm_num)]
    norm_num
  have h_le : (2 : ℝ) ^ (⌈logb 2 √n⌉₊ + 1) - 1 ≤ 2 ^ 2 * √n := by
    have := pow_natCeil_logb_lt_mul one_lt_two hs
    rw [pow_succ]
    linarith
  have h_pos : (0 : ℝ) < 2 ^ (⌈logb 2 √n⌉₊ + 1) - 1 :=
    sub_pos.2 (one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _))
  have h_log := log_le_log h_pos h_le
  rw [log_mul (by norm_num) (by positivity), log_pow, log_sqrt n.cast_nonneg] at h_log
  rw [h_sum]
  push_cast at h_log
  linarith [log_two_lt_d9]

/-- **Combining online subgradient descents to adapt to the learning rate** [Ora, Theorem 6.37]. Let
`V` be a complete convex set containing `0`, let `R > 0` and `L ≥ 0`, and run the combination of the
online subgradient descents of radii `R * 2 ^ j` and learning rates `R * 2 ^ j / (L √n)`, for
`j ≤ ⌈log₂ √n⌉`. Let `g t` be a subgradient of the loss `ℓ t` within `V` at the play of round `t`
with `‖g t‖ ≤ L`, for `t < n`. Then for every `u ∈ V` with `‖u‖ ≤ R √n`, the regret against `u`
after `n` rounds is at most
`max (2 ‖u‖) R * L * (√n * (1 + √(10 + 2 log n)) + 5 + log n)`. -/
theorem regret_run_multiScaleSubgradientDescent_le_max (hVc : IsComplete V) (hV : Convex ℝ V)
    (hV0 : 0 ∈ V) (hR : 0 < R) (hL : 0 ≤ L) (c : ℕ → C) {g : ℕ → E} (hgL : ∀ t < n, ‖g t‖ ≤ L)
    {ℓ : ℕ → E → ℝ}
    (hg : ∀ t < n, HasSubgradientWithinAt (ℓ t) (innerSL ℝ (g t)) V
      ((multiScaleSubgradientDescent V L
        (fun j : Fin (⌈logb 2 √n⌉₊ + 1) ↦ R * 2 ^ (j : ℕ)) 0 n).run c g t))
    {u : E} (hu : u ∈ V) (huR : ‖u‖ ≤ R * √n) :
    regret ℓ ((multiScaleSubgradientDescent V L
        (fun j : Fin (⌈logb 2 √n⌉₊ + 1) ↦ R * 2 ^ (j : ℕ)) 0 n).run c g) u n ≤
      max (2 * ‖u‖) R * L * (√n * (1 + √(10 + 2 * log n)) + 5 + log n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [regret_zero]
    have := hR.le.trans (le_max_right (2 * ‖u‖) R)
    simp only [CharP.cast_eq_zero, log_zero]
    positivity
  obtain ⟨j, huj, hj⟩ := exists_le_mul_two_pow_le_max hR huR
  have h := regret_run_multiScaleSubgradientDescent_le hVc hV hV0 hL
    (d := fun j : Fin (⌈logb 2 √n⌉₊ + 1) ↦ R * 2 ^ (j : ℕ)) (fun _ ↦ by positivity)
    (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.zero_le _)) hR.le)
    c hgL hg hu huj
  simp only [Fin.val_zero, pow_zero, mul_one] at h
  have hM := one_add_log_sum_mul_two_pow_div_le hR hn
  set M := 1 + log ((∑ j : Fin (⌈logb 2 √n⌉₊ + 1), R * 2 ^ (j : ℕ)) / R)
  have h_sqrt : 2 * √M ≤ √(10 + 2 * log n) :=
    calc 2 * √M = √(2 ^ 2 * M) := by rw [sqrt_mul (sq_nonneg 2), sqrt_sq zero_le_two]
      _ ≤ √(10 + 2 * log n) := by
        gcongr
        linarith
  have h_log : 0 ≤ log n := log_natCast_nonneg n
  calc _ ≤ R * 2 ^ (j : ℕ) * L * (√n * (1 + 2 * √M) + 2 * M) := h
    _ ≤ R * 2 ^ (j : ℕ) * L * (√n * (1 + √(10 + 2 * log n)) + 5 + log n) := by
      rw [add_assoc _ 5]
      gcongr
      linarith
    _ ≤ max (2 * ‖u‖) R * L * (√n * (1 + √(10 + 2 * log n)) + 5 + log n) := by gcongr

end OnlineLearner

end LMLExplore.OnlineLearning
