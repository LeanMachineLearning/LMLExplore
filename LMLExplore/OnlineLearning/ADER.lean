/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.ExponentialWeights
public import LMLExplore.OnlineLearning.Reduction.Combination
public import LMLExplore.OnlineLearning.SubgradientDescent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# ADER: dynamic regret without knowledge of the path length

Projected online subgradient descent with a constant learning rate `η` on a convex set `V` of
diameter at most `D`, for losses with subgradients of norm at most `L`, has dynamic regret at most
`(D ^ 2 + 2 D P) / (2 η) + η n L ^ 2 / 2` against comparators of path length `P`
(`onlineSubgradientDescent_dynRegret_le`). The best rate depends on the unknown `P`. ADER
[Zha+18], [Ora, Algorithm 14.1] runs a grid of `N` such descents, the `i`-th with the rate
`D 2 ^ i / (L √n)`, and combines them with exponential weights. At round `t`, the descents play
`xs i t`, the exponential weights play `p t`, and ADER plays `x t = ∑ i, p t i • xs i t`. A
subgradient `g t` of the loss at `x t` is fed to every descent, as the linear loss `⟪g t, ·⟫`, and
the exponential weights receive the losses `⟪g t, xs i t⟫` of the descents, which differ by at most
`L D` within a round.

By the regret identity of combinations (`sum_apply_sum_smul_sub`), the dynamic regret of ADER is at
most the regret of the exponential weights against each descent `i` plus the dynamic regret of that
descent. The first term is at most `log N / η + η n (L D) ^ 2 / 8` for the learning rate `η` of the
exponential weights (`softmax_regret_le_of_antitone_of_sub_le`), whatever the descent `i`
(`ader_dynRegret_le_add`). Since the path length is at most `(n - 1) D`, the best rate
`√(D ^ 2 + 2 D P) / (L √n)` lies within a factor `2` of a rate of the grid when `4 ^ N ≥ 2 n`.
With the grid size `N = ⌈log₂ √(4 + 8 n)⌉ + 1` of [Ora, Theorem 14.4] and the tuned rate
`η = √(8 log N / n) / (L D)`, the dynamic regret is at most
`3 / 2 L √(n (D ^ 2 + 2 D P)) + L D √(n log (2 + log₂ √(4 + 8 n)) / 2)` against every comparator
sequence in `V` (`ader_dynRegret_le`), with no knowledge of `P`.

## Main statements

* `LMLExplore.OnlineLearning.ader_dynRegret_le_add`: for any grid of positive learning rates and
  any learning rate `η > 0` of the exponential weights, the dynamic regret of ADER is at most
  `log N / η + η n (L D) ^ 2 / 8` plus the bound of the dynamic regret of any descent of the grid.
* `LMLExplore.OnlineLearning.ader_dynRegret_le` [Ora, Theorem 14.4]: the dynamic regret of ADER
  with the grid and the learning rate of [Ora, Theorem 14.4].

## Implementation notes

The learners are indexed from `0`, so the rate `D 2 ^ i / (L √n)` of the learner `i < N` is the
rate of the learner `i + 1` of [Ora, Algorithm 14.1]. The term
`√2 L D √(n log (2 + log₂ √(4 + 8 n)))` of [Ora, Theorem 14.4] becomes
`L D √(n log (2 + log₂ √(4 + 8 n)) / 2)`: the losses of the exponential weights within a round lie
in an interval of length `L D`, to which the regret bound of exponential weights through
Hoeffding's lemma applies.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026, Section 14.2.
* [Zha+18] L. Zhang, S. Lu and Z.-H. Zhou, *Adaptive online learning in dynamic environments*,
  NeurIPS 2018.
-/

public section

open Finset Real
open scoped RealInnerProductSpace

namespace LMLExplore.OnlineLearning

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] {V : Set E}
  {D L : ℝ} {n N : ℕ}

/-- **Dynamic regret of ADER, for any grid of learning rates.** Let `V` be convex with
`‖x - y‖ ≤ D` for `x, y ∈ V`, and let `g t` be a subgradient of the loss `ℓ t` within `V` at `x t`
with `‖g t‖ ≤ L`, for `t < n`. Let the learners `j` of a finite family run projected online
subgradient descent on `V` from `xs j 0 ∈ V` with the rates `ηb j > 0` and the linear losses
`⟪g t, ·⟫`, and let `x t = ∑ j, p t j • xs j t` for the exponential weights
`p t = softmax (-(η • ∑ s < t, (j ↦ ⟪g s, xs j s⟫)))` with `η > 0`. Then for comparators
`u t ∈ V`, `t < n`, and every learner `i`, with `N` the number of learners,
`dynRegret ℓ x u n ≤ log N / η + η n (L D) ^ 2 / 8
  + ((D ^ 2 + 2 D * pathLength u n) / (2 ηb i) + ηb i / 2 * n * L ^ 2)`. -/
theorem ader_dynRegret_le_add (hV : Convex ℝ V) (hVD : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ D)
    (ℓ : ℕ → E → ℝ) (g : ℕ → E) (hgL : ∀ t < n, ‖g t‖ ≤ L) {ηb : ι → ℝ} (hηb : ∀ j, 0 < ηb j)
    (xs : ι → ℕ → E) (hxs0 : ∀ j, xs j 0 ∈ V)
    (hxs : ∀ j, ∀ t < n,
      xs j (t + 1) ∈ V ∧ IsMinOn (fun b ↦ ‖b - (xs j t - ηb j • g t)‖) V (xs j (t + 1)))
    {η : ℝ} (hη : 0 < η) (x : ℕ → E)
    (hx : ∀ t < n, x t = ∑ j, softmax (-(η • ∑ s ∈ range t, fun k ↦ ⟪g s, xs k s⟫)) j • xs j t)
    (hg : ∀ t < n, HasSubgradientWithinAt (ℓ t) (innerSL ℝ (g t)) V (x t)) {u : ℕ → E}
    (hu : ∀ t < n, u t ∈ V) (i : ι) :
    dynRegret ℓ x u n ≤ log (Fintype.card ι) / η + η * n * (L * D) ^ 2 / 8 +
      ((D ^ 2 + 2 * D * pathLength u n) / (2 * ηb i) + ηb i / 2 * n * L ^ 2) := by
  classical
  set p : ℕ → ι → ℝ := fun t ↦ softmax (-(η • ∑ s ∈ range t, fun k ↦ ⟪g s, xs k s⟫))
  -- Step 1: linearize at the plays of ADER and split the regret of the combination
  have h_lin := dynRegret_le_sum_apply_sub_of_hasSubgradientWithinAt ℓ
    (fun t ↦ innerSL ℝ (g t)) x hg hu
  have h_split := sum_apply_sum_smul_sub (fun t ↦ innerSL ℝ (g t)) p xs u i n
  simp only [innerSL_apply_apply] at h_lin h_split
  have h_x : ∑ t ∈ range n, ⟪g t, x t - u t⟫ =
      ∑ t ∈ range n, ⟪g t, ∑ j, p t j • xs j t - u t⟫ :=
    sum_congr rfl fun t ht ↦ by rw [hx t (mem_range.1 ht)]
  -- Step 2: the regret of the exponential weights, for losses of range at most `L * D`
  have h_meta := softmax_regret_le_of_antitone_of_sub_le (η := fun _ ↦ η) (fun _ ↦ hη)
    antitone_const (y := fun t k ↦ ⟪g t, xs k t⟫) (b := fun _ ↦ L * D) (n := n)
    (fun t ht k k' ↦ ?range) (single_mem_simplex i)
  case range =>
    have hmem (j : ι) : xs j t ∈ V := by
      cases t with
      | zero => exact hxs0 j
      | succ t => exact (hxs j t (by omega)).1
    rw [← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (mul_le_mul (hgL t ht) (hVD _ (hmem k) _ (hmem k'))
      (norm_nonneg _) ((norm_nonneg _).trans (hgL t ht)))
  simp only [Pi.single_apply, boole_mul, sum_ite_eq', mem_univ, ite_true, sum_const, card_range,
    nsmul_eq_mul] at h_meta
  -- Step 3: the dynamic regret of the descent `i`
  have h_base := onlineSubgradientDescent_dynRegret_le hV (hηb i) hVD
    (fun t ↦ innerSL ℝ (g t)) g (xs i) (fun _ _ ↦ hasSubgradientWithinAt_linear _) (hxs0 i)
    (hxs i) hu
  simp only [dynRegret_def, innerSL_apply_apply, ← inner_sub_right] at h_base
  have h_sq : ∑ t ∈ range n, ‖g t‖ ^ 2 ≤ n * L ^ 2 := by
    refine (sum_le_card_nsmul _ _ (L ^ 2) fun t ht ↦ ?_).trans_eq (by simp)
    exact pow_le_pow_left₀ (norm_nonneg _) (hgL t (mem_range.1 ht)) 2
  have h_base' : ηb i / 2 * ∑ t ∈ range n, ‖g t‖ ^ 2 ≤ ηb i / 2 * n * L ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h_sq (by linarith [hηb i])
  have h_eq : η * (L * D) ^ 2 / 8 * n = η * n * (L * D) ^ 2 / 8 := by ring
  linarith

/-- **The grid of learning rates contains a nearly optimal rate.** If `D ^ 2 ≤ A ≤ (2 n - 1) D ^ 2`
and `2 n ≤ 4 ^ N`, with `n ≥ 1`, `D > 0` and `L > 0`, then some rate `ηi = D 2 ^ i / (L √n)` with
`i < N` gives `A / (2 ηi) + ηi / 2 * n * L ^ 2 ≤ 3 / 2 L √(n A)`. -/
private lemma exists_lt_div_two_mul_add_le (hn : 0 < n) (hD : 0 < D) (hL : 0 < L) {A : ℝ}
    (hA0 : D ^ 2 ≤ A) (hA : A ≤ (2 * n - 1) * D ^ 2) (hN : 2 * n ≤ 4 ^ N) :
    ∃ i < N, A / (2 * (D * 2 ^ i / (L * √n))) + D * 2 ^ i / (L * √n) / 2 * n * L ^ 2 ≤
      3 / 2 * L * √(n * A) := by
  set q := √A with hq_def
  have hq : q ^ 2 = A := sq_sqrt (by nlinarith)
  have hDq : D ≤ q := le_sqrt_of_sq_le hA0
  -- `q < 2 ^ N D`, since `q ^ 2 ≤ (2 n - 1) D ^ 2 < 4 ^ N D ^ 2`
  have hqN : q < 2 ^ N * D := by
    have hN' : (2 * n - 1 : ℝ) < 4 ^ N := by
      have : ((2 * n : ℕ) : ℝ) ≤ ((4 ^ N : ℕ) : ℝ) := by exact_mod_cast hN
      push_cast at this
      linarith
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [hq, mul_pow, ← pow_mul, mul_comm N 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hA.trans_lt (mul_lt_mul_of_pos_right hN' (by positivity))
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near ((one_le_div hD).2 hDq) one_lt_two
  rw [le_div_iff₀ hD] at hi1
  rw [div_lt_iff₀ hD] at hi2
  have hiN : i < N :=
    (pow_lt_pow_iff_right₀ one_lt_two).1 (lt_of_mul_lt_mul_right (hi1.trans_lt hqN) hD.le)
  refine ⟨i, hiN, ?_⟩
  -- with `w = D 2 ^ i`, `w ≤ q < 2 w`, so that `q ^ 2 + w ^ 2 ≤ 3 q w`
  set w := D * 2 ^ i
  have hw1 : w ≤ q := by linarith
  have hw2 : q < 2 * w := by
    rw [pow_succ] at hi2
    linarith
  have hkey : q ^ 2 + w ^ 2 ≤ 3 * q * w := by nlinarith
  set s := √(n : ℝ)
  have hs : 0 < s := sqrt_pos.2 (by exact_mod_cast hn)
  have hns : (n : ℝ) = s ^ 2 := (sq_sqrt (Nat.cast_nonneg n)).symm
  have h_eq : A / (2 * (w / (L * s))) + w / (L * s) / 2 * n * L ^ 2 =
      L * s * (q ^ 2 + w ^ 2) / (2 * w) := by
    rw [hns, ← hq]
    field_simp
  rw [h_eq, sqrt_mul (Nat.cast_nonneg n), ← hq_def, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ L * s)]

/-- **The tuned learning rate of exponential weights.** For `K > 0` and `n > 0`, the
learning rate `η = √(8 K / n) / (L D)` gives `K / η + η n (L D) ^ 2 / 8 = L D √(n K / 2)`. -/
private lemma div_add_mul_div_eq_of_sqrt {K L D : ℝ} (hK : 0 < K) (hn : 0 < n) :
    K / (√(8 * K / n) / (L * D)) + √(8 * K / n) / (L * D) * n * (L * D) ^ 2 / 8 =
      L * D * √(n * K / 2) := by
  set θ := √(8 * K / n)
  have hθ : 0 < θ := sqrt_pos.2 (by positivity)
  have hK_eq : K = θ ^ 2 * n / 8 := by
    rw [sq_sqrt (by positivity)]
    field_simp
  have hsq : √(n * K / 2) = n * θ / 4 := by
    rw [show (n : ℝ) * K / 2 = (n * θ / 4) ^ 2 by rw [hK_eq]; ring]
    exact sqrt_sq (by positivity)
  rw [hsq, hK_eq]
  field_simp
  ring

/-- **Dynamic regret of ADER** [Zha+18], [Ora, Theorem 14.4]. Let `V` be convex with
`‖x - y‖ ≤ D` for `x, y ∈ V`, with `D > 0`, and let `g t` be a subgradient of the loss `ℓ t` within
`V` at `x t` with `‖g t‖ ≤ L`, for `t < n`, with `L > 0`. Let `N = ⌈log₂ √(4 + 8 n)⌉ + 1`. Let the
learners `i < N` run projected online subgradient descent on `V` from `xs i 0 ∈ V` with the rates
`D 2 ^ i / (L √n)` and the linear losses `⟪g t, ·⟫`, and let `x t = ∑ i, p t i • xs i t` for the
exponential weights `p t = softmax (-(η • ∑ s < t, (i ↦ ⟪g s, xs i s⟫)))` with
`η = √(8 log N / n) / (L D)`. Then for comparators `u t ∈ V`, `t < n`,
`dynRegret ℓ x u n ≤ 3 / 2 L √(n (D ^ 2 + 2 D * pathLength u n))
  + L D √(n log (2 + log₂ √(4 + 8 n)) / 2)`. -/
theorem ader_dynRegret_le (hV : Convex ℝ V) (hVD : ∀ x ∈ V, ∀ y ∈ V, ‖x - y‖ ≤ D) (hD : 0 < D)
    (hL : 0 < L) (hN : N = ⌈logb 2 √(4 + 8 * n)⌉₊ + 1) (ℓ : ℕ → E → ℝ) (g : ℕ → E)
    (hgL : ∀ t < n, ‖g t‖ ≤ L) (xs : Fin N → ℕ → E) (hxs0 : ∀ i, xs i 0 ∈ V)
    (hxs : ∀ i, ∀ t < n, xs i (t + 1) ∈ V ∧
      IsMinOn (fun b ↦ ‖b - (xs i t - (D * 2 ^ (i : ℕ) / (L * √n)) • g t)‖) V (xs i (t + 1)))
    (x : ℕ → E)
    (hx : ∀ t < n, x t = ∑ i, softmax (-((√(8 * log N / n) / (L * D)) •
      ∑ s ∈ range t, fun k ↦ ⟪g s, xs k s⟫)) i • xs i t)
    (hg : ∀ t < n, HasSubgradientWithinAt (ℓ t) (innerSL ℝ (g t)) V (x t)) {u : ℕ → E}
    (hu : ∀ t < n, u t ∈ V) :
    dynRegret ℓ x u n ≤ 3 / 2 * L * √(n * (D ^ 2 + 2 * D * pathLength u n)) +
      L * D * √(n * log (2 + logb 2 √(4 + 8 * n)) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dynRegret_zero]
    positivity
  -- Step 1: the grid size, with `2 ^ y = √(4 + 8 n)`
  set y := logb 2 √(4 + 8 * n)
  have hy0 : 0 < y := logb_pos one_lt_two (lt_sqrt zero_le_one |>.2 (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith))
  have h4N : 2 * n ≤ 4 ^ N := by
    have hy : (2 : ℝ) ^ y = √(4 + 8 * n) := rpow_logb two_pos (by norm_num) (by positivity)
    have h2 : √(4 + 8 * n) ≤ (2 : ℝ) ^ ⌈y⌉₊ := by
      rw [← hy, ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil y)
    have h4 : (4 + 8 * n : ℝ) ≤ 4 ^ N :=
      calc (4 + 8 * n : ℝ) = √(4 + 8 * n) ^ 2 := (sq_sqrt (by positivity)).symm
        _ ≤ (2 ^ ⌈y⌉₊) ^ 2 := by gcongr
        _ ≤ (2 ^ N) ^ 2 := by gcongr ?_ ^ 2; exact pow_le_pow_right₀ one_le_two (by omega)
        _ = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact_mod_cast (by linarith : (2 * n : ℝ) ≤ 4 ^ N)
  -- Step 2: a rate of the grid is within a factor `2` of the best rate
  have hP : pathLength u n ≤ (n - 1 : ℝ) * D := by
    refine (pathLength_le_numSwitches_mul fun t ht ↦ hVD _ (hu _ ht) _ (hu t (by omega))).trans ?_
    have h' : ((numSwitches u n : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast numSwitches_le u n
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h'
    exact mul_le_mul_of_nonneg_right h' hD.le
  have hP0 := pathLength_nonneg u n
  obtain ⟨i, hi, h_grid⟩ := exists_lt_div_two_mul_add_le hn hD hL
    (A := D ^ 2 + 2 * D * pathLength u n) (by nlinarith) (by nlinarith) h4N
  -- Step 3: the bound for the descent `i` and the tuned learning rate
  have hN1 : 1 < N := by
    have := Nat.ceil_pos.2 hy0
    omega
  have hK : 0 < log N := log_pos (by exact_mod_cast hN1)
  have h := ader_dynRegret_le_add hV hVD ℓ g hgL (ηb := fun i : Fin N ↦ D * 2 ^ (i : ℕ) / (L * √n))
    (fun _ ↦ by positivity) xs hxs0 hxs (η := √(8 * log N / n) / (L * D))
    (div_pos (sqrt_pos.2 (by positivity)) (by positivity)) x hx hg hu ⟨i, hi⟩
  rw [Fintype.card_fin, div_add_mul_div_eq_of_sqrt hK hn] at h
  -- Step 4: `N ≤ 2 + y`
  have hNle : (N : ℝ) ≤ 2 + y := by
    rw [hN]
    push_cast
    linarith [Nat.ceil_lt_add_one hy0.le]
  have h_mono : √(n * log N / 2) ≤ √(n * log (2 + y) / 2) := by
    gcongr
  linarith [mul_le_mul_of_nonneg_left h_mono (by positivity : 0 ≤ L * D)]

end LMLExplore.OnlineLearning
