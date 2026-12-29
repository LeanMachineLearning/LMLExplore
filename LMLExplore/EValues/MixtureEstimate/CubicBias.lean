/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.MixtureEstimate.BetSizeLaw
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Probability.IdentDistrib
import LMLExplore.Analysis.SpecialFunctions.SmoothTransition
import LMLExplore.EValues.MixtureEstimate.Expansion
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# A symmetric mixing law for which the mixture estimate is far from the empirical mean

A mixture estimate of the mean of observations in `[0, 1]` depends on a mixing measure `π` on the
bets `l ∈ [-1, 1]` (`ProbabilityTheory.IsMixtureEstimate`). This file gives a symmetric mixing law
with a continuous density, `ProbabilityTheory.cubicBiasLaw`, that charges both sides of `0`, so that
the mixture estimates are consistent, and for which they are at a distance of order at least
`n ^ (-1 / 4)` from the empirical mean, along a sequence of sample sizes `n`. This holds for all the
i.i.d. observations with a nonzero third central moment [EVR26, Note 65, Theorem 3.3]. The empirical
mean is at a distance of order `n ^ (-1 / 2)` from the mean, so the mixture estimates are then not
efficient, in the sense of [WR26, Section 4.1]. The density of this law is `0` at `0`.

## Main definitions

* `ProbabilityTheory.cubicBiasLaw`: the mixing law.
* `ProbabilityTheory.cubicBiasSampleSize k`: the sample sizes `2 ^ (8 * 2 ^ k)`.

## Main statements

* `ProbabilityTheory.empiricalMean_add_lt_of_isMixtureEstimate`: a condition on the masses given by
  a symmetric mixing measure to the bets of sizes in `(L, 2 L)`, at most `2 L²` and at least `√L`,
  under which the mixture estimates are above the empirical mean by more than `L² m₃ / 6`, for the
  third empirical central moment `m₃`.
* `ProbabilityTheory.exists_continuous_cubicBiasLaw_eq_withDensity`,
  `ProbabilityTheory.chargesBothSidesOfZero_cubicBiasLaw`: the properties of the law.
* `ProbabilityTheory.eventually_le_abs_sub_empiricalMean_of_isMixtureEstimate_cubicBiasLaw`: along a
  sequence in `[0, 1]` whose third empirical central moment tends to `m ≠ 0`, the distance is at
  least `|m| n ^ (-1 / 4) / 7` for the sample sizes above.
* `ProbabilityTheory.ae_eventually_le_abs_sub_empiricalMean_of_isMixtureEstimate_cubicBiasLaw`: the
  same for almost every sequence of pairwise independent observations with the same law on `[0, 1]`,
  where `m` is their third central moment.

## Implementation notes

The scales are `L k = 2 ^ (-2 ^ k)`, so that `L (k + 1) = (L k)²`. The sizes of the bets are in the
union of the intervals `(L k, 2 L k)`, and the density at `l` is proportional to `exp (-l ^ (-4))`
times the distance of `|l|` to the complement of this set. For `n = (L k) ^ (-8)` and `L = L k`, let
`m₃ > 0` be the third empirical central moment. The wealth of the mixture is smaller at the distance
`L² m₃ / 3` above the empirical mean than at the distance `L² m₃ / 6`:

* the wealth of two opposite bets of size in `(L, 2 L)` decreases by a factor
  (`ProbabilityTheory.constBetWealth_add_constBetWealth_neg_le`);
* the larger bets have a wealth at most `exp (-n L m₃ / 8)`, which is much smaller;
* the smaller bets have a density at most `exp (-n / 16)` and a wealth at most `exp (2 √n)`.

The wealth is a convex function of the mean, so its minimizers are above the first point. The case
`m₃ < 0` follows from the symmetry `x ↦ 1 - x`, `l ↦ -l`.

Adapted from `EValuesResearch/Results/MixtureMeanEstimator/CubicBias.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [WR26] H. Wang and A. Ramdas, *M-estimation with e-statistics*, arXiv:2605.30485.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 65, Section 3.
-/

public section

open Filter MeasureTheory Set
open scoped Function Topology

namespace ProbabilityTheory

variable {π : Measure ℝ} {x : ℕ → ℝ} {n : ℕ} {l s t L : ℝ}

/-! ### The comparison of the wealths at two points above the empirical mean

The two points are `empiricalMean x n + s` and `empiricalMean x n + 2 * s`, where `6 * s` is
`L ^ 2` times the third empirical central moment. -/

section Comparison

/-- The mean of the wealths of two opposite bets. -/
private noncomputable def pairWealth (x : ℕ → ℝ) (n : ℕ) (θ l : ℝ) : ℝ :=
  (constBetWealth x n l θ + constBetWealth x n (-l) θ) / 2

/-- For `n ≠ 0` observations in `[0, 1]`, the third empirical central moment is at most `1` minus
the empirical mean. -/
private lemma empiricalCentralMoment_three_le (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1) :
    empiricalCentralMoment x 3 n ≤ 1 - empiricalMean x n :=
  (empiricalCentralMoment_succ_le_mul even_two fun i hi ↦ (hx i hi).2).trans <|
    mul_le_of_le_one_right (by linarith [(empiricalMean_mem_Icc hn hx).2])
      ((empiricalCentralMoment_two_le_sq hx).trans (by norm_num))

/-- The two points are in `[0, 1]`, for `0 ≤ L ≤ 1` and a nonnegative third empirical central
moment. -/
private lemma empiricalMean_add_mem_Icc (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1)
    (hq : 0 ≤ empiricalCentralMoment x 3 n) (hL : L ∈ Icc 0 1)
    (hs : 6 * s = L ^ 2 * empiricalCentralMoment x 3 n) :
    empiricalMean x n + s ∈ Icc 0 1 ∧ empiricalMean x n + 2 * s ∈ Icc 0 1 := by
  have hm := empiricalMean_mem_Icc hn hx
  have h1 := empiricalCentralMoment_three_le hn hx
  have h2 : L ^ 2 * empiricalCentralMoment x 3 n ≤ empiricalCentralMoment x 3 n :=
    mul_le_of_le_one_left hq (pow_le_one₀ hL.1 hL.2)
  have h3 : 0 ≤ L ^ 2 * empiricalCentralMoment x 3 n := by positivity
  exact ⟨⟨by linarith [hm.1], by linarith⟩, ⟨by linarith [hm.1], by linarith⟩⟩

/-- **The bets of size in `(L, 2 L)`**: the decrease of the mean of the wealths of two opposite bets
between the two points. -/
private lemma exp_div_two_le_pairWealth_sub (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1) (hL : 0 < L)
    (hLq : 1000 * L ≤ empiricalCentralMoment x 3 n)
    (hnL : 24 ≤ n * L ^ 3 * empiricalCentralMoment x 3 n)
    (hs : 6 * s = L ^ 2 * empiricalCentralMoment x 3 n) (hl : |l| ∈ Ioo L (2 * L)) :
    Real.exp (-(n * (5 * L ^ 2))) / 2 ≤
      pairWealth x n (empiricalMean x n + s) l - pairWealth x n (empiricalMean x n + 2 * s) l := by
  have hq1 := empiricalCentralMoment_three_le hn hx
  have hm := empiricalMean_mem_Icc hn hx
  have hθ := (empiricalMean_add_mem_Icc hn hx (by linarith) ⟨hL.le, by linarith [hm.1]⟩ hs).1
  set q := empiricalCentralMoment x 3 n
  have hsL : 1000 * L ^ 3 ≤ 6 * s := by nlinarith [mul_le_mul_of_nonneg_left hLq (sq_nonneg L)]
  have hs0 : 0 < s := by linarith [pow_pos hL 3]
  have hsL' : 6 * s ≤ L ^ 2 :=
    hs.trans_le (mul_le_of_le_one_right (sq_nonneg L) (by linarith [hm.1]))
  have hl3 : |l| ^ 3 ≤ (2 * L) ^ 3 := by gcongr; exact hl.2.le
  have hl2 : L ^ 2 * q ≤ l ^ 2 * q := by
    rw [← sq_abs l]
    gcongr
    exacts [by linarith, hl.1.le]
  have h := constBetWealth_add_constBetWealth_neg_le (l := l) (s := s) hx (by linarith)
    (hs.trans_le hl2)
  -- the factor is at most `1 / 4`
  have hexp : Real.exp (-(n * (|l| * s / 2))) ≤ 1 / 4 := by
    have h2 : 2 ≤ n * (|l| * s / 2) := by
      calc (2 : ℝ) ≤ n * L * (6 * s) / 12 := by rw [hs]; linarith
        _ = n * (L * s / 2) := by ring
        _ ≤ n * (|l| * s / 2) := by gcongr; exact hl.1.le
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.quadratic_le_exp_of_nonneg (zero_le_two.trans h2),
      pow_le_pow_left₀ zero_le_two h2 2]
  -- the lower bound of the wealth of each bet at the first point
  have hW (l' : ℝ) (hl' : |l'| = |l|) :
      Real.exp (-(n * (5 * L ^ 2))) ≤ constBetWealth x n l' (empiricalMean x n + s) := by
    have h2 : l' ^ 2 ≤ (2 * L) ^ 2 := by
      rw [← sq_abs l', hl']
      gcongr
      exact hl.2.le
    have h1 : l' * s ≤ s :=
      mul_le_of_le_one_left hs0.le ((le_abs_self l').trans (by linarith [hl.2, hm.1]))
    refine le_trans (Real.exp_le_exp.2 ?_)
      (exp_le_constBetWealth hx hθ (by rw [hl']; linarith [hl.2, hm.1]))
    rw [← mul_neg, sub_add_cancel_left]
    gcongr
    linarith
  have h1 := hW l rfl
  have h2 := hW (-l) (abs_neg l)
  have h3 := mul_le_mul_of_nonneg_right hexp
    ((Real.exp_pos _).le.trans (h1.trans (le_add_of_nonneg_right ((Real.exp_pos _).le.trans h2))))
  simp only [pairWealth]
  linarith

/-- **The large bets.** For `L ≤ l ^ 2` and `|l| ≤ 1`, the wealth at the second point is at most
`exp (-(n * (L * m₃ / 8)))`, for the third empirical central moment `m₃`. -/
private lemma constBetWealth_le_of_le_sq (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1) (hL : 0 < L)
    (hLq : 1000 * L ≤ empiricalCentralMoment x 3 n)
    (hs : 6 * s = L ^ 2 * empiricalCentralMoment x 3 n) (hl : l ∈ Icc (-1) 1) (hlL : L ≤ l ^ 2) :
    constBetWealth x n l (empiricalMean x n + 2 * s) ≤
      Real.exp (-(n * (L * empiricalCentralMoment x 3 n / 8))) := by
  have hqV := empiricalCentralMoment_succ_le_self even_two hx
  have hq1 := empiricalCentralMoment_three_le hn hx
  have hm := empiricalMean_mem_Icc hn hx
  have hθ := (empiricalMean_add_mem_Icc hn hx (by linarith) ⟨hL.le, by linarith [hm.1]⟩ hs).2
  refine (constBetWealth_le_exp hx hθ hl).trans (Real.exp_le_exp.2 ?_)
  rw [← mul_neg, sub_add_cancel_left]
  gcongr
  have hLq0 : 0 < L * empiricalCentralMoment x 3 n := mul_pos hL (by linarith)
  have h1 : L * empiricalCentralMoment x 3 n ≤
      l ^ 2 * (empiricalCentralMoment x 2 n + (-(2 * s)) ^ 2) := by
    gcongr
    exacts [by linarith, hqV.trans (le_add_of_nonneg_right (sq_nonneg _))]
  have hs1 : 6 * s ≤ 1 / 1000 * (L * empiricalCentralMoment x 3 n) := by
    rw [hs, sq, mul_assoc]
    gcongr
    linarith [hm.1]
  have h2 : -l * s ≤ s := mul_le_of_le_one_left (by nlinarith) (by linarith [hl.1])
  linarith

/-- **The small bets.** For `|l| ≤ 2 * L ^ 2`, the wealth at the second point is at most
`exp (n * (2 * L ^ 4))`. -/
private lemma constBetWealth_le_of_abs_le (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1)
    (hq : 0 ≤ empiricalCentralMoment x 3 n) (hL : L ∈ Icc 0 1)
    (hs : 6 * s = L ^ 2 * empiricalCentralMoment x 3 n) (hl : l ∈ Icc (-1) 1)
    (hlL : |l| ≤ 2 * L ^ 2) :
    constBetWealth x n l (empiricalMean x n + 2 * s) ≤ Real.exp (n * (2 * L ^ 4)) := by
  have hq1 := empiricalCentralMoment_three_le hn hx
  have hm := empiricalMean_mem_Icc hn hx
  have hV := empiricalCentralMoment_nonneg even_two x n
  refine (constBetWealth_le_exp hx (empiricalMean_add_mem_Icc hn hx hq hL hs).2 hl).trans
    (Real.exp_le_exp.2 ?_)
  rw [sub_add_cancel_left]
  gcongr
  have hs0 : 0 ≤ s := by nlinarith [mul_nonneg (sq_nonneg L) hq]
  have hs1 : 6 * s ≤ L ^ 2 :=
    hs.trans_le (mul_le_of_le_one_right (sq_nonneg L) (by linarith [hm.1]))
  have h1 : -l * s ≤ 2 * L ^ 2 * (L ^ 2 / 6) := by
    gcongr
    exacts [(neg_le_abs l).trans hlL, by linarith]
  have h2 : 0 ≤ l ^ 2 * (empiricalCentralMoment x 2 n + (-(2 * s)) ^ 2) / 4 := by positivity
  nlinarith [pow_nonneg hL.1 4]

/-- The comparison of the means of the wealths of two opposite bets at the two points, for the three
groups of bets. -/
private lemma indicator_add_pairWealth_le (hn : n ≠ 0) (hx : ∀ i < n, x i ∈ Icc 0 1) (hL : 0 < L)
    (hLq : 1000 * L ≤ empiricalCentralMoment x 3 n)
    (hnL : 24 ≤ n * L ^ 3 * empiricalCentralMoment x 3 n)
    (hs : 6 * s = L ^ 2 * empiricalCentralMoment x 3 n) (hl : l ∈ Icc (-1) 1)
    (hsize : |l| ∈ Ioo L (2 * L) ∨ |l| ≤ 2 * L ^ 2 ∨ L ≤ l ^ 2) :
    {l | |l| ∈ Ioo L (2 * L)}.indicator (fun _ ↦ Real.exp (-(n * (5 * L ^ 2))) / 2) l +
        pairWealth x n (empiricalMean x n + 2 * s) l ≤
      pairWealth x n (empiricalMean x n + s) l +
        Real.exp (-(n * (L * empiricalCentralMoment x 3 n / 8))) +
          {l | |l| ≤ 2 * L ^ 2}.indicator (fun _ ↦ Real.exp (n * (2 * L ^ 4))) l := by
  have hq : 0 ≤ empiricalCentralMoment x 3 n := by linarith
  have hL01 : L ∈ Icc 0 1 := ⟨hL.le, by
    linarith [empiricalCentralMoment_three_le hn hx, (empiricalMean_mem_Icc hn hx).1]⟩
  have hθ := (empiricalMean_add_mem_Icc hn hx hq hL01 hs).1
  have hl' : -l ∈ Icc (-1) 1 := ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have hb := (Real.exp_pos (-(n * (L * empiricalCentralMoment x 3 n / 8)))).le
  have hc : 0 ≤ {l | |l| ≤ 2 * L ^ 2}.indicator (fun _ ↦ Real.exp (n * (2 * L ^ 4))) l :=
    indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) l
  have hW1 := constBetWealth_nonneg hx hθ hl
  have hW2 := constBetWealth_nonneg hx hθ hl'
  by_cases hlA : |l| ∈ Ioo L (2 * L)
  · have h := exp_div_two_le_pairWealth_sub hn hx hL hLq hnL hs hlA
    rw [indicator_of_mem (by exact hlA)]
    linarith
  rw [indicator_of_notMem (by exact hlA), zero_add]
  simp only [pairWealth]
  rcases hsize.resolve_left hlA with h | h
  · have h3 := constBetWealth_le_of_abs_le hn hx hq hL01 hs hl h
    have h4 := constBetWealth_le_of_abs_le hn hx hq hL01 hs hl' (by rwa [abs_neg])
    rw [indicator_of_mem (by exact h)]
    linarith
  · have h3 := constBetWealth_le_of_le_sq hn hx hL hLq hs hl h
    have h4 := constBetWealth_le_of_le_sq hn hx hL hLq hs hl' (by rwa [neg_sq])
    linarith

/-- **A mixing measure for which the mixture estimates are above the empirical mean** [EVR26, Note
65, proof of Theorem 3.3]. Let `π` be a finite symmetric mixing measure carried by `[-1, 1]`, let
`x i`, `i < n`, be observations in `[0, 1]` with a third empirical central moment `m₃`, and let `L
> 0` with `1000 * L ≤ m₃` and `24 ≤ n * L ^ 3 * m₃`. Suppose that the size of `π`-almost every bet
`l` is in `(L, 2 * L)`, or at most `2 * L ^ 2`, or at least `√L`. Let `π₁` be the mass of the first
group and `π₂` the mass of the second one, and suppose that `exp (-(n * (L * m₃ / 8))) * π univ +
exp (n * (2 * L ^ 4)) * π₂` is less than `exp (-(n * (5 * L ^ 2))) / 2 * π₁`. Then every mixture
estimate is greater than `empiricalMean x n + L ^ 2 * m₃ / 6`. -/
theorem empiricalMean_add_lt_of_isMixtureEstimate [IsFiniteMeasure π] [π.IsNegInvariant]
    (hπ : ∀ᵐ l ∂π, l ∈ Icc (-1) 1) (hx : ∀ i < n, x i ∈ Icc 0 1) (hL : 0 < L)
    (hLq : 1000 * L ≤ empiricalCentralMoment x 3 n)
    (hnL : 24 ≤ n * L ^ 3 * empiricalCentralMoment x 3 n)
    (hsize : ∀ᵐ l ∂π, |l| ∈ Ioo L (2 * L) ∨ |l| ≤ 2 * L ^ 2 ∨ L ≤ l ^ 2)
    (hmass : Real.exp (-(n * (L * empiricalCentralMoment x 3 n / 8))) * π.real univ +
        Real.exp (n * (2 * L ^ 4)) * π.real {l | |l| ≤ 2 * L ^ 2} <
      Real.exp (-(n * (5 * L ^ 2))) / 2 * π.real {l | |l| ∈ Ioo L (2 * L)})
    (ht : IsMixtureEstimate π x n t) :
    empiricalMean x n + L ^ 2 * empiricalCentralMoment x 3 n / 6 < t := by
  have hn : n ≠ 0 := by
    rintro rfl
    norm_num at hnL
  obtain ⟨s, hs⟩ : ∃ s, s = L ^ 2 * empiricalCentralMoment x 3 n / 6 := ⟨_, rfl⟩
  have hs6 : 6 * s = L ^ 2 * empiricalCentralMoment x 3 n := by rw [hs]; ring
  rw [← hs]
  have hq : 0 < empiricalCentralMoment x 3 n := by linarith
  have hs0 : 0 < s := by rw [hs]; positivity
  have h2 := (empiricalMean_add_mem_Icc hn hx hq.le ⟨hL.le, by
    linarith [empiricalCentralMoment_three_le hn hx, (empiricalMean_mem_Icc hn hx).1]⟩ hs6).2
  -- by convexity, it is enough that the wealth of the mixture is smaller at the second point
  suffices hlt : mixtureBetWealth π x n (empiricalMean x n + 2 * s) <
      mixtureBetWealth π x n (empiricalMean x n + s) by
    by_contra! htθ
    have h := (convexOn_mixtureBetWealth hπ hx).le_max_of_mem_Icc ht.mem_Icc h2
      ⟨htθ, by linarith⟩
    rw [max_eq_right (ht.mixtureBetWealth_le h2)] at h
    exact h.not_gt hlt
  -- the integral of the comparison for two opposite bets
  have hA : MeasurableSet {l : ℝ | |l| ∈ Ioo L (2 * L)} :=
    measurableSet_Ioo.preimage continuous_abs.measurable
  have hC : MeasurableSet {l : ℝ | |l| ≤ 2 * L ^ 2} :=
    measurableSet_Iic.preimage continuous_abs.measurable
  have hW (θ : ℝ) : Integrable (pairWealth x n θ) π := by
    have h := integrable_constBetWealth hπ x n θ
    exact (h.add ((Measure.measurePreserving_neg π).integrable_comp_of_integrable h)).div_const 2
  have hiA := (integrable_const (μ := π) (Real.exp (-(n * (5 * L ^ 2))) / 2)).indicator hA
  have hiC := (integrable_const (μ := π) (Real.exp (n * (2 * L ^ 4)))).indicator hC
  have hib := integrable_const (μ := π) (Real.exp (-(n * (L * empiricalCentralMoment x 3 n / 8))))
  have h := integral_mono_ae (hiA.add (hW _)) (((hW _).add hib).add hiC) (by
    filter_upwards [hπ, hsize] with l hl hls
      using indicator_add_pairWealth_le hn hx hL hLq hnL hs6 hl hls)
  rw [integral_add' hiA (hW _), integral_add' ((hW _).add hib) hiC, integral_add' (hW _) hib,
    integral_indicator_const _ hA, integral_indicator_const _ hC, integral_const] at h
  simp only [smul_eq_mul, pairWealth, ← mixtureBetWealth_eq_integral_add_neg_div_two hπ] at h
  linarith

end Comparison

/-! ### The mixing law -/

section Law

/-- The scales `L k = 2 ^ (-2 ^ k)` of the bets. -/
private noncomputable def betScale (k : ℕ) : ℝ := (1 / 2) ^ 2 ^ k

private lemma betScale_succ (k : ℕ) : betScale (k + 1) = betScale k ^ 2 := by
  rw [betScale, betScale, ← pow_mul, pow_succ]

private lemma betScale_pos (k : ℕ) : 0 < betScale k := by
  rw [betScale]
  positivity

private lemma betScale_le_half (k : ℕ) : betScale k ≤ 1 / 2 :=
  pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)

private lemma antitone_betScale : Antitone betScale := fun _ _ h ↦
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.pow_le_pow_right two_pos h)

private lemma tendsto_betScale : Tendsto betScale atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- The sizes of the bets: the union of the intervals `(L k, 2 L k)`. -/
private noncomputable def betSizes : Set ℝ := ⋃ k, Ioo (betScale k) (2 * betScale k)

/-- The weight of a bet of size `l`: `exp (-l ^ (-4))` times its distance to the complement of
`betSizes`. -/
private noncomputable def betWeight : ℝ → ℝ :=
  betSizeWeight (fun l ↦ expNegInvGlue (l ^ 4)) betSizes

/-- The **mixing law of the cubic bias**: the symmetric probability measure on the bets whose
density at `l` is proportional to `exp (-l ^ (-4))` times the distance of `|l|` to the complement
of the union over `k` of the intervals `(L k, 2 * L k)`, with `L k = 2 ^ (-2 ^ k)`. For this law the
mixture estimates of a mean are consistent, but far from the empirical mean: see
`ProbabilityTheory.ae_eventually_le_abs_sub_empiricalMean_of_isMixtureEstimate_cubicBiasLaw`. -/
noncomputable def cubicBiasLaw : Measure ℝ :=
  betSizeLaw (fun l ↦ expNegInvGlue (l ^ 4)) (⋃ k : ℕ, Ioo ((1 / 2) ^ 2 ^ k) (2 * (1 / 2) ^ 2 ^ k))

/-- The mixing law of the cubic bias as a law with prescribed bet sizes. -/
lemma cubicBiasLaw_def : cubicBiasLaw = betSizeLaw (fun l ↦ expNegInvGlue (l ^ 4))
    (⋃ k : ℕ, Ioo ((1 / 2) ^ 2 ^ k) (2 * (1 / 2) ^ 2 ^ k)) := (rfl)

/-- The definition with the notation of this section. -/
private lemma cubicBiasLaw_eq :
    cubicBiasLaw = betSizeLaw (fun l ↦ expNegInvGlue (l ^ 4)) betSizes := (rfl)

private lemma betSizes_subset : betSizes ⊆ Ioo 0 1 := iUnion_subset fun k ↦
  Ioo_subset_Ioo (betScale_pos k).le (by linarith [betScale_le_half k])

private lemma isOpen_betSizes : IsOpen betSizes := isOpen_iUnion fun _ ↦ isOpen_Ioo

private lemma isBounded_betSizes : Bornology.IsBounded betSizes :=
  (Metric.isBounded_Ioo 0 1).subset betSizes_subset

private lemma betSizes_inter_Ioo_nonempty {ε : ℝ} (hε : 0 < ε) : (betSizes ∩ Ioo 0 ε).Nonempty := by
  obtain ⟨k, hk⟩ := (tendsto_betScale.eventually_lt_const (half_pos hε)).exists
  have h := betScale_pos k
  exact ⟨3 / 2 * betScale k, mem_iUnion.2 ⟨k, by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma continuousOn_betDecay : ContinuousOn (fun l : ℝ ↦ expNegInvGlue (l ^ 4)) (Ici 0) :=
  ((expNegInvGlue.contDiff (n := 0)).continuous.comp (continuous_pow 4)).continuousOn

private lemma betDecay_pos : ∀ l ∈ betSizes, 0 < expNegInvGlue (l ^ 4) := fun _ hl ↦
  expNegInvGlue.pos_of_pos (pow_pos (betSizes_subset hl).1 4)

private lemma betSizes_inter_Ici_nonempty : (betSizes ∩ Ici 0).Nonempty :=
  (betSizes_inter_Ioo_nonempty one_pos).mono (inter_subset_inter_right _ (Ioo_subset_Ioi_self.trans
    Ioi_subset_Ici_self))

private lemma integral_betWeight_pos : 0 < ∫ l, betWeight l :=
  integral_betSizeWeight_pos continuousOn_betDecay betDecay_pos isOpen_betSizes isBounded_betSizes
    betSizes_inter_Ici_nonempty

instance isProbabilityMeasure_cubicBiasLaw : IsProbabilityMeasure cubicBiasLaw :=
  isProbabilityMeasure_betSizeLaw continuousOn_betDecay betDecay_pos isOpen_betSizes
    isBounded_betSizes betSizes_inter_Ici_nonempty

instance isNegInvariant_cubicBiasLaw : cubicBiasLaw.IsNegInvariant :=
  isNegInvariant_betSizeLaw _ _

private lemma ae_abs_mem_betSizes : ∀ᵐ l ∂cubicBiasLaw, |l| ∈ betSizes :=
  ae_abs_mem_betSizeLaw continuousOn_betDecay betSizes

/-- The mixing law of the cubic bias is carried by the bets in `[-1, 1]`. -/
lemma ae_mem_Icc_cubicBiasLaw : ∀ᵐ l ∂cubicBiasLaw, l ∈ Icc (-1) 1 :=
  ae_abs_mem_betSizes.mono fun _ hl ↦ abs_le.1 (betSizes_subset hl).2.le

/-- The mixing law of the cubic bias charges both sides of `0`, so that the mixture estimates are
consistent (`ProbabilityTheory.ChargesBothSidesOfZero.ae_tendsto_of_isMixtureEstimate`). -/
lemma chargesBothSidesOfZero_cubicBiasLaw : ChargesBothSidesOfZero cubicBiasLaw :=
  (chargesBothSidesOfZero_betSizeLaw_iff continuousOn_betDecay betDecay_pos isOpen_betSizes
    isBounded_betSizes).2 fun _ hε ↦ betSizes_inter_Ioo_nonempty hε

/-- The mixing law of the cubic bias has a continuous density with respect to the Lebesgue measure,
which vanishes at `0`. -/
lemma exists_continuous_cubicBiasLaw_eq_withDensity : ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧
    cubicBiasLaw = volume.withDensity fun l ↦ ENNReal.ofReal (f l) := by
  refine ⟨fun l ↦ betWeight l / ∫ s, betWeight s,
    (continuous_betSizeWeight continuousOn_betDecay _).div_const _, ?_, betSizeLaw_def _ _⟩
  simp only [betWeight]
  rw [betSizeWeight_eq_zero fun h ↦ (betSizes_subset h).1.ne' abs_zero, zero_div]

/-! ### The masses of the groups of bets -/

private lemma betWeight_nonneg (l : ℝ) : 0 ≤ betWeight l :=
  betSizeWeight_nonneg (fun s hs ↦ (betDecay_pos s hs).le) l

private lemma integrable_betWeight : Integrable betWeight :=
  integrable_betSizeWeight continuousOn_betDecay isBounded_betSizes

/-- The weight of a bet of size at most `r ≤ 1` is at most `exp (-r ^ (-4))`. -/
private lemma betWeight_le {r : ℝ} (hl : |l| ≤ r) (hr : r ≤ 1) :
    betWeight l ≤ expNegInvGlue (r ^ 4) :=
  calc betWeight l ≤ expNegInvGlue (|l| ^ 4) * |l| :=
        betSizeWeight_le (fun h ↦ (betSizes_subset h).1.false) (expNegInvGlue.nonneg _)
    _ ≤ expNegInvGlue (r ^ 4) * 1 := by
        gcongr
        exacts [expNegInvGlue.nonneg _, expNegInvGlue.monotone (by gcongr), hl.trans hr]
    _ = _ := mul_one _

private lemma integral_betWeight_mul_measureReal {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ l, betWeight l) * cubicBiasLaw.real S = ∫ l in S, betWeight l := by
  rw [cubicBiasLaw_eq, measureReal_betSizeLaw continuousOn_betDecay
    (fun s hs ↦ (betDecay_pos s hs).le) hS]
  exact mul_div_cancel₀ _ integral_betWeight_pos.ne'

/-- The mass of the bets of size at most `r ≤ 1`, before the normalization of the density. -/
private lemma integral_mul_measureReal_abs_le_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    (∫ l, betWeight l) * cubicBiasLaw.real {l | |l| ≤ r} ≤ 2 * r * expNegInvGlue (r ^ 4) := by
  have hS : {l : ℝ | |l| ≤ r} = Icc (-r) r := by
    ext l
    simp [abs_le]
  rw [hS, integral_betWeight_mul_measureReal measurableSet_Icc]
  calc ∫ l in Icc (-r) r, betWeight l ≤ ∫ _l in Icc (-r) r, expNegInvGlue (r ^ 4) :=
        setIntegral_mono_on integrable_betWeight.integrableOn (integrableOn_const (by simp))
          measurableSet_Icc fun l hl ↦ betWeight_le (abs_le.2 hl) hr
    _ = 2 * r * expNegInvGlue (r ^ 4) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring

/-- The total mass, before the normalization of the density, is at most `2`. -/
private lemma integral_betWeight_le_two : ∫ l, betWeight l ≤ 2 := by
  have h := integral_mul_measureReal_abs_le_le zero_le_one le_rfl
  have h1 : cubicBiasLaw.real {l | |l| ≤ 1} = 1 := by
    rw [measureReal_def, (mem_ae_iff_prob_eq_one ?_).1, ENNReal.toReal_one]
    · exact ae_mem_Icc_cubicBiasLaw.mono fun l hl ↦ abs_le.2 hl
    · exact measurableSet_Iic.preimage continuous_abs.measurable
  rw [h1] at h
  linarith [expNegInvGlue.lt_one (1 ^ 4)]

/-- The mass of the bets of size in `(L k, 2 L k)`, before the normalization of the density. -/
private lemma le_integral_mul_measureReal_abs_mem_Ioo (k : ℕ) :
    Real.exp (-(betScale k ^ 4)⁻¹) * (betScale k ^ 2 / 8) ≤
      (∫ l, betWeight l) *
        cubicBiasLaw.real {l | |l| ∈ Ioo (betScale k) (2 * betScale k)} := by
  have hL := betScale_pos k
  set L := betScale k
  have hS : MeasurableSet {l : ℝ | |l| ∈ Ioo L (2 * L)} :=
    measurableSet_Ioo.preimage continuous_abs.measurable
  rw [integral_betWeight_mul_measureReal hS]
  have hsub : Icc (5 / 4 * L) (7 / 4 * L) ⊆ {l | |l| ∈ Ioo L (2 * L)} := fun l hl ↦ by
    have h0 : 0 < l := by linarith [hl.1]
    rw [mem_ofPred_eq, abs_of_pos h0]
    exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
  refine le_trans ?_ (setIntegral_mono_set integrable_betWeight.integrableOn
    (ae_of_all _ betWeight_nonneg) (ae_of_all _ hsub))
  calc Real.exp (-(L ^ 4)⁻¹) * (L ^ 2 / 8)
      = ∫ _l in Icc (5 / 4 * L) (7 / 4 * L), Real.exp (-(L ^ 4)⁻¹) * (L / 4) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        ring
    _ ≤ _ := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          integrable_betWeight.integrableOn measurableSet_Icc fun l hl ↦ ?_
        have h0 : |l| = l := abs_of_pos (by linarith [hl.1])
        refine le_trans ?_ (le_betSizeWeight (r := L / 4) (fun h ↦ ?_) (fun y hy ↦ ?_)
          (expNegInvGlue.nonneg _))
        · rw [← expNegInvGlue.eq_exp_of_pos (by positivity), h0]
          have := expNegInvGlue.monotone (pow_le_pow_left₀ hL.le (by linarith [hl.1] : L ≤ l) 4)
          gcongr
        · exact (betSizes_subset (h ▸ mem_univ (0 : ℝ))).1.false
        · rw [h0, Metric.mem_ball, Real.dist_eq, abs_lt] at hy
          exact mem_iUnion.2 ⟨k, by linarith [hl.1], by linarith [hl.2]⟩

/-- The comparison of the masses and of the wealths of the groups of bets, for `L = y⁻¹` and
`n = y ^ 8`. -/
private lemma exp_add_exp_lt {y q : ℝ} (hy : 1000 ≤ y) (hq : 1000 * y⁻¹ ≤ q) :
    Real.exp (-(y ^ 8 * (y⁻¹ * q / 8))) * 2 +
        Real.exp (y ^ 8 * (2 * y⁻¹ ^ 4)) * Real.exp (-(y ^ 8 / 16)) <
      Real.exp (-(y ^ 8 * (5 * y⁻¹ ^ 2))) / 2 * (Real.exp (-y ^ 4) * (y⁻¹ ^ 2 / 8)) := by
  have hy0 : 0 < y := by linarith
  have h4 : 1000 * y ^ 4 ≤ y ^ 6 := by nlinarith [pow_pos hy0 4, pow_pos hy0 5]
  have h3 : 1000 * y ^ 3 ≤ y ^ 6 := by nlinarith [pow_pos hy0 3, pow_pos hy0 4, pow_pos hy0 5]
  have h8 : 1000 * 1000 * y ^ 6 ≤ y ^ 8 := by nlinarith [pow_pos hy0 6, pow_pos hy0 7]
  have h6 : 1000 ≤ y ^ 6 := hy.trans (le_self_pow₀ (by linarith) (by norm_num))
  -- the three exponents
  have e1 : Real.exp (-(y ^ 8 * (y⁻¹ * q / 8))) ≤ Real.exp (-(7 * y ^ 6)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    calc 7 * y ^ 6 ≤ y ^ 8 * (y⁻¹ * (1000 * y⁻¹) / 8) := by field_simp; norm_num
      _ ≤ y ^ 8 * (y⁻¹ * q / 8) := by gcongr
  have e2 : Real.exp (y ^ 8 * (2 * y⁻¹ ^ 4)) * Real.exp (-(y ^ 8 / 16)) ≤
      Real.exp (-(7 * y ^ 6)) := by
    rw [← Real.exp_add]
    gcongr
    have : y ^ 8 * (2 * y⁻¹ ^ 4) = 2 * y ^ 4 := by field_simp
    linarith
  have e3 : Real.exp (-(6 * y ^ 6)) ≤
      Real.exp (-(y ^ 8 * (5 * y⁻¹ ^ 2))) / 2 * (Real.exp (-y ^ 4) * (y⁻¹ ^ 2 / 8)) := by
    have h1 : Real.exp (-y ^ 3) ≤ y⁻¹ ^ 2 / 16 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      calc (y⁻¹ ^ 2 / 16)⁻¹ = 16 * y ^ 2 := by field_simp
        _ ≤ y ^ 3 := by nlinarith [pow_pos hy0 2]
        _ ≤ Real.exp (y ^ 3) := by linarith [Real.add_one_le_exp (y ^ 3)]
    calc Real.exp (-(6 * y ^ 6))
        ≤ Real.exp (-(y ^ 8 * (5 * y⁻¹ ^ 2))) * Real.exp (-y ^ 4) * Real.exp (-y ^ 3) := by
          rw [← Real.exp_add, ← Real.exp_add]
          gcongr
          have : y ^ 8 * (5 * y⁻¹ ^ 2) = 5 * y ^ 6 := by field_simp
          linarith
      _ ≤ Real.exp (-(y ^ 8 * (5 * y⁻¹ ^ 2))) * Real.exp (-y ^ 4) * (y⁻¹ ^ 2 / 16) := by gcongr
      _ = _ := by ring
  have e4 : 3 * Real.exp (-(7 * y ^ 6)) < Real.exp (-(6 * y ^ 6)) := by
    have h : Real.exp (-(6 * y ^ 6)) = Real.exp (y ^ 6) * Real.exp (-(7 * y ^ 6)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h]
    gcongr
    linarith [Real.add_one_le_exp (y ^ 6)]
  linarith

end Law

/-! ### The distance between the mixture estimates and the empirical mean -/

section Distance

/-- The sample sizes `2 ^ (8 * 2 ^ k)` at which the mixture estimates for the law
`ProbabilityTheory.cubicBiasLaw` are far from the empirical mean. -/
def cubicBiasSampleSize (k : ℕ) : ℕ := 2 ^ (8 * 2 ^ k)

/-- The formula that defines the sample sizes. -/
lemma cubicBiasSampleSize_def (k : ℕ) : cubicBiasSampleSize k = 2 ^ (8 * 2 ^ k) := (rfl)

lemma strictMono_cubicBiasSampleSize : StrictMono cubicBiasSampleSize := fun i j h ↦ by
  simp only [cubicBiasSampleSize_def]
  gcongr <;> exact one_lt_two

private lemma cast_cubicBiasSampleSize (k : ℕ) :
    (cubicBiasSampleSize k : ℝ) = (betScale k)⁻¹ ^ 8 := by
  simp [cubicBiasSampleSize_def, betScale, pow_mul']

private lemma cubicBiasSampleSize_rpow (k : ℕ) :
    (cubicBiasSampleSize k : ℝ) ^ (-(1 / 4) : ℝ) = betScale k ^ 2 := by
  have hL := betScale_pos k
  rw [cast_cubicBiasSampleSize, inv_pow, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hL.le,
    ← Real.rpow_natCast]
  norm_num

/-- The mixture estimates for the law of the cubic bias are above the empirical mean at a sample
size `n = cubicBiasSampleSize k` for which the scale `L k` is small with respect to the third
empirical central moment. -/
private lemma empiricalMean_add_lt_of_isMixtureEstimate_cubicBiasLaw {k : ℕ}
    (hx : ∀ i < cubicBiasSampleSize k, x i ∈ Icc 0 1)
    (hLq : 1000 * betScale k ≤ empiricalCentralMoment x 3 (cubicBiasSampleSize k))
    (ht : IsMixtureEstimate cubicBiasLaw x (cubicBiasSampleSize k) t) :
    empiricalMean x (cubicBiasSampleSize k) +
      betScale k ^ 2 * empiricalCentralMoment x 3 (cubicBiasSampleSize k) / 6 < t := by
  have hL := betScale_pos k
  have hN := cast_cubicBiasSampleSize k
  have hn : cubicBiasSampleSize k ≠ 0 := by rw [cubicBiasSampleSize_def]; positivity
  have hq1 := empiricalCentralMoment_three_le hn hx
  have hm := empiricalMean_mem_Icc hn hx
  have hL1 : betScale k ≤ 1 / 1000 := by linarith [hm.1]
  have hy : 1000 ≤ (betScale k)⁻¹ := by rw [le_inv_comm₀ (by norm_num) hL]; linarith
  refine empiricalMean_add_lt_of_isMixtureEstimate ae_mem_Icc_cubicBiasLaw hx hL hLq ?_ ?_ ?_ ht
  · -- the sample size is large
    rw [hN]
    calc (24 : ℝ) ≤ 1000 * (betScale k)⁻¹ ^ 4 := by
          linarith [one_le_pow₀ (n := 4) ((by norm_num : (1 : ℝ) ≤ 1000).trans hy)]
      _ = (betScale k)⁻¹ ^ 8 * betScale k ^ 3 * (1000 * betScale k) := by field_simp
      _ ≤ _ := by gcongr
  · -- the sizes of the bets
    filter_upwards [ae_abs_mem_betSizes] with l hl
    obtain ⟨j, hj⟩ := mem_iUnion.1 hl
    rcases lt_trichotomy j k with h | rfl | h
    · refine .inr (.inr ((antitone_betScale (Nat.succ_le_of_lt h)).trans ?_))
      rw [Nat.succ_eq_add_one, betScale_succ, ← sq_abs l]
      exact pow_le_pow_left₀ (betScale_pos j).le hj.1.le 2
    · exact .inl hj
    · refine .inr (.inl (hj.2.le.trans ?_))
      rw [← betScale_succ]
      exact mul_le_mul_of_nonneg_left (antitone_betScale (Nat.succ_le_of_lt h)) zero_le_two
  · -- the masses of the bets, multiplied by the integral of the weight
    refine lt_of_mul_lt_mul_left ?_ integral_betWeight_pos.le
    have hr : 2 * betScale k ^ 2 ≤ 1 := by nlinarith
    have h1 := le_integral_mul_measureReal_abs_mem_Ioo k
    have h2 := (integral_mul_measureReal_abs_le_le (by positivity) hr).trans
      (mul_le_of_le_one_left (expNegInvGlue.nonneg _) (by nlinarith))
    have h3 := exp_add_exp_lt hy (hLq.trans_eq' (by rw [inv_inv]))
    simp only [inv_inv] at h3
    rw [expNegInvGlue.eq_exp_of_pos (by positivity)] at h2
    have e1 : ((2 * betScale k ^ 2) ^ 4)⁻¹ = (betScale k)⁻¹ ^ 8 / 16 := by field_simp; norm_num
    have e2 : (betScale k ^ 4)⁻¹ = (betScale k)⁻¹ ^ 4 := (inv_pow _ _).symm
    rw [e1] at h2
    rw [e2] at h1
    rw [hN, probReal_univ, mul_one]
    refine lt_of_le_of_lt ?_ (h3.trans_le ((mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ Real.exp (-((betScale k)⁻¹ ^ 8 * (5 * betScale k ^ 2))) / 2)).trans_eq
        (mul_left_comm _ _ _)))
    rw [mul_add, mul_comm (∫ l, betWeight l), mul_left_comm (∫ l, betWeight l)]
    exact add_le_add (mul_le_mul_of_nonneg_left integral_betWeight_le_two (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)

/-- The distance is at least `m n ^ (-1 / 4) / 7` when the third empirical central moment tends to
`m > 0`. -/
private lemma eventually_le_sub_empiricalMean {t : ℕ → ℝ} {m : ℝ} (hx : ∀ i, x i ∈ Icc 0 1)
    (hm : 0 < m) (hxm : Tendsto (empiricalCentralMoment x 3) atTop (𝓝 m))
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate cubicBiasLaw x n (t n)) :
    ∀ᶠ k in atTop, m * (cubicBiasSampleSize k : ℝ) ^ (-(1 / 4) : ℝ) / 7 ≤
      t (cubicBiasSampleSize k) - empiricalMean x (cubicBiasSampleSize k) := by
  have hN := strictMono_cubicBiasSampleSize.tendsto_atTop
  filter_upwards [hN.eventually ht,
    hN.eventually (hxm.eventually_const_lt (by linarith : 6 / 7 * m < m)),
    tendsto_betScale.eventually_lt_const (by positivity : 0 < 6 / 7 * m / 1000)] with k h1 h2 h3
  have h4 := empiricalMean_add_lt_of_isMixtureEstimate_cubicBiasLaw (fun i _ ↦ hx i)
    (by linarith) h1
  rw [cubicBiasSampleSize_rpow]
  linarith [mul_le_mul_of_nonneg_left h2.le (sq_nonneg (betScale k))]

/-- **The mixture estimates are far from the empirical mean, along a sequence**
[EVR26, Note 65, proof of Theorem 3.3]. Let `x` be a sequence in `[0, 1]` whose third empirical
central moment tends to `m ≠ 0`, and let `t n` be a mixture estimate for the mixing law
`cubicBiasLaw`, for all large `n`. Then for all large `k`, the distance between `t n` and the
empirical mean is at least `|m| * n ^ (-1 / 4) / 7`, for `n = cubicBiasSampleSize k`. -/
theorem eventually_le_abs_sub_empiricalMean_of_isMixtureEstimate_cubicBiasLaw {t : ℕ → ℝ} {m : ℝ}
    (hx : ∀ i, x i ∈ Icc 0 1) (hm : m ≠ 0)
    (hxm : Tendsto (empiricalCentralMoment x 3) atTop (𝓝 m))
    (ht : ∀ᶠ n in atTop, IsMixtureEstimate cubicBiasLaw x n (t n)) :
    ∀ᶠ k in atTop, |m| * (cubicBiasSampleSize k : ℝ) ^ (-(1 / 4) : ℝ) / 7 ≤
      |t (cubicBiasSampleSize k) - empiricalMean x (cubicBiasSampleSize k)| := by
  rcases hm.lt_or_gt with hm | hm
  · -- the symmetry `x ↦ 1 - x`, `l ↦ -l`
    have hx1 : (fun i ↦ 1 - x i) = fun i ↦ 1 + -1 * x i := by
      ext i
      ring
    have hxm' : Tendsto (empiricalCentralMoment (fun i ↦ 1 - x i) 3) atTop (𝓝 (-m)) :=
      hxm.neg.congr fun n ↦ by
        rw [hx1, empiricalCentralMoment_affine]
        ring
    have ht' : ∀ᶠ n in atTop, IsMixtureEstimate cubicBiasLaw (fun i ↦ 1 - x i) n (1 - t n) :=
      ht.mono fun n hn ↦ by
        rw [← Measure.neg_eq_self cubicBiasLaw]
        exact isMixtureEstimate_neg_one_sub_iff.2 hn
    filter_upwards [eventually_le_sub_empiricalMean
      (fun i ↦ ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩) (neg_pos.2 hm) hxm' ht'] with k hk
    rw [hx1, empiricalMean_affine _ _ _ (by rw [cubicBiasSampleSize_def]; positivity)] at hk
    rw [abs_of_neg hm, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · filter_upwards [eventually_le_sub_empiricalMean hx hm hxm ht] with k hk
    rw [abs_of_pos hm]
    exact hk.trans (le_abs_self _)

/-- **A symmetric mixing law with a continuous density for which the mixture estimates are far from
the empirical mean** [EVR26, Note 65, Theorem 3.3]. Let `X i` be pairwise independent observations
with the same law, carried by `[0, 1]`, with a nonzero third central moment `m₃`. Almost surely, for
every sequence `t` of mixture estimates for the mixing law `cubicBiasLaw` and for all large `k`, the
distance between `t n` and the empirical mean is at least `|m₃| * n ^ (-1 / 4) / 7`, for
`n = cubicBiasSampleSize k`. -/
theorem ae_eventually_le_abs_sub_empiricalMean_of_isMixtureEstimate_cubicBiasLaw {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ᵐ ω ∂P, X 0 ω ∈ Icc 0 1) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hm : centralMoment (X 0) 3 P ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t : ℕ → ℝ, (∀ᶠ n in atTop, IsMixtureEstimate cubicBiasLaw (X · ω) n (t n)) →
      ∀ᶠ k in atTop,
        |centralMoment (X 0) 3 P| * (cubicBiasSampleSize k : ℝ) ^ (-(1 / 4) : ℝ) / 7 ≤
          |t (cubicBiasSampleSize k) - empiricalMean (X · ω) (cubicBiasSampleSize k)| := by
  have hX' : ∀ᵐ ω ∂P, ∀ i, X i ω ∈ Icc 0 1 := ae_all_iff.2 fun i ↦
    (hident i).symm.ae_snd (p := fun y ↦ y ∈ Icc 0 1) measurableSet_Icc hX
  filter_upwards [hX', ae_tendsto_empiricalCentralMoment (k := 3)
    (memLp_of_bounded hX (hident 0).aemeasurable_fst.aestronglyMeasurable 3) hindep hident]
    with ω h1 h2 t ht
  exact eventually_le_abs_sub_empiricalMean_of_isMixtureEstimate_cubicBiasLaw h1 hm h2 ht

end Distance

end ProbabilityTheory
