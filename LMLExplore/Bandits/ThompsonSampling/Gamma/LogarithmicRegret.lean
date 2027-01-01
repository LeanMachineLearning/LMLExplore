/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins
public import LMLExplore.Bandits.ThompsonSampling.Basic
public import LMLExplore.Probability.Distributions.ExponentialFamily.Gamma
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Analysis.SpecificLimits.Normed
import LMLExplore.Bandits.ThompsonSampling.Gamma.Basic
import LMLExplore.Bandits.ThompsonSampling.Jeffreys
import LMLExplore.EValues.LowerTailPValue
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import LMLExplore.Probability.Distributions.Gamma
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Logarithmic regret of Thompson sampling with the Jeffreys prior for gamma arms

The gamma laws of a known shape form a one-dimensional natural exponential family, on which
Thompson sampling with the Jeffreys prior does not have the asymptotically optimal regret stated in
[KKM13, Theorem 1] when the best arm is unique
(`Bandits/ThompsonSampling/Gamma/Optimality.lean`). This file proves that its regret is nevertheless
logarithmic: on every bandit whose arms have gamma laws of known shapes, `E[R_n] ≤ C (1 + log n)`
for every horizon `n`, with a constant `C` that depends on the bandit. In particular the algorithm
is consistent over these bandits.

By [LS, Theorem 36.2] with odds truncated at the horizon, the number of pulls of a suboptimal arm
`i` is controlled by `∑_{s < n} E[min (1 / G_{j s} - 1) n]`, where `G_{j s}` is the probability that
the mean sampled for a better arm `j`, after its first `s` rewards, exceeds a level `c` below the
mean of `j`. If the rewards of `j` have the gamma law of shape `κ` and rate `l`, their sum `S` has
the gamma law of shape `κ s` and rate `l`, and `G_{j s}` is the mass that the gamma law of shape
`κ s` and rate `κ / c > l` gives `(-∞, S]`. The expectation of `1 / G_{j 1}` is infinite, but the
truncated odds have expectation at most `C exp (-δ s) (1 + log n)`
(`ProbabilityTheory.exists_lintegral_min_inv_gammaMeasure_Iic_sub_one_le`). Summing over `s` gives
the logarithmic bound.

## Main statements

* `lintegral_streamMeasure_comp_expFamilyTSStackLaw_gammaMeasure_Ioi`: the law of the probability
  `G_{j s}` for a gamma arm `j`.
* `sum_lintegral_streamMeasure_comp_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le`: if
  `φ 0 = 0` and the expectation of `φ` at the odds is at most `C exp (-δ k)` for gamma laws of every
  shape `k ≥ κ`, then `∑_{s < n} E[φ (1 / G_{j s} - 1)] ≤ C (1 + 1 / (δ κ))` for every `n`.
* `exists_sum_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le`:
  for a gamma arm `j` and a level `c` below its mean,
  `∑_{s < n} E[min (1 / G_{j s} - 1) n] ≤ C (1 + log n)` for every `n`.
* `tendsto_sum_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_gammaMeasure_div_log`: for such
  an arm of mean `μ_j` and such a level, `(∑_{s < n} E[min (1 / G_{j s} - 1) n]) / log n` tends to
  `q / (1 - q)`, for `q = (c / μ_j) ^ κ`.
* `exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_rpow_le`: for
  such an arm and such a level, and an exponent `0 < p < 1`, `∑_{s < n} E[(1 / G_{j s} - 1) ^ p]` is
  bounded uniformly in `n`.
* `exists_sum_streamMeasure_inv_lt_expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi_le`: for a
  gamma arm `i`, a level `c` above its mean `μ_i` and `0 < β < d_i(μ_i, c)`,
  `∑_{s < n} P(G_{i s} > 1 / n) ≤ log n / β + C` for every `n`.
* `exists_sum_lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Ioi_rpow_le`: for such an
  arm and such a level, and an exponent `p > 0`, `∑_{s < n} E[G_{i s} ^ p]` is bounded uniformly in
  `n`.
* `ExpFamilyTS.exists_sum_lintegral_measure_pi_forall_le_le_gammaMeasure`: the expected number of
  rounds at which every sampled mean is at most `c` is bounded uniformly in the horizon, for a level
  `c > 0` below the means of two gamma arms.
* `ExpFamilyTS.sum_lintegral_measure_pi_forall_le_le_eventually_le_gammaMeasure`: for a level
  `c > 0` below the mean `μ_j` of one gamma arm `j`, this number is eventually at most `y log n`,
  for every `y > q / (1 - q)` with `q = (c / μ_j) ^ κ_j`.
* `ExpFamilyTS.exists_integral_pullCount_le_mul_one_add_log_gammaMeasure`: a gamma arm whose
  mean is smaller than that of another gamma arm is pulled at most `C (1 + log n)` times in
  expectation during the first `n` rounds.
* `exists_expFamilyTS_jeffreysPrior_regret_le_mul_one_add_log_gammaMeasure`: the expected regret on
  a bandit with gamma arms of known shapes is at most `C (1 + log n)`.
* `isConsistent_expFamilyTS_jeffreysPrior_gammaMeasure`: the algorithm is consistent over the
  bandits with gamma arms of known shapes.

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013 (arXiv 1307.3400), Theorem 1.
* [LS] T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Theorem 36.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Real
open scoped ENNReal Topology

namespace LMLExplore.Bandits

variable {κ r l c : ℝ}

/-- **The law of the probability that a gamma arm is given a large mean, in the reward-stack
model.** Let the rewards of the arm `j` have the gamma law of shape `κ` and rate `l`, and let `G_s`
be the probability that the perturbation of `j` after its first `s ≠ 0` rewards, in Thompson
sampling with the Jeffreys prior, exceeds the level `c > 0`. Then `G_s` has the law of `Q (Iic y)`,
for the gamma law `Q` of shape `κ s` and rate `κ / c` and an observation `y` with the gamma law of
shape `κ s` and rate `l`. -/
lemma lintegral_streamMeasure_comp_expFamilyTSStackLaw_gammaMeasure_Ioi {α : Type*}
    [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} (hκ : 0 < κ) (hr : 0 < r)
    (hl : 0 < l) (hν : ν j = gammaMeasure κ l) (hc : 0 < c) {s : ℕ} (hs : s ≠ 0)
    {φ : ℝ≥0∞ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ (expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
        (∑ k ∈ Finset.range s, x k j) (Set.Ioi (c : EReal))) ∂(streamMeasure ν) =
      ∫⁻ y, φ (gammaMeasure (κ * s) (κ / c) (Set.Iic y)) ∂(gammaMeasure (κ * s) l) := by
  have hm : Measurable fun y ↦ φ (gammaMeasure (κ * s) (κ / c) (Set.Iic y)) :=
    hφ.comp (measurable_measure_Iic _)
  rw [← (hasLaw_sum_streamMeasure_gammaMeasure hκ hl hν hs).lintegral_comp hm.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_sum_streamMeasure_gammaMeasure hκ hl hν hs] with x hx
  rw [expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi hκ hr hs hx hc]

/-- **Functions of the odds of a gamma arm in the reward-stack model.** Let the rewards of the arm
`j` have the gamma law of shape `κ` and rate `l`, and let `G_s` be the probability that the
perturbation of `j` after its first `s` rewards, in Thompson sampling with the Jeffreys prior,
exceeds the level `c > 0`. Let `φ` be measurable with `φ 0 = 0`. If for every shape `k ≥ κ`, the
expectation of `φ (Q (Iic y)⁻¹ - 1)`, for the gamma law `Q` of shape `k` and rate `κ / c` and `y`
with the gamma law of shape `k` and rate `l`, is at most `C exp (-δ k)`, then
`E[φ (G_s⁻¹ - 1)] ≤ C exp (-δ κ s)` for every `s`. -/
private lemma lintegral_streamMeasure_comp_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} (hκ : 0 < κ)
    (hr : 0 < r) (hl : 0 < l) (hν : ν j = gammaMeasure κ l) (hc : 0 < c) {φ : ℝ≥0∞ → ℝ≥0∞}
    (hφ : Measurable φ) (hφ0 : φ 0 = 0) {δ C : ℝ}
    (h : ∀ k ≥ κ, ∫⁻ y, φ ((gammaMeasure k (κ / c) (Set.Iic y))⁻¹ - 1) ∂(gammaMeasure k l) ≤
      ENNReal.ofReal (C * exp (-(δ * k)))) (s : ℕ) :
    ∫⁻ x, φ ((expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
        (∑ k ∈ Finset.range s, x k j) (Set.Ioi (c : EReal)))⁻¹ - 1) ∂(streamMeasure ν) ≤
      ENNReal.ofReal (C * exp (-(δ * κ * s))) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [expFamilyTSStackLaw_zero, hφ0]
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hs)
  rw [lintegral_streamMeasure_comp_expFamilyTSStackLaw_gammaMeasure_Ioi hκ hr hl hν hc hs
    (φ := fun y ↦ φ (y⁻¹ - 1)) (by fun_prop)]
  simpa only [mul_assoc] using h (κ * s) (le_mul_of_one_le_right hκ.le hs1)

/-- **Sums of functions of the odds of a gamma arm in the reward-stack model.** Let the rewards of
the arm `j` have the gamma law of shape `κ` and rate `l`, and let `G_s` be the probability that the
perturbation of `j` after its first `s` rewards, in Thompson sampling with the Jeffreys prior,
exceeds the level `c > 0`. Let `φ` be measurable with `φ 0 = 0`. If for every shape `k ≥ κ`, the
expectation of `φ (Q (Iic y)⁻¹ - 1)`, for the gamma law `Q` of shape `k` and rate `κ / c` and `y`
with the gamma law of shape `k` and rate `l`, is at most `C exp (-δ k)`, then
`∑_{s < n} E[φ (G_s⁻¹ - 1)] ≤ C (1 + 1 / (δ κ))` for every `n`. -/
theorem sum_lintegral_streamMeasure_comp_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} (hκ : 0 < κ)
    (hr : 0 < r) (hl : 0 < l) (hν : ν j = gammaMeasure κ l) (hc : 0 < c) {φ : ℝ≥0∞ → ℝ≥0∞}
    (hφ : Measurable φ) (hφ0 : φ 0 = 0) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∀ k ≥ κ, ∫⁻ y, φ ((gammaMeasure k (κ / c) (Set.Iic y))⁻¹ - 1) ∂(gammaMeasure k l) ≤
      ENNReal.ofReal (C * exp (-(δ * k)))) (n : ℕ) :
    ∑ s ∈ Finset.range n, ∫⁻ x,
        φ ((expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
          (∑ k ∈ Finset.range s, x k j) (Set.Ioi (c : EReal)))⁻¹ - 1) ∂(streamMeasure ν) ≤
      ENNReal.ofReal (C * (1 + (δ * κ)⁻¹)) := by
  refine (Finset.sum_le_sum fun s _ ↦
    lintegral_streamMeasure_comp_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le hκ hr hl hν hc
      hφ hφ0 h s).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by positivity, ← Finset.mul_sum]
  gcongr
  exact sum_range_exp_neg_mul_le_one_add (mul_pos hδ hκ) n

/-- **Under-sampling of a gamma arm by Thompson sampling with the Jeffreys prior, in the
reward-stack model.** Let the rewards of the arm `j` have the gamma law of shape `κ` and rate `l`,
and let `0 < c < κ / l` be a level below its mean. In the reward-stack model `streamMeasure ν`,
write `G_s` for the probability that the perturbation of `j` after its first `s` rewards exceeds
`c`. Then there is a constant `C ≥ 0` such that `∑_{s < n} E[min (G_s⁻¹ - 1) n] ≤ C (1 + log n)`
for every `n`. -/
theorem exists_sum_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} (hκ : 0 < κ)
    (hr : 0 < r) (hl : 0 < l) (hν : ν j = gammaMeasure κ l) (hc : 0 < c) (hcl : c < κ / l) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ x,
        min ((expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
          (∑ k ∈ Finset.range s, x k j) (Set.Ioi (c : EReal)))⁻¹ - 1) n ∂(streamMeasure ν) ≤
      ENNReal.ofReal (C * (1 + log n)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ :=
    exists_lintegral_min_inv_gammaMeasure_Iic_sub_one_le hκ hl ((lt_div_comm₀ hc hl).1 hcl)
  refine ⟨C * (1 + (δ * κ)⁻¹), by positivity, fun n ↦ ?_⟩
  have hL : 0 ≤ log n := log_natCast_nonneg n
  refine (sum_lintegral_streamMeasure_comp_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le
    hκ hr hl hν hc (φ := fun y ↦ min y n) (measurable_id.min measurable_const) (by simp) hδ
    (C := C * (1 + log n)) (by positivity) (fun k hk ↦ (h k hk n).trans_eq ?_) n).trans_eq ?_
  · rw [mul_right_comm]
  · rw [mul_right_comm]

/-- In the setting of
`exists_sum_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le`, the
ratios `E[min (G_s⁻¹ - 1) n] / log n` are dominated by a geometric sequence in `s`, uniformly in the
`n` with `log n ≥ 1`. -/
private lemma exists_toReal_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_div_log_le
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} (hκ : 0 < κ)
    (hr : 0 < r) (hl : 0 < l) (hν : ν j = gammaMeasure κ l) (hc : 0 < c) (hcl : c < κ / l) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ log n → ∀ s : ℕ, (∫⁻ x,
        min ((expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
          (∑ k ∈ Finset.range s, x k j) (Set.Ioi (c : EReal)))⁻¹ - 1) n ∂(streamMeasure ν)).toReal /
            log n ≤ C * exp (-(δ * s)) := by
  obtain ⟨δ, hδ, C, hC, h⟩ :=
    exists_lintegral_min_inv_gammaMeasure_Iic_sub_one_le hκ hl ((lt_div_comm₀ hc hl).1 hcl)
  refine ⟨δ * κ, mul_pos hδ hκ, 2 * C, by positivity, fun n hn s ↦ ?_⟩
  have hle := lintegral_streamMeasure_comp_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le
    hκ hr hl hν hc (φ := fun y ↦ min y n) (measurable_id.min measurable_const) (by simp)
    (C := C * (1 + log n)) (fun k hk ↦ (h k hk n).trans_eq (by rw [mul_right_comm])) s
  rw [div_le_iff₀ (one_pos.trans_le hn)]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans ?_
  have : 0 ≤ C * exp (-(δ * κ * s)) := by positivity
  nlinarith

/-- **The logarithmic rate of the under-sampling of a gamma arm by Thompson sampling with the
Jeffreys prior, in the reward-stack model.** Let the rewards of the arm `j` have the gamma law of
shape `κ` and rate `l`, and let `0 < c < κ / l` be a level below its mean. In the reward-stack model
`streamMeasure ν`, write `G_s` for the probability that the perturbation of `j` after its first `s`
rewards exceeds `c`, and let `q = (c / (κ / l)) ^ κ`. Then
`(∑_{s < n} E[min (G_s⁻¹ - 1) n]) / log n → q / (1 - q)`. -/
theorem tendsto_sum_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_gammaMeasure_div_log
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} (hκ : 0 < κ)
    (hr : 0 < r) (hl : 0 < l) (hν : ν j = gammaMeasure κ l) (hc : 0 < c) (hcl : c < κ / l) :
    Tendsto (fun n : ℕ ↦ (∑ s ∈ Finset.range n, ∫⁻ x,
        min ((expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
          (∑ k ∈ Finset.range s, x k j) (Set.Ioi (c : EReal)))⁻¹ - 1) n ∂(streamMeasure ν)).toReal /
            log n) atTop
      (𝓝 ((c / (κ / l)) ^ κ / (1 - (c / (κ / l)) ^ κ))) := by
  have hlc : l < κ / c := (lt_div_comm₀ hc hl).1 hcl
  set q := (c / (κ / l)) ^ κ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := rpow_lt_one (by positivity) ((div_lt_one (div_pos hκ hl)).2 hcl) hκ
  set E : ℕ → ℕ → ℝ≥0∞ := fun s n ↦ ∫⁻ x,
    min ((expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
      (∑ k ∈ Finset.range s, x k j) (Set.Ioi (c : EReal)))⁻¹ - 1) n ∂(streamMeasure ν)
  have hE0 (n : ℕ) : E 0 n = 0 := by simp [E, expFamilyTSStackLaw_zero]
  have hE {s : ℕ} (hs : s ≠ 0) (n : ℕ) : E s n =
      ∫⁻ y, min ((gammaMeasure (κ * s) (κ / c) (Set.Iic y))⁻¹ - 1) n ∂(gammaMeasure (κ * s) l) :=
    lintegral_streamMeasure_comp_expFamilyTSStackLaw_gammaMeasure_Ioi hκ hr hl hν hc hs
      (φ := fun y ↦ min (y⁻¹ - 1) n) (by fun_prop)
  -- Step 1: the limit of the term of each sample size
  have hterm (s : ℕ) : Tendsto (fun n : ℕ ↦ if s < n then (E s n).toReal / log n else 0) atTop
      (𝓝 (if s = 0 then 0 else q ^ s)) := by
    refine Tendsto.congr' ((eventually_gt_atTop s).mono fun n hn ↦ (ite_eq_left hn).symm) ?_
    split_ifs with hs
    · simp [hs, hE0]
    have hκs : 0 < κ * s := mul_pos hκ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hs))
    simp only [hE hs]
    convert tendsto_lintegral_min_inv_gammaMeasure_Iic_sub_one_div_log hκs hl hlc.le using 2
    rw [← rpow_mul_natCast (by positivity)]
    congr 1
    field_simp
  -- Step 2: the domination of the terms, uniform in `n`
  obtain ⟨δ, hδ, C, hC, h⟩ :=
    exists_toReal_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_div_log_le hκ hr hl hν hc hcl
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ,
      ‖if s < n then (E s n).toReal / log n else 0‖ ≤ C * exp (-(δ * s)) := by
    filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n (hn : 1 ≤ log n) s
    split_ifs
    · rw [norm_of_nonneg (by positivity)]
      exact h n hn s
    · rw [norm_zero]
      positivity
  have hsum : Summable fun s : ℕ ↦ C * exp (-(δ * s)) := by
    refine Summable.mul_left _ ?_
    simpa using summable_exp_neg_mul_rpow hδ one_pos
  -- Step 3: Tannery's theorem, and the sum of the geometric series
  have hgeom : HasSum (fun s : ℕ ↦ if s = 0 then 0 else q ^ s) (q / (1 - q)) :=
    (hasSum_nat_add_iff' 1).1 (by simpa using hasSum_pow_succ_of_lt_one hq0 hq1)
  rw [← hgeom.tsum_eq]
  refine (tendsto_tsum_of_dominated_convergence hsum hterm hbound).congr fun n ↦ ?_
  rw [tsum_eq_sum (s := Finset.range n) fun s hs ↦ ite_eq_right (by simpa using hs),
    ENNReal.toReal_sum, Finset.sum_div]
  · exact Finset.sum_congr rfl fun s hs ↦ ite_eq_left (Finset.mem_range.1 hs)
  · exact fun s _ ↦
      (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _ ⟨n, fun _ ↦ min_le_right ..⟩).ne

/-- **Powers of the odds of a gamma arm in the reward-stack model.** Let the rewards of the arm `j`
have the gamma law of shape `κ` and rate `l`, and let `0 < c < κ / l` be a level below its mean. In
the reward-stack model `streamMeasure ν`, write `G_s` for the probability that the perturbation of
`j` after its first `s` rewards, in Thompson sampling with the Jeffreys prior, exceeds `c`. Then for
every exponent `0 < p < 1`, there is a constant `C ≥ 0` such that
`∑_{s < n} E[(G_s⁻¹ - 1) ^ p] ≤ C` for every `n`. -/
theorem exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_rpow_le
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {j : α} {κ r l c p : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hl : 0 < l) (hν : ν j = gammaMeasure κ l) (hc : 0 < c)
    (hcl : c < κ / l) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ x,
        ((expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
          (∑ m ∈ Finset.range s, x m j) (Set.Ioi (c : EReal)))⁻¹ - 1) ^ p ∂(streamMeasure ν) ≤
      ENNReal.ofReal C := by
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_lintegral_inv_gammaMeasure_Iic_sub_one_rpow_le hκ hl
    ((lt_div_comm₀ hc hl).1 hcl) hp0 hp1
  exact ⟨C * (1 + (δ * κ)⁻¹), by positivity,
    sum_lintegral_streamMeasure_comp_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le
      hκ hr hl hν hc (φ := fun y ↦ y ^ p) (measurable_id.pow_const p) (ENNReal.zero_rpow_of_pos hp0)
      hδ hC h⟩

/-- **Over-sampling of a gamma arm by Thompson sampling with the Jeffreys prior, in the reward-stack
model.** Let the rewards of the arm `i` have the gamma law of shape `κ` and rate `l`, and let `c` be
a level above its mean `κ / l`. In the reward-stack model `streamMeasure ν`, write `G_s` for the
probability that the perturbation of `i` after its first `s` rewards exceeds `c`. Then for every
`0 < β < d(κ / l, c)`, there is a constant `C` such that for every `n`, the expected number of
sample sizes `s < n` with `G_s > 1 / n` is at most `log n / β + C`. -/
theorem exists_sum_streamMeasure_inv_lt_expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi_le
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {i : α} (hκ : 0 < κ)
    (hr : 0 < r) (hl : 0 < l) (hν : ν i = gammaMeasure κ l) (hlc : κ / l < c) {β : ℝ} (hβ : 0 < β)
    (hβd : β < (gammaMeasure κ r).expFamilyDiv id (κ / l) c) :
    ∃ C : ℝ, ∀ n : ℕ, ∑ s ∈ Finset.range n, streamMeasure ν {x | (n : ℝ≥0∞)⁻¹ <
        expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
          (∑ k ∈ Finset.range s, x k i) (Set.Ioi (c : EReal))} ≤
      ENNReal.ofReal (log n / β + C) := by
  have hμ : 0 < κ / l := div_pos hκ hl
  have hmeans := expFamilyMeans_gammaMeasure hκ hr
  refine exists_sum_streamMeasure_inv_lt_expFamilyTSStackLaw_jeffreysPrior_Ioi_le (μ := κ / l) ?_
    (not_ae_eq_const_gammaMeasure hκ hr) (by rwa [hmeans]) (by rw [hmeans]; exact hμ.trans hlc) hlc
    ⟨1, 1, (isProbabilityMeasure_expFamilyPosterior_gammaMeasure_jeffreysPrior hκ hr one_ne_zero
      one_pos).ne_zero⟩ hβ hβd
  -- the law of `i` is the member of mean `κ / l`
  rw [expFamily_natParam_gammaMeasure hκ hr hμ, div_div_cancel₀ hκ.ne', ← hν]
  exact (IdentDistrib.refl aemeasurable_id).mgfDominatedOn

/-- **Powers of the probabilities that a gamma arm is given a large mean, in the reward-stack
model.** Let the rewards of the arm `i` have the gamma law of shape `κ` and rate `l`, and let `c` be
a level above its mean `κ / l`. In the reward-stack model `streamMeasure ν`, write `G_s` for the
probability that the perturbation of `i` after its first `s` rewards, in Thompson sampling with the
Jeffreys prior, exceeds `c`. Then for every exponent `p > 0`, there is a constant `C ≥ 0` such that
`∑_{s < n} E[G_s ^ p] ≤ C` for every `n`. -/
theorem exists_sum_lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Ioi_rpow_le
    {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {i : α} {κ r l c p : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hl : 0 < l) (hν : ν i = gammaMeasure κ l) (hlc : κ / l < c)
    (hp : 0 < p) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ s ∈ Finset.range n, ∫⁻ x,
        expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
          (∑ m ∈ Finset.range s, x m i) (Set.Ioi (c : EReal)) ^ p ∂(streamMeasure ν) ≤
      ENNReal.ofReal C := by
  have hc : 0 < c := (div_pos hκ hl).trans hlc
  have hκc : 0 < κ / c := div_pos hκ hc
  have hcl : κ / c < l := (div_lt_comm₀ hl hc).1 hlc
  -- the ratio `q` of the geometric series that bounds the sum
  set a := 4 * (κ / c) * l / (κ / c + l) ^ 2
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.2 hcl)]
  set p' := min p 1
  have hp' : 0 < p' := lt_min hp one_pos
  set q := a ^ (κ * p')
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := rpow_lt_one ha0 ha1 (by positivity)
  have hterm (s : ℕ) : ∫⁻ x,
      expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
        (∑ m ∈ Finset.range s, x m i) (Set.Ioi (c : EReal)) ^ p ∂(streamMeasure ν) ≤
      ENNReal.ofReal (q ^ s) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [expFamilyTSStackLaw_zero]
    have hκs : 0 < κ * s := mul_pos hκ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hs))
    have := isProbabilityMeasure_gammaMeasure hκs hl
    rw [lintegral_streamMeasure_comp_expFamilyTSStackLaw_gammaMeasure_Ioi hκ hr hl hν hc hs
      (φ := fun y ↦ y ^ p) (by fun_prop)]
    have := isProbabilityMeasure_gammaMeasure hκs hκc
    calc _ ≤ ∫⁻ y, gammaMeasure (κ * s) (κ / c) (Set.Iic y) ^ p' ∂gammaMeasure (κ * s) l :=
          lintegral_mono fun y ↦
            ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one (min_le_left p 1)
      _ ≤ (∫⁻ y, gammaMeasure (κ * s) (κ / c) (Set.Iic y) ∂gammaMeasure (κ * s) l) ^ p' := by
          simpa using lintegral_rpow_le_rpow_lintegral_mul (μ := gammaMeasure (κ * s) l)
            (fun y ↦ gammaMeasure (κ * s) (κ / c) (Set.Iic y)) hp'.le (min_le_right p 1)
      _ ≤ ENNReal.ofReal (a ^ (κ * s)) ^ p' := by
          gcongr
          exact lintegral_gammaMeasure_Iic_gammaMeasure_le hκs hκc hcl.le
      _ = ENNReal.ofReal (q ^ s) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp'.le, ← rpow_mul ha0,
            ← rpow_mul_natCast ha0, mul_right_comm]
  refine ⟨(1 - q)⁻¹, inv_nonneg.2 (sub_pos.2 hq1).le, fun n ↦ ?_⟩
  refine (Finset.sum_le_sum fun s _ ↦ hterm s).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ pow_nonneg hq0 s, ← tsum_geometric_of_lt_one hq0 hq1]
  exact ENNReal.ofReal_le_ofReal
    ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun s _ ↦ pow_nonneg hq0 s)

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {κ r l : α → ℝ}

/-- **The rounds at which every sampled mean of the gamma arms is small.** In a run of Thompson
sampling with the Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the
stochastic bandit `Environment.bandit ν`, let the arms `i ≠ j` have the gamma laws of shapes `κ i`,
`κ j` and rates `l i`, `l j`, and let `c > 0` be a level below both means. The expected number of
rounds `t < n` at which no perturbation exceeds `c` is bounded uniformly in `n`. -/
theorem ExpFamilyTS.exists_sum_lintegral_measure_pi_forall_le_le_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j : α} (hij : i ≠ j) (hκ : ∀ a ∈ ({i, j} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j} : Finset α), 0 < r a) (hl : ∀ a ∈ ({i, j} : Finset α), 0 < l a)
    (hν : ∀ a ∈ ({i, j} : Finset α), ν a = gammaMeasure (κ a) (l a)) {c : ℝ} (hc : 0 < c)
    (hcl : ∀ a ∈ ({i, j} : Finset α), c < κ a / l a) :
    ∃ C ≥ 0, ∀ n : ℕ, ∑ t ∈ Finset.range n, ∫⁻ ω, Measure.pi (expFamilyTSLaw
      (fun a ↦ gammaMeasure (κ a) (r a)) (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t
        (history O A R t ω)) {θ | ∀ a, θ a ≤ (c : EReal)} ∂P ≤ ENNReal.ofReal C := by
  have hsum (a : α) (ha : a ∈ ({i, j} : Finset α)) :=
    exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_rpow_le
      (p := 2⁻¹) (hκ a ha) (hr a ha) (hl a ha) (hν a ha) hc (hcl a ha) (by norm_num) (by norm_num)
  obtain ⟨Ci, hCi, hi⟩ := hsum i (by simp)
  obtain ⟨Cj, hCj, hj⟩ := hsum j (by simp)
  refine ⟨2 * (Ci * Cj), by positivity, fun n ↦ ?_⟩
  rw [expFamilyTS_def] at h
  refine (PerturbedLeader.sum_lintegral_measure_pi_forall_le_le_mul h
    (fun a ↦ expFamilyTSStackLaw (gammaMeasure (κ a) (r a))
      ((gammaMeasure (κ a) (r a)).jeffreysPrior id))
    (fun a ↦ measurable_expFamilyTSStackLaw _ _) (fun t x a ↦ expFamilyTSLaw_def _ _ t x.1 a) hij
    c n).trans ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hCi, ENNReal.ofReal_ofNat]
  gcongr
  · exact hi n
  · exact hj n

/-- **The rounds at which every sampled mean is small, for one gamma arm of large mean.** In a run
of Thompson sampling with the Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against
the stochastic bandit `Environment.bandit ν`, let the arm `j` have the gamma law of shape `κ j > 0`
and rate `l j > 0`, with `r j > 0`, and let `0 < c < κ j / l j` be a level below its mean. Let
`q = (c / (κ j / l j)) ^ κ j`. Then for every `y > q / (1 - q)`, for every large `n`, the expected
number of rounds `t < n` at which no perturbation exceeds `c` is at most `y log n`. The laws of the
other arms are arbitrary. -/
theorem ExpFamilyTS.sum_lintegral_measure_pi_forall_le_le_eventually_le_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {j : α} (hκ : 0 < κ j) (hr : 0 < r j) (hl : 0 < l j) (hν : ν j = gammaMeasure (κ j) (l j))
    {c : ℝ} (hc : 0 < c) (hcl : c < κ j / l j) {y : ℝ}
    (hy : (c / (κ j / l j)) ^ κ j / (1 - (c / (κ j / l j)) ^ κ j) < y) :
    ∀ᶠ n : ℕ in atTop, ∑ t ∈ Finset.range n, ∫⁻ ω, Measure.pi (expFamilyTSLaw
      (fun a ↦ gammaMeasure (κ a) (r a)) (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t
        (history O A R t ω)) {θ | ∀ a, θ a ≤ (c : EReal)} ∂P ≤ ENNReal.ofReal (y * log n) := by
  rw [expFamilyTS_def] at h
  have hlim := tendsto_sum_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_gammaMeasure_div_log
    hκ hr hl hν hc hcl
  filter_upwards [hlim.eventually_lt_const hy, eventually_gt_atTop 1] with n hn hn1
  refine (PerturbedLeader.sum_lintegral_measure_pi_forall_le_le h
    (fun a ↦ expFamilyTSStackLaw (gammaMeasure (κ a) (r a))
      ((gammaMeasure (κ a) (r a)).jeffreysPrior id))
    (fun a ↦ measurable_expFamilyTSStackLaw _ _) (fun t x a ↦ expFamilyTSLaw_def _ _ t x.1 a) j
    c n).trans ?_
  have hle := ((div_lt_iff₀ (log_pos (by exact_mod_cast hn1))).1 hn).le
  exact (ENNReal.le_ofReal_iff_toReal_le (ENNReal.sum_ne_top.2 fun s _ ↦
    (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal _ ⟨n, fun _ ↦ min_le_right ..⟩).ne)
    (ENNReal.toReal_nonneg.trans hle)).2 hle

/-- **Logarithmic number of pulls of a suboptimal gamma arm.** In a run of Thompson sampling with
the Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the stochastic bandit
`Environment.bandit ν`, let `i` and `j` be arms with positive shapes `κ i`, `κ j` and positive
parameters `r i`, `r j`, whose laws are the gamma laws of shapes `κ i`, `κ j` and of positive rates,
with a smaller mean for `i`. Then there is a constant `C ≥ 0` such that
`E[T_i(n)] ≤ C (1 + log n)` for every horizon `n`. The laws of the other arms are arbitrary. -/
theorem ExpFamilyTS.exists_integral_pullCount_le_mul_one_add_log_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j : α} (hκi : 0 < κ i) (hκj : 0 < κ j) (hri : 0 < r i) (hrj : 0 < r j) {li lj : ℝ}
    (hli : 0 < li) (hlj : 0 < lj) (hνi : ν i = gammaMeasure (κ i) li)
    (hνj : ν j = gammaMeasure (κ j) lj) (hij : (ν i)[id] < (ν j)[id]) :
    ∃ C ≥ 0, ∀ n : ℕ, P[fun ω ↦ (pullCount A i n ω : ℝ)] ≤ C * (1 + log n) := by
  -- a level `c` between the two means, and a rate `β` below the divergence from `μ_i` to `c`
  have hμi : 0 < κ i / li := div_pos hκi hli
  rw [hνi, hνj, integral_id_gammaMeasure_eq_div hκi hli,
    integral_id_gammaMeasure_eq_div hκj hlj] at hij
  obtain ⟨c, hic, hcj⟩ := exists_between hij
  have hc : 0 < c := hμi.trans hic
  have hmeans := expFamilyMeans_gammaMeasure hκi hri
  obtain ⟨β, hβ, hβd⟩ := exists_between (Measure.expFamilyDiv_pos (ρ := gammaMeasure (κ i) (r i))
    (T := id) (by rwa [hmeans]) (by rwa [hmeans]) hic.ne)
  obtain ⟨C₁, hC₁⟩ :=
    exists_sum_streamMeasure_inv_lt_expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi_le hκi hri
      hli hνi hic hβ hβd
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_sum_lintegral_streamMeasure_min_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_le hκj
      hrj hlj hνj hc hcj
  refine ⟨1 + C₂ + (β⁻¹ + |C₁|), by positivity, fun n ↦ ?_⟩
  have hL : 0 ≤ log n := log_natCast_nonneg n
  have hle : log n / β + C₁ ≤ (β⁻¹ + |C₁|) * (1 + log n) := by
    have := mul_nonneg (abs_nonneg C₁) hL
    have := inv_pos.2 hβ
    rw [div_eq_inv_mul]
    linarith [le_abs_self C₁]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← lintegral_pullCount_eq_ofReal_integral h.measurable_action]
  calc ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal (C₂ * (1 + log n)) +
          ENNReal.ofReal ((β⁻¹ + |C₁|) * (1 + log n)) := by
        rw [ENNReal.ofReal_one]
        refine (ExpFamilyTS.lintegral_pullCount_le h i j c n).trans ?_
        gcongr
        · exact h₂ n
        · exact (hC₁ n).trans (ENNReal.ofReal_le_ofReal hle)
    _ ≤ ENNReal.ofReal ((1 + C₂ + (β⁻¹ + |C₁|)) * (1 + log n)) := by
        rw [← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith

/-- **Logarithmic regret of Thompson sampling with the Jeffreys prior for gamma arms.** In a run of
Thompson sampling with the Jeffreys priors of the gamma families of shapes `κ a > 0`, generated by
any members `gammaMeasure (κ a) (r a)`, against a stochastic bandit whose arms have the gamma laws
of shapes `κ a` and rates `l a > 0`, there is a constant `C ≥ 0` such that the expected regret at
every horizon `n` is at most `C (1 + log n)`. -/
theorem exists_expFamilyTS_jeffreysPrior_regret_le_mul_one_add_log_gammaMeasure
    (hκ : ∀ a, 0 < κ a) (hr : ∀ a, 0 < r a) (hl : ∀ a, 0 < l a)
    (hν : ∀ a, ν a = gammaMeasure (κ a) (l a))
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P) :
    ∃ C ≥ 0, ∀ n : ℕ, P[regret ν A n] ≤ C * (1 + log n) := by
  have harm (a : α) : ∃ C ≥ 0, ∀ n : ℕ,
      gap ν a * P[fun ω ↦ (pullCount A a n ω : ℝ)] ≤ C * (1 + log n) := by
    rcases gap_nonneg.eq_or_lt' (a := gap ν a) with h0 | h0
    · exact ⟨0, le_rfl, fun n ↦ by simp [h0]⟩
    obtain ⟨C, hC, hCn⟩ := ExpFamilyTS.exists_integral_pullCount_le_mul_one_add_log_gammaMeasure
      h (hκ a) (hκ _) (hr a) (hr _) (hl a) (hl (bestArm ν)) (hν a) (hν _)
      (by linarith [gap_eq_bestArm_sub (ν := ν) (a := a)])
    refine ⟨gap ν a * C, by positivity, fun n ↦ ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCn n) h0.le
  choose C hC hCn using harm
  refine ⟨∑ a, C a, Finset.sum_nonneg fun a _ ↦ hC a, fun n ↦ ?_⟩
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount h.measurable_action, Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ ↦ hCn a n

/-- **Consistency of Thompson sampling with the Jeffreys prior for gamma arms**: the algorithm for
the gamma families of shapes `κ a > 0`, generated by any members `gammaMeasure (κ a) (r a)`, is
consistent over the bandits whose arms `a` have laws in these families. -/
theorem isConsistent_expFamilyTS_jeffreysPrior_gammaMeasure (hκ : ∀ a, 0 < κ a)
    (hr : ∀ a, 0 < r a) :
    IsConsistent (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
        fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id)
      {ν : Kernel α ℝ | ∀ a, ν a ∈ (gammaMeasure (κ a) (r a)).expFamily id ''
        interior (integrableExpSet id (gammaMeasure (κ a) (r a)))} := by
  refine isConsistent_of_eventually_le_mul_log fun ν hν _ ↦ ?_
  have hrate (a : α) : ∃ l > 0, gammaMeasure (κ a) l = ν a := by
    simpa only [image_expFamily_gammaMeasure (hκ a) (hr a), Set.mem_image, Set.mem_Ioi] using hν a
  choose l hl hνl using hrate
  obtain ⟨C, hC, hCn⟩ := exists_expFamilyTS_jeffreysPrior_regret_le_mul_one_add_log_gammaMeasure
    hκ hr hl (fun a ↦ (hνl a).symm) (IT.isAlgEnvSeq_trajMeasure _ (Environment.bandit ν))
  refine ⟨2 * C, ?_⟩
  -- `1 + log n ≤ 2 log n` as soon as `log n ≥ 1`
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n (hn : 1 ≤ log n)
  refine (hCn n).trans ?_
  rw [mul_comm 2 C, mul_assoc]
  gcongr
  linarith

end LMLExplore.Bandits
