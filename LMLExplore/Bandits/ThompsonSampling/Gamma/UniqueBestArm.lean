/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.LaiRobbins
public import LMLExplore.Bandits.ThompsonSampling.Basic
public import LMLExplore.Probability.Distributions.ExponentialFamily.Gamma
import LMLExplore.Analysis.Asymptotics.Lemmas
import LMLExplore.Bandits.Starvation
import LMLExplore.Bandits.ThompsonSampling.Gamma.Basic
import LMLExplore.Bandits.ThompsonSampling.Gamma.LogarithmicRegret
import LMLExplore.Bandits.ThompsonSampling.Gamma.PullCount
import LMLExplore.EValues.LowerTailPValue
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Probability.Distributions.Gamma

/-!
# Regret of Thompson sampling with the Jeffreys prior for gamma arms with a unique best arm

[KKM13, Theorem 1] states that Thompson sampling with the Jeffreys prior satisfies
`E[R_n] / log n → L`, for the Lai–Robbins constant `L = ∑_{i : Δ_i > 0} Δ_i / d_i(μ_i, μ*)`, on the
bandits whose arms belong to a one-dimensional canonical exponential family. For gamma arms of known
shapes `κ_i` with a unique best arm `b`, this file proves that the limit is instead
`L + Δ_a q / (1 - q)`, with `q = (μ_a / μ_b) ^ κ_b`, for a second best arm `a`. The added term is
positive, so that the statement of [KKM13] does not hold for these bandits.

The added term is the cost of the starvation of `b`. After `k` rewards of `b` of sum `S`, let `G` be
the probability that the mean sampled for `b` exceeds a level `c < μ_a`. Since the sampled means of
all the arms other than `b` are rarely below `c`, `b` is played with probability about `G` at every
round, and waits about `1 / G` rounds for its next pull. The law of `G` has a density close to
`(c / μ_b) ^ (κ_b k)` near `0`: hence the expected number of rounds before `n` that `b` spends at
`k` pulls is of order `(c / μ_b) ^ (κ_b k) log n`. Letting `c` tend to `μ_a` and summing over
`k ≥ 1` gives the geometric series `∑_k q ^ k = q / (1 - q)`, and each of these rounds, up to `k` of
them, costs at least the gap `Δ_a`.

Conversely, for a level `z` slightly above `μ_a`, the rounds at which every sampled mean is at most
`z` number at most about `log n` times the same series at `z`. The arms worse than `a` are played a
bounded number of times only with a sampled mean below a level smaller than `μ_a`, so that these
rounds cost `Δ_a` each, up to a bounded number of them. The other rounds cost at most `L log n`, up
to lower order terms (`Bandits/ThompsonSampling/Gamma/PullCount.lean`).

## Main statements

* `lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Iic_le`: in the reward-stack model, the
  mean sampled for a gamma arm of shape `κ` and rate `l` after `s ≥ 1` rewards is at most a level
  `0 < z ≤ κ / l` with probability at most `((4 l z / κ) ^ κ) ^ s`, and
  `eventually_sum_mul_lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Iic_le`: the sums
  over `s` of these probabilities, with weights `k + m s + 1`, are small for small `z`.
* `ExpFamilyTS.eventually_mul_log_le_sum_measureReal_pullCount_eq_gammaMeasure`: for `k ≠ 0` and
  `y < q ^ k`, the expected number of rounds before `n` that the unique best arm spends at `k` pulls
  is at least `y log n` for every large `n`.
* `eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_gammaMeasure`: the lower bound
  `liminf_n E[R_n] / log n ≥ L + Δ_a q / (1 - q)`.
* `eventually_expFamilyTS_jeffreysPrior_regret_le_mul_log_gammaMeasure`: the upper bound
  `limsup_n E[R_n] / log n ≤ L + Δ_a q / (1 - q)`.
* `tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure_of_forall_le`: the limit
  `E[R_n] / log n → L + Δ_a q / (1 - q)`.

## Implementation notes

The number of rounds at `k` pulls is bounded from below by
`PerturbedLeader.lintegral_streamMeasure_le_sum_measure_pullCount_eq_add`, applied to the weight
`1 / G` truncated at `n ^ (1 - ε)`. The error terms of this bound are at most a constant and `ε`
times the main term. The regret follows from the lower bound for consistent algorithms that starve
their best arm (`Bandits/Starvation.lean`).

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013 (arXiv 1307.3400), Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Asymptotics
open scoped ENNReal Topology

namespace LMLExplore.Bandits

section Stack

variable {α : Type*} [MeasurableSpace α] {ν : Kernel α ℝ} [IsMarkovKernel ν] {κ r l : ℝ}

/-- **A gamma arm is rarely given a small mean, in the reward-stack model.** Let the rewards of the
arm `a` have the gamma law of shape `κ` and rate `l`, and let `0 < z ≤ κ / l` be a level at most its
mean. After its first `s` rewards, the perturbation of `a` in Thompson sampling with the Jeffreys
prior is at most `z` with expected probability at most `0` if `s = 0`, and at most
`((4 l z / κ) ^ κ) ^ s` otherwise. -/
theorem lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Iic_le {a : α} (hκ : 0 < κ)
    (hr : 0 < r) (hl : 0 < l) (hν : ν a = gammaMeasure κ l) {z : ℝ} (hz : 0 < z)
    (hzl : z ≤ κ / l) (s : ℕ) :
    ∫⁻ x, expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
        (∑ i ∈ range s, x i a) (Set.Iic (z : EReal)) ∂(streamMeasure ν) ≤
      if s = 0 then 0 else ENNReal.ofReal (((4 * l * z / κ) ^ κ) ^ s) := by
  split_ifs with hs
  · simp [hs]
  have hκs : 0 < κ * s := mul_pos hκ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hs))
  have hκz : 0 < κ / z := div_pos hκ hz
  have hlz : l ≤ κ / z := (le_div_comm₀ hz hl).1 hzl
  have := isProbabilityMeasure_gammaMeasure hκs hκz
  calc _ = ∫⁻ y, gammaMeasure (κ * s) (κ / z) (Set.Ioi y) ∂gammaMeasure (κ * s) l := by
        simp_rw [← Set.compl_Ioi, ← Set.compl_Iic (α := ℝ), prob_compl_eq_one_sub measurableSet_Ioi,
          prob_compl_eq_one_sub measurableSet_Iic]
        exact lintegral_streamMeasure_comp_expFamilyTSStackLaw_gammaMeasure_Ioi hκ hr hl hν hz hs
          (φ := fun y ↦ 1 - y) (by fun_prop)
    _ ≤ ENNReal.ofReal ((4 * (κ / z) * l / (κ / z + l) ^ 2) ^ (κ * s)) :=
        lintegral_gammaMeasure_Ioi_gammaMeasure_le hκs hl hlz
    _ ≤ _ := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hκs.le)
        calc 4 * (κ / z) * l / (κ / z + l) ^ 2 ≤ 4 * (κ / z) * l / (κ / z) ^ 2 := by
              gcongr
              linarith
          _ = _ := by field_simp

/-- **Gamma arms are rarely given a small mean, in the reward-stack model, summed over the sample
sizes.** Let the rewards of the arm `a` have the gamma law of shape `κ` and rate `l`. For all `k`
and `m` and every `η > 0`, for every small enough level `z > 0` and every `n`, the sum over `s < n`
of `k + m s + 1` times the expected probability that the perturbation of `a` after its first `s`
rewards is at most `z` is at most `η`. -/
theorem eventually_sum_mul_lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Iic_le {a : α}
    (hκ : 0 < κ) (hr : 0 < r) (hl : 0 < l) (hν : ν a = gammaMeasure κ l) (k m : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ z : ℝ in 𝓝[>] 0, ∀ n : ℕ, ∑ s ∈ range n, (k + m * s + 1 : ℕ) *
      ∫⁻ x, expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
        (∑ i ∈ range s, x i a) (Set.Iic (z : EReal)) ∂(streamMeasure ν) ≤ ENNReal.ofReal η := by
  -- the ratio `q z` of the geometric series tends to `0` with `z`
  set q : ℝ → ℝ := fun z ↦ (4 * l * z / κ) ^ κ
  have hq : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun z : ℝ ↦ 4 * l * z / κ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun z : ℝ ↦ 4 * l * z / κ := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [q, Real.zero_rpow hκ.ne'] using h.rpow_const (p := κ) (Or.inr hκ.le)
  set M : ℝ := k + m + 1
  have hM : 0 < M := by positivity
  filter_upwards [self_mem_nhdsWithin, hq.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num),
    hq.eventually_le_const (show 0 < η / (4 * M) by positivity),
    nhdsWithin_le_nhds (Iic_mem_nhds (div_pos hκ hl))] with z hz hq1 hq2 hzl n
  rw [Set.mem_Ioi] at hz
  have hq0 : 0 ≤ q z := by positivity
  -- each term is at most `M (2 q) ^ s`, since `k + m s + 1 ≤ M s ≤ M 2 ^ s` for `s ≠ 0`
  have hterm (s : ℕ) : ((k + m * s + 1 : ℕ) : ℝ≥0∞) *
      ∫⁻ x, expFamilyTSStackLaw (gammaMeasure κ r) ((gammaMeasure κ r).jeffreysPrior id) s
        (∑ i ∈ range s, x i a) (Set.Iic (z : EReal)) ∂(streamMeasure ν) ≤
      ENNReal.ofReal (if s = 0 then 0 else M * (2 * q z) ^ s) := by
    refine (mul_le_mul_right (lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Iic_le hκ hr
      hl hν hz hzl s) _).trans ?_
    split_ifs with hs
    · simp
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_pow, ← mul_assoc]
    gcongr
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hs)
    have h2 : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
    calc ((k + m * s + 1 : ℕ) : ℝ) ≤ M * s := by
          push_cast
          nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ M * 2 ^ s := by gcongr
  calc _ ≤ ∑ s ∈ range n, ENNReal.ofReal (if s = 0 then 0 else M * (2 * q z) ^ s) :=
        sum_le_sum fun s _ ↦ hterm s
    _ ≤ ∑ s ∈ range (n + 1), ENNReal.ofReal (if s = 0 then 0 else M * (2 * q z) ^ s) :=
        sum_le_sum_of_subset (range_subset_range.2 n.le_succ)
    _ = ENNReal.ofReal (2 * M * q z * ∑ s ∈ range n, (2 * q z) ^ s) := by
        rw [sum_range_succ', ← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ by positivity]
        simp only [ite_true, ENNReal.ofReal_zero, add_zero, Nat.succ_ne_zero, ite_false, mul_sum]
        congr 1
        exact sum_congr rfl fun s _ ↦ by ring
    _ ≤ ENNReal.ofReal (2 * M * q z * 2) := by
        gcongr
        have h2q : 2 * q z < 1 := by linarith
        refine ((summable_geometric_of_lt_one (by positivity) h2q).sum_le_tsum (range n)
          fun _ _ ↦ by positivity).trans ?_
        rw [tsum_geometric_of_lt_one (by positivity) h2q, inv_le_comm₀ (by linarith) two_pos]
        linarith
    _ ≤ ENNReal.ofReal η := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ (by positivity)] at hq2
        linarith

end Stack

section Run

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {κ r l : α → ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- The number of rounds that an arm `b` spends at `k ≠ 0` pulls, at a fixed horizon `n`, among at
least two arms. Let the arm `b` have the gamma law of shape `κ b` and rate `l b`. Let
`0 < z ≤ c ≤ κ b / l b` be levels and `0 < δ ≤ 1` a threshold. Let `C` bound the expected number of
rounds `t < n` at which no perturbation exceeds `c`, and let `0 ≤ η < 1` bound the error term of the
arms other than `b` in `PerturbedLeader.lintegral_streamMeasure_le_sum_measure_pullCount_eq_add`.
Then `(1 - η) (l_b c / κ_b) ^ (κ_b k) log (1 / δ)` is at most the expected number of rounds `t < n`
before which `b` was pulled `k` times, up to an additive error. -/
private lemma one_sub_mul_le_sum_measureReal_pullCount_eq_add [Nontrivial α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit}
    {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {b : α} (hκ : 0 < κ b) (hr : 0 < r b) (hl : 0 < l b) (hν : ν b = gammaMeasure (κ b) (l b))
    {k : ℕ} (hk : k ≠ 0) (n : ℕ) {c z δ C η : ℝ} (hc : 0 < c) (hcl : c ≤ κ b / l b) (hz : 0 < z)
    (hzc : z ≤ c) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C)
    (hCn : ∑ t ∈ range n, ∫⁻ ω, Measure.pi (expFamilyTSLaw
      (fun a ↦ gammaMeasure (κ a) (r a)) (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t
        (history O A R t ω)) {θ | ∀ a, θ a ≤ (c : EReal)} ∂P ≤ ENNReal.ofReal C)
    (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hη : ∑ a ∈ univ.erase b, ∑ s ∈ range n, (k + Fintype.card α * s + 1 : ℕ) *
      ∫⁻ x, expFamilyTSStackLaw (gammaMeasure (κ a) (r a))
        ((gammaMeasure (κ a) (r a)).jeffreysPrior id) s (∑ i ∈ range s, x i a)
          (Set.Iic (z : EReal)) ∂(streamMeasure ν) ≤ ENNReal.ofReal η) :
    (1 - η) * ((l b / (κ b / c)) ^ (κ b * k) * -Real.log δ) ≤
      ∑ t ∈ range n, P.real {ω | pullCount A b t ω = k} +
        ((c / z) ^ (κ b * k) * (1 + C) + δ⁻¹ * P.real {ω | pullCount A b n ω ≤ k}) := by
  have hκk : 0 < κ b * k := mul_pos hκ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hk))
  have hκc : 0 < κ b / c := div_pos hκ hc
  have hlc : l b ≤ κ b / c := (le_div_comm₀ hc hl).1 hcl
  have := isProbabilityMeasure_gammaMeasure hκk hκc
  -- Step 1: the weight `w`, the inverse of the probability `G y` that the perturbation of `b`
  -- after `k` rewards of sum `y` exceeds `c`, where `G y ≥ δ`
  set G : ℝ → ℝ≥0∞ := fun y ↦ gammaMeasure (κ b * k) (κ b / c) (Set.Iic y)
  have hG : Measurable G := measurable_measure_Iic _
  set v : ℝ → ℝ≥0∞ := fun y ↦ (Set.Ici (ENNReal.ofReal δ)).indicator (·⁻¹) (G y)
  have hv : Measurable v := (measurable_inv.indicator measurableSet_Ici).comp hG
  have hvG (y : ℝ) : v y * G y ≤ 1 := by
    by_cases hy : G y ∈ Set.Ici (ENNReal.ofReal δ)
    · simpa only [v, Set.indicator_of_mem hy] using ENNReal.inv_mul_le_one (G y)
    · simp [v, Set.indicator_of_notMem hy]
  have hvδ (y : ℝ) : v y ≤ ENNReal.ofReal δ⁻¹ := by
    by_cases hy : G y ∈ Set.Ici (ENNReal.ofReal δ)
    · simpa only [v, Set.indicator_of_mem hy, ENNReal.ofReal_inv_of_pos hδ0]
        using ENNReal.inv_le_inv.2 hy
    · simp [v, Set.indicator_of_notMem hy]
  set w : ℝ → ℝ≥0∞ := (Set.Ioi 0).indicator v
  have hw : Measurable w := hv.indicator measurableSet_Ioi
  set Φ : α → ℕ → ℝ → Measure EReal := fun a ↦ expFamilyTSStackLaw (gammaMeasure (κ a) (r a))
    ((gammaMeasure (κ a) (r a)).jeffreysPrior id)
  have hw_pos {y : ℝ} (hy : 0 < y) : w y = v y := Set.indicator_of_mem (Set.mem_Ioi.2 hy) v
  have hw_nonpos {y : ℝ} (hy : y ≤ 0) : w y = 0 := Set.indicator_of_notMem (by simpa using hy) v
  have hΦ {y : ℝ} (hy : 0 < y) {c' : ℝ} (hc' : 0 < c') : Φ b k y (Set.Ioi (c' : EReal)) =
      gammaMeasure (κ b * k) (κ b / c') (Set.Iic y) :=
    expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi hκ hr hk hy hc'
  have hwc (y : ℝ) : w y * Φ b k y (Set.Ioi (c : EReal)) ≤ 1 := by
    rcases lt_or_ge 0 y with hy | hy
    · rw [hw_pos hy, hΦ hy hc]
      exact hvG y
    · simp [hw_nonpos hy]
  -- the domination of gamma laws compares the levels `z` and `c`
  have hwz (y : ℝ) : w y * Φ b k y (Set.Ioi (z : EReal)) ≤
      ENNReal.ofReal ((c / z) ^ (κ b * k)) := by
    rcases lt_or_ge 0 y with hy | hy
    · have hle := gammaMeasure_le_smul_gammaMeasure hκk hκc
        (div_le_div_of_nonneg_left hκ.le hz hzc) (Set.Iic y)
      rw [div_div_div_cancel_left₀ _ _ hκ.ne', smul_apply, smul_eq_mul] at hle
      rw [hw_pos hy, hΦ hy hz]
      calc _ ≤ v y * (ENNReal.ofReal ((c / z) ^ (κ b * k)) * G y) := by gcongr
        _ = ENNReal.ofReal ((c / z) ^ (κ b * k)) * (v y * G y) := by ring
        _ ≤ _ := mul_le_of_le_one_right' (hvG y)
    · simp [hw_nonpos hy]
  have hwδ (y : ℝ) : w y ≤ ENNReal.ofReal δ⁻¹ := (Set.indicator_le_self _ _ _).trans (hvδ y)
  -- Step 2: the expectation `E` of the weight in the reward-stack model
  set E := ∫⁻ x, w (∑ i ∈ range k, x i b) ∂(streamMeasure ν)
  have hE : ENNReal.ofReal ((l b / (κ b / c)) ^ (κ b * k) * -Real.log δ) ≤ E := by
    refine (ofReal_mul_neg_log_le_lintegral_indicator_inv_gammaMeasure_Iic hκk hl hlc hδ0
      hδ1).trans_eq ?_
    rw [← (hasLaw_sum_streamMeasure_gammaMeasure hκ hl hν hk).lintegral_comp hv.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pos_sum_streamMeasure_gammaMeasure hκ hl hν hk] with x hx
    exact (hw_pos hx).symm
  have hEtop : E ≠ ∞ := ((lintegral_mono fun _ ↦ hwδ _).trans_lt (by simp)).ne
  -- Step 3: the general bound, in real numbers
  rw [expFamilyTS_def] at h
  have hmain := PerturbedLeader.lintegral_streamMeasure_le_sum_measure_pullCount_eq_add h Φ
    (fun a ↦ measurable_expFamilyTSStackLaw _ _) (fun t x a ↦ expFamilyTSLaw_def _ _ t x.1 a) b k n
    z c hw hwc hwz hwδ
  have hreal : E.toReal ≤ ∑ t ∈ range n, P.real {ω | pullCount A b t ω = k} +
      (c / z) ^ (κ b * k) * (1 + C) + E.toReal * η +
        δ⁻¹ * P.real {ω | pullCount A b n ω ≤ k} := by
    have hle : E ≤ ∑ t ∈ range n, P {ω | pullCount A b t ω = k} +
        ENNReal.ofReal ((c / z) ^ (κ b * k)) * (1 + ENNReal.ofReal C) + E * ENNReal.ofReal η +
          ENNReal.ofReal δ⁻¹ * P {ω | pullCount A b n ω ≤ k} := hmain.trans (by gcongr)
    have hsum : ∑ t ∈ range n, P {ω | pullCount A b t ω = k} ≠ ∞ :=
      ENNReal.sum_ne_top.2 fun _ _ ↦ measure_ne_top _ _
    refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
    simp (disch := first | positivity | finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
      ENNReal.toReal_sum, ENNReal.toReal_ofReal, ENNReal.toReal_one, measureReal_def]
  have hE' := (ENNReal.ofReal_le_iff_le_toReal hEtop).1 hE
  have h1 := mul_le_mul_of_nonneg_left hE' (sub_pos.2 hη1).le
  linarith

/-- **The number of rounds that the best gamma arm spends at `k` pulls.** Consider Thompson sampling
with the Jeffreys priors of the families of `gammaMeasure (κ a) (r a)`, on a stochastic bandit whose
arms have the gamma laws of shapes `κ a` and rates `l a`, with a unique best arm `b`. Let `a ≠ b` be
another arm and `k ≠ 0`. Then for every `y < ((μ_a / μ_b) ^ κ_b) ^ k` and every large `n`, the
expected number of rounds `t < n` before which `b` was pulled exactly `k` times is at least
`y log n`. The bound is the largest for a second best arm `a`. -/
theorem ExpFamilyTS.eventually_mul_log_le_sum_measureReal_pullCount_eq_gammaMeasure
    (hκ : ∀ a, 0 < κ a) (hr : ∀ a, 0 < r a) (hl : ∀ a, 0 < l a)
    (hν : ∀ a, ν a = gammaMeasure (κ a) (l a)) {a b : α} (hab : a ≠ b)
    (hb : ∀ i ≠ b, (ν i)[id] < (ν b)[id]) {k : ℕ} (hk : k ≠ 0) {y : ℝ}
    (hy : y < (((ν a)[id] / (ν b)[id]) ^ κ b) ^ k) :
    ∀ᶠ n : ℕ in atTop, y * Real.log n ≤ ∑ t ∈ range n,
      (trajMeasure (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
        fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν)).real
          {ω | pullCount IT.action b t ω = k} := by
  have : Nontrivial α := ⟨a, b, hab⟩
  have hmean (i : α) : (ν i)[id] = κ i / l i := by
    simp only [hν i, id_eq, TauCeti.Probability.integral_id_gammaMeasure (hκ i) (hl i)]
  have hμ (i : α) : 0 < κ i / l i := div_pos (hκ i) (hl i)
  have hμab : κ a / l a < κ b / l b := by simpa only [hmean] using hb a hab
  set alg := expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
    fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id
  have hrun := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  -- Step 1: a level `c < μ_a` with `y < g`, for `g = (l_b c / κ_b) ^ (κ_b k)`
  have hcont : ContinuousAt (fun c ↦ (l b / (κ b / c)) ^ (κ b * k)) (κ a / l a) :=
    (continuousAt_const.div (continuousAt_const.div continuousAt_id (hμ a).ne')
      (div_pos (hκ b) (hμ a)).ne').rpow_const (Or.inr (mul_nonneg (hκ b).le k.cast_nonneg))
  have hya : y < (l b / (κ b / (κ a / l a))) ^ (κ b * k) := by
    rw [hmean, hmean, ← Real.rpow_mul_natCast (div_pos (hμ a) (hμ b)).le] at hy
    refine hy.trans_eq (congrArg (· ^ (κ b * k)) ?_)
    have := (hκ a).ne'
    field_simp
  obtain ⟨c, hyc, hc0 : 0 < c, hca : c < κ a / l a⟩ :=
    ((hcont.eventually_const_lt hya).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsLT (hμ a))).exists
  set g := (l b / (κ b / c)) ^ (κ b * k)
  -- Step 2: a margin `ε` with `y < (1 - ε) (g (1 - ε))`
  obtain ⟨ε, hyε, hε0 : 0 < ε, hε1 : ε < 1⟩ : ∃ ε : ℝ, y < (1 - ε) * (g * (1 - ε)) ∧ ε ∈
      Set.Ioo 0 1 := by
    have h : ContinuousAt (fun ε : ℝ ↦ (1 - ε) * (g * (1 - ε))) 0 := by fun_prop
    exact ((h.eventually_const_lt (by simpa using hyc)).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsGT one_pos)).exists
  -- Step 3: the error terms: a level `z`, and the rounds at which no perturbation exceeds `c`
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨z, hz, hz0 : 0 < z, hzc : z < c⟩ :=
    (((eventually_all_finset (univ.erase b)).2 fun i _ ↦
      eventually_sum_mul_lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Iic_le (hκ i)
        (hr i) (hl i) (hν i) k (Fintype.card α) (div_pos hε0 hK)).and
      (Ioo_mem_nhdsGT hc0)).exists
  obtain ⟨C, hC, hCn⟩ := ExpFamilyTS.exists_sum_lintegral_measure_pi_forall_le_le_gammaMeasure hrun
    hab (fun i _ ↦ hκ i) (fun i _ ↦ hr i) (fun i _ ↦ hl i) (fun i _ ↦ hν i) hc0 fun i hi ↦ by
      rcases mem_insert.1 hi with rfl | hi
      · exact hca
      · exact mem_singleton.1 hi ▸ hca.trans hμab
  -- Step 4: `b` is pulled at most `k` times with probability at most `2 n ^ (ε - 1)`
  obtain ⟨d, hd, hmin⟩ := (univ.erase b).exists_min_image (gap ν)
    ⟨a, mem_erase.2 ⟨hab, mem_univ a⟩⟩
  have hpull := (isConsistent_expFamilyTS_jeffreysPrior_gammaMeasure hκ
    hr).eventually_measureReal_pullCount_lt_le_rpow (ν := ν) (a := b) (fun i ↦ by
      rw [hν i]
      exact gammaMeasure_mem_image_expFamily_gammaMeasure (hκ i) (hr i) (hl i))
    (gap_pos_of_forall_lt hb (ne_of_mem_erase hd))
    (fun i hi ↦ hmin i (mem_erase.2 ⟨hi, mem_univ i⟩)) (k + 1) hε0
  -- Step 5: the bound at the horizon `n` with the threshold `δ = n ^ (ε - 1)`
  have hlog : Tendsto (fun n : ℕ ↦ ((1 - ε) * (g * (1 - ε)) - y) * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.2 hyε)
  filter_upwards [hpull, hlog.eventually_ge_atTop ((c / z) ^ (κ b * k) * (1 + C) + 2),
    eventually_ge_atTop 1] with n hn hlogn hn1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hδ0 : 0 < (n : ℝ) ^ (ε - 1) := Real.rpow_pos_of_pos hn0 _
  have hmain := one_sub_mul_le_sum_measureReal_pullCount_eq_add hrun (hκ b) (hr b) (hl b) (hν b) hk
    n hc0 (hca.trans hμab).le hz0 hzc.le hδ0
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hn1) (by linarith)) hC (hCn n) hε0.le
    hε1 (by
      refine (sum_le_card_nsmul _ _ _ fun i hi ↦ hz i hi n).trans ?_
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (#(univ.erase b) : ℝ) * (ε / Fintype.card α) ≤
            Fintype.card α * (ε / Fintype.card α) := by
            gcongr
            exact card_le_univ _
        _ = ε := mul_div_cancel₀ _ hK.ne')
  have hrare : ((n : ℝ) ^ (ε - 1))⁻¹ * (trajMeasure alg (Environment.bandit ν)).real
      {ω | pullCount IT.action b n ω ≤ k} ≤ 2 := by
    rw [inv_mul_le_iff₀ hδ0, mul_comm]
    simpa only [Nat.lt_succ_iff] using hn
  rw [Real.log_rpow hn0, show (1 - ε) * (g * -((ε - 1) * Real.log n)) =
    (1 - ε) * (g * (1 - ε)) * Real.log n by ring] at hmain
  rw [sub_mul] at hlogn
  linarith

/-- **Regret of Thompson sampling with the Jeffreys prior for gamma arms with a unique best arm.**
Let the law of every arm `i` be the gamma law of shape `κ i > 0` and rate `l i > 0`, and let the arm
`b` be the unique best arm. Let `a` be a second best arm: its mean is smaller than that of `b`, and
at least that of every other arm. In a run of Thompson sampling with the Jeffreys priors of the
gamma families of shapes `κ i`, generated by any members `gammaMeasure (κ i) (r i)`,
`liminf_n E[R_n] / log n ≥ ∑_{i : Δ_i > 0} Δ_i / d_i(μ_i, μ*) + Δ_a q / (1 - q)`, where
`q = (μ_a / μ_b) ^ κ_b`: for every `c` below that constant, eventually `c log n ≤ E[R_n]`. The first
term is the Lai–Robbins constant. -/
theorem eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_gammaMeasure
    (hκ : ∀ i, 0 < κ i) (hr : ∀ i, 0 < r i) (hl : ∀ i, 0 < l i)
    (hν : ∀ i, ν i = gammaMeasure (κ i) (l i)) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun i ↦ gammaMeasure (κ i) (r i))
      fun i ↦ (gammaMeasure (κ i) (r i)).jeffreysPrior id) (Environment.bandit ν) P)
    {a b : α} (hab : (ν a)[id] < (ν b)[id]) (ha : ∀ i ≠ b, (ν i)[id] ≤ (ν a)[id]) {c : ℝ}
    (hc : c < ∑ i ∈ univ.filter (fun i ↦ 0 < gap ν i),
        gap ν i / (gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν (bestArm ν))[id] +
      gap ν a * (((ν a)[id] / (ν b)[id]) ^ κ b / (1 - ((ν a)[id] / (ν b)[id]) ^ κ b))) :
    ∀ᶠ n : ℕ in atTop, c * Real.log n ≤ P[regret ν A n] := by
  have hb (i : α) (hi : i ≠ b) : (ν i)[id] < (ν b)[id] := (ha i hi).trans_lt hab
  have hne : a ≠ b := by
    rintro rfl
    exact hab.false
  have : Nontrivial α := ⟨a, b, hne⟩
  have hΔ0 : 0 < gap ν a := gap_pos_of_forall_lt hb hne
  have hΔ (i : α) (hi : i ≠ b) : gap ν a ≤ gap ν i := by
    rw [gap_eq_sub_of_forall_lt hb, gap_eq_sub_of_forall_lt hb]
    linarith [ha i hi]
  have hmem (i : α) : ν i ∈ (gammaMeasure (κ i) (r i)).expFamily id ''
      interior (integrableExpSet id (gammaMeasure (κ i) (r i))) := by
    rw [hν i]
    exact gammaMeasure_mem_image_expFamily_gammaMeasure (hκ i) (hr i) (hl i)
  have hμ (i : α) : 0 < (ν i)[id] := by
    rw [hν i]
    exact integral_id_gammaMeasure_pos (hκ i) (hl i)
  set L := ∑ i ∈ univ.filter (fun i ↦ 0 < gap ν i),
    gap ν i / (gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν (bestArm ν))[id]
  -- Step 1: a partial sum of the geometric series, and a constant `x` below it
  set q := ((ν a)[id] / (ν b)[id]) ^ κ b
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_pos (hμ a) (hμ b)).le _
  have hq1 : q < 1 := Real.rpow_lt_one (div_pos (hμ a) (hμ b)).le ((div_lt_one (hμ b)).2 hab) (hκ b)
  have hgeom : HasSum (fun s : ℕ ↦ q ^ (s + 1)) (q / (1 - q)) := by
    simpa only [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
  have hcL : (c - L) / gap ν a < q / (1 - q) := by
    rw [div_lt_iff₀' hΔ0]
    linarith
  obtain ⟨m, hm⟩ := (hgeom.tendsto_sum_nat.eventually_const_lt hcL).exists
  obtain ⟨x, hcx, hxm⟩ := exists_between hm
  rw [div_lt_iff₀ hΔ0] at hcx
  -- Step 2: the best arm is pulled at most `m` times during `x log n` rounds
  set e := (∑ s ∈ range m, q ^ (s + 1) - x) / (m + 1)
  have he : 0 < e := div_pos (sub_pos.2 hxm) (by positivity)
  have hstarve : ∀ᶠ n : ℕ in atTop, x * Real.log n ≤ ∑ t ∈ range n,
      (trajMeasure (expFamilyTS (fun i ↦ gammaMeasure (κ i) (r i))
        fun i ↦ (gammaMeasure (κ i) (r i)).jeffreysPrior id) (Environment.bandit ν)).real
          {ω | pullCount IT.action b t ω < m + 1} := by
    filter_upwards [(eventually_all_finset (range m)).2 fun s _ ↦
      ExpFamilyTS.eventually_mul_log_le_sum_measureReal_pullCount_eq_gammaMeasure hκ hr hl hν hne hb
        s.succ_ne_zero (sub_lt_self (q ^ (s + 1)) he)] with n hn
    have hx : x ≤ ∑ s ∈ range m, (q ^ (s + 1) - e) := by
      have h1 : (m + 1) * e = ∑ s ∈ range m, q ^ (s + 1) - x := mul_div_cancel₀ _ (by positivity)
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith
    refine (mul_le_mul_of_nonneg_right hx (Real.log_natCast_nonneg n)).trans ?_
    rw [sum_mul]
    refine (sum_le_sum hn).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun t _ ↦ ?_
    have hdisj : (range m : Set ℕ).PairwiseDisjoint
        fun s ↦ {ω : ℕ → Round Unit α ℝ | pullCount IT.action b t ω = s + 1} :=
      fun s _ s' _ hs ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hs (by
        rw [Set.mem_ofPred_eq] at h1 h2
        omega)
    rw [← measureReal_biUnion_finset hdisj fun s _ ↦
      measurable_pullCount IT.measurable_action b t (measurableSet_singleton (s + 1))]
    refine measureReal_mono (Set.iUnion₂_subset fun s hs ω hω ↦ ?_)
    rw [Set.mem_ofPred_eq] at hω ⊢
    linarith [mem_range.1 hs]
  -- Step 3: the regret of a consistent algorithm that starves its best arm
  filter_upwards [eventually_mul_log_le_integral_regret_expFamily_of_mul_log_le_sum_measureReal
    (isConsistent_expFamilyTS_jeffreysPrior_gammaMeasure hκ hr) hmem (fun i _ ↦ by
      rw [hν]
      exact integral_id_gammaMeasure_mem_expFamilyMeans (hκ i) (hr i) (hκ _) (hl _))
    hΔ0 hΔ hstarve (c := c) (by linarith)] with n hn
  rwa [h.integral_regret_eq_integral_trajMeasure]

/-- For `κ > 0` and `0 < m < M`, if the value at `z = m` of the sum `q / (1 - q)` of the geometric
series of ratio `q = (z / M) ^ κ` is less than `x`, then its value at some `z` between `m` and `M`
is nonnegative and less than `x`. -/
private lemma exists_mem_Ioo_rpow_div_one_sub_rpow_lt {κ m M x : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hmM : m < M) (hx : (m / M) ^ κ / (1 - (m / M) ^ κ) < x) :
    ∃ z ∈ Set.Ioo m M, 0 ≤ (z / M) ^ κ / (1 - (z / M) ^ κ) ∧
      (z / M) ^ κ / (1 - (z / M) ^ κ) < x := by
  have hM : 0 < M := hm.trans hmM
  have hq1 {z : ℝ} (hz : 0 < z) (hzM : z < M) : (z / M) ^ κ < 1 :=
    Real.rpow_lt_one (div_pos hz hM).le ((div_lt_one hM).2 hzM) hκ
  have hq : ContinuousAt (fun z ↦ (z / M) ^ κ) m :=
    (continuousAt_id.div_const _).rpow_const (Or.inr hκ.le)
  have hQ := hq.div (continuousAt_const.sub hq) (sub_pos.2 (hq1 hm hmM)).ne'
  obtain ⟨z, hzx, hz⟩ := ((hQ.eventually_lt_const hx).filter_mono nhdsWithin_le_nhds |>.and
    (Ioo_mem_nhdsGT hmM)).exists
  have hz0 : 0 < z := hm.trans hz.1
  exact ⟨z, hz, div_nonneg (by positivity) (sub_pos.2 (hq1 hz0 hz.2)).le, hzx⟩

/-- **Upper bound on the regret of Thompson sampling with the Jeffreys prior for gamma arms with a
unique best arm.** In the setting of
`eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_gammaMeasure`, with a unique best arm `b`
and a second best arm `a`, `limsup_n E[R_n] / log n ≤ ∑_{i : Δ_i > 0} Δ_i / d_i(μ_i, μ*) +
Δ_a q / (1 - q)`, where `q = (μ_a / μ_b) ^ κ_b`: for every `c` above that constant, eventually
`E[R_n] ≤ c log n`. -/
theorem eventually_expFamilyTS_jeffreysPrior_regret_le_mul_log_gammaMeasure
    (hκ : ∀ i, 0 < κ i) (hr : ∀ i, 0 < r i) (hl : ∀ i, 0 < l i)
    (hν : ∀ i, ν i = gammaMeasure (κ i) (l i)) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun i ↦ gammaMeasure (κ i) (r i))
      fun i ↦ (gammaMeasure (κ i) (r i)).jeffreysPrior id) (Environment.bandit ν) P)
    {a b : α} (hab : (ν a)[id] < (ν b)[id]) (ha : ∀ i ≠ b, (ν i)[id] ≤ (ν a)[id]) {c : ℝ}
    (hc : ∑ i ∈ univ.filter (fun i ↦ 0 < gap ν i),
        gap ν i / (gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν (bestArm ν))[id] +
      gap ν a * (((ν a)[id] / (ν b)[id]) ^ κ b / (1 - ((ν a)[id] / (ν b)[id]) ^ κ b)) < c) :
    ∀ᶠ n : ℕ in atTop, P[regret ν A n] ≤ c * Real.log n := by
  have hb (i : α) (hi : i ≠ b) : (ν i)[id] < (ν b)[id] := (ha i hi).trans_lt hab
  have hgap (i : α) : gap ν i = (ν b)[id] - (ν i)[id] := gap_eq_sub_of_forall_lt hb i
  have hΔ0 : 0 < gap ν a := by
    rw [hgap]
    exact sub_pos.2 hab
  have hmean (i : α) : (ν i)[id] = κ i / l i := by
    simp only [hν i, id_eq, TauCeti.Probability.integral_id_gammaMeasure (hκ i) (hl i)]
  have hμ (i : α) : 0 < (ν i)[id] := by
    rw [hmean]
    exact div_pos (hκ i) (hl i)
  rw [bestArm_eq_of_forall_lt hb] at hc
  simp only [div_eq_mul_inv (gap ν _)] at hc
  set S := univ.filter fun i ↦ 0 < gap ν i
  set L := ∑ i ∈ S, gap ν i *
    ((gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν b)[id])⁻¹
  -- Step 1: a level `z` above `μ_a`, and a constant `y` above the geometric series at `z`
  obtain ⟨z, ⟨haz, hzb⟩, hz0, hzc⟩ := exists_mem_Ioo_rpow_div_one_sub_rpow_lt (hκ b) (hμ a) hab
    (x := (c - L) / gap ν a) (by rw [lt_div_iff₀' hΔ0]; linarith)
  obtain ⟨y, hzy, hyc⟩ := exists_between hzc
  rw [lt_div_iff₀' hΔ0] at hyc
  -- Step 2: the rounds at which every sampled mean is at most `z`, and those at which moreover the
  -- arm `i` is played
  set law : ℕ → Ω → α → Measure EReal := fun t ω ↦ expFamilyTSLaw
    (fun i ↦ gammaMeasure (κ i) (r i)) (fun i ↦ (gammaMeasure (κ i) (r i)).jeffreysPrior id) t
      (history O A R t ω)
  set D : ℕ → ℝ≥0∞ := fun n ↦
    ∑ t ∈ range n, ∫⁻ ω, Measure.pi (law t ω) {θ | ∀ i, θ i ≤ (z : EReal)} ∂P
  set e : α → ℕ → ℝ≥0∞ := fun i n ↦
    ∑ t ∈ range n, ∫⁻ ω, Measure.pi (law t ω) {θ | argmax θ = i ∧ θ i ≤ (z : EReal)} ∂P
  have hD : ∀ᶠ n : ℕ in atTop, D n ≤ ENNReal.ofReal (y * Real.log n) := by
    refine ExpFamilyTS.sum_lintegral_measure_pi_forall_le_le_eventually_le_gammaMeasure h (hκ b)
      (hr b) (hl b) (hν b) ((hμ a).trans haz) (by rwa [← hmean]) ?_
    rwa [← hmean]
  have heD (s : Finset α) (n : ℕ) : ∑ i ∈ s, e i n ≤ D n := by
    rw [sum_comm]
    exact sum_le_sum fun t _ ↦ (sum_lintegral_le_lintegral_sum _ _ _).trans
      (lintegral_mono fun ω ↦ sum_measure_argmax_eq_and_le_le _ s _)
  have he (n : ℕ) (hn : D n ≤ ENNReal.ofReal (y * Real.log n)) (i : α) : e i n ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (((sum_singleton _ i).ge.trans (heD {i} n)).trans hn)
  -- Step 3: the other rounds at which a second best arm is played, and all the rounds at which a
  -- worse arm is played
  have harm (i : α) (hi : i ∈ S) (c' : ℝ)
      (hc' : c' > ((gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν b)[id])⁻¹) :
      ∀ᶠ n : ℕ in atTop, P[fun ω ↦ (pullCount A i n ω : ℝ)] -
        (if gap ν i = gap ν a then (e i n).toReal else 0) ≤ c' * Real.log n := by
    have hib : (ν i)[id] < (ν b)[id] := by linarith [hgap i, (mem_filter.1 hi).2]
    have hia : (ν i)[id] ≤ (ν a)[id] := ha i (by rintro rfl; exact hib.false)
    split_ifs with hi'
    · filter_upwards [ExpFamilyTS.lintegral_pullCount_eventually_le_add_sum_gammaMeasure h
        (fun i _ ↦ hκ i) (fun i _ ↦ hr i) (fun i _ ↦ ⟨l i, hl i, hν i⟩) (hia.trans_lt haz) hib hc',
        hD] with n (hn : _ ≤ _ + e i n) hDn
      have hc0 : 0 ≤ c' * Real.log n := by
        refine mul_nonneg ((inv_nonneg.2 (Measure.expFamilyDiv_nonneg ?_ ?_)).trans hc'.le)
          (Real.log_natCast_nonneg n) <;>
        · rw [hν]
          exact integral_id_gammaMeasure_mem_expFamilyMeans (hκ i) (hr i) (hκ _) (hl _)
      rw [lintegral_pullCount_eq_ofReal_integral h.measurable_action,
        ← ENNReal.ofReal_toReal (he n hDn i), ← ENNReal.ofReal_add hc0 ENNReal.toReal_nonneg,
        ENNReal.ofReal_le_ofReal_iff (add_nonneg hc0 ENNReal.toReal_nonneg)] at hn
      linarith
    · simp only [sub_zero]
      refine ExpFamilyTS.integral_pullCount_eventually_le_gammaMeasure h (fun i _ ↦ hκ i)
        (fun i _ ↦ hr i) (fun i _ ↦ ⟨l i, hl i, hν i⟩) (k := a) (by rintro rfl; exact hab.false) hib
        (hia.lt_of_ne fun hne ↦ hi' (by rw [hgap, hgap, hne])) hc'
  -- Step 4: the sum over the arms
  filter_upwards [hD, eventually_sum_mul_le_mul_of_forall_eventually_le_mul
    (fun i _ ↦ gap_nonneg (ν := ν)) (.of_forall fun n ↦ Real.log_natCast_nonneg n) _ harm
    (show L < c - gap ν a * y by linarith)] with n hDn hn
  have hsecond : ∑ i ∈ S, gap ν i * (if gap ν i = gap ν a then (e i n).toReal else 0) ≤
      gap ν a * (y * Real.log n) := by
    calc _ ≤ ∑ i ∈ S, gap ν a * (e i n).toReal := by
          refine sum_le_sum fun i _ ↦ ?_
          split_ifs with hi
          · rw [hi]
          · rw [mul_zero]
            positivity
      _ = gap ν a * (∑ i ∈ S, e i n).toReal := by
          rw [ENNReal.toReal_sum fun i _ ↦ he n hDn i, mul_sum]
      _ ≤ _ := by
          gcongr
          exact ENNReal.toReal_le_of_le_ofReal
            (mul_nonneg (hz0.trans hzy.le) (Real.log_natCast_nonneg n)) ((heD S n).trans hDn)
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount h.measurable_action,
    ← sum_filter_of_ne fun i _ hi ↦ gap_nonneg.lt_of_ne' (left_ne_zero_of_mul hi)]
  simp only [mul_sub, sum_sub_distrib] at hn
  linarith

/-- **Asymptotic regret of Thompson sampling with the Jeffreys prior for gamma arms with a unique
best arm.** Let the law of every arm `i` be the gamma law of shape `κ i > 0` and rate `l i > 0`, and
let the arm `b` be the unique best arm. Let `a` be a second best arm: its mean is smaller than that
of `b`, and at least that of every other arm. In a run of Thompson sampling with the Jeffreys priors
of the gamma families of shapes `κ i`, generated by any members `gammaMeasure (κ i) (r i)`,
`E[R_n] / log n → ∑_{i : Δ_i > 0} Δ_i / d_i(μ_i, μ*) + Δ_a q / (1 - q)`, where
`q = (μ_a / μ_b) ^ κ_b`. The first term is the Lai–Robbins constant. -/
theorem tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure_of_forall_le
    (hκ : ∀ i, 0 < κ i) (hr : ∀ i, 0 < r i) (hl : ∀ i, 0 < l i)
    (hν : ∀ i, ν i = gammaMeasure (κ i) (l i)) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun i ↦ gammaMeasure (κ i) (r i))
      fun i ↦ (gammaMeasure (κ i) (r i)).jeffreysPrior id) (Environment.bandit ν) P)
    {a b : α} (hab : (ν a)[id] < (ν b)[id]) (ha : ∀ i ≠ b, (ν i)[id] ≤ (ν a)[id]) :
    Tendsto (fun n : ℕ ↦ P[regret ν A n] / Real.log n) atTop
      (𝓝 (∑ i ∈ univ.filter (fun i ↦ 0 < gap ν i),
        gap ν i / (gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν (bestArm ν))[id] +
          gap ν a * (((ν a)[id] / (ν b)[id]) ^ κ b / (1 - ((ν a)[id] / (ν b)[id]) ^ κ b)))) :=
  tendsto_div_of_eventually_mul_le
    ((eventually_gt_atTop 1).mono fun _ hn ↦ Real.log_pos (Nat.one_lt_cast.2 hn))
    (fun _ ↦ eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_gammaMeasure hκ hr hl hν h
      hab ha)
    fun _ ↦ eventually_expFamilyTS_jeffreysPrior_regret_le_mul_log_gammaMeasure hκ hr hl hν h
      hab ha

end Run

end LMLExplore.Bandits
