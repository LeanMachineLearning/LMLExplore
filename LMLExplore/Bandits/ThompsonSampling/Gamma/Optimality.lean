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
import LMLExplore.Bandits.ThompsonSampling.Gamma.LogarithmicRegret
import LMLExplore.Bandits.ThompsonSampling.Gamma.UniqueBestArm
import LMLExplore.Bandits.ThompsonSampling.Optimality
import LMLExplore.Probability.Distributions.Gamma

/-!
# When is Thompson sampling with the Jeffreys prior optimal for gamma arms?

For a known shape `κ > 0`, the gamma laws `gammaMeasure κ l` of positive rates `l` form the natural
exponential family of any of them. [KKM13, Theorem 1] states that Thompson sampling with the
Jeffreys prior satisfies `E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d(μ_a, μ*)` on the bandits whose
arms belong to a one-dimensional canonical exponential family, among which [KKM13, Figure 1] lists
the gamma laws of known shape. This file proves that for at least two gamma arms of known shapes,
whatever these shapes, this limit holds if and only if the best arm is not unique. The
hypothesis of `tendsto_expFamilyTS_jeffreysPrior_regret_div_log`
(`Bandits/AsymptoticOptimality.lean`) that the Jeffreys prior is finite on the natural parameters of
the means at most `m`, for every mean `m` of the family, therefore cannot be replaced by the
properness of the posteriors: the Jeffreys posteriors of the gamma laws are proper after one
observation.

If the best arm is unique, the algorithm starves it often enough to add a multiple of `log n` to the
Lai–Robbins lower bound on the regret (`Bandits/ThompsonSampling/Gamma/UniqueBestArm.lean`).

If two arms `j` and `k` are optimal, a suboptimal arm `i` is over-played only if both are starved.
Write `G_{a s}` for the probability that the mean sampled for the arm `a`, after its first `s`
rewards, exceeds a level `c < μ*`. The odds `1 / G_{j 1} - 1` have an infinite expectation, and this
is why the analysis of [KKM13] does not apply to gamma arms. Their square roots have a finite
expectation, which decays exponentially with the number of rewards. The rewards of `j` and `k` are
independent, and the comparison of `i` with both arms bounds the cost of their starvation by the
product of the sums `∑_s E[(1 / G_{j s} - 1) ^ (1 / 2)]` and `∑_s E[(1 / G_{k s} - 1) ^ (1 / 2)]`
(`ExpFamilyTS.lintegral_pullCount_le_mul`), which does not depend on the horizon.

## Main statements

* `ExpFamilyTS.exists_lintegral_pullCount_le_log_div_add_gammaMeasure`: for a gamma arm `i` and two
  gamma arms `j ≠ k` whose means are above a level `c > μ_i`, for every `0 < β < d_i(μ_i, c)`,
  `E[T_i(n)] ≤ log n / β + C` for every `n`.
* `ExpFamilyTS.integral_pullCount_eventually_le_gammaMeasure`: if the means of `j ≠ k` are at least
  `m > μ_i`, then `limsup_n E[T_i(n)] / log n ≤ 1 / d_i(μ_i, m)`.
* `tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure`: on a bandit with gamma arms of
  known shapes, at least two of them optimal, `E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`.
* `tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure_iff`: on a bandit with at least two
  gamma arms of known shapes, `E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)` if and only if
  two distinct arms are optimal.
* `not_forall_tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure`: for every shape
  `κ > 0`, the conclusion of [KKM13, Theorem 1] fails for some bandit with gamma arms of shape `κ`.

## References

* [KKM13] N. Korda, E. Kaufmann and R. Munos, *Thompson sampling for 1-dimensional exponential
  family bandits*, NeurIPS 2013 (arXiv 1307.3400), Theorem 1 and Figure 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Asymptotics
open scoped ENNReal Topology

namespace LMLExplore.Bandits

section Run

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {κ r : α → ℝ}

/-- **Number of pulls of a gamma arm with two better arms.** In a run of Thompson sampling with the
Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the stochastic bandit
`Environment.bandit ν`, let the arms `i`, `j ≠ k` have gamma laws of shapes `κ a > 0` and positive
rates, with `r a > 0`. Let the means of `j` and `k` be larger than a level `c`, itself larger than
the mean `μ_i` of `i`. Then for every `0 < β < d_i(μ_i, c)`, there is a constant `C` such that
`E[T_i(n)] ≤ log n / β + C` for every horizon `n`. The laws of the other arms are arbitrary. -/
theorem ExpFamilyTS.exists_lintegral_pullCount_le_log_div_add_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j k : α} (hκ : ∀ a ∈ ({i, j, k} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j, k} : Finset α), 0 < r a)
    (hν : ∀ a ∈ ({i, j, k} : Finset α), ∃ l > 0, ν a = gammaMeasure (κ a) l) (hjk : j ≠ k) {c : ℝ}
    (hic : (ν i)[id] < c) (hcj : c < (ν j)[id]) (hck : c < (ν k)[id]) {β : ℝ} (hβ : 0 < β)
    (hβd : β < (gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] c) :
    ∃ C : ℝ, ∀ n : ℕ,
      ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (Real.log n / β + C) := by
  have hmean {a : α} {l : ℝ} (hκ : 0 < κ a) (hl : 0 < l) (hν : ν a = gammaMeasure (κ a) l) :
      (ν a)[id] = κ a / l := by
    simp only [hν, id_eq, TauCeti.Probability.integral_id_gammaMeasure hκ hl]
  -- Step 1: the over-sampling of `i`
  have hκi := hκ i (by simp)
  obtain ⟨li, hli, hνi⟩ := hν i (by simp)
  rw [hmean hκi hli hνi] at hic hβd
  have hc : 0 < c := (div_pos hκi hli).trans hic
  obtain ⟨C₁, hC₁⟩ :=
    exists_sum_streamMeasure_inv_lt_expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi_le hκi
      (hr i (by simp)) hli hνi hic hβ hβd
  -- Step 2: the under-sampling of `j` and `k`
  have hsum (a : α) (ha : a ∈ ({i, j, k} : Finset α)) (hca : c < (ν a)[id]) :
      ∃ C ≥ 0, ∀ n : ℕ, ∑ s ∈ range n, ∫⁻ x, ((expFamilyTSStackLaw (gammaMeasure (κ a) (r a))
          ((gammaMeasure (κ a) (r a)).jeffreysPrior id) s (∑ m ∈ range s, x m a)
            (Set.Ioi (c : EReal)))⁻¹ - 1) ^ (2⁻¹ : ℝ) ∂(streamMeasure ν) ≤ ENNReal.ofReal C := by
    obtain ⟨l, hl, hνa⟩ := hν a ha
    exact
      exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_rpow_le
        (hκ a ha) (hr a ha) hl hνa hc (hmean (hκ a ha) hl hνa ▸ hca) (by norm_num)
        (by norm_num)
  obtain ⟨Cj, hCj, hj⟩ := hsum j (by simp) hcj
  obtain ⟨Ck, hCk, hk⟩ := hsum k (by simp) hck
  -- Step 3: the comparison of `i` with `j` and `k`
  refine ⟨1 + 2 * (Cj * Ck) + max C₁ 0, fun n ↦ ?_⟩
  have hL : 0 ≤ Real.log n / β := div_nonneg (Real.log_natCast_nonneg n) hβ.le
  have hC₁0 : 0 ≤ max C₁ 0 := le_max_right _ _
  calc ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P
      ≤ 1 + 2 * (ENNReal.ofReal Cj * ENNReal.ofReal Ck) +
          ENNReal.ofReal (Real.log n / β + max C₁ 0) := by
        refine (ExpFamilyTS.lintegral_pullCount_le_mul h i hjk c n).trans ?_
        gcongr
        · exact hj n
        · exact hk n
        · exact (hC₁ n).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
    _ = ENNReal.ofReal (1 + 2 * (Cj * Ck) + (Real.log n / β + max C₁ 0)) := by
        rw [ENNReal.ofReal_add (p := 1 + _) (by positivity) (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_mul hCj]
        simp
    _ = ENNReal.ofReal (Real.log n / β + (1 + 2 * (Cj * Ck) + max C₁ 0)) := by ring_nf

/-- **Asymptotic number of pulls of a gamma arm with two better arms.** In a run of Thompson
sampling with the Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the
stochastic bandit `Environment.bandit ν`, let the arms `i`, `j ≠ k` have gamma laws of shapes
`κ a > 0` and positive rates, with `r a > 0`. Let the means of `j` and `k` be at least `m`, for a
level `m` larger than the mean `μ_i` of `i`. Then for every `c > 1 / d_i(μ_i, m)`, the expected
number of pulls of `i` before round `n` is eventually at most `c log n`; that is,
`limsup_n E[T_i(n)] / log n ≤ 1 / d_i(μ_i, m)`. The laws of the other arms are arbitrary. -/
theorem ExpFamilyTS.integral_pullCount_eventually_le_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j k : α} (hκ : ∀ a ∈ ({i, j, k} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j, k} : Finset α), 0 < r a)
    (hν : ∀ a ∈ ({i, j, k} : Finset α), ∃ l > 0, ν a = gammaMeasure (κ a) l) (hjk : j ≠ k) {m : ℝ}
    (him : (ν i)[id] < m) (hmj : m ≤ (ν j)[id]) (hmk : m ≤ (ν k)[id]) {c : ℝ}
    (hc : ((gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] m)⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, P[fun ω ↦ (pullCount A i n ω : ℝ)] ≤ c * Real.log n := by
  have hκi := hκ i (by simp)
  have hμi : 0 < (ν i)[id] := by
    obtain ⟨l, hl, hνi⟩ := hν i (by simp)
    rw [hνi]
    exact integral_id_gammaMeasure_pos hκi hl
  have hmeans := expFamilyMeans_gammaMeasure hκi (hr i (by simp))
  refine integral_pullCount_eventually_le_of_forall_lt_expFamilyDiv h.measurable_action
    (by rwa [hmeans]) (by rw [hmeans]; exact hμi.trans him) him ?_ hc
  have h_Ioo : ∀ᶠ x in 𝓝[<] m, x ∈ Set.Ioo (ν i)[id] m := Ioo_mem_nhdsLT him
  filter_upwards [h_Ioo] with x ⟨hix, hxm⟩ β hβ hβd
  exact exists_lintegral_pullCount_le_log_div_add_gammaMeasure h hκ hr hν hjk hix
    (hxm.trans_le hmj) (hxm.trans_le hmk) hβ hβd

/-- **Asymptotic optimality of Thompson sampling with the Jeffreys prior for gamma arms, at least
two of them optimal**: a case of [KKM13, Theorem 1]. Let the law of every arm `a` be the gamma law
of shape `κ a > 0` and rate `l a > 0`, with two distinct optimal arms. The expected regret of
Thompson sampling with the Jeffreys priors of the gamma families of shapes `κ a`, generated by any
members `gammaMeasure (κ a) (r a)`, satisfies `E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`,
the Lai–Robbins constant of the gamma bandits with these shapes. -/
theorem tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure {l : α → ℝ}
    (hκ : ∀ a, 0 < κ a) (hr : ∀ a, 0 < r a) (hl : ∀ a, 0 < l a)
    (hν : ∀ a, ν a = gammaMeasure (κ a) (l a))
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {j k : α} (hjk : j ≠ k) (hj : gap ν j = 0) (hk : gap ν k = 0) :
    Tendsto (fun n : ℕ ↦ P[regret ν A n] / Real.log n) atTop
      (𝓝 (∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
        gap ν a / (gammaMeasure (κ a) (r a)).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id])) := by
  have hmem (a : α) : ν a ∈ (gammaMeasure (κ a) (r a)).expFamily id ''
      interior (integrableExpSet id (gammaMeasure (κ a) (r a))) := by
    rw [hν a]
    exact gammaMeasure_mem_image_expFamily_gammaMeasure (hκ a) (hr a) (hl a)
  have hμs (a : α) (_ : 0 < gap ν a) :
      (ν (bestArm ν))[id] ∈ (gammaMeasure (κ a) (r a)).expFamilyMeans id := by
    rw [expFamilyMeans_gammaMeasure (hκ a) (hr a),
      ← expFamilyMeans_gammaMeasure (hκ (bestArm ν)) (hr (bestArm ν))]
    exact Measure.integral_mem_expFamilyMeans_of_mem_image (hmem _)
  refine tendsto_div_of_eventually_mul_le
    ((eventually_gt_atTop 1).mono fun n hn ↦ Real.log_pos (by exact_mod_cast hn)) (fun c hc ↦ ?_)
    fun c hc ↦ ?_
  · -- the Lai–Robbins lower bound
    filter_upwards [eventually_mul_log_le_integral_regret_expFamily
      (isConsistent_expFamilyTS_jeffreysPrior_gammaMeasure hκ hr) hmem hμs hc] with n hn
    rwa [← h.integral_regret_eq_integral_trajMeasure] at hn
  · -- each suboptimal arm is compared with the optimal arms `j` and `k`
    refine integral_regret_eventually_le_of_forall_integral_pullCount_eventually_le
      h.measurable_action (.of_forall fun n ↦ Real.log_natCast_nonneg n)
      (fun a ↦ ((gammaMeasure (κ a) (r a)).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id])⁻¹)
      (fun a ha _ hc ↦ ?_) (by simpa only [div_eq_mul_inv] using hc)
    exact ExpFamilyTS.integral_pullCount_eventually_le_gammaMeasure h (fun a _ ↦ hκ a)
      (fun a _ ↦ hr a) (fun a _ ↦ ⟨l a, hl a, hν a⟩) hjk
      (by linarith [gap_eq_bestArm_sub (ν := ν) (a := a)]) (integral_eq_of_gap_eq_zero hj).le
      (integral_eq_of_gap_eq_zero hk).le hc

/-- **Thompson sampling with the Jeffreys prior is asymptotically optimal for gamma arms if and only
if the best arm is not unique.** Let the law of every arm `a`, among at least two arms, be the gamma
law of shape `κ a > 0` and rate `l a > 0`. The expected regret of Thompson sampling with the
Jeffreys priors of the gamma families of shapes `κ a`, generated by any members
`gammaMeasure (κ a) (r a)`, satisfies `E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d_a(μ_a, μ*)`, the
conclusion of [KKM13, Theorem 1], if and only if two distinct arms are optimal. -/
theorem tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure_iff [Nontrivial α]
    {l : α → ℝ} (hκ : ∀ a, 0 < κ a) (hr : ∀ a, 0 < r a) (hl : ∀ a, 0 < l a)
    (hν : ∀ a, ν a = gammaMeasure (κ a) (l a))
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P) :
    Tendsto (fun n : ℕ ↦ P[regret ν A n] / Real.log n) atTop
        (𝓝 (∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
          gap ν a / (gammaMeasure (κ a) (r a)).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id])) ↔
      ∃ j k, j ≠ k ∧ gap ν j = 0 ∧ gap ν k = 0 := by
  refine ⟨fun hlim ↦ ?_, fun ⟨j, k, hjk, hj, hk⟩ ↦
    tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure hκ hr hl hν h hjk hj hk⟩
  -- otherwise `b = bestArm ν` is the unique best arm
  by_contra! hne
  set b := bestArm ν
  have hb (a : α) (ha : a ≠ b) : (ν a)[id] < (ν b)[id] := by
    have hgap : gap ν b = 0 := by simp [b, gap_eq_bestArm_sub]
    have := (gap_nonneg (ν := ν) (a := a)).lt_of_ne' fun h0 ↦ hne a _ ha h0 hgap
    linarith [gap_eq_bestArm_sub (ν := ν) (a := a)]
  -- a second best arm `a`, and the positive excess of the regret over the Lai–Robbins constant
  obtain ⟨a, ha, hmax⟩ := (univ.erase b).exists_max_image (fun i ↦ (ν i)[id])
    ((exists_ne b).imp fun a ha ↦ mem_erase.2 ⟨ha, mem_univ a⟩)
  have hab := hb a (ne_of_mem_erase ha)
  have hμ (i : α) : 0 < (ν i)[id] := by
    rw [hν i]
    exact integral_id_gammaMeasure_pos (hκ i) (hl i)
  set q := ((ν a)[id] / (ν b)[id]) ^ κ b
  have hq0 : 0 < q := Real.rpow_pos_of_pos (div_pos (hμ a) (hμ b)) _
  have hq1 : q < 1 := Real.rpow_lt_one (div_pos (hμ a) (hμ b)).le ((div_lt_one (hμ b)).2 hab) (hκ b)
  have hexc : 0 < gap ν a * (q / (1 - q)) :=
    mul_pos (gap_pos_of_forall_lt hb (ne_of_mem_erase ha)) (div_pos hq0 (sub_pos.2 hq1))
  obtain ⟨c, hLc, hc⟩ := exists_between (lt_add_of_pos_right (∑ a ∈ univ.filter
    (fun a ↦ 0 < gap ν a), gap ν a / (gammaMeasure (κ a) (r a)).expFamilyDiv id (ν a)[id]
      (ν b)[id]) hexc)
  refine hLc.not_ge (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_mul_log_le_expFamilyTS_jeffreysPrior_regret_gammaMeasure hκ hr hl hν h
    hab (fun i hi ↦ hmax i (mem_erase.2 ⟨hi, mem_univ i⟩)) hc, eventually_gt_atTop 1]
    with n hn hn1
  exact (le_div_iff₀ (Real.log_pos (by exact_mod_cast hn1))).2 hn

end Run

section CommonShape

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {κ r : ℝ}

/-- **Counterexample to the asymptotic optimality of Thompson sampling with the Jeffreys prior**
stated in [KKM13, Theorem 1]. For at least two arms, it is false that the expected regret of
Thompson sampling with the Jeffreys prior satisfies
`E[R_n] / log n → ∑_{a : Δ_a > 0} Δ_a / d(μ_a, μ*)` on every bandit whose arms have
gamma laws of shape `κ` and positive rates, whatever the shape `κ > 0`. The Jeffreys posteriors of
the family are nevertheless proper after `s ≠ 0` observations of positive sum
(`isProbabilityMeasure_expFamilyPosterior_gammaMeasure_jeffreysPrior`). -/
theorem not_forall_tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure (hκ : 0 < κ)
    (hr : 0 < r) :
    ¬ ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
      (∀ a, ν a ∈
        (gammaMeasure κ r).expFamily id '' interior (integrableExpSet id (gammaMeasure κ r))) →
        Tendsto (fun n : ℕ ↦ (∫ ω, regret ν IT.action n ω ∂trajMeasure (expFamilyTS
          (fun _ ↦ gammaMeasure κ r) fun _ ↦ (gammaMeasure κ r).jeffreysPrior id)
            (Environment.bandit ν)) / Real.log n) atTop
          (𝓝 (∑ a ∈ univ.filter (fun a ↦ 0 < gap ν a),
            gap ν a / (gammaMeasure κ r).expFamilyDiv id (ν a)[id] (ν (bestArm ν))[id])) := by
  intro H
  -- a bandit whose arm `b` has rate `1` and the others rate `2`
  obtain ⟨b⟩ : Nonempty α := inferInstance
  set l : α → ℝ := fun a ↦ if a = b then 1 else 2
  have hl (a : α) : 0 < l a := by
    simp only [l]
    split_ifs <;> norm_num
  have (a : α) : IsProbabilityMeasure (gammaMeasure κ (l a)) :=
    isProbabilityMeasure_gammaMeasure hκ (hl a)
  set ν : Kernel α ℝ := Kernel.ofFunOfCountable fun a ↦ gammaMeasure κ (l a)
  have hν (a : α) : ν a ∈
      (gammaMeasure κ r).expFamily id '' interior (integrableExpSet id (gammaMeasure κ r)) := by
    exact gammaMeasure_mem_image_expFamily_gammaMeasure hκ hr (hl a)
  have hmean (a : α) : (ν a)[id] = κ / l a :=
    TauCeti.Probability.integral_id_gammaMeasure hκ (hl a)
  have hb (a : α) (ha : a ≠ b) : (ν a)[id] < (ν b)[id] := by
    rw [hmean, hmean]
    simp only [l, ha, ite_false, ite_true]
    linarith
  -- `b` is its unique best arm
  obtain ⟨j, k, hjk, hj, hk⟩ :=
    (tendsto_expFamilyTS_jeffreysPrior_regret_div_log_gammaMeasure_iff (fun _ ↦ hκ) (fun _ ↦ hr) hl
      (fun _ ↦ rfl) (IT.isAlgEnvSeq_trajMeasure _ _)).1 (H ν hν)
  rcases ne_or_eq j b with hjb | rfl
  · exact (gap_pos_of_forall_lt hb hjb).ne' hj
  · exact (gap_pos_of_forall_lt hb hjk.symm).ne' hk

end CommonShape

end LMLExplore.Bandits
