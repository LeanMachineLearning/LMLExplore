/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Bandits.ThompsonSampling.Basic
public import LMLExplore.Probability.Distributions.ExponentialFamily.Gamma
import LMLExplore.Bandits.ThompsonSampling.Gamma.LogarithmicRegret
import LMLExplore.Bandits.ThompsonSampling.Optimality
import LMLExplore.Probability.Distributions.Gamma

/-!
# Number of pulls of Thompson sampling with the Jeffreys prior for gamma arms

Thompson sampling with the Jeffreys prior runs against a stochastic bandit some of whose arms have
gamma laws of known shapes. This file bounds the expected number of pulls of a gamma arm `i` by the
asymptotically optimal number `log n / d_i(μ_i, μ_j)`, for a gamma arm `j` of larger mean, plus the
expected number of rounds at which `i` is played with a sampled mean at most a level `z > μ_i`.

Let `c` be a level between `μ_i` and `μ_j`. The algorithm plays `i` with a sampled mean above `c`
about `log n / d_i(μ_i, c)` times. It plays `i` with a sampled mean between `z` and `c` a bounded
number of times only, as this event requires both a sampled mean of `i` above its mean and a sampled
mean of `j` below its mean: the cost is bounded by the product of a sum over the rewards of `i` and
a sum over the rewards of `j`.

If a third gamma arm `k` has a mean larger than `μ_i`, the level `z` can be taken below the means of
`j` and `k`, and the number of rounds at which all the sampled means are at most `z` is bounded.
The number of pulls of `i` is then asymptotically optimal. Without such an arm, these rounds add a
multiple of `log n` to it (`Bandits/ThompsonSampling/Gamma/UniqueBestArm.lean`).

## Main statements

* `ExpFamilyTS.exists_lintegral_pullCount_le_log_div_add_sum_gammaMeasure`: for gamma arms `i` and
  `j` and levels `z > μ_i` and `μ_i < c < μ_j`, for every `0 < β < d_i(μ_i, c)`, `E[T_i(n)]` is at
  most `log n / β + C` plus the expected number of rounds `t < n` at which `i` is played with a
  perturbation at most `z`, for every `n`.
* `ExpFamilyTS.lintegral_pullCount_eventually_le_add_sum_gammaMeasure`: for gamma arms `i` and `j`
  with `μ_i < μ_j`, a level `z > μ_i` and `c > 1 / d_i(μ_i, μ_j)`, `E[T_i(n)]` is eventually at most
  `c log n` plus the same number of rounds, and
  `ExpFamilyTS.integral_pullCount_sub_toReal_sum_eventually_le_gammaMeasure`: the same bound between
  real numbers.
* `ExpFamilyTS.exists_lintegral_pullCount_le_log_div_add_gammaMeasure`: for gamma arms `i` and
  `j ≠ k` with `μ_i < c < μ_j` and `μ_i < μ_k`, for every `0 < β < d_i(μ_i, c)`,
  `E[T_i(n)] ≤ log n / β + C` for every `n`.
* `ExpFamilyTS.integral_pullCount_eventually_le_gammaMeasure`: for gamma arms `i` and `j ≠ k` of
  larger means than `i`, `limsup_n E[T_i(n)] / log n ≤ 1 / d_i(μ_i, μ_j)`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits
open scoped ENNReal Topology

namespace LMLExplore.Bandits.ExpFamilyTS

/-- If the arms `a` of `s` have gamma laws of shapes `κ a > 0` and positive rates, and `r a > 0`,
then their means are means of the natural exponential family of `gammaMeasure (κ i) (r i)`, for
every arm `i` of `s`. -/
private lemma integral_id_mem_expFamilyMeans_of_forall_mem {α : Type*} [MeasurableSpace α]
    {ν : Kernel α ℝ} {κ r : α → ℝ} {s : Finset α} (hκ : ∀ a ∈ s, 0 < κ a) (hr : ∀ a ∈ s, 0 < r a)
    (hν : ∀ a ∈ s, ∃ l > 0, ν a = gammaMeasure (κ a) l) {a i : α} (hi : i ∈ s) (ha : a ∈ s) :
    (ν a)[id] ∈ (gammaMeasure (κ i) (r i)).expFamilyMeans id := by
  obtain ⟨l, hl, hνa⟩ := hν a ha
  rw [hνa]
  exact integral_id_gammaMeasure_mem_expFamilyMeans (hκ i hi) (hr i hi) (hκ a ha) hl

variable {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {κ r : α → ℝ}

/-- **Number of pulls of a gamma arm with a better arm.** In a run of Thompson sampling with the
Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the stochastic bandit
`Environment.bandit ν`, let the arms `i` and `j` have gamma laws of shapes `κ a > 0` and positive
rates, with `r a > 0`. Let `z` and `c < μ_j` be levels larger than the mean `μ_i` of `i`. Then for
every `0 < β < d_i(μ_i, c)`, there is a constant `C` such that for every horizon `n`, `E[T_i(n)]` is
at most `log n / β + C` plus the expected number of rounds `t < n` at which `i` is played with a
perturbation at most `z`. The laws of the other arms are arbitrary. -/
theorem exists_lintegral_pullCount_le_log_div_add_sum_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j : α} (hκ : ∀ a ∈ ({i, j} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j} : Finset α), 0 < r a)
    (hν : ∀ a ∈ ({i, j} : Finset α), ∃ l > 0, ν a = gammaMeasure (κ a) l) {z c : ℝ}
    (hiz : (ν i)[id] < z) (hic : (ν i)[id] < c) (hcj : c < (ν j)[id]) {β : ℝ} (hβ : 0 < β)
    (hβd : β < (gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] c) :
    ∃ C : ℝ, ∀ n : ℕ, ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (Real.log n / β + C) + ∑ t ∈ range n, ∫⁻ ω, Measure.pi (expFamilyTSLaw
        (fun a ↦ gammaMeasure (κ a) (r a)) (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t
          (history O A R t ω)) {θ | argmax θ = i ∧ θ i ≤ (z : EReal)} ∂P := by
  have hji : j ≠ i := by
    rintro rfl
    exact (hic.trans hcj).false
  have hi : i ∈ ({i, j} : Finset α) := by simp
  have hj : j ∈ ({i, j} : Finset α) := by simp
  choose! l hl hν using hν
  rw [hν i hi, integral_id_gammaMeasure_eq_div (hκ i hi) (hl i hi)] at hiz hic hβd
  rw [hν j hj, integral_id_gammaMeasure_eq_div (hκ j hj) (hl j hj)] at hcj
  have hc : 0 < c := (div_pos (hκ i hi) (hl i hi)).trans hic
  -- Step 1: the rounds at which the perturbation of `i` exceeds `c`
  obtain ⟨C₁, hC₁⟩ :=
    exists_sum_streamMeasure_inv_lt_expFamilyTSStackLaw_gammaMeasure_jeffreysPrior_Ioi_le (hκ i hi)
      (hr i hi) (hl i hi) (hν i hi) hic hβ hβd
  -- Step 2: the rounds at which it is between `z` and `c`
  obtain ⟨C₂, hC₂, hC₂n⟩ :=
    exists_sum_lintegral_streamMeasure_inv_expFamilyTSStackLaw_gammaMeasure_Ioi_sub_one_rpow_le
      (p := 2⁻¹) (hκ j hj) (hr j hj) (hl j hj) (hν j hj) hc hcj (by norm_num) (by norm_num)
  obtain ⟨C₃, hC₃, hC₃n⟩ :=
    exists_sum_lintegral_streamMeasure_expFamilyTSStackLaw_gammaMeasure_Ioi_rpow_le
      (p := 2⁻¹) (hκ i hi) (hr i hi) (hl i hi) (hν i hi) hiz (by norm_num)
  have h' := h
  rw [expFamilyTS_def] at h'
  have hmid (n : ℕ) := PerturbedLeader.sum_lintegral_measure_pi_argmax_eq_and_le_le_add_mul h'
    (fun a ↦ expFamilyTSStackLaw (gammaMeasure (κ a) (r a))
      ((gammaMeasure (κ a) (r a)).jeffreysPrior id))
    (fun a ↦ measurable_expFamilyTSStackLaw _ _) (fun t x a ↦ expFamilyTSLaw_def _ _ t x.1 a)
    hji z c n
  -- Step 3: the sum of the bounds
  refine ⟨1 + 2 * (C₂ * C₃) + max C₁ 0, fun n ↦ ?_⟩
  have hL : 0 ≤ Real.log n / β := div_nonneg (Real.log_natCast_nonneg n) hβ.le
  have hC₁0 : 0 ≤ max C₁ 0 := le_max_right _ _
  set D := ∑ t ∈ range n, ∫⁻ ω, Measure.pi (expFamilyTSLaw
    (fun a ↦ gammaMeasure (κ a) (r a)) (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t
      (history O A R t ω)) {θ | argmax θ = i ∧ θ i ≤ (z : EReal)} ∂P
  calc ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P
      ≤ 1 + (D + 2 * (ENNReal.ofReal C₂ * ENNReal.ofReal C₃)) +
          ENNReal.ofReal (Real.log n / β + max C₁ 0) := by
        refine (lintegral_pullCount_le_sum_lintegral_add_sum h i c n).trans ?_
        gcongr
        · refine (hmid n).trans ?_
          gcongr
          · exact hC₂n n
          · exact hC₃n n
        · exact (hC₁ n).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
    _ = ENNReal.ofReal (1 + 2 * (C₂ * C₃) + (Real.log n / β + max C₁ 0)) + D := by
        have hsum : ENNReal.ofReal (1 + 2 * (C₂ * C₃)) =
            1 + 2 * (ENNReal.ofReal C₂ * ENNReal.ofReal C₃) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_mul hC₂, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        rw [ENNReal.ofReal_add (by positivity) (add_nonneg hL hC₁0), hsum]
        ring
    _ = ENNReal.ofReal (Real.log n / β + (1 + 2 * (C₂ * C₃) + max C₁ 0)) + D := by ring_nf

/-- **Asymptotic number of pulls of a gamma arm with a better arm.** In a run of Thompson sampling
with the Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the stochastic bandit
`Environment.bandit ν`, let the arms `i` and `j` have gamma laws of shapes `κ a > 0` and positive
rates, with `r a > 0` and means `μ_i < μ_j`, and let `z > μ_i` be a level. Then for every
`c > 1 / d_i(μ_i, μ_j)`, for every large `n`, `E[T_i(n)]` is at most `c log n` plus the expected
number of rounds `t < n` at which `i` is played with a perturbation at most `z`. The laws of the
other arms are arbitrary. -/
theorem lintegral_pullCount_eventually_le_add_sum_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j : α} (hκ : ∀ a ∈ ({i, j} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j} : Finset α), 0 < r a)
    (hν : ∀ a ∈ ({i, j} : Finset α), ∃ l > 0, ν a = gammaMeasure (κ a) l) {z : ℝ}
    (hiz : (ν i)[id] < z) (hij : (ν i)[id] < (ν j)[id]) {c : ℝ}
    (hc : ((gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν j)[id])⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (c * Real.log n) + ∑ t ∈ range n, ∫⁻ ω, Measure.pi (expFamilyTSLaw
        (fun a ↦ gammaMeasure (κ a) (r a)) (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t
          (history O A R t ω)) {θ | argmax θ = i ∧ θ i ≤ (z : EReal)} ∂P := by
  have hmem {a : α} (ha : a ∈ ({i, j} : Finset α)) :=
    integral_id_mem_expFamilyMeans_of_forall_mem (i := i) hκ hr hν (by simp) ha
  simp_rw [← tsub_le_iff_right]
  refine Measure.eventually_le_mul_log_of_forall_lt_expFamilyDiv (hmem (by simp)) (hmem (by simp))
    hij ?_ hc
  have h_Ioo : ∀ᶠ x in 𝓝[<] (ν j)[id], x ∈ Set.Ioo (ν i)[id] (ν j)[id] := Ioo_mem_nhdsLT hij
  filter_upwards [h_Ioo] with x ⟨hix, hxj⟩ β hβ hβd
  simpa only [tsub_le_iff_right] using
    exists_lintegral_pullCount_le_log_div_add_sum_gammaMeasure h hκ hr hν hiz hix hxj hβ hβd

/-- **Asymptotic number of pulls of a gamma arm with a better arm**, in real form. In the setting of
`lintegral_pullCount_eventually_le_add_sum_gammaMeasure`, for every `c > 1 / d_i(μ_i, μ_j)`, for
every large `n`, `E[T_i(n)]` minus the expected number of rounds `t < n` at which `i` is played with
a perturbation at most `z` is at most `c log n`. -/
theorem integral_pullCount_sub_toReal_sum_eventually_le_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j : α} (hκ : ∀ a ∈ ({i, j} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j} : Finset α), 0 < r a)
    (hν : ∀ a ∈ ({i, j} : Finset α), ∃ l > 0, ν a = gammaMeasure (κ a) l) {z : ℝ}
    (hiz : (ν i)[id] < z) (hij : (ν i)[id] < (ν j)[id]) {c : ℝ}
    (hc : ((gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν j)[id])⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, P[fun ω ↦ (pullCount A i n ω : ℝ)] -
      (∑ t ∈ range n, ∫⁻ ω, Measure.pi (expFamilyTSLaw
        (fun a ↦ gammaMeasure (κ a) (r a)) (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t
          (history O A R t ω)) {θ | argmax θ = i ∧ θ i ≤ (z : EReal)} ∂P).toReal ≤
      c * Real.log n := by
  have hmem {a : α} (ha : a ∈ ({i, j} : Finset α)) :=
    integral_id_mem_expFamilyMeans_of_forall_mem (i := i) hκ hr hν (by simp) ha
  have hc0 : 0 ≤ c :=
    (inv_nonneg.2 (Measure.expFamilyDiv_nonneg (hmem (by simp)) (hmem (by simp)))).trans hc.le
  filter_upwards [lintegral_pullCount_eventually_le_add_sum_gammaMeasure h hκ hr hν hiz hij hc]
    with n hn
  have hL : 0 ≤ c * Real.log n := mul_nonneg hc0 (Real.log_natCast_nonneg n)
  -- each term of the sum is the expectation of a probability
  have htop := ENNReal.sum_ne_top.2 fun t (_ : t ∈ range n) ↦
    (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal (μ := P)
      (f := fun ω ↦ Measure.pi (expFamilyTSLaw (fun a ↦ gammaMeasure (κ a) (r a))
        (fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) t (history O A R t ω))
          {θ | argmax θ = i ∧ θ i ≤ (z : EReal)}) ⟨1, fun ω ↦ by simpa using prob_le_one⟩).ne
  rw [lintegral_pullCount_eq_ofReal_integral h.measurable_action, ← ENNReal.ofReal_toReal htop,
    ← ENNReal.ofReal_add hL ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hL ENNReal.toReal_nonneg)] at hn
  linarith

/-- **Number of pulls of a gamma arm with two better arms.** In a run of Thompson sampling with the
Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the stochastic bandit
`Environment.bandit ν`, let the arms `i`, `j ≠ k` have gamma laws of shapes `κ a > 0` and positive
rates, with `r a > 0`. Let the means of `j` and `k` be larger than the mean `μ_i` of `i`, and let
`c` be a level between `μ_i` and the mean of `j`. Then for every `0 < β < d_i(μ_i, c)`, there is a
constant `C` such that `E[T_i(n)] ≤ log n / β + C` for every horizon `n`. The laws of the other arms
are arbitrary. -/
theorem exists_lintegral_pullCount_le_log_div_add_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j k : α} (hκ : ∀ a ∈ ({i, j, k} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j, k} : Finset α), 0 < r a)
    (hν : ∀ a ∈ ({i, j, k} : Finset α), ∃ l > 0, ν a = gammaMeasure (κ a) l) (hjk : j ≠ k) {c : ℝ}
    (hic : (ν i)[id] < c) (hcj : c < (ν j)[id]) (hik : (ν i)[id] < (ν k)[id]) {β : ℝ} (hβ : 0 < β)
    (hβd : β < (gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] c) :
    ∃ C : ℝ, ∀ n : ℕ,
      ∫⁻ ω, (pullCount A i n ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (Real.log n / β + C) := by
  have hij (a : α) (ha : a ∈ ({i, j} : Finset α)) : a ∈ ({i, j, k} : Finset α) := by
    simp only [mem_insert, mem_singleton] at ha ⊢
    tauto
  have hjk' (a : α) (ha : a ∈ ({j, k} : Finset α)) : a ∈ ({i, j, k} : Finset α) :=
    mem_insert_of_mem ha
  -- a level `z` between the mean of `i` and the means of `j` and `k`
  obtain ⟨z, hiz, hz⟩ := exists_between (lt_min (hic.trans hcj) hik)
  obtain ⟨hzj, hzk⟩ := lt_min_iff.1 hz
  obtain ⟨C₁, hC₁⟩ := exists_lintegral_pullCount_le_log_div_add_sum_gammaMeasure h
    (fun a ha ↦ hκ a (hij a ha)) (fun a ha ↦ hr a (hij a ha)) (fun a ha ↦ hν a (hij a ha)) hiz hic
    hcj hβ hβd
  -- the number of rounds at which no perturbation exceeds `z` is bounded
  choose! l hl hν using hν
  have hi : i ∈ ({i, j, k} : Finset α) := by simp
  have hz0 : 0 < z := by
    refine LT.lt.trans ?_ hiz
    rw [hν i hi]
    exact integral_id_gammaMeasure_pos (hκ i hi) (hl i hi)
  obtain ⟨C₂, hC₂, hC₂n⟩ := exists_sum_lintegral_measure_pi_forall_le_le_gammaMeasure h hjk
    (fun a ha ↦ hκ a (hjk' a ha)) (fun a ha ↦ hr a (hjk' a ha)) (fun a ha ↦ hl a (hjk' a ha))
    (fun a ha ↦ hν a (hjk' a ha)) hz0 fun a ha ↦ by
      rw [← integral_id_gammaMeasure_eq_div (hκ a (hjk' a ha)) (hl a (hjk' a ha)),
        ← hν a (hjk' a ha)]
      rcases mem_insert.1 ha with rfl | ha
      · exact hzj
      · rwa [mem_singleton.1 ha]
  refine ⟨max C₁ 0 + C₂, fun n ↦ (hC₁ n).trans ?_⟩
  have hL : 0 ≤ Real.log n / β := div_nonneg (Real.log_natCast_nonneg n) hβ.le
  rw [← add_assoc, ENNReal.ofReal_add (add_nonneg hL (le_max_right _ _)) hC₂]
  gcongr
  · exact le_max_left _ _
  · exact (sum_le_sum fun t _ ↦ lintegral_mono fun ω ↦ measure_argmax_eq_and_le_le _ i _).trans
      (hC₂n n)

/-- **Asymptotic number of pulls of a gamma arm with two better arms.** In a run of Thompson
sampling with the Jeffreys priors of the families of `gammaMeasure (κ a) (r a)` against the
stochastic bandit `Environment.bandit ν`, let the arms `i`, `j ≠ k` have gamma laws of shapes
`κ a > 0` and positive rates, with `r a > 0`. Let the means of `j` and `k` be larger than the mean
`μ_i` of `i`. Then for every `c > 1 / d_i(μ_i, μ_j)`, the expected number of pulls of `i` before
round `n` is eventually at most `c log n`; that is,
`limsup_n E[T_i(n)] / log n ≤ 1 / d_i(μ_i, μ_j)`. The laws of the other arms are arbitrary. -/
theorem integral_pullCount_eventually_le_gammaMeasure
    (h : IsAlgEnvSeq O A R (expFamilyTS (fun a ↦ gammaMeasure (κ a) (r a))
      fun a ↦ (gammaMeasure (κ a) (r a)).jeffreysPrior id) (Environment.bandit ν) P)
    {i j k : α} (hκ : ∀ a ∈ ({i, j, k} : Finset α), 0 < κ a)
    (hr : ∀ a ∈ ({i, j, k} : Finset α), 0 < r a)
    (hν : ∀ a ∈ ({i, j, k} : Finset α), ∃ l > 0, ν a = gammaMeasure (κ a) l) (hjk : j ≠ k)
    (hij : (ν i)[id] < (ν j)[id]) (hik : (ν i)[id] < (ν k)[id]) {c : ℝ}
    (hc : ((gammaMeasure (κ i) (r i)).expFamilyDiv id (ν i)[id] (ν j)[id])⁻¹ < c) :
    ∀ᶠ n : ℕ in atTop, P[fun ω ↦ (pullCount A i n ω : ℝ)] ≤ c * Real.log n := by
  have hmem {a : α} (ha : a ∈ ({i, j, k} : Finset α)) :=
    integral_id_mem_expFamilyMeans_of_forall_mem (i := i) hκ hr hν (by simp) ha
  refine integral_pullCount_eventually_le_of_forall_lt_expFamilyDiv h.measurable_action
    (hmem (by simp)) (hmem (by simp)) hij ?_ hc
  have h_Ioo : ∀ᶠ x in 𝓝[<] (ν j)[id], x ∈ Set.Ioo (ν i)[id] (ν j)[id] := Ioo_mem_nhdsLT hij
  filter_upwards [h_Ioo] with x ⟨hix, hxj⟩ β hβ hβd
  exact exists_lintegral_pullCount_le_log_div_add_gammaMeasure h hκ hr hν hjk hix hxj hik hβ hβd

end LMLExplore.Bandits.ExpFamilyTS
