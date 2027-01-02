/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.EvidenceStopping
public import LMLExplore.Identification.Task.BestArm.Gaussian.Basic
public import LMLExplore.Probability.Distributions.Gaussian.OneSidedMixture
import LMLExplore.Algebra.Order.Field.Basic
import LMLExplore.SequentialLearning.FiniteActions
import LMLExplore.SequentialLearning.StoppedNoise
import LMLExplore.SequentialLearning.SumRewards
import TauCeti.Analysis.Real.Sqrt

/-!
# Explicit evidences for Gaussian best arm identification

For best arm identification with arms of means `μ c` and known variances `v c`, this file gives
evidences that are explicit functions of the numbers of pulls `N c` and of the sums of the rewards
`S c` [EVR26, Note 67, Section 6]. Let `U s t = ∫ exp (g⁺ s - (g⁺)² t / 2) d𝒩(0, 1)(g)` be the
one-sided Gaussian mixture (`LMLExplore.oneSidedGaussianMixture`), which has a closed form with the
cumulative distribution function of the standard Gaussian law. For two arms `i ≠ j` and a real
number `m`, the evidence of the pair `(i, j)` at `m`,
`U ((S i - N i m) / √(v i)) (N i) * U ((N j m - S j) / √(v j)) (N j)`,
is large if the rewards of `i` are above `m` and those of `j` are below `m`. The evidence for the
answer `i` is its infimum over `j ≠ i` and `m`.

These evidences are valid: if `μ i ≤ μ j`, then for `m ∈ [μ i, μ j]` the evidence of the pair
`(i, j)` at `m` has expectation at most `1` at every stopping time, for every sampling rule. This
only uses that the rewards of the arm `c` are `v c`-sub-Gaussian. So the evidences are a certificate
system for the sub-Gaussian bandits, and the rule that stops when the evidence of some answer
reaches `(K - 1) / δ`, for `K` arms, is `δ`-correct.

They are also nearly as large as the generalized likelihood ratio. Let `μ̂` be the vector of the
empirical means after `n` rounds, with largest coordinate `μ̂ i`, and let
`Z j = N i N j (μ̂ i - μ̂ j)² / (2 (v i N j + v j N i))` be the generalized log-likelihood ratio
statistic of the pair `(i, j)`. The logarithm of the evidence of the pair `(i, j)` is at least
`Z j - (μ̂ i - μ̂ j)² / (2 min (v i) (v j)) - log (2 (n + 2))` at every `m`. The minimum of `Z j`
over `j ≠ i` is the cost `D(μ̂, N, ¬i)` of the alternatives to `i`. Hence the rule with threshold
`c` has stopped after `n` rounds (`stoppingTime_evidenceAlg_le`) if this cost is at least
`log c + log (2 (n + 2)) + max_j (μ̂ i - μ̂ j)² / (2 min (v i) (v j))`.

## Main definitions

* `LMLExplore.Identification.gaussianBaiPairEvidence v i j m`: the evidence of the pair `(i, j)` at
  `m`, a function of the history.
* `LMLExplore.Identification.gaussianBaiEvidence v i`: the evidence for the answer `i`, the infimum
  over `j ≠ i` and `m` of the evidences of the pairs.

## Main statements

In the namespace `LMLExplore.Identification`:

* `setLIntegral_stoppedHistMeasure_gaussianBaiPairEvidence_le_one`: if the rewards of the arms
  `i ≠ j` are sub-Gaussian with parameters `v i` and `v j` around `mi` and `mj`, and
  `mi ≤ m ≤ mj`, then the evidence of the pair `(i, j)` at `m` has expectation at most `1` at the
  history stopped by any measurable rule, on the event that the rule stops.
* `isCertificate_gaussianBaiEvidence`: for countably many arms, the evidences are a certificate
  system along every sampling rule, for bandits with `v c`-sub-Gaussian arms.
* `isDeltaCorrectOnStop_evidenceAlg_gaussianBaiEvidence`: for `K` arms, `v c`-sub-Gaussian, and
  `0 ≤ δ`, the evidence stopping rule with threshold `(K - 1) / δ` is `δ`-correct when it stops.
* `ofReal_exp_le_gaussianBaiPairEvidence`: the lower bound on the evidence of a pair `(i, j)` with
  `μ̂ j ≤ μ̂ i` and nonzero variances.
* `ofReal_exp_le_gaussianBaiEvidence`: for finitely many arms with nonzero variances and `i` with
  the largest empirical mean, the evidence for `i` is at least `exp b` if the cost of the
  alternatives to `i` at `μ̂` is at least `b + B + log (2 (n + 2))`, for a bound `B` on
  `(μ̂ i - μ̂ j)² / (2 min (v i) (v j))`, `j ≠ i`.

## Implementation notes

For an arm `c` with `v c = 0` or that has not been pulled, a factor of the evidence does not depend
on `m`, by the convention `x / 0 = 0`. The validity of the evidences holds with these conventions,
and the lower bounds hold for arms that have not been pulled, with empirical mean `0`.

The definitions are adapted from `EValuesResearch/Results/SecondOrderIdentification/Basic.lean`, the
lower bounds from `EValuesResearch/Results/SecondOrderIdentification/ExplicitEvidence.lean` and the
correctness from `EValuesResearch/Results/SecondOrderIdentification/DTracking.lean`, in
`RemyDegenne/evalues_research` at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*, Section 6.
-/

public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α : Type*} {mα : MeasurableSpace α} [DecidableEq α] {v : α → ℝ≥0} {i j : α}

/-! ### The evidences -/

/-- The **evidence of the pair `(i, j)` at `m`**, for arms of known variances `v c`
[EVR26, Note 67, Section 6]: the product of the one-sided Gaussian mixtures of the normalized noises
`(S i - N i m) / √(v i)` and `(N j m - S j) / √(v j)` of the two arms around `m`, where `N c` and
`S c` are the number of pulls and the sum of the rewards of the arm `c` in the history. It is large
if the rewards of `i` are above `m` and those of `j` are below `m`. -/
noncomputable def gaussianBaiPairEvidence (v : α → ℝ≥0) (i j : α) (m : ℝ)
    (x : Σ n, Hist Unit α ℝ n) : ℝ≥0∞ :=
  oneSidedGaussianMixture ((sumRewards' x.1 x.2 i - pullCount' x.1 x.2 i * m) / √(v i))
      (pullCount' x.1 x.2 i) *
    oneSidedGaussianMixture ((pullCount' x.1 x.2 j * m - sumRewards' x.1 x.2 j) / √(v j))
      (pullCount' x.1 x.2 j)

/-- The defining formula of `gaussianBaiPairEvidence`. -/
lemma gaussianBaiPairEvidence_def (v : α → ℝ≥0) (i j : α) (m : ℝ) (x : Σ n, Hist Unit α ℝ n) :
    gaussianBaiPairEvidence v i j m x =
      oneSidedGaussianMixture ((sumRewards' x.1 x.2 i - pullCount' x.1 x.2 i * m) / √(v i))
          (pullCount' x.1 x.2 i) *
        oneSidedGaussianMixture ((pullCount' x.1 x.2 j * m - sumRewards' x.1 x.2 j) / √(v j))
          (pullCount' x.1 x.2 j) := (rfl)

/-- The evidence of a pair of arms at `m` is a measurable function of the history. -/
@[fun_prop]
lemma measurable_gaussianBaiPairEvidence [MeasurableSingletonClass α] (v : α → ℝ≥0) (i j : α)
    (m : ℝ) : Measurable (gaussianBaiPairEvidence v i j m) := by
  rw [funext (gaussianBaiPairEvidence_def v i j m)]
  have hN (a : α) : Measurable fun x : Σ n, Hist Unit α ℝ n ↦ (pullCount' x.1 x.2 a : ℝ) :=
    measurable_from_nat.comp (measurable_sigma_pullCount' a)
  exact (measurable_oneSidedGaussianMixture.comp (.prodMk (by fun_prop) (hN i))).mul
    (measurable_oneSidedGaussianMixture.comp (.prodMk (by fun_prop) (hN j)))

/-- The evidence of a pair of arms at `m` is continuous in `m`. -/
@[fun_prop]
lemma continuous_gaussianBaiPairEvidence (v : α → ℝ≥0) (i j : α) (x : Σ n, Hist Unit α ℝ n) :
    Continuous fun m ↦ gaussianBaiPairEvidence v i j m x := by
  simp only [gaussianBaiPairEvidence_def]
  have hN (a : α) : (-1 : ℝ) < pullCount' x.1 x.2 a := neg_one_lt_zero.trans_le (Nat.cast_nonneg _)
  exact ((continuous_oneSidedGaussianMixture (hN i)).comp (by fun_prop)).ennreal_mul
    ((continuous_oneSidedGaussianMixture (hN j)).comp (by fun_prop))
    (fun _ ↦ .inr (oneSidedGaussianMixture_ne_top (hN j) _))
    (fun _ ↦ .inr (oneSidedGaussianMixture_ne_top (hN i) _))

/-- The **explicit evidence for the answer `i`** of best arm identification with arms of known
variances `v c` [EVR26, Note 67, Section 6]: the infimum over the arms `j ≠ i` and the real numbers
`m` of the evidences of the pairs `(i, j)` at `m`. It is `∞` if `i` is the only arm. -/
noncomputable def gaussianBaiEvidence (v : α → ℝ≥0) (i : α) (x : Σ n, Hist Unit α ℝ n) : ℝ≥0∞ :=
  ⨅ (j) (_ : j ≠ i) (m : ℝ), gaussianBaiPairEvidence v i j m x

/-- The defining formula of `gaussianBaiEvidence`. -/
lemma gaussianBaiEvidence_def (v : α → ℝ≥0) (i : α) (x : Σ n, Hist Unit α ℝ n) :
    gaussianBaiEvidence v i x =
      ⨅ (j) (_ : j ≠ i) (m : ℝ), gaussianBaiPairEvidence v i j m x := (rfl)

/-- The evidence for the answer `i` is at most the evidence of every pair `(i, j)`, `j ≠ i`, at
every `m`. -/
lemma gaussianBaiEvidence_le (v : α → ℝ≥0) (hij : j ≠ i) (m : ℝ) (x : Σ n, Hist Unit α ℝ n) :
    gaussianBaiEvidence v i x ≤ gaussianBaiPairEvidence v i j m x :=
  iInf₂_le_of_le j hij (iInf_le _ m)

/-- For countably many arms, the evidence for an answer is a measurable function of the history. -/
@[fun_prop]
lemma measurable_gaussianBaiEvidence [Countable α] [MeasurableSingletonClass α] (v : α → ℝ≥0)
    (i : α) : Measurable (gaussianBaiEvidence v i) := by
  rw [funext (gaussianBaiEvidence_def v i)]
  refine .iInf fun j ↦ .iInf fun _ ↦ ?_
  -- by continuity, the infimum over the reals is the infimum over a countable dense set
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
  have := hDc.to_subtype
  simp_rw [← hDd.ciInf' (continuous_gaussianBaiPairEvidence v i j _)]
  exact .iInf fun m ↦ measurable_gaussianBaiPairEvidence v i j m

/-! ### Validity -/

/-- The exponent of a one-sided mixture of the normalized sum `s / √v`, at a value `c ≥ 0` of the
positive part of the Gaussian variable, is at most the exponent of the sub-Gaussian bound with
parameter `c / √v` for any sum `s' ≥ s`. -/
private lemma mul_div_sqrt_sub_le {c s s' N : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N) (hs : s ≤ s') (v : ℝ≥0) :
    c * (s / √v) - c ^ 2 * N / 2 ≤ c / √v * s' - N * (v * (c / √v) ^ 2 / 2) := by
  have h : v * (c / √v) ^ 2 ≤ c ^ 2 := by
    rcases eq_or_ne v 0 with rfl | hv
    · simpa using sq_nonneg c
    · rw [div_pow, Real.sq_sqrt v.coe_nonneg, mul_div_cancel₀ _ (NNReal.coe_ne_zero.2 hv)]
  have h1 : c / √v * s ≤ c / √v * s' := by gcongr
  have h2 : N * (v * (c / √v) ^ 2) ≤ N * c ^ 2 := by gcongr
  calc c * (s / √v) - c ^ 2 * N / 2 = c / √v * s - N * c ^ 2 / 2 := by ring
  _ ≤ _ := by linarith

/-- **Validity of the evidence of a pair of arms.** Let the rewards of two arms `i ≠ j` be
sub-Gaussian with parameters `v i` and `v j` around `mi` and `mj`, with `mi ≤ m ≤ mj`. Run an
algorithm against the bandit `κ` until the stopping rule `S` stops. Then the evidence of the pair
`(i, j)` at `m` has expectation at most `1` at the stopped history, on the event that the rule
stops. -/
theorem setLIntegral_stoppedHistMeasure_gaussianBaiPairEvidence_le_one [MeasurableSingletonClass α]
    {κ : Kernel α ℝ} [IsMarkovKernel κ] {alg : Algorithm Unit α ℝ} {S : Set (Σ n, Hist Unit α ℝ n)}
    (hij : j ≠ i) {mi mj m : ℝ} (hi : HasSubgaussianMGF (fun y ↦ y - mi) (v i) (κ i))
    (hj : HasSubgaussianMGF (fun y ↦ y - mj) (v j) (κ j)) (him : mi ≤ m) (hmj : m ≤ mj)
    (hS : MeasurableSet S) :
    ∫⁻ x in S, gaussianBaiPairEvidence v i j m x
      ∂stoppedHistMeasure alg (Environment.bandit κ) S ≤ 1 := by
  -- the evidence is at most a mixture, over two independent standard Gaussian variables, of the
  -- exponentials of the noises of `i` and `j` with parameters `g₁⁺ / √(v i)` and `-g₂⁺ / √(v j)`
  set γ := gaussianReal 0 1
  set θ : ℝ × ℝ → α → ℝ := fun g a ↦
    if a = i then max g.1 0 / √(v i) else -(max g.2 0 / √(v j)) with hθ
  refine (lintegral_mono fun x ↦ ?_).trans
    ((setLIntegral_stoppedHistMeasure_lintegral_exp_sum_sumRewards'_sub_le (alg := alg) (κ := κ)
      (π := γ.prod γ) (s := {i, j}) (m := fun a ↦ if a = i then mi else mj) (v := v) (θ := θ)
      (by simp [hij, hi, hj]) ?_ hS).trans_eq measure_univ)
  · rw [gaussianBaiPairEvidence_def, oneSidedGaussianMixture_def, oneSidedGaussianMixture_def,
      ← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    refine lintegral_mono fun g ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_pair hij.symm]
    simp only [hθ, ite_true, ite_eq_right hij]
    gcongr ENNReal.ofReal (Real.exp (?_ + ?_))
    · refine mul_div_sqrt_sub_le (le_max_right _ _) (Nat.cast_nonneg _) ?_ _
      gcongr
    · refine (mul_div_sqrt_sub_le (le_max_right _ _) (Nat.cast_nonneg _)
        (s' := pullCount' x.1 x.2 j * mj - sumRewards' x.1 x.2 j) ?_ _).trans_eq (by ring)
      gcongr
  · intro a _
    by_cases ha : a = i <;> simp only [hθ, ha, ite_true, ite_false] <;> fun_prop

section Certificate

variable [MeasurableSingletonClass α] {Θ : Type*} {ν : Θ → Kernel α ℝ} [∀ θ, IsMarkovKernel (ν θ)]
  {mean : Θ → α → ℝ}

/-- **The explicit evidences are a certificate system** for best arm identification with countably
many sub-Gaussian arms, along every sampling rule: suppose that, for every model `θ` with a unique
best arm, the rewards of each arm `a` are `v a`-sub-Gaussian around `mean θ a`. Then the evidence
for the answer `i` is an e-process for the alternatives to `i`. Gaussian arms of variances `v a`
satisfy the hypothesis (`hasSubgaussianMGF_sub_of_hasLaw_gaussianReal`). -/
theorem isCertificate_gaussianBaiEvidence [Countable α]
    (hν : ∀ θ ∈ (baiTask ν mean).M, ∀ a, HasSubgaussianMGF (fun y ↦ y - mean θ a) (v a) (ν θ a))
    (alg : Algorithm Unit α ℝ) :
    (baiTask ν mean).IsCertificate alg (gaussianBaiEvidence v) := by
  refine IdentTask.isCertificate_iff.2 fun i ↦ IdentTask.isAltEProcess_iff.2
    ⟨measurable_gaussianBaiEvidence v i, ?_⟩
  rintro _ ⟨θ, hθ, S, hS, rfl⟩
  obtain ⟨hθM, hi⟩ := (IdentTask.mem_alt_iff _).1 hθ
  -- some other arm `j` has a mean at least that of `i`, and the evidence for `i` is at most that of
  -- the pair `(i, j)` at the mean of `j`
  obtain ⟨j, hji, hij⟩ : ∃ j ≠ i, mean θ i ≤ mean θ j := by simpa using hi
  exact (lintegral_mono fun x ↦ gaussianBaiEvidence_le v hji (mean θ j) x).trans
    (setLIntegral_stoppedHistMeasure_gaussianBaiPairEvidence_le_one hji
      (by simpa using hν θ hθM i) (by simpa using hν θ hθM j) hij le_rfl hS)

/-- **Correctness of the explicit evidence stopping rule** [EVR26, Note 67, Section 6]. Consider
best arm identification with `K` arms such that, for every model `θ` with a unique best arm, the
rewards of each arm `a` are `v a`-sub-Gaussian around `mean θ a`. For every sampling rule and
`0 ≤ δ`, the rule that stops when the explicit evidence for some arm is at least `(K - 1) / δ`, and
answers the arm with the largest evidence, is `δ`-correct when it stops. -/
theorem isDeltaCorrectOnStop_evidenceAlg_gaussianBaiEvidence [Fintype α] [Nonempty α]
    (hν : ∀ θ ∈ (baiTask ν mean).M, ∀ a, HasSubgaussianMGF (fun y ↦ y - mean θ a) (v a) (ν θ a))
    (alg : Algorithm Unit α ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (baiTask ν mean).IsDeltaCorrectOnStop (evidenceAlg alg (gaussianBaiEvidence v)
      (measurable_gaussianBaiEvidence v)
      (((Fintype.card α - 1 : ℕ) : ℝ≥0∞) / ENNReal.ofReal δ)) δ :=
  (isCertificate_gaussianBaiEvidence hν alg).isDeltaCorrectOnStop_evidenceAlg
    (fun θ _ ↦ (subsingleton_correct_baiTask ν mean θ).measurableSet)
    (fun _ hθ ↦ by simpa [Set.Nonempty] using hθ) hδ

end Certificate

/-! ### Comparison with the generalized likelihood ratio -/

/-- For `N` pulls of an arm of variance `v` and a deviation `y` of its empirical mean, the exponent
`((N y / √v)⁺)² / (2 (1 + N))` of the lower bound on the one-sided mixture is at least
`(N - 1) c² / (2 v)` for `0 ≤ c ≤ y⁺`. -/
private lemma mul_sq_div_sub_sq_div_le {N v c y : ℝ} (hN : 0 ≤ N) (hv : 0 < v) (hc : 0 ≤ c)
    (hcy : c ≤ max y 0) :
    N * c ^ 2 / (2 * v) - c ^ 2 / (2 * v) ≤ max (N * y / √v) 0 ^ 2 / (2 * (1 + N)) := by
  have h : N * c / √v ≤ max (N * y / √v) 0 := by
    rcases le_max_iff.1 hcy with h | h
    · exact le_max_of_le_left (by gcongr)
    · exact le_max_of_le_right (by simp [le_antisymm h hc])
  calc N * c ^ 2 / (2 * v) - c ^ 2 / (2 * v)
  _ ≤ (N * c / √v) ^ 2 / (2 * (1 + N)) := by
    rw [div_pow, Real.sq_sqrt hv.le, div_div, ← sub_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hv.le (sq_nonneg c)]
  _ ≤ _ := by gcongr

/-- For `N` and `M` pulls of two arms of variances `v₁` and `v₂`, with empirical means `q ≤ p`, the
sum of the exponents of the lower bounds on the one-sided mixtures of the two arms around `m` is at
least `N M (p - q)² / (2 (v₁ M + v₂ N)) - (p - q)² / (2 min v₁ v₂)`. -/
private lemma mul_mul_sub_sq_div_sub_le {N M v₁ v₂ p q : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hqp : q ≤ p) (m : ℝ) :
    N * M * (p - q) ^ 2 / (2 * (v₁ * M + v₂ * N)) - (p - q) ^ 2 / (2 * min v₁ v₂) ≤
      max (N * (p - m) / √v₁) 0 ^ 2 / (2 * (1 + N)) +
        max (M * (m - q) / √v₂) 0 ^ 2 / (2 * (1 + M)) := by
  -- split `p - q` into `c ≤ (p - m)⁺` and `d ≤ (m - q)⁺`
  obtain ⟨c, d, hc, hd, hcd, hcp, hdq⟩ : ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ c + d = p - q ∧
      c ≤ max (p - m) 0 ∧ d ≤ max (m - q) 0 := by
    rcases le_total (p - q) (max (p - m) 0) with h | h
    · exact ⟨p - q, 0, sub_nonneg.2 hqp, le_rfl, add_zero _, h, le_max_right _ _⟩
    · refine ⟨max (p - m) 0, p - q - max (p - m) 0, le_max_right _ _, sub_nonneg.2 h,
        add_sub_cancel _ _, le_rfl, le_max_of_le_left ?_⟩
      linarith [le_max_left (p - m) 0]
  have hmin : 0 < min v₁ v₂ := lt_min hv₁ hv₂
  have h_min : c ^ 2 / (2 * v₁) + d ^ 2 / (2 * v₂) ≤ (c + d) ^ 2 / (2 * min v₁ v₂) :=
    calc c ^ 2 / (2 * v₁) + d ^ 2 / (2 * v₂)
    _ ≤ c ^ 2 / (2 * min v₁ v₂) + d ^ 2 / (2 * min v₁ v₂) := by
      gcongr
      exacts [min_le_left _ _, min_le_right _ _]
    _ ≤ (c + d) ^ 2 / (2 * min v₁ v₂) := by
      rw [← add_div]
      gcongr
      nlinarith
  have h_cs : N * M * (c + d) ^ 2 / (2 * (v₁ * M + v₂ * N)) ≤
      N * c ^ 2 / (2 * v₁) + M * d ^ 2 / (2 * v₂) := by
    convert mul_mul_add_sq_div_le hN hM (mul_pos two_pos hv₁) (mul_pos two_pos hv₂) c d using 2
    ring
  rw [← hcd]
  linarith [mul_sq_div_sub_sq_div_le hN hv₁ hc hcp, mul_sq_div_sub_sq_div_le hM hv₂ hd hdq]

/-- **The evidence of a pair of arms and the generalized likelihood ratio** [EVR26, Note 67, (6.1)].
Let `i ≠ j` be arms with `v i ≠ 0` and `v j ≠ 0`. After `n` rounds, with numbers of pulls `N` and
empirical means `μ̂` such that `μ̂ j ≤ μ̂ i`, the logarithm of the evidence of the pair `(i, j)` at
any `m` is at least `Z - (μ̂ i - μ̂ j)² / (2 min (v i) (v j)) - log (2 (n + 2))`, where
`Z = N i N j (μ̂ i - μ̂ j)² / (2 (v i N j + v j N i))` is the generalized log-likelihood ratio
statistic of the pair for arms with laws `𝒩(μ c, v c)`. -/
theorem ofReal_exp_le_gaussianBaiPairEvidence (hvi : v i ≠ 0) (hvj : v j ≠ 0) (hij : j ≠ i)
    {x : Σ n, Hist Unit α ℝ n} (hle : empMean' x.1 x.2 j ≤ empMean' x.1 x.2 i) (m : ℝ) :
    ENNReal.ofReal (Real.exp (pullCount' x.1 x.2 i * pullCount' x.1 x.2 j *
        (empMean' x.1 x.2 i - empMean' x.1 x.2 j) ^ 2 /
          (2 * (v i * pullCount' x.1 x.2 j + v j * pullCount' x.1 x.2 i)) -
        (empMean' x.1 x.2 i - empMean' x.1 x.2 j) ^ 2 / (2 * min (v i) (v j)) -
        Real.log (2 * (x.1 + 2)))) ≤
      gaussianBaiPairEvidence v i j m x := by
  have hNM : (pullCount' x.1 x.2 i : ℝ) + pullCount' x.1 x.2 j ≤ x.1 := by
    exact_mod_cast (Finset.sum_pair hij.symm).symm.trans_le (sum_pullCount'_le {i, j} x.1 x.2)
  rw [gaussianBaiPairEvidence_def, ← pullCount'_mul_empMean' _ x.2 i,
    ← pullCount'_mul_empMean' _ x.2 j, ← mul_sub, ← mul_sub]
  have hN : 0 ≤ (pullCount' x.1 x.2 i : ℝ) := Nat.cast_nonneg _
  have hM : 0 ≤ (pullCount' x.1 x.2 j : ℝ) := Nat.cast_nonneg _
  generalize (pullCount' x.1 x.2 i : ℝ) = N at *
  generalize (pullCount' x.1 x.2 j : ℝ) = M at *
  -- the product of the normalizing factors of the two mixtures is at most `2 (n + 2)`
  have h_sqrt : 2 * √(1 + N) * (2 * √(1 + M)) ≤ 2 * (x.1 + 2) := by
    rw [mul_mul_mul_comm, ← Real.sqrt_mul (by positivity)]
    linarith [Real.sqrt_mul_le_half_add (a := 1 + N) (b := 1 + M) (by positivity)]
  refine le_trans ?_ (mul_le_mul' (ofReal_exp_div_le_oneSidedGaussianMixture hN _)
    (ofReal_exp_div_le_oneSidedGaussianMixture hM _))
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_comm, ← Real.exp_add, Real.exp_sub,
    Real.exp_log (by positivity)]
  gcongr
  exact mul_mul_sub_sq_div_sub_le hN hM (by positivity) (by positivity) hle m

/-- **The explicit evidence and the generalized likelihood ratio** [EVR26, Note 67, (6.1)]. Let
`ν μ` be the bandit with finitely many arms of laws `𝒩(μ c, v c)`, with variances `v c ≠ 0`. After
`n` rounds, with numbers of pulls `N` and empirical means `μ̂`, let `i` be an arm with the largest
empirical mean and let `B` be a bound on `(μ̂ i - μ̂ j)² / (2 min (v i) (v j))` for all `j ≠ i`. If
the cost `D(μ̂, N, ¬i)` of the alternatives to `i`, which is the generalized log-likelihood ratio
statistic for `i`, is at least `b + B + log (2 (n + 2))`, then the explicit evidence for `i` is at
least `exp b`. -/
theorem ofReal_exp_le_gaussianBaiEvidence [Fintype α] (hv : ∀ c, v c ≠ 0)
    {ν : (α → ℝ) → Kernel α ℝ} [∀ μ, IsMarkovKernel (ν μ)]
    (hν : ∀ μ c, ν μ c = gaussianReal (μ c) (v c)) {x : Σ n, Hist Unit α ℝ n}
    (hi : ∀ j, empMean' x.1 x.2 j ≤ empMean' x.1 x.2 i) {b B : ℝ}
    (hB : ∀ j ≠ i, (empMean' x.1 x.2 i - empMean' x.1 x.2 j) ^ 2 / (2 * min (v i) (v j)) ≤ B)
    (hb : ENNReal.ofReal (b + B + Real.log (2 * (x.1 + 2))) ≤
      (baiTask ν id).altCost (empMean' x.1 x.2) (fun a ↦ pullCount' x.1 x.2 a) i) :
    ENNReal.ofReal (Real.exp b) ≤ gaussianBaiEvidence v i x := by
  rw [altCost_baiTask_gaussianReal hv hν hi fun a ↦ Nat.cast_nonneg _] at hb
  rw [gaussianBaiEvidence_def]
  refine le_iInf₂ fun j hj ↦ le_iInf fun m ↦ le_trans ?_
    (ofReal_exp_le_gaussianBaiPairEvidence (hv i) (hv j) hj (hi j) m)
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hb.trans (iInf₂_le j hj))
  gcongr
  linarith [hB j hj]

end LMLExplore.Identification
