/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Blockwise
public import LMLExplore.EValues.Null.PrefixBet
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.ProductMeasure.Blocks
public import TauCeti.Probability.Process.Filtration.Comp
public import Mathlib.Probability.Process.HittingTime
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.EValues.EProcess.Closure
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.SubGaussian
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecificLimits.Basic

/-!
# Offset block bets and their cash-hedged mixture

Let `G` be a bet on blocks of `m ≥ 1` observations, an e-variable for the `m`-sample null of a null
`S₁` of probability measures. Its product over the consecutive blocks of `m` observations after the
first `s` is a test supermartingale for the filtration of the observations sampled at the block
ends `s + k m`, and so, kept at the block ends and set to `0` at the other times, an e-process for
the filtration of the observations (`ProbabilityTheory.IsEProcess.extend`). The average of these
lifted products over the `m` offsets `s < m` is the *offset block bet* of `G` [Ram26, (3.12)]: at
time `n`, the product of `G` over the `⌊n / m⌋` blocks that end at `n`, divided by `m`. Unlike the
product over the blocks from the first observation held between the block ends, it is an e-process,
and unlike the time mixture of `ProbabilityTheory.timeMixture`, it pays the bet at every time with
the constant weight `1 / m`.

For countably many bets `exp (v j)`, with `|v j| ≤ B j`, the *cash-hedged mixture*
`E_n = 1/2 + (1/2) ∑ j, w j V_j n` of their offset block bets, with the weights
`w j = 2^{-(j+1)} exp (-N_j B_j)`, `N_j = ⌈2^j B_j^6⌉`, is the e-process of [Ram26, Lemma 3.22]:
it is at least `1/2`, finite everywhere, and under the i.i.d. law of every probability measure `Q`,
`(1/n) log E_n` tends almost surely to `r(Q) = max (0, sup_j (∫ v j ∂Q ^ m j) / m j)` and
`(1/n) 𝔼 log E_n` has `liminf` at least `r(Q)`. The lower bounds come from the strong law of large
numbers along the blocks of each offset; the upper bound from Hoeffding's inequality and the
Borel–Cantelli lemma, the weights making the probabilities that the bet `j` is large at time `n`
summable over `j` and `n`. Its threshold tests have the expected sample size [Ram26, (3.11)], by
Wald's bound along the blocks of the offset `0`.

## Main definitions

* `ProbabilityTheory.offsetBlockBet m G`: the offset block bet of a bet `G` on `m` observations.
* `ProbabilityTheory.cashBlockMixture m G w`: the cash-hedged mixture of the offset block bets of
  the bets `G j` with the weights `w j`.
* `ProbabilityTheory.blockMixtureWeight B`: the weights of [Ram26, proof of Lemma 3.22].
* `ProbabilityTheory.expBlockMixture m v B`: the cash-hedged mixture of the offset block bets of
  the bets `exp (v j)`, with these weights.

## Main statements

* `ProbabilityTheory.isTestSupermartingale_seqBlockProd_shift_iterate`,
  `ProbabilityTheory.isEProcess_offsetBlockBet`, `ProbabilityTheory.isEProcess_cashBlockMixture`:
  the products over the blocks of an offset, the offset block bets and their cash-hedged mixtures
  are test supermartingales and e-processes.
* `ProbabilityTheory.expBlockMixture_ne_top`: the mixture is finite everywhere.
* `ProbabilityTheory.ae_tendsto_log_expBlockMixture`,
  `ProbabilityTheory.le_liminf_eintegral_log_expBlockMixture_of_forall`: its growth rate, almost
  surely and in expectation [Ram26, Lemma 3.22, (3.10)].
* `ProbabilityTheory.measure_le_sum_seqBlock_sub_le`: Hoeffding's inequality along the blocks.
* `ProbabilityTheory.lintegral_hittingAfter_expBlockMixture_le`: the expected sample size of its
  threshold tests [Ram26, Lemma 3.22, (3.11)].

## Implementation notes

[Ram26] takes `N_j = ⌈j² (m_j + B_j)⁴⌉`; the choice `N_j = ⌈2^j B_j^6⌉` makes the probabilities of
the large values of the bets summable through the bound `exp (-y) ≤ 6 / y³`, with no geometric
series in the rate of each bet.

The e-process of `ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_le_iSup`
(`EValues/BipolarRate/AttainsRate.lean`) is the time mixture of the products of the bets from the
first observation: it is nondecreasing, but it is `0` at time `0`, and the weights of its bets
depend on the time. The cash-hedged mixture here is at least `1/2`, it is finite everywhere when the
bets are bounded, and its tests have an explicit expected sample size at every alternative at which
one bet has a positive mean.

The file is adapted from `Ramdas2026Complete/ForLMLExplore/EValues/BipolarRate/OffsetBlockBet.lean`
in `RemyDegenne/Ramdas2026Complete` at commit `30d4d95`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory Filter
open TauCeti.Probability (shift shift_iterate_apply measurable_shift_iterate)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### The product of a bet over the blocks of an offset -/

/-- The ends `s + k * m` of the blocks of `m ≥ 1` observations after the first `s` are strictly
increasing. -/
lemma strictMono_add_mul {m : ℕ} (hm : m ≠ 0) (s : ℕ) : StrictMono fun k : ℕ ↦ s + k * m :=
  fun _ _ hab ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hab (Nat.pos_of_ne_zero hm)) s

/-- The product of `G` over the first `k` blocks of `m` observations after the first `s` is a
function of the first `s + k * m` observations. -/
lemma dependsOn_seqBlockProd_shift_iterate {m : ℕ} (G : (Fin m → 𝓧) → ℝ≥0∞) (s k : ℕ) :
    DependsOn (fun ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) (Set.Iio (s + k * m)) :=
  dependsOn_comp_shift_iterate (dependsOn_seqBlockProd G k) s

/-- The block `k` of `m` observations after the first `s` is the initial segment of length `m` of
the sequence shifted by `s + k * m`. -/
lemma seqBlock_shift_iterate (m s k : ℕ) (ω : ℕ → 𝓧) :
    seqBlock m k ((shift 𝓧)^[s] ω) = initSeg m ((shift 𝓧)^[s + k * m] ω) := by
  rw [seqBlock_eq_initSeg_shift_iterate, ← Function.iterate_add_apply, Nat.add_comm]

/-- **The product of a bet over the blocks of an offset is a test supermartingale.** For a bet `G`
on `m ≥ 1` observations, an e-variable for the `m`-sample null of a null `S₁` of probability
measures, the product of `G` over the first `k` blocks of `m` observations after the first `s` is
a test supermartingale for the i.i.d. null and the filtration of the observations sampled at the
block ends `s + k * m`. -/
lemma isTestSupermartingale_seqBlockProd_shift_iterate (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {m : ℕ} (hm : m ≠ 0) {G : (Fin m → 𝓧) → ℝ≥0∞} (hG : IsEVar G (sampleNull S₁ m)) (s : ℕ) :
    IsTestSupermartingale (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω))
      ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp (strictMono_add_mul hm s).monotone)
      (iidNull S₁) where
  adapted k := (Filtration.measurable_comp_iff _ _ k).2
    (Filtration.measurable_piLT_of_dependsOn
      ((measurable_seqBlockProd hG.measurable k).comp (measurable_shift_iterate s))
      (dependsOn_seqBlockProd_shift_iterate G s k))
  setLIntegral_succ_le := forall_mem_iidNull.2 fun P hP k A hA ↦ by
    have := hS₁ P hP
    set t := s + k * m
    set F : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ G (initSeg m ω)
    have hF : Measurable F := hG.measurable.comp (measurable_initSeg _)
    have hA' : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) t] A :=
      (Filtration.measurableSet_comp_iff _ _ k).1 hA
    have hAm : MeasurableSet A := Filtration.le _ _ _ hA'
    have hk : Measurable (fun ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) :=
      (measurable_seqBlockProd hG.measurable k).comp (measurable_shift_iterate s)
    have hdep : DependsOn (A.indicator fun ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω))
        (Set.Iio t) := by
      intro ω ω' h
      have hAω : ω ∈ A ↔ ω' ∈ A := hA'.dependsOn_of_piLT fun i hi ↦ h i hi
      have hf := dependsOn_seqBlockProd_shift_iterate G s k h
      by_cases hω : ω ∈ A
      · simp only [Set.indicator, hω, hAω.1 hω, ite_true]
        exact hf
      · simp [Set.indicator, hω, mt hAω.2 hω]
    calc ∫⁻ ω in A, seqBlockProd m G (k + 1) ((shift 𝓧)^[s] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ P)
    _ = ∫⁻ ω, A.indicator (fun ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) ω *
        F ((shift 𝓧)^[t] ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
      rw [← lintegral_indicator hAm]
      congr 1
      funext ω
      by_cases hω : ω ∈ A
      · simp [hω, seqBlockProd_succ, seqBlock_shift_iterate, F, t]
      · simp [hω]
    _ = (∫⁻ ω, A.indicator (fun ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) ω
          ∂Measure.infinitePi (fun _ : ℕ ↦ P)) *
        ∫⁻ ω, F ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) :=
      lintegral_mul_comp_shift_iterate P (hk.indicator hAm) hdep hF
    _ ≤ (∫⁻ ω, A.indicator (fun ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) ω
          ∂Measure.infinitePi (fun _ : ℕ ↦ P)) * 1 := by
      gcongr
      rw [(measurePreserving_initSeg P m).lintegral_comp hG.measurable]
      exact hG.lintegral_le_one (pi_mem_sampleNull hP)
    _ = ∫⁻ ω in A, seqBlockProd m G k ((shift 𝓧)^[s] ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
      rw [mul_one, lintegral_indicator hAm]
  lintegral_zero_le := forall_mem_iidNull.2 fun P hP ↦ by
    have := hS₁ P hP
    simp

/-- **The lifted product of a bet over the blocks of an offset is an e-process.** The product of
a bet `G` on `m ≥ 1` observations over the first `k` blocks of `m` observations after the first
`s`, at the time `s + k * m`, and `0` at the times that are not block ends, is an e-process for the
i.i.d. null in the filtration of the observations. -/
lemma isEProcess_extend_seqBlockProd_shift_iterate (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {m : ℕ} (hm : m ≠ 0) {G : (Fin m → 𝓧) → ℝ≥0∞} (hG : IsEVar G (sampleNull S₁ m)) (s : ℕ) :
    IsEProcess (Function.extend (fun k : ℕ ↦ s + k * m)
      (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) 0)
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) := by
  refine IsEProcess.extend (strictMono_add_mul hm s) ?_
  refine (isTestSupermartingale_seqBlockProd_shift_iterate hS₁ hm hG s).isEProcess ?_
  refine forall_mem_iidNull.2 fun P hP ↦ ?_
  have := hS₁ P hP
  infer_instance

/-! ### The average over the offsets -/

/-- **The offset block bet** of a bet `G` on `m` observations [Ram26, (3.12)]: at time `n`, the
product of `G` over the `⌊n / m⌋` blocks of `m` observations that end at `n`, after the first
`n % m` observations, divided by `m`. It is the average over the `m` offsets `s < m` of the products
of `G` over the blocks after the first `s` observations, each kept at its block ends and set to `0`
at the other times. -/
noncomputable def offsetBlockBet (m : ℕ) (G : (Fin m → 𝓧) → ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) :
    ℝ≥0∞ :=
  (m : ℝ≥0∞)⁻¹ * seqBlockProd m G (n / m) ((shift 𝓧)^[n % m] ω)

/-- The offset block bet is the average over the offsets `s < m` of the lifted products of the bet
over the blocks after the first `s` observations. -/
lemma offsetBlockBet_eq_sum {m : ℕ} (hm : m ≠ 0) (G : (Fin m → 𝓧) → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) :
    offsetBlockBet m G n ω = ∑ s : Fin m, (m : ℝ≥0∞)⁻¹ *
      Function.extend (fun k : ℕ ↦ (s : ℕ) + k * m)
        (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) 0 n ω := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  rw [offsetBlockBet, Finset.sum_eq_single (⟨n % m, Nat.mod_lt n hmpos⟩ : Fin m)]
  · congr 1
    have h : n % m + n / m * m = n := by
      rw [Nat.mul_comm]
      exact Nat.mod_add_div n m
    have h' : Function.extend (fun k : ℕ ↦ n % m + k * m)
        (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[n % m] ω)) 0 (n % m + n / m * m) =
          fun ω ↦ seqBlockProd m G (n / m) ((shift 𝓧)^[n % m] ω) :=
      (strictMono_add_mul hm (n % m)).injective.extend_apply _ 0 (n / m)
    rw [h] at h'
    exact (congrFun h' ω).symm
  · intro s _ hs
    rw [Function.extend_apply', Pi.zero_apply, Pi.zero_apply, mul_zero]
    rintro ⟨k, hk⟩
    refine hs (Fin.ext ?_)
    change (s : ℕ) = n % m
    rw [← hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  · simp

/-- **The offset block bet is an e-process** for the i.i.d. null, in the filtration of the
observations, if `G` is an e-variable for the `m`-sample null [Ram26, proof of Lemma 3.22]. -/
lemma isEProcess_offsetBlockBet (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {m : ℕ} (hm : m ≠ 0)
    {G : (Fin m → 𝓧) → ℝ≥0∞} (hG : IsEVar G (sampleNull S₁ m)) :
    IsEProcess (offsetBlockBet m G) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) := by
  have h := isEProcess_tsum_mul (ι := Fin m)
    (fun s ↦ isEProcess_extend_seqBlockProd_shift_iterate hS₁ hm hG s)
    (w := fun _ ↦ (m : ℝ≥0∞)⁻¹) (by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (by exact_mod_cast hm) (ENNReal.natCast_ne_top m)])
  have heq : offsetBlockBet m G = fun n ω ↦ ∑' s : Fin m, (m : ℝ≥0∞)⁻¹ *
      Function.extend (fun k : ℕ ↦ (s : ℕ) + k * m)
        (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) 0 n ω := by
    funext n ω
    rw [offsetBlockBet_eq_sum hm, tsum_fintype]
  rw [heq]
  exact h

/-! ### The mixture with a cash reserve -/

/-- **The cash-hedged mixture of offset block bets** [Ram26, (3.13)]: half of the wealth is kept
in cash, and the other half is spread over the offset block bets of the bets `G j` with the weights
`w j`, `1/2 + (1/2) ∑ j, w j V_j n`. -/
noncomputable def cashBlockMixture (m : ℕ → ℕ) (G : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  2⁻¹ + 2⁻¹ * ∑' j, w j * offsetBlockBet (m j) (G j) n ω

section CashBlockMixture

variable {m : ℕ → ℕ} {G : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ≥0∞} {w : ℕ → ℝ≥0∞}

/-- The cash-hedged mixture keeps its cash reserve: it is at least `1/2`. -/
lemma inv_two_le_cashBlockMixture (n : ℕ) (ω : ℕ → 𝓧) : 2⁻¹ ≤ cashBlockMixture m G w n ω :=
  le_self_add

/-- The weighted offset block bet of each bet `G j` is at most twice the cash-hedged mixture. -/
lemma inv_two_mul_le_cashBlockMixture (j n : ℕ) (ω : ℕ → 𝓧) :
    2⁻¹ * (w j * offsetBlockBet (m j) (G j) n ω) ≤ cashBlockMixture m G w n ω := by
  refine le_add_left ?_
  gcongr
  exact le_tsum (fun j ↦ w j * offsetBlockBet (m j) (G j) n ω) j

/-- **The cash-hedged mixture is an e-process** for the i.i.d. null, in the filtration of the
observations, if the bets `G j` on `m j ≥ 1` observations are e-variables for the sample nulls and
the weights have sum at most `1` [Ram26, proof of Lemma 3.22]. -/
lemma isEProcess_cashBlockMixture (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hm : ∀ j, m j ≠ 0)
    (hG : ∀ j, IsEVar (G j) (sampleNull S₁ (m j))) (hw : ∑' j, w j ≤ 1) :
    IsEProcess (cashBlockMixture m G w) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull S₁) := by
  have hF := isEProcess_tsum_mul (fun j ↦ isEProcess_offsetBlockBet hS₁ (hm j) (hG j)) hw
  have h1 := isEProcess_one (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (S := iidNull S₁)
    (forall_mem_iidNull.2 fun P hP ↦ by have := hS₁ P hP; simp)
  have h : IsEProcess ((2⁻¹ : ℝ≥0∞) • (1 : ℕ → (ℕ → 𝓧) → ℝ≥0∞) +
      (2⁻¹ : ℝ≥0∞) • fun n ω ↦ ∑' j, w j * offsetBlockBet (m j) (G j) n ω)
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) :=
    convex_isEProcess _ _ h1 hF (by simp) (by simp) ENNReal.inv_two_add_inv_two
  convert h using 1
  funext n ω
  simp [cashBlockMixture]

/-- The logarithm of the cash-hedged mixture is at least `-log 2`. -/
lemma neg_log_two_le_log_cashBlockMixture (n : ℕ) (ω : ℕ → 𝓧) :
    ((-Real.log 2 : ℝ) : EReal) ≤ ENNReal.log (cashBlockMixture m G w n ω) := by
  rw [← ENNReal.log_ofReal_exp, Real.exp_neg, Real.exp_log two_pos,
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ENNReal.log_le_log (inv_two_le_cashBlockMixture n ω)

/-- The cash-hedged mixture grows at a nonnegative rate on every sequence of observations:
`liminf (1/n) log E_n ≥ 0`. -/
lemma zero_le_liminf_log_cashBlockMixture (ω : ℕ → 𝓧) :
    0 ≤ liminf (fun n : ℕ ↦ ENNReal.log (cashBlockMixture m G w n ω) / (n : EReal)) atTop := by
  have hlim : Tendsto (fun n : ℕ ↦ (((-Real.log 2) / n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [← EReal.coe_zero, ← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  rw [EReal.coe_div, EReal.coe_natCast]
  exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
    (neg_log_two_le_log_cashBlockMixture n ω)

/-- The expected logarithm of the cash-hedged mixture grows at a nonnegative rate under every
probability measure: `liminf (1/n) 𝔼 log E_n ≥ 0`. -/
lemma zero_le_liminf_eintegral_log_cashBlockMixture (P : Measure (ℕ → 𝓧))
    [IsProbabilityMeasure P] :
    0 ≤ liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (cashBlockMixture m G w n ω) ∂P) / (n : EReal))
      atTop := by
  have hlim : Tendsto (fun n : ℕ ↦ (((-Real.log 2) / n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [← EReal.coe_zero, ← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  rw [EReal.coe_div, EReal.coe_natCast]
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) ?_
  calc ((-Real.log 2 : ℝ) : EReal) = ∫ᵉ _, ((-Real.log 2 : ℝ) : EReal) ∂P := by
        rw [eintegral_const, measure_univ, EReal.coe_ennreal_one, mul_one]
  _ ≤ ∫ᵉ ω, ENNReal.log (cashBlockMixture m G w n ω) ∂P :=
        eintegral_mono fun ω ↦ neg_log_two_le_log_cashBlockMixture n ω

end CashBlockMixture

/-! ### Bets with bounded logarithms -/

/-- The weight of the bet `j` in the mixture of [Ram26, proof of Lemma 3.22], for bets whose
logarithms are bounded by `B j ≥ 1`: `2^{-(j+1)} exp (-N_j B_j)`, with `N_j = ⌈2^j B_j^6⌉`. Up to
the factor `2^{-(j+1)}`, the weighted offset block bet stays below `1` during the first `N_j`
observations. -/
noncomputable def blockMixtureWeight (B : ℕ → ℝ) (j : ℕ) : ℝ :=
  2⁻¹ ^ (j + 1) * Real.exp (-(⌈2 ^ j * B j ^ 6⌉₊ * B j))

/-- **The cash-hedged mixture of the offset block bets `exp (v j)`** [Ram26, (3.13)], with the
weights `blockMixtureWeight B`. -/
noncomputable def expBlockMixture (m : ℕ → ℕ) (v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ) (B : ℕ → ℝ) :
    ℕ → (ℕ → 𝓧) → ℝ≥0∞ :=
  cashBlockMixture m (fun j x ↦ ENNReal.ofReal (Real.exp (v j x)))
    (fun j ↦ ENNReal.ofReal (blockMixtureWeight B j))

section ExpBlockMixture

variable {m : ℕ → ℕ} {v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} {B : ℕ → ℝ}

/-- The weights of the mixture are positive. -/
lemma blockMixtureWeight_pos (B : ℕ → ℝ) (j : ℕ) : 0 < blockMixtureWeight B j := by
  unfold blockMixtureWeight
  positivity

/-- The weight of the bet `j` is at most `2^{-(j+1)}`. -/
lemma blockMixtureWeight_le {j : ℕ} (hB : 0 ≤ B j) : blockMixtureWeight B j ≤ 2⁻¹ ^ (j + 1) := by
  unfold blockMixtureWeight
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_nonpos]
  positivity

/-- The weights of the mixture have sum at most `1`. -/
lemma tsum_ofReal_blockMixtureWeight_le (hB : ∀ j, 0 ≤ B j) :
    ∑' j, ENNReal.ofReal (blockMixtureWeight B j) ≤ 1 := by
  refine (tsum_le_tsum fun j ↦ ?_).trans_eq ENNReal.tsum_geometric_two_add_one
  refine (ENNReal.ofReal_le_ofReal (blockMixtureWeight_le (hB j))).trans_eq ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The cash-hedged mixture of the offset block bets `exp (v j)` is an e-process for the i.i.d.
null, in the filtration of the observations, if each `exp (v j)` is an e-variable for the
`m j`-sample null, `m j ≥ 1`. -/
lemma isEProcess_expBlockMixture (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hm : ∀ j, m j ≠ 0)
    (hv : ∀ j, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (v j x))) (sampleNull S₁ (m j)))
    (hB : ∀ j, 0 ≤ B j) :
    IsEProcess (expBlockMixture m v B) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) :=
  isEProcess_cashBlockMixture hS₁ hm hv (tsum_ofReal_blockMixtureWeight_le hB)

/-- The offset block bet of `exp v` at time `n` is the exponential of the sum of `v` over the
blocks that end at `n`, divided by `m`. -/
lemma offsetBlockBet_ofReal_exp {m : ℕ} (v : (Fin m → 𝓧) → ℝ) (n : ℕ) (ω : ℕ → 𝓧) :
    offsetBlockBet m (fun x ↦ ENNReal.ofReal (Real.exp (v x))) n ω = (m : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (n / m),
        v (seqBlock m i ((shift 𝓧)^[n % m] ω)))) := by
  rw [offsetBlockBet, seqBlockProd_ofReal_exp]

/-- At time `n`, the cash-hedged mixture is at least the weight of the bet `j` divided by `2 m j`,
times the exponential of the sum of `v j` over the blocks of `m j` observations that end at `n`. -/
lemma ofReal_le_expBlockMixture (B : ℕ → ℝ) {j : ℕ} (hm : m j ≠ 0) (n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal (blockMixtureWeight B j / (2 * m j) * Real.exp (∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)))) ≤ expBlockMixture m v B n ω := by
  refine le_of_eq_of_le ?_ (inv_two_mul_le_cashBlockMixture j n ω)
  rw [offsetBlockBet_ofReal_exp, ENNReal.ofReal_mul (by
      have := blockMixtureWeight_pos B j
      positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  ring

/-- The logarithm of the cash-hedged mixture at time `n` is at least the logarithm of the weight
of the bet `j` divided by `2 m j`, plus the sum of `v j` over the blocks of `m j` observations that
end at `n`. -/
lemma le_log_expBlockMixture (B : ℕ → ℝ) {j : ℕ} (hm : m j ≠ 0) (n : ℕ) (ω : ℕ → 𝓧) :
    ((Real.log (blockMixtureWeight B j / (2 * m j)) + ∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) : ℝ) : EReal) ≤
      ENNReal.log (expBlockMixture m v B n ω) := by
  have hc : 0 < blockMixtureWeight B j / (2 * m j) := by
    have := blockMixtureWeight_pos B j
    have : (0 : ℝ) < m j := by exact_mod_cast Nat.pos_of_ne_zero hm
    positivity
  rw [← ENNReal.log_ofReal_exp, Real.exp_add, Real.exp_log hc]
  exact ENNReal.log_le_log (ofReal_le_expBlockMixture B hm n ω)

/-- The sum of a function bounded by `C` over the blocks is at most `C` times their number. -/
private lemma sum_seqBlock_le {m : ℕ} {u : (Fin m → 𝓧) → ℝ} {C : ℝ} (hu : ∀ x, u x ≤ C)
    (k : ℕ) (ω : ℕ → 𝓧) : ∑ i ∈ Finset.range k, u (seqBlock m i ω) ≤ k * C := by
  simpa using Finset.sum_le_card_nsmul (Finset.range k) _ C fun i _ ↦ hu _

/-- The weighted offset block bet `j` at time `n`, for bets of logarithm at most `B j ≥ 0`, is at
most `2^{-(j+1)} exp ((n - N_j) B_j)`. -/
private lemma ofReal_mul_offsetBlockBet_le {j : ℕ} (hm : m j ≠ 0) (hv : ∀ x, v j x ≤ B j)
    (hB : 0 ≤ B j) (n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal (blockMixtureWeight B j) *
      offsetBlockBet (m j) (fun x ↦ ENNReal.ofReal (Real.exp (v j x))) n ω ≤
      ENNReal.ofReal (2⁻¹ ^ (j + 1) * Real.exp ((n - ⌈2 ^ j * B j ^ 6⌉₊) * B j)) := by
  rw [offsetBlockBet_ofReal_exp, ← mul_assoc, mul_comm _ (m j : ℝ≥0∞)⁻¹, mul_assoc,
    ← ENNReal.ofReal_mul (blockMixtureWeight_pos B j).le]
  refine (mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hm))).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [blockMixtureWeight, mul_assoc, ← Real.exp_add]
  gcongr
  have hsum := sum_seqBlock_le hv (n / m j) ((shift 𝓧)^[n % m j] ω)
  have hk : ((n / m j : ℕ) : ℝ) * B j ≤ n * B j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self n (m j)) hB
  nlinarith

/-- **The cash-hedged mixture is finite everywhere** [Ram26, proof of Lemma 3.22], for bets of
logarithm at most `B j`, `B j ≥ 1`. -/
lemma expBlockMixture_ne_top (hm : ∀ j, m j ≠ 0) (hv : ∀ j x, v j x ≤ B j)
    (hB : ∀ j, 1 ≤ B j) (n : ℕ) (ω : ℕ → 𝓧) : expBlockMixture m v B n ω ≠ ⊤ := by
  have hB0 (j : ℕ) : 0 ≤ B j := zero_le_one.trans (hB j)
  -- each weighted bet is at most `2^{-(j+1)}` beyond `j = n`, and finite before
  have hle (j : ℕ) : ENNReal.ofReal (blockMixtureWeight B j) *
      offsetBlockBet (m j) (fun x ↦ ENNReal.ofReal (Real.exp (v j x))) n ω ≤
      (if j < n then ENNReal.ofReal (Real.exp (n * B j)) else 0) + 2⁻¹ ^ (j + 1) := by
    refine (ofReal_mul_offsetBlockBet_le (hm j) (hv j) (hB0 j) n ω).trans ?_
    split_ifs with hj
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      refine (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans (Real.exp_le_exp.2 ?_)
      have : (0 : ℝ) ≤ ⌈2 ^ j * B j ^ 6⌉₊ * B j := mul_nonneg (Nat.cast_nonneg _) (hB0 j)
      nlinarith
    · refine le_add_left ?_
      rw [ENNReal.ofReal_mul (p := 2⁻¹ ^ (j + 1)) (by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      refine mul_le_of_le_one_right zero_le ?_
      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
      refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (hB0 j)
      -- `N_j ≥ 2^j B_j^6 ≥ 2^j > j ≥ n`
      have h1 : (n : ℝ) ≤ 2 ^ j := by
        have := Nat.lt_two_pow_self (n := j)
        exact_mod_cast (le_of_not_gt hj).trans this.le
      have h2 : (2 : ℝ) ^ j ≤ 2 ^ j * B j ^ 6 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hB j))
      exact h1.trans (h2.trans (Nat.le_ceil _))
  refine ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 two_ne_zero, ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.2 two_ne_zero) (ne_top_of_le_ne_top ?_ (tsum_le_tsum hle))⟩
  rw [tsum_add, ENNReal.tsum_geometric_two_add_one,
    tsum_eq_sum (s := Finset.range n) fun j hj ↦ by simp [Finset.mem_range.not.1 hj]]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ ↦ by split_ifs <;> simp,
    ENNReal.one_ne_top⟩

end ExpBlockMixture

/-! ### The growth of the mixture -/

section Growth

variable {m : ℕ → ℕ} {v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} {B : ℕ → ℝ}

/-- **The strong law of large numbers along the offsets.** Under the i.i.d. law of `Q`, the sum of
an integrable function `u` of `m ≥ 1` observations over the `⌊n / m⌋` blocks that end at time `n`,
after the first `n % m` observations, divided by `n`, tends almost surely to the mean of `u` under
`Q ^ m` divided by `m`. -/
lemma ae_tendsto_sum_seqBlock_shift_iterate_mod_div (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {m : ℕ} (hm : m ≠ 0) {u : (Fin m → 𝓧) → ℝ} (hu : Integrable u (Measure.pi fun _ : Fin m ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range (n / m), u (seqBlock m i ((shift 𝓧)^[n % m] ω))) /
        n) atTop (𝓝 ((∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q) / m)) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hae : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ s : Fin m,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range (n / m),
        u (seqBlock m i ((shift 𝓧)^[s] ω))) atTop
        (𝓝 ((m : ℝ)⁻¹ • ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q)) := by
    rw [ae_all_iff]
    intro s
    exact (measurePreserving_shift_iterate Q s).quasiMeasurePreserving.ae
      (strong_law_ae_seqBlock_nat_div Q hu)
  filter_upwards [hae] with ω hω
  refine tendsto_iff_forall_eventually_mem.2 fun U hU ↦ ?_
  have hU' : U ∈ 𝓝 ((m : ℝ)⁻¹ • ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q) := by
    rwa [smul_eq_mul, ← div_eq_inv_mul]
  filter_upwards [eventually_all.2 fun s ↦ tendsto_iff_forall_eventually_mem.1 (hω s) U hU']
    with n hn
  have h := hn ⟨n % m, Nat.mod_lt n hmpos⟩
  rwa [smul_eq_mul, ← div_eq_inv_mul] at h

/-- **Growth of the mixture, almost surely, from below** [Ram26, proof of Lemma 3.22]. Under the
i.i.d. law of `Q`, almost surely, `(1/n) log E_n` has `liminf` at least the normalized mean
`(∫ v j ∂Q ^ m j) / m j` of every member `v j` of the family, integrable under `Q ^ m j`. -/
lemma ae_le_liminf_log_expBlockMixture (B : ℕ → ℝ) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {j : ℕ} (hm : m j ≠ 0) (hint : Integrable (v j) (Measure.pi fun _ : Fin (m j) ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop := by
  filter_upwards [ae_tendsto_sum_seqBlock_shift_iterate_mod_div Q hm hint] with ω hω
  set c := Real.log (blockMixtureWeight B j / (2 * m j))
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat c).add hω
  rw [zero_add] at hlim
  calc (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal)
  _ = liminf (fun n : ℕ ↦ (((c + ∑ i ∈ Finset.range (n / m j),
        v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω))) / n : ℝ) : EReal)) atTop := by
      refine ((continuous_coe_real_ereal.tendsto _).comp (hlim.congr fun n ↦ ?_)).liminf_eq.symm
      rw [add_div]
  _ ≤ liminf (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n ↦ by
      rw [EReal.coe_div, EReal.coe_natCast]
      exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
        (le_log_expBlockMixture B hm n ω))

/-- Under the i.i.d. law of `Q`, the sum of a bounded measurable function `u` of `m` observations
over the first `k` blocks of `m` observations after the first `s` has expectation `k` times the mean
of `u` under `Q ^ m`. -/
lemma integral_sum_seqBlock_shift_iterate (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    {u : (Fin m → 𝓧) → ℝ} (hu : Measurable u) {C : ℝ} (huC : ∀ x, |u x| ≤ C) (k s : ℕ) :
    ∫ ω, ∑ i ∈ Finset.range k, u (seqBlock m i ((shift 𝓧)^[s] ω))
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) = k * ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q := by
  have hmp := measurePreserving_shift_iterate Q s
  have hi (i : ℕ) : Integrable (fun ω ↦ u (seqBlock m i ((shift 𝓧)^[s] ω)))
      (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    Integrable.of_bound ((hu.comp ((measurable_seqBlock _ _).comp
      (measurable_shift_iterate _))).aestronglyMeasurable) C
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using huC _)
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  have h (i : ℕ) : ∫ ω, u (seqBlock m i ((shift 𝓧)^[s] ω)) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q := by
    calc ∫ ω, u (seqBlock m i ((shift 𝓧)^[s] ω)) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
    _ = ∫ ω, u (seqBlock m i ω) ∂Measure.map ((shift 𝓧)^[s])
          (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
        (integral_map (f := fun ω ↦ u (seqBlock m i ω)) hmp.measurable.aemeasurable (by
          rw [hmp.map_eq]
          exact (hu.comp (measurable_seqBlock m i)).aestronglyMeasurable)).symm
    _ = ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q := by
        rw [hmp.map_eq]
        exact integral_comp_seqBlock (fun _ ↦ Q) m i hu.aestronglyMeasurable
  simp [h]

/-- **Growth of the mixture, in expectation, from below** [Ram26, proof of Lemma 3.22]. Under the
i.i.d. law of `Q`, `(1/n) 𝔼 log E_n` has `liminf` at least the normalized mean
`(∫ v j ∂Q ^ m j) / m j` of every bounded measurable member `v j` of the family. -/
lemma le_liminf_eintegral_log_expBlockMixture (B : ℕ → ℝ) (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {j : ℕ} (hm : m j ≠ 0) (hvm : Measurable (v j)) {C : ℝ}
    (hvC : ∀ x, |v j x| ≤ C) :
    (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (expBlockMixture m v B n ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop := by
  set μ := ∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)
  set c := Real.log (blockMixtureWeight B j / (2 * m j))
  have hint (n : ℕ) : Integrable (fun ω ↦ c + ∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω))) (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    (integrable_const c).add (integrable_finsetSum _ fun i _ ↦
      Integrable.of_bound ((hvm.comp ((measurable_seqBlock _ _).comp
        (measurable_shift_iterate _))).aestronglyMeasurable) C
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hvC _))
  have hval (n : ℕ) : ∫ ω, (c + ∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω))) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
        c + (n / m j : ℕ) * μ := by
    rw [integral_add (integrable_const c) ((hint n).sub (integrable_const c) |>.congr
      (ae_of_all _ fun ω ↦ by simp)), integral_const, probReal_univ, one_smul,
      integral_sum_seqBlock_shift_iterate Q hvm hvC]
  have hlim : Tendsto (fun n : ℕ ↦ (c + (n / m j : ℕ) * μ) / n) atTop (𝓝 (μ / m j)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat c).add
      ((LMLExplore.tendsto_nat_div_div_atTop (m := m j)).mul_const μ)
    rw [zero_add, inv_mul_eq_div] at h
    refine h.congr fun n ↦ ?_
    rw [add_div, div_mul_eq_mul_div]
  calc ((μ / m j : ℝ) : EReal)
  _ = liminf (fun n : ℕ ↦ (((c + (n / m j : ℕ) * μ) / n : ℝ) : EReal)) atTop :=
      ((continuous_coe_real_ereal.tendsto _).comp hlim).liminf_eq.symm
  _ ≤ liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (expBlockMixture m v B n ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun n ↦ by
      rw [EReal.coe_div, EReal.coe_natCast, ← hval n, ← eintegral_eq_integral (hint n)]
      exact EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n)
        (eintegral_mono fun ω ↦ le_log_expBlockMixture B hm n ω))

/-- **Hoeffding's inequality along the blocks.** Under the i.i.d. law of `Q`, for a measurable
function `u` of `m` observations with `|u| ≤ B`, the probability that the sum of `u` minus its mean
under `Q ^ m` over the first `k` blocks of `m` observations is at least `t ≥ 0` is at most
`exp (-t² / (2 k B²))`. -/
lemma measure_le_sum_seqBlock_sub_le (Q : Measure 𝓧) [IsProbabilityMeasure Q] {m : ℕ}
    {u : (Fin m → 𝓧) → ℝ} (hu : Measurable u) {B : ℝ} (huB : ∀ x, |u x| ≤ B) (hB : 0 ≤ B)
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | t ≤ ∑ i ∈ Finset.range k,
      (u (seqBlock m i ω) - ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q)} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * k * B ^ 2))) := by
  set P := Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hY (i : ℕ) : HasSubgaussianMGF (fun ω ↦ u (seqBlock m i ω) -
      ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q) ((‖B - -B‖₊ / 2) ^ 2) P := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun ω ↦ u (seqBlock m i ω))
      (a := -B) (b := B) (hu.comp (measurable_seqBlock m i)).aemeasurable
      (ae_of_all _ fun ω ↦ abs_le.1 (huB _))
    rwa [integral_comp_seqBlock (fun _ ↦ Q) m i hu.aestronglyMeasurable] at h
  have hind : iIndepFun (fun i ω ↦ u (seqBlock m i ω) -
      ∫ x, u x ∂Measure.pi fun _ : Fin m ↦ Q) P :=
    (iIndepFun_seqBlock (fun _ ↦ Q) m).comp (fun _ x ↦ u x - ∫ x, u x ∂Measure.pi fun _ ↦ Q)
      fun _ ↦ hu.sub_const _
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hind (n := k)
    (fun i _ ↦ hY i) ht
  have hc : (((‖B - -B‖₊ / 2) ^ 2 : NNReal) : ℝ) = B ^ 2 := by
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, sub_neg_eq_add,
      abs_of_nonneg (by linarith)]
    push_cast
    ring
  rw [hc] at h
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h

/-- `exp (-y) ≤ 6 / y³` for `y > 0`. -/
private lemma exp_neg_le_six_div_pow {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 6 / y ^ 3 := by
  have h := Real.pow_div_factorial_le_exp y hy.le 3
  rw [Real.exp_neg, show (6 : ℝ) / y ^ 3 = (y ^ 3 / 6)⁻¹ by rw [inv_div]]
  exact inv_anti₀ (by positivity) (by simpa [Nat.factorial] using h)

/-- **The probability that the bet `j` is large at time `n`** [Ram26, proof of Lemma 3.22]. Under
the i.i.d. law of `Q`, the probability that `n > N_j` and the sum of `v j - μ_j` over the blocks of
`m j` observations that end at `n` is at least `n ε` is at most `48 / ε⁶ (1 / n²) 2^{-j}`, which
has a finite sum over `j` and `n`. -/
private lemma measure_lt_ceil_and_le_sum_le (Q : Measure 𝓧) [IsProbabilityMeasure Q] {j : ℕ}
    (hvm : Measurable (v j)) (hvB : ∀ x, |v j x| ≤ B j) (hB : 1 ≤ B j) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | ⌈2 ^ j * B j ^ 6⌉₊ < n ∧
      n * ε ≤ ∑ i ∈ Finset.range (n / m j), (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) -
        ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q)} ≤
      ENNReal.ofReal (48 / ε ^ 6 * (1 / (n : ℝ) ^ 2)) * 2⁻¹ ^ j := by
  set N := ⌈2 ^ j * B j ^ 6⌉₊
  set μ := ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q
  by_cases hn : N < n
  swap
  · simp [hn]
  set k := n / m j with hk_def
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
  rcases Nat.eq_zero_or_pos k with hk | hk
  · have hempty : {ω | N < n ∧ n * ε ≤ ∑ i ∈ Finset.range k,
        (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) - μ)} = ∅ := by
      ext ω
      simp only [hk, Finset.range_zero, Finset.sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun _ ↦ mul_pos hnpos hε
    rw [hempty, measure_empty]
    exact zero_le
  have hmp := measurePreserving_shift_iterate Q (n % m j)
  have hmeas : MeasurableSet {ω : ℕ → 𝓧 | n * ε ≤ ∑ i ∈ Finset.range k,
      (v j (seqBlock (m j) i ω) - μ)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦
      (hvm.comp (measurable_seqBlock _ _)).sub_const _)
  have hB0 : 0 ≤ B j := zero_le_one.trans hB
  calc Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | N < n ∧ n * ε ≤ ∑ i ∈ Finset.range k,
        (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) - μ)}
  _ ≤ Measure.infinitePi (fun _ : ℕ ↦ Q) ((shift 𝓧)^[n % m j] ⁻¹'
        {ω | n * ε ≤ ∑ i ∈ Finset.range k, (v j (seqBlock (m j) i ω) - μ)}) :=
      measure_mono fun ω hω ↦ hω.2
  _ = Measure.infinitePi (fun _ : ℕ ↦ Q)
        {ω | n * ε ≤ ∑ i ∈ Finset.range k, (v j (seqBlock (m j) i ω) - μ)} :=
      hmp.measure_preimage hmeas.nullMeasurableSet
  _ ≤ ENNReal.ofReal (Real.exp (-(n * ε) ^ 2 / (2 * k * B j ^ 2))) :=
      measure_le_sum_seqBlock_sub_le Q hvm hvB hB0 k (by positivity)
  _ ≤ ENNReal.ofReal (48 / ε ^ 6 * (1 / (n : ℝ) ^ 2)) * 2⁻¹ ^ j := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hn' : (2 : ℝ) ^ j * B j ^ 6 ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.2 hn.le)
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n (m j)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      set y := n * ε ^ 2 / (2 * B j ^ 2)
      have hy : 0 < y := by positivity
      calc Real.exp (-(n * ε) ^ 2 / (2 * k * B j ^ 2))
      _ ≤ Real.exp (-y) := by
          refine Real.exp_le_exp.2 ?_
          rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ n * ε ^ 2 * (2 * B j ^ 2) := by positivity
          nlinarith
      _ ≤ 6 / y ^ 3 := exp_neg_le_six_div_pow hy
      _ = 48 * B j ^ 6 / (ε ^ 6 * n ^ 3) := by
          simp only [y]
          field_simp
          ring
      _ ≤ 48 / ε ^ 6 * (1 / (n : ℝ) ^ 2) * 2⁻¹ ^ j := by
          rw [inv_pow, div_le_iff₀ (by positivity)]
          have h2 : (0 : ℝ) < 2 ^ j := by positivity
          field_simp
          have := mul_le_mul_of_nonneg_left hn' (by positivity : (0 : ℝ) ≤ 48 * n ^ 2)
          nlinarith

/-- **Growth of the mixture, almost surely, from above** [Ram26, proof of Lemma 3.22]. If the
normalized means `(∫ v j ∂Q ^ m j) / m j` of the bets are at most `r ≥ 0`, then under the i.i.d. law
of `Q`, almost surely, `(1/n) log E_n` has `limsup` at most `r`. -/
lemma ae_limsup_log_expBlockMixture_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hm : ∀ j, m j ≠ 0) (hvm : ∀ j, Measurable (v j)) (hvB : ∀ j x, |v j x| ≤ B j)
    (hB : ∀ j, 1 ≤ B j) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ j, (∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j ≤ r) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      limsup (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop ≤ r := by
  have hB0 (j : ℕ) : 0 ≤ B j := zero_le_one.trans (hB j)
  -- for every `ε > 0`, eventually `E_n ≤ exp (n (r + ε))`
  have hε (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ᶠ n in atTop,
      expBlockMixture m v B n ω ≤ ENNReal.ofReal (Real.exp (n * (r + ε))) := by
    set A : ℕ → ℕ → Set (ℕ → 𝓧) := fun n j ↦ {ω | ⌈2 ^ j * B j ^ 6⌉₊ < n ∧
      n * ε ≤ ∑ i ∈ Finset.range (n / m j), (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) -
        ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q)}
    have hsumm : Summable fun n : ℕ ↦ 48 / ε ^ 6 * (1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
    have hsum : ∑' n, Measure.infinitePi (fun _ : ℕ ↦ Q) (⋃ j, A n j) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ (measure_iUnion_le _).trans
        (tsum_le_tsum fun j ↦ measure_lt_ceil_and_le_sum_le Q (hvm j) (hvB j) (hB j) hε n))
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    filter_upwards [hω] with n hn
    simp only [Set.mem_iUnion, not_exists] at hn
    set X := ENNReal.ofReal (Real.exp (n * (r + ε)))
    have hX : 1 ≤ X := by
      rw [ENNReal.one_le_ofReal]
      exact Real.one_le_exp (by positivity)
    -- each weighted bet is at most `2^{-(j+1)} X`
    have hterm (j : ℕ) : ENNReal.ofReal (blockMixtureWeight B j) *
        offsetBlockBet (m j) (fun x ↦ ENNReal.ofReal (Real.exp (v j x))) n ω ≤
        2⁻¹ ^ (j + 1) * X := by
      have h2 : (2⁻¹ : ℝ≥0∞) ^ (j + 1) = ENNReal.ofReal (2⁻¹ ^ (j + 1)) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
      rw [h2, ← ENNReal.ofReal_mul (by positivity)]
      by_cases hN : ⌈2 ^ j * B j ^ 6⌉₊ < n
      · have hsmall : ∑ i ∈ Finset.range (n / m j),
            (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) -
              ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q) < n * ε :=
          lt_of_not_ge fun h ↦ hn j ⟨hN, h⟩
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsmall
        -- `k μ ≤ n r`
        have hkμ : ((n / m j : ℕ) : ℝ) * ∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q) ≤
            n * r := by
          have hmpos : (0 : ℝ) < m j := by exact_mod_cast Nat.pos_of_ne_zero (hm j)
          have h1 : ∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q) ≤ m j * r := by
            have := hr j
            rwa [div_le_iff₀ hmpos, mul_comm] at this
          have h2 : ((n / m j : ℕ) : ℝ) * m j ≤ n := by
            exact_mod_cast Nat.div_mul_le_self n (m j)
          calc ((n / m j : ℕ) : ℝ) * ∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)
          _ ≤ ((n / m j : ℕ) : ℝ) * (m j * r) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (((n / m j : ℕ) : ℝ) * m j) * r := by ring
          _ ≤ n * r := mul_le_mul_of_nonneg_right h2 hr0
        rw [offsetBlockBet_ofReal_exp, ← mul_assoc, mul_comm _ (m j : ℝ≥0∞)⁻¹, mul_assoc,
          ← ENNReal.ofReal_mul (blockMixtureWeight_pos B j).le]
        refine (mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 (by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (hm j)))).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
        · exact blockMixtureWeight_le (hB0 j)
        · linarith
      · refine (ofReal_mul_offsetBlockBet_le (hm j) (fun x ↦ (le_abs_self _).trans (hvB j x))
          (hB0 j) n ω).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : (n : ℝ) ≤ ⌈2 ^ j * B j ^ 6⌉₊ := by exact_mod_cast not_lt.1 hN
        have : 0 ≤ (n : ℝ) * (r + ε) := by positivity
        nlinarith [hB0 j]
    calc expBlockMixture m v B n ω
    _ ≤ 2⁻¹ + 2⁻¹ * ∑' j, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * X := by
        unfold expBlockMixture cashBlockMixture
        gcongr 2⁻¹ + 2⁻¹ * ?_
        exact tsum_le_tsum hterm
    _ = 2⁻¹ + 2⁻¹ * X := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two_add_one, one_mul]
    _ ≤ 2⁻¹ * X + 2⁻¹ * X := by
        gcongr
        exact le_mul_of_one_le_right zero_le hX
    _ = X := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  -- along `ε = 1 / (p + 1)`
  have hall : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ p : ℕ, ∀ᶠ n in atTop,
      expBlockMixture m v B n ω ≤ ENNReal.ofReal (Real.exp (n * (r + 1 / (p + 1)))) :=
    ae_all_iff.2 fun p ↦ hε _ (by positivity)
  filter_upwards [hall] with ω hω
  have hlim : Tendsto (fun p : ℕ ↦ (((r + 1 / (p + 1) : ℝ)) : EReal)) atTop (𝓝 (r : EReal)) := by
    have h := tendsto_const_nhds (x := r).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    exact (continuous_coe_real_ereal.tendsto _).comp h
  refine ge_of_tendsto' hlim fun p ↦ limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hω p, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : EReal) < n := by exact_mod_cast hn0
  rw [EReal.div_le_iff_le_mul hn0' (EReal.natCast_ne_top n)]
  refine (ENNReal.log_le_log hn).trans_eq ?_
  rw [ENNReal.log_ofReal_exp, ← EReal.coe_natCast, ← EReal.coe_mul]

end Growth

/-! ### The expected time of the tests -/

/-- **The expected sample size of the threshold tests of the mixture** [Ram26, (3.11)]. Let `v j`
be a measurable member of the family on `m j ≥ 1` observations, bounded from above, with a positive
mean `μ_j` under `Q ^ m j`, and `α ∈ (0, 1)`. Under the i.i.d. law of `Q`, the first time
`n ≥ 1` at which the mixture reaches `1/α` has expectation at most
`(m j / μ_j) (log (2 m j / (α w_j)) + max (0, sup v j))`, for the weight `w_j` of the bet `j`. -/
lemma lintegral_hittingAfter_expBlockMixture_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {m : ℕ → ℕ} {v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} {B : ℕ → ℝ} (hB : ∀ j, 0 ≤ B j) {j : ℕ}
    (hm : m j ≠ 0) (hvm : Measurable (v j)) (hbdd : BddAbove (Set.range (v j)))
    (hpos : 0 < ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (expBlockMixture m v B) (Set.Ici (ENNReal.ofReal α)⁻¹) 1
        ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      ENNReal.ofReal (m j / (∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q) *
        (Real.log (2 * m j / (α * blockMixtureWeight B j)) + max 0 (⨆ x, v j x))) := by
  set μ := ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q
  set w := blockMixtureWeight B j
  set h := Real.log (2 * m j / (α * w))
  set C := max 0 (⨆ x, v j x)
  have hw0 : 0 < w := blockMixtureWeight_pos B j
  have hw1 : w ≤ 1 / 2 := (blockMixtureWeight_le (hB j)).trans (by
    calc (2⁻¹ : ℝ) ^ (j + 1) ≤ 2⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num)
  have hm1 : (1 : ℝ) ≤ m j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hh : 0 < h := by
    refine Real.log_pos ?_
    rw [one_lt_div (by positivity)]
    nlinarith
  have hvC (x : Fin (m j) → 𝓧) : v j x ≤ C := (le_ciSup hbdd x).trans (le_max_right _ _)
  -- pathwise, the test stops after at most `m j` times the number of blocks at which the sum of
  -- `v j` reaches `h`
  have hpath (ω : ℕ → 𝓧) : ENat.toENNReal (hittingAfter (expBlockMixture m v B)
      (Set.Ici (ENNReal.ofReal α)⁻¹) 1 ω) ≤ m j * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω)) (Set.Ici h) 0 ω) := by
    set K := hittingAfter (fun k ω ↦ ∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω))
      (Set.Ici h) 0 ω with hK
    rcases eq_or_ne K ⊤ with hKt | hKt
    · rw [ENat.toENNReal_eq_top.2 hKt, ENNReal.mul_top (by exact_mod_cast hm)]
      exact le_top
    obtain ⟨k, hk⟩ := WithTop.exists_eq_natCast_of_ne_top hKt
    have hmem := hittingAfter_mem_set_of_ne_top hKt
    rw [← hK, hk, Set.mem_Ici, WithTop.untopA_natCast] at hmem
    have hk1 : k ≠ 0 := by
      rintro rfl
      rw [Finset.range_zero, Finset.sum_empty] at hmem
      linarith
    have hle : hittingAfter (expBlockMixture m v B) (Set.Ici (ENNReal.ofReal α)⁻¹) 1 ω ≤
        (k * m j : ℕ) := by
      refine hittingAfter_le_of_mem (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk1 hm)) ?_
      rw [Set.mem_Ici]
      refine le_trans ?_ (ofReal_le_expBlockMixture B hm (k * m j) ω)
      rw [Nat.mul_mod_left, Nat.mul_div_cancel k (Nat.pos_of_ne_zero hm), Function.iterate_zero,
        id, ← ENNReal.ofReal_inv_of_pos hα0]
      refine ENNReal.ofReal_le_ofReal ?_
      calc α⁻¹ = w / (2 * m j) * Real.exp h := by
            rw [Real.exp_log (by positivity)]
            field_simp
      _ ≤ w / (2 * m j) * Real.exp (∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω)) := by
            gcongr
    calc ENat.toENNReal (hittingAfter (expBlockMixture m v B) (Set.Ici (ENNReal.ofReal α)⁻¹) 1 ω)
    _ ≤ ENat.toENNReal ((k * m j : ℕ) : ℕ∞) := ENat.toENNReal_le.2 hle
    _ = m j * ENat.toENNReal K := by
        have h2 : ENat.toENNReal K = k := by
          rw [hk]
          exact ENat.toENNReal_coe k
        rw [h2, ENat.toENNReal_coe]
        push_cast
        ring
  have hwald := lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q) hvm hvC hpos (fun _ ↦ le_rfl) h
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter (expBlockMixture m v B) (Set.Ici (ENNReal.ofReal α)⁻¹)
        1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ ≤ ∫⁻ ω, m j * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω)) (Set.Ici h) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := lintegral_mono hpath
  _ = m j * ∫⁻ ω, ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω)) (Set.Ici h) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
      lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
  _ ≤ m j * ENNReal.ofReal ((h + C) / μ) := by gcongr
  _ = ENNReal.ofReal (m j / μ * (h + C)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

/-! ### The growth rate of the mixture -/

section Rate

variable {m : ℕ → ℕ} {v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} {B : ℕ → ℝ}

/-- **The growth rate of the mixture, almost surely** [Ram26, Lemma 3.22, (3.10)]. For bounded
measurable bets `exp (v j)` on `m j ≥ 1` observations, with `|v j| ≤ B j`, `B j ≥ 1`, under the
i.i.d. law of every probability measure `Q`, almost surely, `(1/n) log E_n` tends to
`r(Q) = max (0, sup_j (∫ v j ∂Q ^ m j) / m j)`, possibly `∞`. -/
lemma ae_tendsto_log_expBlockMixture (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hm : ∀ j, m j ≠ 0) (hvm : ∀ j, Measurable (v j)) (hvB : ∀ j x, |v j x| ≤ B j)
    (hB : ∀ j, 1 ≤ B j) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      Tendsto (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop
        (𝓝 (max 0 (⨆ j, (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) :
          EReal)))) := by
  set r := max 0 (⨆ j, (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal))
  have hint (j : ℕ) : Integrable (v j) (Measure.pi fun _ : Fin (m j) ↦ Q) :=
    Integrable.of_bound (hvm j).aestronglyMeasurable (B j)
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hvB j x)
  have hlow : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ j,
      (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop :=
    ae_all_iff.2 fun j ↦ ae_le_liminf_log_expBlockMixture B Q (hm j) (hint j)
  have hup : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      limsup (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop ≤ r := by
    rcases eq_or_ne r ⊤ with hr | hr
    · exact ae_of_all _ fun ω ↦ hr ▸ le_top
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr' : r = ((r.toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hr (ne_bot_of_le_ne_bot EReal.zero_ne_bot hr0)).symm
    rw [hr']
    refine ae_limsup_log_expBlockMixture_le Q hm hvm hvB hB (EReal.toReal_nonneg hr0) fun j ↦ ?_
    have h : (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) ≤ r :=
      (le_iSup (fun j ↦ (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) :
        EReal)) j).trans (le_max_right 0 _)
    rw [hr'] at h
    exact EReal.coe_le_coe_iff.1 h
  filter_upwards [hlow, hup] with ω hl hu
  exact tendsto_of_le_liminf_of_limsup_le
    (max_le (zero_le_liminf_log_cashBlockMixture ω) (iSup_le hl)) hu

/-- **The growth rate of the mixture, in expectation** [Ram26, Lemma 3.22, (3.10)]. For bounded
measurable bets `exp (v j)` on `m j ≥ 1` observations, under the i.i.d. law of every probability
measure `Q`, `(1/n) 𝔼 log E_n` has `liminf` at least
`r(Q) = max (0, sup_j (∫ v j ∂Q ^ m j) / m j)`. -/
lemma le_liminf_eintegral_log_expBlockMixture_of_forall (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hm : ∀ j, m j ≠ 0) (hvm : ∀ j, Measurable (v j))
    (hvB : ∀ j x, |v j x| ≤ B j) :
    max 0 (⨆ j, (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal)) ≤
      liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (expBlockMixture m v B n ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop :=
  max_le (zero_le_liminf_eintegral_log_cashBlockMixture _)
    (iSup_le fun j ↦ le_liminf_eintegral_log_expBlockMixture B Q (hm j) (hvm j) (hvB j))

end Rate

end ProbabilityTheory
