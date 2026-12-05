/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Blockwise
public import LMLExplore.EValues.Null.Basic
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.ProductMeasure.Blocks
public import TauCeti.Probability.Process.Filtration.Comp
public import Mathlib.Probability.Process.HittingTime
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.EValues.EProcess.Closure
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.PSeries
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner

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
numbers along the blocks of each offset
(`ProbabilityTheory.ae_tendsto_sum_seqBlock_shift_iterate_mod_div`); the upper bound from
Hoeffding's inequality along the blocks (`ProbabilityTheory.measure_sum_seqBlock_sub_ge_le`) and
the Borel–Cantelli lemma, the weights making the probabilities that the bet `j` is large at time
`n` summable over `j` and `n`. Its threshold tests have the expected sample size [Ram26, (3.11)],
by Wald's bound along the blocks of the offset `0`.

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
* `ProbabilityTheory.inv_two_le_cashBlockMixture`: the cash-hedged mixture is at least `1/2`.
* `ProbabilityTheory.expBlockMixture_ne_top`: the mixture of bounded bets is finite everywhere.
* `ProbabilityTheory.ae_tendsto_log_expBlockMixture`,
  `ProbabilityTheory.le_liminf_eintegral_log_expBlockMixture_of_forall`: its growth rate, almost
  surely and in expectation [Ram26, Lemma 3.22, (3.10)].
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

public section

open MeasureTheory Filter
open TauCeti.Probability (shift shift_iterate_apply measurable_shift_iterate)
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-! ### The product of a bet over the blocks of an offset -/

/-- **The product of a bet over the blocks of an offset is a test supermartingale.** For a bet `G`
on `m ≥ 1` observations, an e-variable for the `m`-sample null of a null `S₁` of probability
measures, the product of `G` over the first `k` blocks of `m` observations after the first `s` is
a test supermartingale for the i.i.d. null and the filtration of the observations sampled at the
block ends `s + k * m`. -/
lemma isTestSupermartingale_seqBlockProd_shift_iterate (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {m : ℕ} (hm : m ≠ 0) {G : (Fin m → 𝓧) → ℝ≥0∞} (hG : IsEVar G (sampleNull S₁ m)) (s : ℕ) :
    IsTestSupermartingale (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω))
      ((Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)).comp
        ((strictMono_mul_right_of_pos (Nat.pos_of_ne_zero hm)).const_add s).monotone)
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

/-- **The lifted product of a bet over the blocks of an offset is an e-process.** For a null `S₁`
of probability measures, the product of a bet `G` on `m ≥ 1` observations, an e-variable for the
`m`-sample null, over the first `k` blocks of `m` observations after the first
`s`, at the time `s + k * m`, and `0` at the times that are not block ends, is an e-process for the
i.i.d. null in the filtration of the observations. -/
lemma isEProcess_extend_seqBlockProd_shift_iterate (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {m : ℕ} (hm : m ≠ 0) {G : (Fin m → 𝓧) → ℝ≥0∞} (hG : IsEVar G (sampleNull S₁ m)) (s : ℕ) :
    IsEProcess (Function.extend (fun k : ℕ ↦ s + k * m)
      (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) 0)
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) := by
  refine IsEProcess.extend ((strictMono_mul_right_of_pos (Nat.pos_of_ne_zero hm)).const_add s) ?_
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

lemma offsetBlockBet_def (m : ℕ) (G : (Fin m → 𝓧) → ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) :
    offsetBlockBet m G n ω = (m : ℝ≥0∞)⁻¹ * seqBlockProd m G (n / m) ((shift 𝓧)^[n % m] ω) :=
  (rfl)

/-- The offset block bet is the average over the offsets `s < m` of the lifted products of the bet
over the blocks after the first `s` observations. -/
lemma offsetBlockBet_eq_sum {m : ℕ} (hm : m ≠ 0) (G : (Fin m → 𝓧) → ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) :
    offsetBlockBet m G n ω = ∑ s : Fin m, (m : ℝ≥0∞)⁻¹ *
      Function.extend (fun k : ℕ ↦ (s : ℕ) + k * m)
        (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[s] ω)) 0 n ω := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  rw [offsetBlockBet_def, Finset.sum_eq_single (⟨n % m, Nat.mod_lt n hmpos⟩ : Fin m)]
  · congr 1
    have h : n % m + n / m * m = n := by
      rw [Nat.mul_comm]
      exact Nat.mod_add_div n m
    have h' : Function.extend (fun k : ℕ ↦ n % m + k * m)
        (fun k ω ↦ seqBlockProd m G k ((shift 𝓧)^[n % m] ω)) 0 (n % m + n / m * m) =
          fun ω ↦ seqBlockProd m G (n / m) ((shift 𝓧)^[n % m] ω) :=
      ((strictMono_mul_right_of_pos hmpos).const_add (n % m)).injective.extend_apply _ 0 (n / m)
    rw [h] at h'
    exact (congrFun h' ω).symm
  · intro s _ hs
    rw [Function.extend_apply', Pi.zero_apply, Pi.zero_apply, mul_zero]
    rintro ⟨k, hk⟩
    have h : (s : ℕ) = n % m := by
      rw [← hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
    exact hs (Fin.ext h)
  · simp

/-- **The offset block bet is an e-process** for the i.i.d. null of a null `S₁` of probability
measures, in the filtration of the observations, if `G` is an e-variable for the `m`-sample null,
`m ≥ 1` [Ram26, proof of Lemma 3.22]. -/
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

variable (m G w) in
lemma cashBlockMixture_def (n : ℕ) (ω : ℕ → 𝓧) :
    cashBlockMixture m G w n ω = 2⁻¹ + 2⁻¹ * ∑' j, w j * offsetBlockBet (m j) (G j) n ω :=
  (rfl)

/-- The cash-hedged mixture keeps its cash reserve: it is at least `1/2`. -/
lemma inv_two_le_cashBlockMixture (n : ℕ) (ω : ℕ → 𝓧) : 2⁻¹ ≤ cashBlockMixture m G w n ω := by
  rw [cashBlockMixture_def]
  exact le_self_add

/-- The weighted offset block bet of each bet `G j` is at most twice the cash-hedged mixture. -/
lemma inv_two_mul_le_cashBlockMixture (j n : ℕ) (ω : ℕ → 𝓧) :
    2⁻¹ * (w j * offsetBlockBet (m j) (G j) n ω) ≤ cashBlockMixture m G w n ω := by
  rw [cashBlockMixture_def]
  refine le_add_left ?_
  gcongr
  exact le_tsum (fun j ↦ w j * offsetBlockBet (m j) (G j) n ω) j

/-- If, at time `n`, each weighted offset block bet `w j V_j n` is at most `2^{-(j+1)} X` for some
`X ≥ 1`, then the cash-hedged mixture is at most `X` at time `n`. -/
lemma cashBlockMixture_le_of_forall_le {n : ℕ} {ω : ℕ → 𝓧} {X : ℝ≥0∞} (hX : 1 ≤ X)
    (h : ∀ j, w j * offsetBlockBet (m j) (G j) n ω ≤ 2⁻¹ ^ (j + 1) * X) :
    cashBlockMixture m G w n ω ≤ X :=
  calc cashBlockMixture m G w n ω
  _ ≤ 2⁻¹ + 2⁻¹ * ∑' j, (2⁻¹ : ℝ≥0∞) ^ (j + 1) * X := by
      rw [cashBlockMixture_def]
      gcongr 2⁻¹ + 2⁻¹ * ?_
      exact tsum_le_tsum h
  _ = 2⁻¹ + 2⁻¹ * X := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two_add_one, one_mul]
  _ ≤ 2⁻¹ * X + 2⁻¹ * X := by
      gcongr
      exact le_mul_of_one_le_right zero_le hX
  _ = X := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **The cash-hedged mixture is an e-process** for the i.i.d. null of a null `S₁` of probability
measures, in the filtration of the observations, if the bets `G j` on `m j ≥ 1` observations are
e-variables for the sample nulls and the weights have sum at most `1` [Ram26, proof of
Lemma 3.22]. -/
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
  simp [cashBlockMixture_def]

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
  rw [← EReal.coe_zero]
  exact EReal.le_liminf_div_natCast_of_le (r := fun _ ↦ -Real.log 2)
    (tendsto_const_div_atTop_nhds_zero_nat _)
    (.of_forall fun n ↦ neg_log_two_le_log_cashBlockMixture n ω)

/-- The expected logarithm of the cash-hedged mixture grows at a nonnegative rate under every
probability measure: `liminf (1/n) 𝔼 log E_n ≥ 0`. -/
lemma zero_le_liminf_eintegral_log_cashBlockMixture (P : Measure (ℕ → 𝓧))
    [IsProbabilityMeasure P] :
    0 ≤ liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (cashBlockMixture m G w n ω) ∂P) / (n : EReal))
      atTop := by
  rw [← EReal.coe_zero]
  refine EReal.le_liminf_div_natCast_of_le (r := fun _ ↦ -Real.log 2)
    (tendsto_const_div_atTop_nhds_zero_nat _) (.of_forall fun n ↦ ?_)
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

lemma blockMixtureWeight_def (B : ℕ → ℝ) (j : ℕ) :
    blockMixtureWeight B j = 2⁻¹ ^ (j + 1) * Real.exp (-(⌈2 ^ j * B j ^ 6⌉₊ * B j)) :=
  (rfl)

/-- **The cash-hedged mixture of the offset block bets `exp (v j)`** [Ram26, (3.13)], with the
weights `blockMixtureWeight B`. -/
noncomputable def expBlockMixture (m : ℕ → ℕ) (v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ) (B : ℕ → ℝ) :
    ℕ → (ℕ → 𝓧) → ℝ≥0∞ :=
  cashBlockMixture m (fun j x ↦ ENNReal.ofReal (Real.exp (v j x)))
    (fun j ↦ ENNReal.ofReal (blockMixtureWeight B j))

lemma expBlockMixture_def (m : ℕ → ℕ) (v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ) (B : ℕ → ℝ) :
    expBlockMixture m v B = cashBlockMixture m (fun j x ↦ ENNReal.ofReal (Real.exp (v j x)))
      (fun j ↦ ENNReal.ofReal (blockMixtureWeight B j)) :=
  (rfl)

section ExpBlockMixture

variable {m : ℕ → ℕ} {v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} {B : ℕ → ℝ}

/-- The weights of the mixture are positive. -/
lemma blockMixtureWeight_pos (B : ℕ → ℝ) (j : ℕ) : 0 < blockMixtureWeight B j := by
  rw [blockMixtureWeight_def]
  positivity

/-- The weight of the bet `j` is at most `2^{-(j+1)}`. -/
lemma blockMixtureWeight_le {j : ℕ} (hB : 0 ≤ B j) : blockMixtureWeight B j ≤ 2⁻¹ ^ (j + 1) := by
  rw [blockMixtureWeight_def]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_nonpos]
  positivity

/-- The weights of the mixture have sum at most `1`. -/
lemma tsum_ofReal_blockMixtureWeight_le (hB : ∀ j, 0 ≤ B j) :
    ∑' j, ENNReal.ofReal (blockMixtureWeight B j) ≤ 1 := by
  refine (tsum_le_tsum fun j ↦ ?_).trans_eq ENNReal.tsum_geometric_two_add_one
  refine (ENNReal.ofReal_le_ofReal (blockMixtureWeight_le (hB j))).trans_eq ?_
  simp [ENNReal.inv_pow]

/-- The cash-hedged mixture of the offset block bets `exp (v j)` is an e-process for the i.i.d.
null of a null `S₁` of probability measures, in the filtration of the observations, if each
`exp (v j)` is an e-variable for the `m j`-sample null, `m j ≥ 1`, and `B j ≥ 0`. -/
lemma isEProcess_expBlockMixture (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hm : ∀ j, m j ≠ 0)
    (hv : ∀ j, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (v j x))) (sampleNull S₁ (m j)))
    (hB : ∀ j, 0 ≤ B j) :
    IsEProcess (expBlockMixture m v B) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull S₁) := by
  rw [expBlockMixture_def]
  exact isEProcess_cashBlockMixture hS₁ hm hv (tsum_ofReal_blockMixtureWeight_le hB)

/-- The offset block bet of `exp v` at time `n` is the exponential of the sum of `v` over the
blocks that end at `n`, divided by `m`. -/
lemma offsetBlockBet_ofReal_exp {m : ℕ} (v : (Fin m → 𝓧) → ℝ) (n : ℕ) (ω : ℕ → 𝓧) :
    offsetBlockBet m (fun x ↦ ENNReal.ofReal (Real.exp (v x))) n ω = (m : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range (n / m),
        v (seqBlock m i ((shift 𝓧)^[n % m] ω)))) := by
  rw [offsetBlockBet_def, seqBlockProd_ofReal_exp]

/-- For a weight `w ≥ 0` and bets on `m ≥ 1` observations, the weighted offset block bet of `exp v`
at time `n` is at most `w` times the exponential of the sum of `v` over the blocks that end at
`n`. -/
private lemma ofReal_mul_offsetBlockBet_le_ofReal_exp_sum {m : ℕ} (hm : m ≠ 0)
    (v : (Fin m → 𝓧) → ℝ) {w : ℝ} (hw : 0 ≤ w) (n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal w * offsetBlockBet m (fun x ↦ ENNReal.ofReal (Real.exp (v x))) n ω ≤
      ENNReal.ofReal (w * Real.exp (∑ i ∈ Finset.range (n / m),
        v (seqBlock m i ((shift 𝓧)^[n % m] ω)))) := by
  rw [offsetBlockBet_ofReal_exp, ← mul_assoc, mul_comm _ (m : ℝ≥0∞)⁻¹, mul_assoc,
    ← ENNReal.ofReal_mul hw]
  exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hm))

/-- At time `n`, the cash-hedged mixture is at least the weight of the bet `j` divided by `2 m j`,
times the exponential of the sum of `v j` over the blocks of `m j` observations that end at `n`. -/
lemma ofReal_le_expBlockMixture (B : ℕ → ℝ) (j n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal (blockMixtureWeight B j / (2 * m j) * Real.exp (∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)))) ≤ expBlockMixture m v B n ω := by
  rcases eq_or_ne (m j) 0 with hm | hm
  · have h0 : ((m j : ℕ) : ℝ) = 0 := by exact_mod_cast hm
    simp [h0]
  rw [expBlockMixture_def]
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
  exact ENNReal.log_le_log (ofReal_le_expBlockMixture B j n ω)

/-- The weighted offset block bet `j` at time `n`, for bets of logarithm at most `B j ≥ 0`, is at
most `2^{-(j+1)} exp ((n - N_j) B_j)`. -/
private lemma ofReal_mul_offsetBlockBet_le {j : ℕ} (hm : m j ≠ 0) (hv : ∀ x, v j x ≤ B j)
    (hB : 0 ≤ B j) (n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.ofReal (blockMixtureWeight B j) *
      offsetBlockBet (m j) (fun x ↦ ENNReal.ofReal (Real.exp (v j x))) n ω ≤
      ENNReal.ofReal (2⁻¹ ^ (j + 1) * Real.exp ((n - ⌈2 ^ j * B j ^ 6⌉₊) * B j)) := by
  refine (ofReal_mul_offsetBlockBet_le_ofReal_exp_sum hm (v j) (blockMixtureWeight_pos B j).le n
    ω).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [blockMixtureWeight_def, mul_assoc, ← Real.exp_add]
  gcongr
  have hsum : ∑ i ∈ Finset.range (n / m j), v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) ≤
      (n / m j : ℕ) * B j := by
    simpa using Finset.sum_le_card_nsmul (Finset.range (n / m j)) _ (B j) fun i _ ↦ hv _
  have hk : ((n / m j : ℕ) : ℝ) * B j ≤ n * B j :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self n (m j)) hB
  nlinarith

/-- **The cash-hedged mixture is finite everywhere** [Ram26, proof of Lemma 3.22], for bets on
`m j ≥ 1` observations of logarithm at most `B j`, `B j ≥ 1`. -/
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
        show ENNReal.ofReal (2⁻¹ ^ (j + 1)) = 2⁻¹ ^ (j + 1) by simp [ENNReal.inv_pow]]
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
  rw [expBlockMixture_def, cashBlockMixture_def]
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

/-- **Growth of the mixture, almost surely, from below** [Ram26, proof of Lemma 3.22]. Under the
i.i.d. law of `Q`, almost surely, `(1/n) log E_n` has `liminf` at least the normalized mean
`(∫ v j ∂Q ^ m j) / m j` of every member `v j` of the family on `m j ≥ 1` observations, integrable
under `Q ^ m j`. -/
lemma ae_le_liminf_log_expBlockMixture (B : ℕ → ℝ) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {j : ℕ} (hm : m j ≠ 0) (hint : Integrable (v j) (Measure.pi fun _ : Fin (m j) ↦ Q)) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop := by
  filter_upwards [ae_tendsto_sum_seqBlock_shift_iterate_mod_div Q hm hint] with ω hω
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat
    (Real.log (blockMixtureWeight B j / (2 * m j)))).add hω
  rw [zero_add] at hlim
  exact EReal.le_liminf_div_natCast_of_le (hlim.congr fun n ↦ (add_div _ _ _).symm)
    (.of_forall fun n ↦ le_log_expBlockMixture B hm n ω)

/-- **Growth of the mixture, in expectation, from below** [Ram26, proof of Lemma 3.22]. Under the
i.i.d. law of `Q`, `(1/n) 𝔼 log E_n` has `liminf` at least the normalized mean
`(∫ v j ∂Q ^ m j) / m j` of every member `v j` of the family on `m j ≥ 1` observations, integrable
under `Q ^ m j`. -/
lemma le_liminf_eintegral_log_expBlockMixture (B : ℕ → ℝ) (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {j : ℕ} (hm : m j ≠ 0)
    (hint : Integrable (v j) (Measure.pi fun _ : Fin (m j) ↦ Q)) :
    (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (expBlockMixture m v B n ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop := by
  set μ := ∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)
  set c := Real.log (blockMixtureWeight B j / (2 * m j))
  have hsum (n : ℕ) : Integrable (fun ω ↦ ∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω))) (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_seqBlock_shift_iterate Q hint i _
  have hcsum (n : ℕ) : Integrable (fun ω ↦ c + ∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω))) (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    (integrable_const c).add (hsum n)
  have hval (n : ℕ) : ∫ ω, (c + ∑ i ∈ Finset.range (n / m j),
      v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω))) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
        c + (n / m j : ℕ) * μ := by
    rw [integral_add (integrable_const c) (hsum n), integral_const, probReal_univ, one_smul,
      integral_sum_seqBlock_shift_iterate Q hint]
  have hlim : Tendsto (fun n : ℕ ↦ (c + (n / m j : ℕ) * μ) / n) atTop (𝓝 (μ / m j)) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat c).add
      ((LMLExplore.tendsto_nat_div_div_atTop (m := m j)).mul_const μ)
    rw [zero_add, inv_mul_eq_div] at h
    refine h.congr fun n ↦ ?_
    rw [add_div, div_mul_eq_mul_div]
  refine EReal.le_liminf_div_natCast_of_le hlim (.of_forall fun n ↦ ?_)
  rw [← hval n, ← eintegral_eq_integral (hcsum n)]
  exact eintegral_mono fun ω ↦ le_log_expBlockMixture B hm n ω

/-- The real inequality behind the choice `N_j = ⌈2^j B_j^6⌉`: for `0 < k ≤ n`, `B > 0`, `ε > 0`
and `2^j B⁶ ≤ n`, the Hoeffding bound `exp (-2 (n ε)² / (k (B - (-B))²))` for `k` blocks with values
in `[-B, B]` is at most `48 / ε⁶ (1 / n²) 2^{-j}`. -/
private lemma exp_hoeffding_le_of_two_pow_mul_le {n k B ε : ℝ} {j : ℕ} (hk : 0 < k)
    (hkn : k ≤ n) (hB : 0 < B) (hε : 0 < ε) (hn : 2 ^ j * B ^ 6 ≤ n) :
    Real.exp (-(2 * (n * ε) ^ 2 / (k * (B - -B) ^ 2))) ≤ 48 / ε ^ 6 * (1 / n ^ 2) * 2⁻¹ ^ j := by
  have hnpos : 0 < n := hk.trans_le hkn
  set y := n * ε ^ 2 / (2 * B ^ 2)
  have hy : 0 < y := by positivity
  calc Real.exp (-(2 * (n * ε) ^ 2 / (k * (B - -B) ^ 2)))
  _ ≤ Real.exp (-y) := by
      -- `y ≤ (n ε)² / (2 k B²)` since `k ≤ n`
      refine Real.exp_le_exp.2 ?_
      rw [neg_le_neg_iff, div_le_div_iff₀ (by positivity) (mul_pos hk (pow_pos (by linarith) 2))]
      have : 0 ≤ n * ε ^ 2 * (2 * B ^ 2) := by positivity
      nlinarith
  _ ≤ 6 / y ^ 3 := by simpa [Nat.factorial] using Real.exp_neg_le_factorial_div_pow hy 3
  _ = 48 * B ^ 6 / (ε ^ 6 * n ^ 3) := by
      simp only [y]
      field_simp
      ring
  _ ≤ 48 / ε ^ 6 * (1 / n ^ 2) * 2⁻¹ ^ j := by
      rw [inv_pow, div_le_iff₀ (by positivity)]
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      field_simp
      have := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 48 * n ^ 2)
      nlinarith

/-- **The probability that the bet `j` is large at time `n`** [Ram26, proof of Lemma 3.22]. Under
the i.i.d. law of `Q`, the probability that `n > N_j` and the sum of `v j - μ_j` over the blocks of
`m j` observations that end at `n` is at least `n ε` is at most `48 / ε⁶ (1 / n²) 2^{-j}`, which
has a finite sum over `j` and `n`. -/
private lemma measure_lt_ceil_and_sum_ge_le (Q : Measure 𝓧) [IsProbabilityMeasure Q] {j : ℕ}
    (hvm : Measurable (v j)) (hvB : ∀ x, |v j x| ≤ B j) (hB : 1 ≤ B j) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | ⌈2 ^ j * B j ^ 6⌉₊ < n ∧
      n * ε ≤ ∑ i ∈ Finset.range (n / m j), (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) -
        ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q)} ≤
      ENNReal.ofReal (48 / ε ^ 6 * (1 / (n : ℝ) ^ 2)) * 2⁻¹ ^ j := by
  set N := ⌈2 ^ j * B j ^ 6⌉₊
  set μ := ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q
  -- Step 1: the event is empty when `n ≤ N_j`, or when there is no complete block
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
  -- Step 2: drop the offset by invariance of the i.i.d. law under the shift, apply Hoeffding's
  -- inequality along the `k` blocks, and bound the result using `2^j B_j^6 ≤ N_j < n`
  have hmp := measurePreserving_shift_iterate Q (n % m j)
  have hmeas : MeasurableSet {ω : ℕ → 𝓧 | n * ε ≤ ∑ i ∈ Finset.range k,
      (v j (seqBlock (m j) i ω) - μ)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ ↦
      (hvm.comp (measurable_seqBlock _ _)).sub_const _)
  calc Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | N < n ∧ n * ε ≤ ∑ i ∈ Finset.range k,
        (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) - μ)}
  _ ≤ Measure.infinitePi (fun _ : ℕ ↦ Q) ((shift 𝓧)^[n % m j] ⁻¹'
        {ω | n * ε ≤ ∑ i ∈ Finset.range k, (v j (seqBlock (m j) i ω) - μ)}) :=
      measure_mono fun ω hω ↦ hω.2
  _ = Measure.infinitePi (fun _ : ℕ ↦ Q)
        {ω | n * ε ≤ ∑ i ∈ Finset.range k, (v j (seqBlock (m j) i ω) - μ)} :=
      hmp.measure_preimage hmeas.nullMeasurableSet
  _ ≤ ENNReal.ofReal (Real.exp (-(2 * (n * ε) ^ 2 / (k * (B j - -B j) ^ 2)))) :=
      measure_sum_seqBlock_sub_ge_le Q hvm (fun x ↦ Set.mem_Icc.2 (abs_le.1 (hvB x))) k
        (by positivity)
  _ ≤ ENNReal.ofReal (48 / ε ^ 6 * (1 / (n : ℝ) ^ 2)) * 2⁻¹ ^ j := by
      rw [show (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal (2⁻¹ ^ j) by simp [ENNReal.inv_pow],
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (exp_hoeffding_le_of_two_pow_mul_le
        (by exact_mod_cast hk) (by exact_mod_cast Nat.div_le_self n (m j))
        (zero_lt_one.trans_le hB) hε ((Nat.le_ceil _).trans (Nat.cast_le.2 hn.le)))

/-- At a time `n` at which, if `n > N_j`, the sum of `v j` minus `μ` over the blocks of `m j ≥ 1`
observations that end at `n` is below `n ε`, the weighted offset block bet `j` of bets with
`|v j| ≤ B j`, `B j ≥ 0`, is at most `2^{-(j+1)} exp (n (r + ε))`, when `μ / m j ≤ r`, `r ≥ 0`,
`ε > 0`. -/
private lemma ofReal_mul_offsetBlockBet_le_of_sum_lt {j : ℕ} (hm : m j ≠ 0)
    (hvB : ∀ x, |v j x| ≤ B j) (hB : 0 ≤ B j) {μ r ε : ℝ} (hr0 : 0 ≤ r) (hε : 0 < ε)
    (hr : μ / m j ≤ r) {n : ℕ} {ω : ℕ → 𝓧}
    (hsmall : ⌈2 ^ j * B j ^ 6⌉₊ < n → ∑ i ∈ Finset.range (n / m j),
      (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) - μ) < n * ε) :
    ENNReal.ofReal (blockMixtureWeight B j) *
      offsetBlockBet (m j) (fun x ↦ ENNReal.ofReal (Real.exp (v j x))) n ω ≤
      2⁻¹ ^ (j + 1) * ENNReal.ofReal (Real.exp (n * (r + ε))) := by
  rw [show (2⁻¹ : ℝ≥0∞) ^ (j + 1) = ENNReal.ofReal (2⁻¹ ^ (j + 1)) by simp [ENNReal.inv_pow],
    ← ENNReal.ofReal_mul (by positivity)]
  by_cases hN : ⌈2 ^ j * B j ^ 6⌉₊ < n
  · have hs := hsmall hN
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    -- `k μ ≤ n r`, for the number `k = n / m j` of blocks
    have hmpos : (0 : ℝ) < m j := by exact_mod_cast Nat.pos_of_ne_zero hm
    have h1 : μ ≤ m j * r := by rwa [div_le_iff₀ hmpos, mul_comm] at hr
    have h2 : ((n / m j : ℕ) : ℝ) * m j ≤ n := by exact_mod_cast Nat.div_mul_le_self n (m j)
    have hkμ : ((n / m j : ℕ) : ℝ) * μ ≤ n * r := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (n / m j)),
        mul_le_mul_of_nonneg_right h2 hr0]
    refine (ofReal_mul_offsetBlockBet_le_ofReal_exp_sum hm (v j) (blockMixtureWeight_pos B j).le n
      ω).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    · exact blockMixtureWeight_le hB
    · linarith
  · refine (ofReal_mul_offsetBlockBet_le hm (fun x ↦ (le_abs_self _).trans (hvB x)) hB n
      ω).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (n : ℝ) ≤ ⌈2 ^ j * B j ^ 6⌉₊ := by exact_mod_cast not_lt.1 hN
    have : 0 ≤ (n : ℝ) * (r + ε) := by positivity
    nlinarith

/-- **Growth of the mixture, almost surely, from above, with a margin.** For measurable bets on
`m j ≥ 1` observations with `|v j| ≤ B j`, `B j ≥ 1`, if the normalized means
`(∫ v j ∂Q ^ m j) / m j` are at most `r ≥ 0`, then for every `ε > 0`, under the i.i.d. law of `Q`,
almost surely, eventually `E_n ≤ exp (n (r + ε))`. -/
lemma ae_eventually_expBlockMixture_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hm : ∀ j, m j ≠ 0) (hvm : ∀ j, Measurable (v j)) (hvB : ∀ j x, |v j x| ≤ B j)
    (hB : ∀ j, 1 ≤ B j) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ j, (∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ᶠ n in atTop,
      expBlockMixture m v B n ω ≤ ENNReal.ofReal (Real.exp (n * (r + ε))) := by
  set A : ℕ → ℕ → Set (ℕ → 𝓧) := fun n j ↦ {ω | ⌈2 ^ j * B j ^ 6⌉₊ < n ∧
    n * ε ≤ ∑ i ∈ Finset.range (n / m j), (v j (seqBlock (m j) i ((shift 𝓧)^[n % m j] ω)) -
      ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q)}
  have hsumm : Summable fun n : ℕ ↦ 48 / ε ^ 6 * (1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  -- Borel–Cantelli: almost surely, eventually no bet is large
  have hsum : ∑' n, Measure.infinitePi (fun _ : ℕ ↦ Q) (⋃ j, A n j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ (measure_iUnion_le _).trans
      (tsum_le_tsum fun j ↦ measure_lt_ceil_and_sum_ge_le Q (hvm j) (hvB j) (hB j) hε n))
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  simp only [Set.mem_iUnion, not_exists] at hn
  rw [expBlockMixture_def]
  refine cashBlockMixture_le_of_forall_le ?_ fun j ↦ ?_
  · rw [ENNReal.one_le_ofReal]
    exact Real.one_le_exp (by positivity)
  · exact ofReal_mul_offsetBlockBet_le_of_sum_lt (hm j) (hvB j) (zero_le_one.trans (hB j)) hr0 hε
      (hr j) fun hN ↦ lt_of_not_ge fun h ↦ hn j ⟨hN, h⟩

/-- **Growth of the mixture, almost surely, from above** [Ram26, proof of Lemma 3.22]. For
measurable bets on `m j ≥ 1` observations with `|v j| ≤ B j`, `B j ≥ 1`, if the normalized means
`(∫ v j ∂Q ^ m j) / m j` of the bets are at most `r ≥ 0`, then under the i.i.d. law of `Q`, almost
surely, `(1/n) log E_n` has `limsup` at most `r`. -/
lemma ae_limsup_log_expBlockMixture_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hm : ∀ j, m j ≠ 0) (hvm : ∀ j, Measurable (v j)) (hvB : ∀ j x, |v j x| ≤ B j)
    (hB : ∀ j, 1 ≤ B j) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ j, (∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j ≤ r) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
      limsup (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop ≤ r := by
  -- along the margins `ε = 1 / (p + 1)`
  have hall : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ p : ℕ, ∀ᶠ n in atTop,
      expBlockMixture m v B n ω ≤ ENNReal.ofReal (Real.exp (n * (r + 1 / (p + 1)))) :=
    ae_all_iff.2 fun p ↦ ae_eventually_expBlockMixture_le Q hm hvm hvB hB hr0 hr (by positivity)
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

section HittingTime

variable {m : ℕ → ℕ} {v : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} {B : ℕ → ℝ}

/-- **The tests of the mixture stop before the sums over the blocks reach a level.** On every
sequence of observations, for a bet `j` on `m j ≥ 1` observations with `B j ≥ 0`, and
`α ∈ (0, 1)`, the first time `n ≥ 1` at which the mixture reaches `1/α` is at most `m j` times the
first number of blocks of `m j` observations over which the sum of `v j` reaches
`log (2 m j / (α w_j))`, for the weight `w_j` of the bet `j`. -/
lemma toENNReal_hittingAfter_expBlockMixture_le {j : ℕ} (hB : 0 ≤ B j) (hm : m j ≠ 0) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ω : ℕ → 𝓧) :
    ENat.toENNReal (hittingAfter (expBlockMixture m v B) (Set.Ici (ENNReal.ofReal α)⁻¹) 1 ω) ≤
      m j * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω))
        (Set.Ici (Real.log (2 * m j / (α * blockMixtureWeight B j)))) 0 ω) := by
  set w := blockMixtureWeight B j
  set h := Real.log (2 * m j / (α * w))
  have hw0 : 0 < w := blockMixtureWeight_pos B j
  have hw1 : w ≤ 1 / 2 := (blockMixtureWeight_le hB).trans (by
    calc (2⁻¹ : ℝ) ^ (j + 1) ≤ 2⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num)
  have hm1 : (1 : ℝ) ≤ m j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm
  have hh : 0 < h := by
    refine Real.log_pos ?_
    rw [one_lt_div (by positivity)]
    nlinarith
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
    refine le_trans ?_ (ofReal_le_expBlockMixture B j (k * m j) ω)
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

/-- **The expected sample size of the threshold tests of the mixture** [Ram26, (3.11)]. Let `v j`
be a measurable member of the family on `m j ≥ 1` observations, bounded from above, with a positive
mean `μ_j` under `Q ^ m j`, let `B j ≥ 0`, and let `α ∈ (0, 1)`. Under the i.i.d. law of `Q`, the
first time `n ≥ 1` at which the mixture reaches `1/α` has expectation at most
`(m j / μ_j) (log (2 m j / (α w_j)) + max (0, sup v j))`, for the weight `w_j` of the bet `j`. -/
lemma lintegral_hittingAfter_expBlockMixture_le (Q : Measure 𝓧) [IsProbabilityMeasure Q] {j : ℕ}
    (hB : 0 ≤ B j) (hm : m j ≠ 0) (hvm : Measurable (v j)) (hbdd : BddAbove (Set.range (v j)))
    (hpos : 0 < ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (expBlockMixture m v B) (Set.Ici (ENNReal.ofReal α)⁻¹) 1
        ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      ENNReal.ofReal (m j / (∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q) *
        (Real.log (2 * m j / (α * blockMixtureWeight B j)) + max 0 (⨆ x, v j x))) := by
  set μ := ∫ x, v j x ∂Measure.pi fun _ : Fin (m j) ↦ Q
  set h := Real.log (2 * m j / (α * blockMixtureWeight B j))
  set C := max 0 (⨆ x, v j x)
  have hvC (x : Fin (m j) → 𝓧) : v j x ≤ C := (le_ciSup hbdd x).trans (le_max_right _ _)
  have hwald := lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q) hvm hvC hpos (fun _ ↦ le_rfl) h
  calc ∫⁻ ω, ENat.toENNReal (hittingAfter (expBlockMixture m v B) (Set.Ici (ENNReal.ofReal α)⁻¹)
        1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  _ ≤ ∫⁻ ω, m j * ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω)) (Set.Ici h) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
      lintegral_mono (toENNReal_hittingAfter_expBlockMixture_le hB hm hα0 hα1)
  _ = m j * ∫⁻ ω, ENat.toENNReal (hittingAfter
        (fun k ω ↦ ∑ i ∈ Finset.range k, v j (seqBlock (m j) i ω)) (Set.Ici h) 0 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
      lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
  _ ≤ m j * ENNReal.ofReal ((h + C) / μ) := by gcongr
  _ = ENNReal.ofReal (m j / μ * (h + C)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp

end HittingTime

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
  have hlow : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), ∀ j,
      (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) ≤
        liminf (fun n : ℕ ↦ ENNReal.log (expBlockMixture m v B n ω) / (n : EReal)) atTop :=
    ae_all_iff.2 fun j ↦ ae_le_liminf_log_expBlockMixture B Q (hm j)
      (LMLExplore.integrable_of_abs_le (hvm j) (hvB j) _)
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
  have h0 := zero_le_liminf_log_cashBlockMixture (m := m)
    (G := fun j x ↦ ENNReal.ofReal (Real.exp (v j x)))
    (w := fun j ↦ ENNReal.ofReal (blockMixtureWeight B j)) ω
  rw [← expBlockMixture_def] at h0
  exact tendsto_of_le_liminf_of_limsup_le (max_le h0 (iSup_le hl)) hu

/-- **The growth rate of the mixture, in expectation** [Ram26, Lemma 3.22, (3.10)]. For bets
`exp (v j)` on `m j ≥ 1` observations, under the i.i.d. law of a probability measure `Q` for which
every `v j` is integrable under `Q ^ m j`, `(1/n) 𝔼 log E_n` has `liminf` at least
`r(Q) = max (0, sup_j (∫ v j ∂Q ^ m j) / m j)`. -/
lemma le_liminf_eintegral_log_expBlockMixture_of_forall (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hm : ∀ j, m j ≠ 0)
    (hint : ∀ j, Integrable (v j) (Measure.pi fun _ : Fin (m j) ↦ Q)) :
    max 0 (⨆ j, (((∫ x, v j x ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal)) ≤
      liminf (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (expBlockMixture m v B n ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop := by
  have h0 := zero_le_liminf_eintegral_log_cashBlockMixture (m := m)
    (G := fun j x ↦ ENNReal.ofReal (Real.exp (v j x)))
    (w := fun j ↦ ENNReal.ofReal (blockMixtureWeight B j)) (Measure.infinitePi fun _ : ℕ ↦ Q)
  rw [← expBlockMixture_def] at h0
  exact max_le h0 (iSup_le fun j ↦ le_liminf_eintegral_log_expBlockMixture B Q (hm j) (hint j))

end Rate

end ProbabilityTheory
