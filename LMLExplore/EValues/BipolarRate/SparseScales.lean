/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.SequenceNull.TestSize
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Dynamics.BirkhoffSum.Basic
import LMLExplore.Dynamics.BirkhoffSum.Integrable
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.Null.PrefixBet
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Map
import LMLExplore.MeasureTheory.Integral.Lebesgue.Markov
import LMLExplore.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.BirkhoffSum.Integrable
import TauCeti.MeasureTheory.MeasurableSpace.Embedding

/-!
# The strong converse of the Stein lemma, uniform along sparse scales

Let `Q` be a probability measure and let `S` be a null of measures of mass at most one. The strong
converse of the Stein lemma (`LMLExplore.EValues.BipolarRate.Stein`) is a limit theorem for one pair
`(Q, S)`. This file proves a form that is uniform in the space, in the law `Q` and in the null `S`.
For `s' < s''` and `θ > 0`, there are a number `M` of scales and a ratio `κ > 0`, which depend on
`s'`, `s''` and `θ` only, with the following property. If `bipolarRate Q S ≤ s'`, then among any `M`
sample sizes `m 0, …, m (M - 1)` with `1 ≤ κ m 0` and `m k ≤ κ m (k + 1)`, there is one at which
every test of level `exp (-s'' m k)` has mean less than `θ` under `m k` independent observations
with law `Q`. Along all the sample sizes, for one pair `(Q, S)`, the means of the tests of level
`exp (-s m)`, `s > bipolarRate Q S`, tend to `0` uniformly in the test.

## Main statements

* `ProbabilityTheory.sub_mul_measureReal_forall_lt_le_bipolarRate`: let `S` be a null of probability
  measures, let `G i`, `i ∈ I`, be finitely many e-variables for the i.i.d. null, functions of the
  first `ℓ i ≥ 1` observations, let `u` be real, and let `ε` be the probability, under the i.i.d.
  law of a probability measure `Q`, that no `G i` pays at least `2 #I exp (u ℓ i)`. Then
  `u - (u + log 2) ε ≤ bipolarRate Q S`.
* `ProbabilityTheory.exists_forall_exists_forall_isTest_lintegral_lt`: **the strong converse,
  uniform along sparse scales**, for tests with values in `[0, 1]` and nulls of measures of mass at
  most one.
* `ProbabilityTheory.exists_forall_sum_lintegral_isTest_le`: the same uniform statement for
  averages: for `s' < s''` and `ε > 0`, along a sparse sequence of sample sizes, the average over
  the first `T` sizes of the means of tests of level `exp (-s'' m k)` is at most `ε`, for every `T`
  larger than a number that depends on `s'`, `s''` and `ε` only.
* `ProbabilityTheory.exists_forall_exists_le_minTestSize`: the same statement for the smallest size
  `minTestSize` of a rejection region of power at least `θ`.
* `ProbabilityTheory.eventually_forall_isTest_lintegral_le`: for one pair `(Q, S)` with
  `bipolarRate Q S < s` and `ε > 0`, for all large `m`, every test of level `exp (-s m)` for `m`
  independent observations has mean at most `ε` under `Q`.

## Implementation notes

The proof of the first statement is a bet on an i.i.d. sequence. At each position the gambler looks
at the next observations. If some `G i` pays at least `2 #I exp (u ℓ i)`, the gambler collects it
and moves forward by `ℓ i`; otherwise the gambler skips one observation and loses a factor `2`. The
logarithm of a lower bound on this wealth is the private definition `logWealth`. By strong induction
on the number of observations, the wealth is an e-variable: it is at most a mixture of a skip and of
the `#I` bets, each followed by the wealth on the next observations.

For the strong converse, the test of the scale `k` is read on the block of `m k` observations that
follows the blocks of the scales before it, so that the tests are independent. A null of measures of
mass at most one is completed into a null of probability measures by one more point
(`ProbabilityTheory.exists_isProbabilityMeasure_image_comap_some_eq`).

The code is adapted from `EValuesResearch/Results/SeveralAnswers/SparseScales.lean` and
`EValuesResearch/Results/SeveralAnswers/StrongConverse.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, and the statement for averages from the second file at commit `d64e10e`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 59, and the
  Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory Finset LMLExplore
open TauCeti.Probability (shift)
open scoped ENNReal

namespace ProbabilityTheory

universe u

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-! ### Bets chosen by looking at the next observations -/

section Lookahead

variable {F : Set (ℕ → 𝓧)} {u : ℝ} {L N l : ℕ} {ω : ℕ → 𝓧}

/-- The logarithm of the wealth of a gambler who gains `u` per observation, except that each of the
first `N` positions at which the shifted sequence is in `F` costs `u + log 2`, and that `L` more
such costs are paid in advance. -/
private noncomputable def logWealth (F : Set (ℕ → 𝓧)) (u : ℝ) (L N : ℕ) (ω : ℕ → 𝓧) : ℝ :=
  u * N - (u + Real.log 2) * (L + birkhoffSum (shift 𝓧) (F.indicator 1) N ω)

/-- Skipping an observation divides the wealth by `2` at a position in `F`. -/
private lemma logWealth_succ_of_mem (hω : ω ∈ F) :
    logWealth F u L (N + 1) ω = logWealth F u L N (shift 𝓧 ω) - Real.log 2 := by
  rw [logWealth, logWealth, birkhoffSum_succ_apply', Set.indicator_of_mem hω]
  push_cast [Pi.one_apply]
  ring

/-- The wealth gained on the first `l` observations is at most `exp (u l)`. -/
private lemma logWealth_le_add (hu : 0 ≤ u) (hl : l ≤ N) :
    logWealth F u L N ω ≤ u * l + logWealth F u L (N - l) ((shift 𝓧)^[l] ω) := by
  have h := mul_le_mul_of_nonneg_left (birkhoffSum_sub_iterate_le (f := F.indicator 1)
    (Set.indicator_nonneg fun _ _ ↦ zero_le_one) (shift 𝓧) hl ω)
    (add_nonneg hu (Real.log_nonneg one_le_two))
  rw [logWealth, logWealth, Nat.cast_sub hl]
  linarith

/-- The wealth is at most `1` after at most `L` observations. -/
private lemma logWealth_nonpos (hu : 0 ≤ u) (hN : N ≤ L) : logWealth F u L N ω ≤ 0 := by
  have h2 := Real.log_nonneg one_le_two
  have h := birkhoffSum_nonneg (f := F.indicator (1 : (ℕ → 𝓧) → ℝ))
    (Set.indicator_nonneg fun _ _ ↦ zero_le_one) (shift 𝓧) N ω
  have hNL : (N : ℝ) ≤ L := by exact_mod_cast hN
  rw [logWealth]
  nlinarith [mul_nonneg hu h, mul_nonneg h2 h, mul_nonneg hu (sub_nonneg.2 hNL),
    mul_nonneg h2 (Nat.cast_nonneg (α := ℝ) L)]

private lemma measurable_logWealth (hF : MeasurableSet[Filtration.piLT L] F) (N : ℕ) :
    Measurable[Filtration.piLT (N + L)] (logWealth F u L N) := by
  refine measurable_const.sub (Measurable.const_mul (measurable_const.add ?_) _)
  refine Finset.measurable_fun_sum _ fun t ht ↦ ?_
  exact (Measurable.indicator measurable_const hF).comp
    (measurable_piLT_shift_iterate (by have := Finset.mem_range.1 ht; omega))

variable {S : Set (Measure 𝓧)} {ι : Type*} {I : Finset ι} {G : ι → (ℕ → 𝓧) → ℝ≥0∞} {ℓ : ι → ℕ}

/-- **The wealth is dominated by a mixture**: outside `F`, the bet `G i` pays at least
`2 #I exp (u ℓ i)`, so that the wealth is at most the average of `1/2` times the wealth after
skipping one observation and of the bets `G i`, each followed by the wealth on the next
observations. -/
private lemma ofReal_exp_logWealth_succ_le (hu : 0 ≤ u) (hℓ : ∀ i ∈ I, ℓ i ≤ N + 1)
    (hG : ∀ ω ∉ F, ∃ i ∈ I, 2 * #I * ENNReal.ofReal (Real.exp (u * ℓ i)) ≤ G i ω)
    (ω : ℕ → 𝓧) :
    ENNReal.ofReal (Real.exp (logWealth F u L (N + 1) ω)) ≤
      2⁻¹ * ENNReal.ofReal (Real.exp (logWealth F u L N ((shift 𝓧)^[1] ω))) +
        2⁻¹ * ∑ i ∈ I, (#I : ℝ≥0∞)⁻¹ * (G i ω *
          ENNReal.ofReal (Real.exp (logWealth F u L (N + 1 - ℓ i) ((shift 𝓧)^[ℓ i] ω)))) := by
  by_cases hω : ω ∈ F
  · -- the position is skipped
    refine le_trans (le_of_eq ?_) le_self_add
    rw [logWealth_succ_of_mem hω, Real.exp_sub, Real.exp_log two_pos,
      ENNReal.ofReal_div_of_pos two_pos]
    simp [ENNReal.div_eq_inv_mul]
  · -- one of the bets pays enough
    obtain ⟨i, hi, hGi⟩ := hG ω hω
    refine le_trans ?_ le_add_self
    have hI0 : (#I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)
    set V := ENNReal.ofReal (Real.exp (logWealth F u L (N + 1 - ℓ i) ((shift 𝓧)^[ℓ i] ω))) with hV
    calc ENNReal.ofReal (Real.exp (logWealth F u L (N + 1) ω))
    _ ≤ ENNReal.ofReal (Real.exp (u * ℓ i)) * V := by
      rw [hV, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      gcongr
      exact logWealth_le_add hu (hℓ i hi)
    _ = 2⁻¹ * ((#I : ℝ≥0∞)⁻¹ * (2 * #I * ENNReal.ofReal (Real.exp (u * ℓ i)) * V)) := by
      have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
      have h3 : (#I : ℝ≥0∞)⁻¹ * #I = 1 := ENNReal.inv_mul_cancel hI0 (ENNReal.natCast_ne_top _)
      calc ENNReal.ofReal (Real.exp (u * ℓ i)) * V
      _ = (2⁻¹ * 2) * ((#I : ℝ≥0∞)⁻¹ * #I) * (ENNReal.ofReal (Real.exp (u * ℓ i)) * V) := by
        rw [h2, h3, one_mul, one_mul]
      _ = _ := by ring
    _ ≤ 2⁻¹ * ((#I : ℝ≥0∞)⁻¹ * (G i ω * V)) := by gcongr
    _ ≤ _ := by
      gcongr
      exact Finset.single_le_sum
        (f := fun j ↦ (#I : ℝ≥0∞)⁻¹ * (G j ω * ENNReal.ofReal
          (Real.exp (logWealth F u L (N + 1 - ℓ j) ((shift 𝓧)^[ℓ j] ω))))) (fun _ _ ↦ zero_le) hi

/-- The wealth is an e-variable for the i.i.d. null. -/
private lemma isEVar_ofReal_exp_logWealth (hu : 0 ≤ u) (hGe : ∀ i ∈ I, IsEVar (G i) (iidNull S))
    (hGm : ∀ i ∈ I, Measurable[Filtration.piLT (ℓ i)] (G i)) (hℓ0 : ∀ i ∈ I, ℓ i ≠ 0)
    (hℓL : ∀ i ∈ I, ℓ i ≤ L) (hF : MeasurableSet[Filtration.piLT L] F)
    (hG : ∀ ω ∉ F, ∃ i ∈ I, 2 * #I * ENNReal.ofReal (Real.exp (u * ℓ i)) ≤ G i ω) (N : ℕ) :
    IsEVar (fun ω ↦ ENNReal.ofReal (Real.exp (logWealth F u L N ω))) (iidNull S) := by
  have hmeas (N : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (Real.exp (logWealth F u L N ω)) :=
    ((measurable_logWealth hF N).mono (Filtration.piLT.le _) le_rfl).exp.ennreal_ofReal
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases le_or_gt N L with hN | hN
  · -- at most `L` observations: the wealth is at most `1`
    refine (isEVar_one (measure_univ_le_one_of_mem_iidNull S)).mono_ae (hmeas N)
      (.of_forall fun ω ↦ ?_)
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (logWealth_nonpos hu hN))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hN)
  -- the mixture that dominates the wealth is an e-variable
  have hmix := isEVar_mul_comp_shift_iterate_add_mul_sum ENNReal.inv_two_add_inv_two
    (w := fun _ ↦ (#I : ℝ≥0∞)⁻¹) (by simp) (ih n n.lt_succ_self) hGe hGm
    (fun i hi ↦ ih (n + 1 - ℓ i) (by have := hℓ0 i hi; omega)) 1
  exact hmix.mono_ae (hmeas _) (.of_forall fun ω ↦
    ofReal_exp_logWealth_succ_le hu (fun i hi ↦ (hℓL i hi).trans hN.le) hG ω)

/-- The expected logarithm of the wealth under an i.i.d. law. -/
private lemma integral_logWealth (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hF : MeasurableSet F)
    (N : ℕ) :
    Integrable (logWealth F u L N) (Measure.infinitePi fun _ : ℕ ↦ Q) ∧
      ∫ ω, logWealth F u L N ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
        u * N - (u + Real.log 2) * (L + N * (Measure.infinitePi fun _ : ℕ ↦ Q).real F) := by
  have hsum : Integrable (birkhoffSum (shift 𝓧) (F.indicator (1 : (ℕ → 𝓧) → ℝ)) N)
      (Measure.infinitePi fun _ : ℕ ↦ Q) :=
    integrable_birkhoffSum (measurePreserving_shift Q) ((integrable_const 1).indicator hF)
  have hcost : Integrable (fun ω ↦ (u + Real.log 2) *
      (L + birkhoffSum (shift 𝓧) (F.indicator (1 : (ℕ → 𝓧) → ℝ)) N ω))
      (Measure.infinitePi fun _ : ℕ ↦ Q) := ((integrable_const _).add hsum).const_mul _
  refine ⟨(integrable_const _).sub hcost, ?_⟩
  simp only [logWealth]
  rw [integral_sub (integrable_const _) hcost, integral_const_mul (u + Real.log 2),
    integral_add (integrable_const _) hsum,
    (measurePreserving_shift Q).integral_birkhoffSum_indicator_one hF (measure_ne_top _ _)]
  simp

/-- **Bets chosen by looking at the next observations.** Let `S` be a null of probability measures
and let `G i`, `i ∈ I`, be finitely many e-variables for the i.i.d. null, `G i` a function of the
first `ℓ i ≥ 1` observations. Let `u` be real, and let `ε` be the probability, under the i.i.d. law
of a probability measure `Q`, that no `G i` pays at least `2 #I exp (u ℓ i)`. Then the bipolar rate
of `Q` against `S` is at least `u - (u + log 2) ε`. -/
theorem sub_mul_measureReal_forall_lt_le_bipolarRate (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hGe : ∀ i ∈ I, IsEVar (G i) (iidNull S))
    (hGm : ∀ i ∈ I, Measurable[Filtration.piLT (ℓ i)] (G i)) (hℓ0 : ∀ i ∈ I, ℓ i ≠ 0) (u : ℝ) :
    ((u - (u + Real.log 2) * (Measure.infinitePi fun _ : ℕ ↦ Q).real
      {ω | ∀ i ∈ I, G i ω < 2 * #I * ENNReal.ofReal (Real.exp (u * ℓ i))} : ℝ) : EReal) ≤
        bipolarRate Q S := by
  set F := {ω | ∀ i ∈ I, G i ω < 2 * #I * ENNReal.ofReal (Real.exp (u * ℓ i))} with hFdef
  set L := I.sup ℓ
  have hℓL (i : ι) (hi : i ∈ I) : ℓ i ≤ L := Finset.le_sup hi
  have hF : MeasurableSet[Filtration.piLT L] F := by
    have h : F = ⋂ i ∈ I, {ω | G i ω < 2 * #I * ENNReal.ofReal (Real.exp (u * ℓ i))} := by
      ext ω
      simp [hFdef]
    rw [h]
    exact Finset.measurableSet_biInter _ fun i hi ↦
      Filtration.piLT.mono (hℓL i hi) _ (hGm i hi measurableSet_Iio)
  have hG (ω : ℕ → 𝓧) (hω : ω ∉ F) :
      ∃ i ∈ I, 2 * #I * ENNReal.ofReal (Real.exp (u * ℓ i)) ≤ G i ω := by
    simpa [hFdef] using hω
  have hS1 (P : Measure 𝓧) (hP : P ∈ S) : P Set.univ ≤ 1 := (hS P hP).measure_univ.le
  set ε := (Measure.infinitePi fun _ : ℕ ↦ Q).real F
  rcases lt_or_ge u 0 with hu | hu
  · -- the bound is nonpositive
    refine le_trans (EReal.coe_nonpos.2 ?_) (bipolarRate_nonneg Q hS1)
    have hε0 : 0 ≤ ε := measureReal_nonneg
    have hε1 : ε ≤ 1 := measureReal_le_one
    nlinarith [mul_nonneg (Real.log_nonneg one_le_two) hε0]
  rcases eq_or_ne (bipolarRate Q S) ⊤ with hd | hd
  · rw [hd]
    exact le_top
  rw [← coe_toReal_bipolarRate hS1 hd, EReal.coe_le_coe_iff]
  set d := (bipolarRate Q S).toReal
  -- the expected logarithm of the wealth after `N` observations, a function of `N + L` ones
  have hbound (N : ℕ) (hN : N ≠ 0) :
      u * N - (u + Real.log 2) * (L + N * ε) ≤ (N + L) * d := by
    obtain ⟨hint, hval⟩ := integral_logWealth (u := u) (L := L) Q (Filtration.piLT.le _ _ hF) N
    have hW := isEVar_ofReal_exp_logWealth hu hGe hGm hℓ0 hℓL hF hG N
    have h := (hW.eintegral_log_le_maxLogGrowth Q hS
      (measurable_logWealth hF N).exp.ennreal_ofReal).trans
      (maxLogGrowth_le_mul_bipolarRate Q S (by omega))
    simp only [ENNReal.log_ofReal_exp] at h
    rw [eintegral_eq_integral hint, hval, ← coe_toReal_bipolarRate hS1 hd] at h
    exact_mod_cast h
  -- divide by `N → ∞`
  by_contra! hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (((u + Real.log 2) * L + L * d) / (u - (u + Real.log 2) * ε - d))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hN
  have h := hbound (N + 1) N.succ_ne_zero
  push_cast at h
  linarith

end Lookahead

/-! ### Tests at several scales -/

/-- Functions `φ k` of `m k` observations, for `k < M`, with values in `[0, 1]` and means at least
`p + t` under `Q`, read on consecutive blocks of an i.i.d. sequence of law `Q`, are all at most `t`
with probability at most `(1 - p) ^ M`. -/
private lemma measureReal_forall_block_le_le_pow (Q : Measure 𝓧) [IsProbabilityMeasure Q] {M : ℕ}
    {m : ℕ → ℕ} {φ : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ≥0∞} (hφ : ∀ k < M, Measurable (φ k))
    (hφ1 : ∀ k < M, φ k ≤ 1) {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hQ : ∀ k < M, ENNReal.ofReal p + ENNReal.ofReal t ≤
      ∫⁻ x, φ k x ∂Measure.pi (fun _ : Fin (m k) ↦ Q)) :
    (Measure.infinitePi fun _ : ℕ ↦ Q).real {ω | ∀ k < M,
      φ k (initSeg (m k) ((shift 𝓧)^[∑ i ∈ range k, m i] ω)) ≤ ENNReal.ofReal t} ≤
        (1 - p) ^ M := by
  have hB (k : ℕ) (hk : k < M) : MeasurableSet {x | φ k x ≤ ENNReal.ofReal t} :=
    hφ k hk measurableSet_Iic
  have hle (k : ℕ) (hk : k < M) : (Measure.infinitePi fun _ : ℕ ↦ Q)
      (initSeg (m k) ⁻¹' {x | φ k x ≤ ENNReal.ofReal t}) ≤ ENNReal.ofReal (1 - p) := by
    rw [(measurePreserving_initSeg (fun _ ↦ Q) (m k)).measure_preimage
      (hB k hk).nullMeasurableSet, ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
    have h := (add_le_add_left (hQ k hk) _).trans (lintegral_add_meas_le_le_of_le_one
      (.of_forall (hφ1 k hk)) (ENNReal.ofReal t))
    rw [measure_univ, mul_one, add_right_comm,
      ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at h
    exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top h
  refine ENNReal.toReal_le_of_le_ofReal (pow_nonneg (sub_nonneg.2 hp1) M) ?_
  refine (infinitePi_setOf_forall_shift_iterate_sum_mem Q
    (A := fun k ↦ initSeg (m k) ⁻¹' {x | φ k x ≤ ENNReal.ofReal t})
    fun k hk ↦ Filtration.measurable_piLT_initSeg le_rfl (hB k hk)).trans_le ?_
  refine (prod_le_prod fun k hk ↦ hle k (mem_range.1 hk)).trans_eq ?_
  rw [prod_const, card_range, ENNReal.ofReal_pow (sub_nonneg.2 hp1)]

/-- The theorem `sub_mul_pow_le_bipolarRate` for a null of probability measures. -/
private lemma sub_mul_pow_le_bipolarRate_of_isProbabilityMeasure (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, IsProbabilityMeasure P) {M : ℕ}
    {m : ℕ → ℕ} (hm : ∀ k < M, m k ≠ 0) {a : ℕ → ℝ} {φ : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ≥0∞}
    (hφ : ∀ k < M, IsTest (φ k) (sampleNull S (m k)) (ENNReal.ofReal (Real.exp (-a k))))
    {u p t : ℝ} (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : ∀ k < M, 2 * M * Real.exp (u * ∑ i ∈ range (k + 1), m i - a k) ≤ t)
    (hQ : ∀ k < M, ENNReal.ofReal p + ENNReal.ofReal t ≤
      ∫⁻ x, φ k x ∂Measure.pi (fun _ : Fin (m k) ↦ Q)) :
    ((u - (u + Real.log 2) * (1 - p) ^ M : ℝ) : EReal) ≤ bipolarRate Q S := by
  -- the bet on the test `φ k`, on the block of the scale `k`
  let G (k : ℕ) (ω : ℕ → 𝓧) : ℝ≥0∞ :=
    φ k (initSeg (m k) ((shift 𝓧)^[∑ i ∈ range k, m i] ω)) / ENNReal.ofReal (Real.exp (-a k))
  have hGe (k : ℕ) (hk : k ∈ range M) : IsEVar (G k) (iidNull S) :=
    (hφ k (mem_range.1 hk)).isEVar_div.comp_initSeg.comp_shift_iterate _
  have hGm (k : ℕ) (hk : k ∈ range M) :
      Measurable[Filtration.piLT (∑ i ∈ range (k + 1), m i)] (G k) :=
    ((hφ k (mem_range.1 hk)).measurable.div_const _).comp ((Filtration.measurable_piLT_initSeg
      le_rfl).comp (measurable_piLT_shift_iterate (sum_range_succ m k).ge))
  have hℓ0 (k : ℕ) (hk : k ∈ range M) : ∑ i ∈ range (k + 1), m i ≠ 0 := by
    have := hm k (mem_range.1 hk)
    rw [sum_range_succ]
    omega
  have h := sub_mul_measureReal_forall_lt_le_bipolarRate Q hS hGe hGm hℓ0 u
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
  have hu2 : 0 ≤ u + Real.log 2 := add_nonneg hu (Real.log_nonneg one_le_two)
  gcongr
  -- when no bet pays, every test is at most `t` on its block
  refine (measureReal_mono ?_).trans (measureReal_forall_block_le_le_pow Q
    (fun k hk ↦ (hφ k hk).measurable) (fun k hk ↦ (hφ k hk).le_one) hp0 hp1 hQ)
  intro ω hω k hk
  have h1 := (ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top).1
    (hω k (mem_range.2 hk)).le
  refine h1.trans (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (ht k hk)))
  rw [sub_eq_add_neg, Real.exp_add]
  simp [ENNReal.ofReal_mul, Real.exp_nonneg, mul_assoc]

/-- **Tests at `M` scales bound the bipolar rate from below.** Let `S` be a null of measures of mass
at most one, let `φ k`, for `k < M`, be a test of level `exp (-a k)` for `m k ≥ 1` independent
observations with law in `S`, and let `u ≥ 0` and `0 ≤ p ≤ 1`. Let `t` be such that
`2 M exp (u (m 0 + … + m k) - a k) ≤ t` for every `k < M`. If each `φ k` has mean at least `p + t`
under `m k` independent observations with law a probability measure `Q`, then the bipolar rate of
`Q` against `S` is at least `u - (u + log 2) (1 - p) ^ M`. -/
private lemma sub_mul_pow_le_bipolarRate (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, P Set.univ ≤ 1) {M : ℕ} {m : ℕ → ℕ}
    (hm : ∀ k < M, m k ≠ 0) {a : ℕ → ℝ}
    {φ : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ≥0∞}
    (hφ : ∀ k < M, IsTest (φ k) (sampleNull S (m k)) (ENNReal.ofReal (Real.exp (-a k))))
    {u p t : ℝ} (hu : 0 ≤ u) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht : ∀ k < M, 2 * M * Real.exp (u * ∑ i ∈ range (k + 1), m i - a k) ≤ t)
    (hQ : ∀ k < M, ENNReal.ofReal p + ENNReal.ofReal t ≤
      ∫⁻ x, φ k x ∂Measure.pi (fun _ : Fin (m k) ↦ Q)) :
    ((u - (u + Real.log 2) * (1 - p) ^ M : ℝ) : EReal) ≤ bipolarRate Q S := by
  -- complete the members of the null by an additional point
  obtain ⟨T, hT, rfl⟩ := exists_isProbabilityMeasure_image_comap_some_eq hS
  have hsome := Option.measurableEmbedding_some (X := 𝓧)
  have hpi (k : ℕ) : MeasurableEmbedding (Pi.map fun _ : Fin (m k) ↦ (some : 𝓧 → Option 𝓧)) :=
    .piMap (fun _ ↦ hsome) (Set.to_countable _)
  rw [← hsome.bipolarRate_map_left]
  refine sub_mul_pow_le_bipolarRate_of_isProbabilityMeasure (Q.map some) hT hm
    (φ := fun k ↦ Function.extend (Pi.map fun _ ↦ some) (φ k) 0) (fun k hk ↦ ?_) hu hp0 hp1 ht
    fun k hk ↦ ?_
  · have hφk := hφ k hk
    rw [hsome.sampleNull_image_comap] at hφk
    exact hφk.extend_zero (hpi k)
  · rw [(hpi k).lintegral_extend_zero, Measure.pi_comap_piMap _ fun _ ↦ hsome, hsome.comap_map]
    exact hQ k hk

/-- Along scales `m 0, m 1, …` with `1 ≤ κ m 0` and `m k ≤ κ m (k + 1)`, where `κ ≤ 1 / 2`, every
scale satisfies `1 ≤ κ m k`, and the scales before it sum to at most `2 κ m k`. -/
private lemma one_le_mul_and_sum_le_of_sparse {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ 1 / 2) {M : ℕ}
    {m : ℕ → ℕ} (h0 : 1 ≤ κ * m 0) (hm : ∀ k, k + 1 < M → (m k : ℝ) ≤ κ * m (k + 1)) {k : ℕ}
    (hk : k < M) : 1 ≤ κ * m k ∧ (∑ i ∈ range k, m i : ℝ) ≤ 2 * κ * m k := by
  induction k with
  | zero => exact ⟨h0, by rw [range_zero, sum_empty]; positivity⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 := hm k hk
    have h4 : κ * m k ≤ 1 / 2 * m k := by gcongr
    have h5 : (0 : ℝ) ≤ m k := Nat.cast_nonneg _
    refine ⟨by linarith, ?_⟩
    rw [sum_range_succ]
    linarith

/-- The constants of the strong converse: for `0 ≤ s' < s''` and `0 < θ ≤ 1`, a number `M` of scales
and a ratio `κ` with which `sub_mul_pow_le_bipolarRate` gives a bipolar rate larger than `s'`. -/
private lemma exists_scales {s' s'' θ : ℝ} (hs' : 0 ≤ s') (hs : s' < s'') (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) :
    ∃ (M : ℕ) (κ u : ℝ), 0 < κ ∧ 0 ≤ u ∧ s' < u - (u + Real.log 2) * (1 - θ / 2) ^ M ∧
      ∀ m : ℕ → ℕ, 1 ≤ κ * m 0 → (∀ k, k + 1 < M → (m k : ℝ) ≤ κ * m (k + 1)) → ∀ k < M,
        m k ≠ 0 ∧ 2 * M * Real.exp (u * ∑ i ∈ range (k + 1), m i - s'' * m k) ≤ θ / 2 := by
  set u := (s' + s'') / 2 with hu
  have hu0 : 0 < u := by linarith
  have hlog := Real.log_pos one_lt_two
  -- the number of scales
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (1 - θ / 2) ^ M < (u - s') / (u + Real.log 2) :=
    exists_pow_lt_of_lt_one (div_pos (by linarith) (by linarith)) (by linarith)
  have hM0 : M ≠ 0 := by
    rintro rfl
    rw [pow_zero, lt_div_iff₀ (by linarith)] at hM
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM0
  rw [lt_div_iff₀ (by linarith)] at hM
  -- the ratio
  set C := Real.log (4 * M / θ) with hC
  have hC0 : 0 < C := Real.log_pos (by rw [lt_div_iff₀ hθ]; linarith)
  set κ := min (1 / 2) ((s'' - u) / (2 * u + C))
  have hκ0 : 0 < κ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hκ : κ * (2 * u + C) ≤ s'' - u :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨M, κ, u, hκ0, hu0.le, by linarith, fun m h0 hm k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := one_le_mul_and_sum_le_of_sparse hκ0 (min_le_left _ _) h0 hm hk
  refine ⟨fun h ↦ by norm_num [h] at h1, ?_⟩
  have hexp : u * ∑ i ∈ range (k + 1), (m i : ℝ) - s'' * m k ≤ -C := by
    rw [sum_range_succ]
    have h3 := mul_le_mul_of_nonneg_left h2 hu0.le
    have h4 := mul_le_mul_of_nonneg_left h1 hC0.le
    have h5 := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℝ) (m k))
    linarith
  calc 2 * M * Real.exp (u * ∑ i ∈ range (k + 1), m i - s'' * m k)
  _ ≤ 2 * M * Real.exp (-C) := by
    gcongr
    exact_mod_cast hexp
  _ = θ / 2 := by
    rw [Real.exp_neg, hC, Real.exp_log (by positivity)]
    field_simp
    norm_num

/-- **The strong converse, uniform along sparse scales** [EVR26, Note 59, Proposition 2]. Let
`s' < s''` and `θ > 0`. There are a number `M` of scales and a ratio `κ > 0`, which depend on `s'`,
`s''` and `θ` only, with the following property. Let `Q` be a probability measure on any measurable
space, let `S` be any null of measures of mass at most one with bipolar rate `bipolarRate Q S ≤ s'`,
and let `m 0, …, m (M - 1)` be sample sizes with `1 ≤ κ m 0` and `m k ≤ κ m (k + 1)`. Then at one of
these sample sizes `m k`, every test of level `exp (-s'' m k)` for `m k` independent observations
with law in `S` has mean less than `θ` under `m k` independent observations with law `Q`. -/
theorem exists_forall_exists_forall_isTest_lintegral_lt {s' s'' θ : ℝ} (hs : s' < s'')
    (hθ : 0 < θ) :
    ∃ (M : ℕ) (κ : ℝ), 0 < κ ∧
      ∀ (𝓧 : Type u) [MeasurableSpace 𝓧] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
        (S : Set (Measure 𝓧)), (∀ P ∈ S, P Set.univ ≤ 1) → bipolarRate Q S ≤ s' →
        ∀ m : ℕ → ℕ, 1 ≤ κ * m 0 → (∀ k, k + 1 < M → (m k : ℝ) ≤ κ * m (k + 1)) →
          ∃ k < M, ∀ φ : (Fin (m k) → 𝓧) → ℝ≥0∞,
            IsTest φ (sampleNull S (m k)) (ENNReal.ofReal (Real.exp (-(s'' * m k)))) →
              ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin (m k) ↦ Q) < ENNReal.ofReal θ := by
  rcases lt_or_ge s' 0 with hs' | hs'
  · -- the bipolar rate is nonnegative
    refine ⟨0, 1, one_pos, fun 𝓧 _ Q _ S hS hd ↦ ?_⟩
    exact absurd ((bipolarRate_nonneg Q hS).trans hd) (not_le.2 (by exact_mod_cast hs'))
  obtain ⟨M, κ, u, hκ, hu, hrate, hscales⟩ :=
    exists_scales hs' hs (lt_min hθ one_pos) (min_le_right θ 1)
  refine ⟨M, κ, hκ, fun 𝓧 _ Q _ S hS hd m h0 hm ↦ ?_⟩
  by_contra! h
  choose! φ hφ hQ using h
  have hle := sub_mul_pow_le_bipolarRate Q hS (fun k hk ↦ (hscales m h0 hm k hk).1) hφ hu
    (half_pos (lt_min hθ one_pos)).le (by linarith [min_le_right θ 1])
    (fun k hk ↦ (hscales m h0 hm k hk).2) fun k hk ↦ by
      have hθ' := (half_pos (lt_min hθ one_pos)).le
      rw [← ENNReal.ofReal_add hθ' hθ', add_halves]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hQ k hk)
  exact absurd (hle.trans hd) (not_le.2 (by exact_mod_cast hrate))

/-- **The strong converse, on average along sparse scales.** Let `s' < s''` and `ε > 0`. There are a
number `N` and a ratio `κ > 0`, which depend on `s'`, `s''` and `ε` only, with the following
property. Let `Q` be a probability measure on any measurable space, let `S` be any null of measures
of mass at most one with bipolar rate `bipolarRate Q S ≤ s'`, and let `m 0, m 1, …` be sample sizes
with `1 ≤ κ m 0` and `m k ≤ κ m (k + 1)`. For every `k`, let `φ k` be a test of level
`exp (-s'' m k)` for `m k` independent observations with law in `S`. Then, for every `T ≥ N`, the
average over `k < T` of the means of the tests `φ k` under `m k` independent observations with law
`Q` is at most `ε`. -/
theorem exists_forall_sum_lintegral_isTest_le {s' s'' : ℝ} (hs : s' < s'') {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (κ : ℝ), 0 < κ ∧
      ∀ (𝓧 : Type u) [MeasurableSpace 𝓧] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
        (S : Set (Measure 𝓧)), (∀ P ∈ S, P Set.univ ≤ 1) → bipolarRate Q S ≤ s' →
        ∀ m : ℕ → ℕ, 1 ≤ κ * m 0 → (∀ k, (m k : ℝ) ≤ κ * m (k + 1)) →
          ∀ φ : (k : ℕ) → (Fin (m k) → 𝓧) → ℝ≥0∞,
            (∀ k, IsTest (φ k) (sampleNull S (m k)) (ENNReal.ofReal (Real.exp (-(s'' * m k))))) →
            ∀ T ≥ N, ∑ k ∈ range T, ∫⁻ x, φ k x ∂Measure.pi (fun _ : Fin (m k) ↦ Q) ≤ T * ε := by
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨θ, -, hθ, hθε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε2
  obtain ⟨M, κ, hκ, h⟩ :=
    exists_forall_exists_forall_isTest_lintegral_lt.{u} hs (ENNReal.ofReal_pos.1 hθ)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hε2.ne' (ENNReal.natCast_ne_top M)
  refine ⟨N, min κ 1, lt_min hκ one_pos, fun 𝓧 _ Q _ S hS hd m h0 hm φ hφ T hT ↦ ?_⟩
  have hmono : Monotone m := monotone_nat_of_le_succ fun k ↦ by
    exact_mod_cast (hm k).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (min_le_right _ _))
  set a : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ x, φ k x ∂Measure.pi (fun _ : Fin (m k) ↦ Q)
  have ha (k : ℕ) : a k ≤ 1 := (lintegral_mono (hφ k).le_one).trans_eq (by simp)
  -- fewer than `M` scales have a mean at least `θ`: otherwise they form a sparse sequence
  set F := {k ∈ range T | ENNReal.ofReal θ ≤ a k}
  have hF : #F ≤ M := by
    by_contra! hcard
    have hmem (k : ℕ) (hk : k < M) : Nat.nth (· ∈ F) k ∈ F :=
      Nat.nth_mem_of_lt_card F.finite_toSet (by simpa using hk.trans hcard)
    obtain ⟨k, hk, hlt⟩ := h 𝓧 Q S hS hd (fun k ↦ m (Nat.nth (· ∈ F) k))
      (h0.trans (mul_le_mul (min_le_left _ _) (Nat.cast_le.2 (hmono (Nat.zero_le _)))
        (Nat.cast_nonneg _) hκ.le)) fun k hk ↦ by
        have hlt : Nat.nth (· ∈ F) k < Nat.nth (· ∈ F) (k + 1) :=
          Nat.nth_lt_nth_of_lt_card F.finite_toSet k.lt_succ_self (by simpa using hk.trans hcard)
        exact (hm _).trans (mul_le_mul (min_le_left _ _) (Nat.cast_le.2 (hmono hlt))
          (Nat.cast_nonneg _) hκ.le)
    exact (hlt _ (hφ _)).not_ge (mem_filter.1 (hmem k hk)).2
  calc ∑ k ∈ range T, a k
  _ = ∑ k ∈ F, a k + ∑ k ∈ range T with ¬ ENNReal.ofReal θ ≤ a k, a k :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  _ ≤ #F • 1 + #(range T) • ENNReal.ofReal θ := by
    refine add_le_add (sum_le_card_nsmul _ _ _ fun k _ ↦ ha k)
      ((sum_le_card_nsmul _ _ _ fun k hk ↦ (not_le.1 (mem_filter.1 hk).2).le).trans ?_)
    gcongr
    exact filter_subset _ _
  _ ≤ T * (ε / 2) + T * (ε / 2) := by
    rw [nsmul_eq_mul, mul_one, nsmul_eq_mul, card_range]
    gcongr
    exact (Nat.cast_le.2 hF).trans (hN.le.trans (by gcongr))
  _ = T * ε := by rw [← mul_add, ENNReal.add_halves]

/-- **Stein's strong converse, uniform along sparse scales.** Let `s' < s''` and `θ > 0`. There are
a number `M` of scales and a ratio `κ > 0`, which depend on `s'`, `s''` and `θ` only, with the
following property. Let `Q` be a probability measure on any measurable space, let `S` be any null of
measures of mass at most one with bipolar rate `bipolarRate Q S ≤ s'`, and let `m 0, …, m (M - 1)`
be sample sizes with `1 ≤ κ m 0` and `m k ≤ κ m (k + 1)`. Then at one of these sample sizes `m k`,
the smallest size `minTestSize` of a rejection region of power at least `θ` is at least
`exp (-s'' m k)`. -/
theorem exists_forall_exists_le_minTestSize {s' s'' θ : ℝ} (hs : s' < s'') (hθ : 0 < θ) :
    ∃ (M : ℕ) (κ : ℝ), 0 < κ ∧
      ∀ (𝓧 : Type u) [MeasurableSpace 𝓧] (Q : Measure 𝓧) [IsProbabilityMeasure Q]
        (S : Set (Measure 𝓧)), (∀ P ∈ S, P Set.univ ≤ 1) → bipolarRate Q S ≤ s' →
        ∀ m : ℕ → ℕ, 1 ≤ κ * m 0 → (∀ k, k + 1 < M → (m k : ℝ) ≤ κ * m (k + 1)) →
          ∃ k < M, ENNReal.ofReal (Real.exp (-(s'' * m k))) ≤
            minTestSize (Measure.pi fun _ : Fin (m k) ↦ Q) (sampleNull S (m k))
              (ENNReal.ofReal θ) := by
  obtain ⟨M, κ, hκ, h⟩ := exists_forall_exists_forall_isTest_lintegral_lt.{u} hs hθ
  refine ⟨M, κ, hκ, fun 𝓧 _ Q _ S hS hd m h0 hm ↦ ?_⟩
  obtain ⟨k, hk, hlt⟩ := h 𝓧 Q S hS hd m h0 hm
  refine ⟨k, hk, le_minTestSize_iff.2 fun C hC hθC ↦ ?_⟩
  by_contra! hsize
  -- the indicator of a rejection region of smaller size is a test
  have hC1 := hlt (C.indicator 1) (isTest_indicator_iff.2
    ⟨hC, fun P hP ↦ (le_iSup₂ (f := fun P _ ↦ P C) P hP).trans hsize.le⟩)
  rw [lintegral_indicator_one hC] at hC1
  exact hC1.not_ge hθC

/-- **Stein's strong converse, for tests with values in `[0, 1]`** [EVR26, Note 59, Proposition 2].
Let `Q` be a probability measure, `S` a null of measures of mass at most one, `s` a real number with
`bipolarRate Q S < s` and `ε > 0`. For all large sample sizes `m`, every test of level `exp (-s m)`
for `m` independent observations with law in `S` has mean at most `ε` under `m` independent
observations with law `Q`. The sample size from which this holds does not depend on the test. -/
theorem eventually_forall_isTest_lintegral_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    {S : Set (Measure 𝓧)} (hS : ∀ P ∈ S, P Set.univ ≤ 1) {s : ℝ} (hs : bipolarRate Q S < s)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ φ : (Fin m → 𝓧) → ℝ≥0∞,
      IsTest φ (sampleNull S m) (ENNReal.ofReal (Real.exp (-(s * m)))) →
        ∫⁻ x, φ x ∂Measure.pi (fun _ : Fin m ↦ Q) ≤ ε := by
  obtain ⟨s', hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  obtain ⟨θ, -, hθ, hθε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨M, κ, hκ, hM⟩ := exists_forall_exists_forall_isTest_lintegral_lt
    (EReal.coe_lt_coe_iff.1 hs2) (ENNReal.ofReal_pos.1 hθ)
  by_contra hcon
  -- a sparse sequence of sample sizes at which some test has a mean larger than `ε`
  obtain ⟨m, hm, h0, hsparse⟩ := (Filter.not_eventually.1 hcon).exists_seq_natCast_le_mul hκ
  obtain ⟨k, -, hk⟩ := hM _ Q S hS hs1.le m h0 fun k _ ↦ hsparse k
  exact hm k fun φ hφ ↦ ((hk φ hφ).trans hθε).le

end ProbabilityTheory
