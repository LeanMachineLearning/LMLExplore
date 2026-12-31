/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.Probability.ProductMeasure.Restart
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.Probability.Process.StoppedValue

/-!
# Bets of fixed length from rounds of random duration

The observations are the coordinates of `ℕ → 𝓧`. A round has a random duration `σ ≥ 1`, a stopping
time counted in observations, and a payoff `V`, known at time `σ`, with `V ≥ δ` for a constant `δ`.
Rounds are played one after the other, each on the observations that follow the previous one. The
bet `renewalBet σ V δ n` stops after `n` observations: it is the product of the payoffs of the
`restartCount σ n` rounds completed by then, times `δ` for the unfinished one.

This turns a bet of random duration into a bet of fixed length [EVR26, Note 61].

* **Validity.** If `V` is an e-variable for the i.i.d. null `iidNull S₁`, so is the bet, which is a
  function of the first `n` observations: composed with the initial segment, it is an `n`-sample
  e-variable (`ProbabilityTheory.exists_isEVar_eq_comp_initSeg`). The unfinished round would pay at
  least `δ`.
* **Growth.** Let `Q` be a probability measure and `r ≥ 0` with `𝔼 σ * r ≤ 𝔼 (log V)` under its
  i.i.d. law. Then the expected logarithm of the bet under this law is at least `(n + 1) r - C`,
  where `C` does not depend on `n`. For a payoff `V ≤ B`, `C = log (B / δ)`. In general, one can
  take `C = (log (B / δ))⁺ + 𝔼 (σ (log (V / B))⁺)`, for any constant `B`.

So the largest expected logarithm `maxLogGrowth Q S₁ n` of an `n`-sample e-variable is at least
`(n + 1) r - C`: per observation, bets of fixed length do as well as rounds of random duration. They
do no better, since the Wald inequality at the bipolar rate
(`ProbabilityTheory.eintegral_log_le_lintegral_mul_bipolarRate`) gives
`𝔼 (log V) ≤ 𝔼 σ * bipolarRate Q S₁` for every such round.

## Main definitions

* `ProbabilityTheory.renewalBet σ V δ n`: the bet on `n` observations made of successive rounds of
  duration `σ` and payoff `V`, with payoff `δ` for the unfinished round.

## Main statements

* `Measurable.renewalBet`: the bet is jointly measurable in the round and in the observations, for
  rounds that depend measurably on a parameter.
* `ProbabilityTheory.pow_le_renewalBet`, `ProbabilityTheory.renewalBet_le_pow_mul`: for a payoff
  with values in `[δ, B]` and `δ ≤ 1 ≤ B`, the bet has values in `[δ ^ (n + 1), B ^ n * δ]`.
* `ProbabilityTheory.lintegral_renewalBet_le_one`: if `V` has mean at most `1` under an i.i.d. law,
  so has the bet.
* `ProbabilityTheory.isEVar_renewalBet`: if `V` is an e-variable for an i.i.d. null, so is the bet.
* `ProbabilityTheory.add_one_mul_sub_le_eintegral_log_renewalBet`: the expected logarithm of the bet
  is at least `(n + 1) r - C`, and
  `ProbabilityTheory.add_one_mul_sub_le_eintegral_log_renewalBet_of_ae_le`, its case of a bounded
  payoff.
* `ProbabilityTheory.add_one_mul_sub_le_maxLogGrowth`: the largest expected logarithm of an
  `n`-sample e-variable is at least `(n + 1) r - C`.

## Implementation notes

The bet and the two theorems on it are adapted from
`EValuesResearch/ForLMLExplore/EValues/Null/RenewalBet.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, where the payoffs are real and bounded, the bet is defined by recursion on the
number of observations left, and the proofs are by strong induction on this number. Here the bet is
written with the number of completed rounds `restartCount σ n`, and the proofs go round by round.
It is not to be confused with `ProbabilityTheory.restartBet`, which plays a fixed number of rounds
and pays `1/2` when they do not fit in the observations.

For the validity, the expectation of `B j + A (j + 1)` is at most that of `A j`, where `A j` is the
payoff of the first `j` rounds on the event that they are completed, and `B j` is the bet on the
event that exactly `j` rounds are completed. For the growth, Wald's identity
(`ProbabilityTheory.lintegral_sum_range_restartCount_add_one`) gives the expectation of the sum of
`log V` over the rounds that start within the `n` observations. Their expected number is at least
`(n + 1) / 𝔼 σ`, and the unfinished one costs at most `C`
(`ProbabilityTheory.lintegral_comp_shift_iterate_restartTime_restartCount_le`).

## References

* [EVR26] the research notes of the paper project `RemyDegenne/evalues_research`: Note 61,
  `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory
open TauCeti.Probability (shift)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {σ : (ℕ → 𝓧) → ℕ} {V : (ℕ → 𝓧) → ℝ≥0∞} {δ : ℝ≥0∞}

/-! ### The bet -/

/-- The bet on `n` observations made of rounds of duration `σ` and payoff `V`, played one after the
other on fresh observations: the product of the payoffs of the `restartCount σ n` rounds completed
within the first `n` observations, times `δ` for the unfinished one. -/
noncomputable def renewalBet (σ : (ℕ → 𝓧) → ℕ) (V : (ℕ → 𝓧) → ℝ≥0∞) (δ : ℝ≥0∞) (n : ℕ)
    (ω : ℕ → 𝓧) : ℝ≥0∞ :=
  restartPayoff σ V (restartCount σ n ω) ω * δ

/-- The bet made of successive rounds, by definition. -/
lemma renewalBet_def (σ : (ℕ → 𝓧) → ℕ) (V : (ℕ → 𝓧) → ℝ≥0∞) (δ : ℝ≥0∞) (n : ℕ) (ω : ℕ → 𝓧) :
    renewalBet σ V δ n ω = restartPayoff σ V (restartCount σ n ω) ω * δ :=
  (rfl)

/-- With no observation, no round is finished and the bet pays `δ`. -/
@[simp]
lemma renewalBet_zero (ω : ℕ → 𝓧) : renewalBet σ V δ 0 ω = δ := by
  simp [renewalBet_def]

/-- The bet made of successive rounds is jointly measurable in the duration and in the payoff of the
rounds and in the observations: for a duration `σ a` and a payoff `V a` that are jointly measurable
in a parameter `a` and in the observations, and for observations `x a` that are a measurable
function of `a`. -/
lemma _root_.Measurable.renewalBet {Ω : Type*} {mΩ : MeasurableSpace Ω} {σ : Ω → (ℕ → 𝓧) → ℕ}
    {V : Ω → (ℕ → 𝓧) → ℝ≥0∞} {x : Ω → ℕ → 𝓧} (hσ : Measurable (Function.uncurry σ))
    (hV : Measurable (Function.uncurry V)) (hx : Measurable x) (n : ℕ) :
    Measurable fun a ↦ ProbabilityTheory.renewalBet (σ a) (V a) δ n (x a) :=
  (measurable_apply_of_countable (fun j ↦ hσ.restartPayoff hV hx j)
    (hσ.restartCount hx n)).mul_const δ

/-- The bet made of successive rounds is measurable. -/
lemma measurable_renewalBet (hσm : Measurable σ) (hVm : Measurable V) (n : ℕ) :
    Measurable (renewalBet σ V δ n) :=
  Measurable.renewalBet (σ := fun _ : ℕ → 𝓧 ↦ σ) (V := fun _ : ℕ → 𝓧 ↦ V)
    (hσm.comp measurable_snd) (hVm.comp measurable_snd) measurable_id n

/-- If the payoff of a round is at least `δ`, with `δ ≤ 1`, the bet on `n` observations made of
successive rounds pays at least `δ ^ (n + 1)`. -/
lemma pow_le_renewalBet (hδ1 : δ ≤ 1) (hδ : ∀ ω, δ ≤ V ω) (n : ℕ) (ω : ℕ → 𝓧) :
    δ ^ (n + 1) ≤ renewalBet σ V δ n ω := by
  rw [renewalBet_def, restartPayoff_eq_prod, pow_succ]
  gcongr
  calc δ ^ n
  _ ≤ δ ^ (Finset.range (restartCount σ n ω)).card := by
    rw [Finset.card_range]
    exact pow_le_pow_right_of_le_one' hδ1 (restartCount_le n ω)
  _ ≤ _ := Finset.pow_card_le_prod _ _ _ fun j _ ↦ hδ _

/-- If the payoff of a round is at most `B`, with `1 ≤ B`, the bet on `n` observations made of
successive rounds pays at most `B ^ n * δ`. -/
lemma renewalBet_le_pow_mul {B : ℝ≥0∞} (hB1 : 1 ≤ B) (hB : ∀ ω, V ω ≤ B) (n : ℕ) (ω : ℕ → 𝓧) :
    renewalBet σ V δ n ω ≤ B ^ n * δ := by
  rw [renewalBet_def, restartPayoff_eq_prod]
  gcongr
  calc _ ≤ B ^ (Finset.range (restartCount σ n ω)).card :=
    Finset.prod_le_pow_card _ _ _ fun j _ ↦ hB _
  _ ≤ B ^ n := by
    rw [Finset.card_range]
    exact pow_le_pow_right₀ hB1 (restartCount_le n ω)

/-- The bet on `n` observations made of successive rounds is a function of these observations. -/
lemma dependsOn_renewalBet (hσ : DependsOnBefore σ σ) (hV : DependsOnBefore σ V)
    (hσ1 : ∀ ω, 1 ≤ σ ω) (n : ℕ) : DependsOn (renewalBet σ V δ n) (Set.Iio n) := by
  intro ω ω' h
  rw [renewalBet_def, renewalBet_def, ← dependsOn_restartCount hσ n h,
    dependsOnBefore_iff.1 (dependsOnBefore_restartPayoff hσ hV _) (fun i hi ↦ h i hi)
      (restartTime_restartCount_le hσ1 n ω)]

/-! ### Validity -/

/-- **Rounds of random duration give a bet of fixed length**, for one i.i.d. law. Let the duration
`σ ≥ 1` of a round be a stopping time and its payoff `V ≥ δ` be known at time `σ`. If `V` has mean
at most `1` under the i.i.d. law of a probability measure `P`, so has the bet on `n` observations
made of successive rounds. -/
theorem lintegral_renewalBet_le_one (hσ : DependsOnBefore σ σ) (hV : DependsOnBefore σ V)
    (hσm : Measurable σ) (hVm : Measurable V) (hσ1 : ∀ ω, 1 ≤ σ ω) (hδ : ∀ ω, δ ≤ V ω)
    (P : Measure 𝓧) [IsProbabilityMeasure P]
    (hP : ∫⁻ ω, V ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1) (n : ℕ) :
    ∫⁻ ω, renewalBet σ V δ n ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1 := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ P)
  -- `A j` is the payoff of the first `j` rounds on the event that they are completed, and `B j` is
  -- the bet on the event that exactly `j` rounds are completed
  set A : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun j ↦ {ω | restartTime σ j ω ≤ n}.indicator (restartPayoff σ V j)
  set B : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun j ↦ {ω | restartCount σ n ω = j}.indicator (renewalBet σ V δ n)
  have hA (j : ℕ) : Measurable (A j) :=
    (measurable_restartPayoff hσm hVm j).indicator (measurable_restartTime hσm j measurableSet_Iic)
  -- Step 1: when the first `j` rounds are completed, the next one pays at least its share of
  -- `B j + A (j + 1)`, since `δ ≤ V`
  have hpt (j : ℕ) (ω : ℕ → 𝓧) : B j ω + A (j + 1) ω ≤ {ω | restartTime σ j ω ≤ n}.indicator
      (fun ω ↦ restartPayoff σ V j ω * V ((shift 𝓧)^[restartTime σ j ω] ω)) ω := by
    simp only [A, B, Set.indicator_apply, Set.mem_ofPred_eq,
      restartTime_le_iff_le_restartCount hσ1, renewalBet_def, restartPayoff_succ]
    rcases lt_trichotomy j (restartCount σ n ω) with hj | hj | hj
    · simp [hj.ne', hj.le, Nat.succ_le_of_lt hj]
    · simp only [← hj, le_refl, ite_true, Nat.not_succ_le_self, ite_false, add_zero]
      gcongr
      exact hδ _
    · simp [hj.ne, hj.not_ge, show ¬ j + 1 ≤ restartCount σ n ω by omega]
  -- Step 2: integrate, the next round being played on fresh observations
  have hstep (j : ℕ) : ∫⁻ ω, B j ω ∂μ + ∫⁻ ω, A (j + 1) ω ∂μ ≤ ∫⁻ ω, A j ω ∂μ := by
    rw [← lintegral_add_right _ (hA (j + 1))]
    refine (lintegral_mono (hpt j)).trans ?_
    rw [(dependsOnBefore_restartTime hσ j).lintegral_indicator_mul_comp_shift_iterate_eq_mul
      (measurable_restartTime hσm j) (dependsOnBefore_restartPayoff hσ hV j)
      (measurable_restartPayoff hσm hVm j) hVm P n]
    exact mul_le_of_le_one_right' hP
  have hsum (J : ℕ) : ∑ j ∈ Finset.range J, ∫⁻ ω, B j ω ∂μ + ∫⁻ ω, A J ω ∂μ ≤ 1 := by
    induction J with
    | zero => simp [A, μ]
    | succ J ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add_right (hstep J) _).trans ih
  -- Step 3: at most `n` rounds are completed
  calc ∫⁻ ω, renewalBet σ V δ n ω ∂μ
  _ = ∑ j ∈ Finset.range (n + 1), ∫⁻ ω, B j ω ∂μ := by
    rw [sum_range_lintegral_indicator_setOf_eq (measurable_restartCount hσm n).aemeasurable
      (measurable_renewalBet hσm hVm n).aemeasurable]
    simp [restartCount_le]
  _ ≤ 1 := le_self_add.trans (hsum (n + 1))

/-- **Rounds of random duration give a bet of fixed length** [EVR26, Note 61]. Let the duration
`σ ≥ 1` of a round be a stopping time and its payoff `V ≥ δ` be known at time `σ`. If `V` is an
e-variable for the i.i.d. null of a set `S₁` of measures, so is the bet on `n` observations made of
successive rounds. It is a function of these observations
(`ProbabilityTheory.dependsOn_renewalBet`). -/
theorem isEVar_renewalBet {S₁ : Set (Measure 𝓧)} (hσ : DependsOnBefore σ σ)
    (hVσ : DependsOnBefore σ V) (hσm : Measurable σ) (hσ1 : ∀ ω, 1 ≤ σ ω) (hδ : ∀ ω, δ ≤ V ω)
    (hV : IsEVar V (iidNull S₁)) (n : ℕ) : IsEVar (renewalBet σ V δ n) (iidNull S₁) :=
  isEVar_iidNull_iff.2 ⟨measurable_renewalBet hσm hV.measurable n, fun P hP _ ↦
    lintegral_renewalBet_le_one hσ hVσ hσm hV.measurable hσ1 hδ P
      (hV.lintegral_le_one (infinitePi_mem_iidNull hP)) n⟩

/-! ### Growth -/

/-- The expected number of rounds that start within the `n` observations is finite. -/
private lemma one_add_lintegral_restartCount_ne_top (μ : Measure (ℕ → 𝓧)) [IsFiniteMeasure μ]
    (n : ℕ) : 1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂μ ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    (IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal μ
      ⟨n, fun ω ↦ by exact_mod_cast restartCount_le n ω⟩).ne⟩

/-- The logarithm of the bet: each of the `K + 1` rounds that start within the `n` observations
counts for `log δ`, and each of the `K` completed ones for `log (V / δ) ≥ 0` in addition. -/
private lemma log_renewalBet (hδ0 : δ ≠ 0) (hδ : ∀ ω, δ ≤ V ω) (n : ℕ) (ω : ℕ → 𝓧) :
    ENNReal.log (renewalBet σ V δ n ω) =
      ((∑ j ∈ Finset.range (restartCount σ n ω),
        (ENNReal.log (V ((shift 𝓧)^[restartTime σ j ω] ω) / δ)).toENNReal : ℝ≥0∞) : EReal) +
      ENNReal.log δ * ((1 + restartCount σ n ω : ℝ≥0∞) : EReal) := by
  set l : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ (ENNReal.log (V ω / δ)).toENNReal
  calc ENNReal.log (renewalBet σ V δ n ω)
  _ = ∑ j ∈ Finset.range (restartCount σ n ω), ENNReal.log (V ((shift 𝓧)^[restartTime σ j ω] ω)) +
        ENNReal.log δ := by
    rw [renewalBet_def, ENNReal.log_mul_add, restartPayoff_eq_prod, ENNReal.log_prod]
  _ = ∑ j ∈ Finset.range (restartCount σ n ω),
        ((l ((shift 𝓧)^[restartTime σ j ω] ω) : EReal) + ENNReal.log δ) + ENNReal.log δ := by
    rw [Finset.sum_congr rfl fun j _ ↦ ENNReal.log_eq_toENNReal_log_div_add hδ0 (hδ _)]
  _ = _ := by
    rw [Finset.sum_add_distrib, add_assoc, Finset.sum_const, ← succ_nsmul]
    simp [EReal.nsmul_eq_mul, EReal.coe_ennreal_finsetSum, mul_comm, add_comm, l]

/-- The expected logarithm of the bet, through the sum of `log (V / δ) ≥ 0` over the completed
rounds and the expected number of rounds that start within the `n` observations. -/
private lemma eintegral_log_renewalBet (hσm : Measurable σ) (hVm : Measurable V) (hδ0 : δ ≠ 0)
    (hδtop : δ ≠ ∞) (hδ : ∀ ω, δ ≤ V ω) (μ : Measure (ℕ → 𝓧)) [IsProbabilityMeasure μ] (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (renewalBet σ V δ n ω) ∂μ =
      ((∫⁻ ω, ∑ j ∈ Finset.range (restartCount σ n ω),
        (ENNReal.log (V ((shift 𝓧)^[restartTime σ j ω] ω) / δ)).toENNReal ∂μ : ℝ≥0∞) : EReal) +
      ENNReal.log δ * ((1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂μ : ℝ≥0∞) : EReal) := by
  have hK := measurable_restartCount hσm n
  have hKm : Measurable fun ω ↦ ((1 + restartCount σ n ω : ℝ≥0∞) : EReal) :=
    ((measurable_from_nat (f := fun k : ℕ ↦ (1 + k : ℝ≥0∞))).comp hK).coe_ereal_ennreal
  have hl : Measurable fun ω ↦ (ENNReal.log (V ω / δ)).toENNReal :=
    (hVm.div_const δ).ennreal_log.ereal_toENNReal
  have hS : Measurable fun ω ↦ ∑ j ∈ Finset.range (restartCount σ n ω),
      (ENNReal.log (V ((shift 𝓧)^[restartTime σ j ω] ω) / δ)).toENNReal :=
    measurable_sum_range_apply
      (fun j ↦ measurable_comp_shift_iterate (fun _ ↦ hl) (measurable_restartTime hσm j)
        measurable_id) hK
  set m := 1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂μ
  have hint : ∫ᵉ ω, ENNReal.log δ * ((1 + restartCount σ n ω : ℝ≥0∞) : EReal) ∂μ =
      ENNReal.log δ * (m : EReal) := by
    rw [eintegral_const_mul (by simpa using hδ0) (by simpa using hδtop)
      (eintegrable_of_nonneg fun ω ↦ EReal.coe_ennreal_nonneg _), eintegral_coe_ennreal,
      lintegral_add_left measurable_const]
    simp [m]
  -- this integral is finite: `log δ` is a real number, and at most `n` rounds are completed
  have hreal : ENNReal.log δ * (m : EReal) =
      (((ENNReal.log δ).toReal * m.toReal : ℝ) : EReal) := by
    rw [EReal.coe_mul, EReal.coe_ennreal_toReal (one_add_lintegral_restartCount_ne_top μ n),
      EReal.coe_toReal (by simpa using hδtop) (by simpa using hδ0)]
  simp_rw [log_renewalBet hδ0 hδ]
  rw [eintegral_add' hS.coe_ereal_ennreal.aemeasurable (hKm.const_mul _).aemeasurable
    (by rw [hint, hreal]; exact EReal.coe_ne_top _) (by rw [hint, hreal]; exact EReal.coe_ne_bot _),
    hint, eintegral_coe_ennreal]

/-- **Wald's identity for the logarithm of the bet.** The expected logarithm of the bet, plus the
expectation of `log (V / δ) ≥ 0` for the unfinished round, is the expected number of rounds that
start within the `n` observations times the expected logarithm of a payoff. -/
private lemma eintegral_log_renewalBet_add_eq (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) (hVm : Measurable V) (hσ1 : ∀ ω, 1 ≤ σ ω) (hδ0 : δ ≠ 0) (hδtop : δ ≠ ∞)
    (hδ : ∀ ω, δ ≤ V ω) (Q : Measure 𝓧) [IsProbabilityMeasure Q] (n : ℕ) :
    ∫ᵉ ω, ENNReal.log (renewalBet σ V δ n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) +
        ((∫⁻ ω, (ENNReal.log (V ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) /
          δ)).toENNReal ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) =
      ((1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) :
        EReal) * ∫ᵉ ω, ENNReal.log (V ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ Q)
  set l : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ (ENNReal.log (V ω / δ)).toENNReal
  have hl : Measurable l := (hVm.div_const δ).ennreal_log.ereal_toENNReal
  set m := 1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂μ
  set S := ∫⁻ ω, ∑ j ∈ Finset.range (restartCount σ n ω), l ((shift 𝓧)^[restartTime σ j ω] ω) ∂μ
  set R := ∫⁻ ω, l ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) ∂μ
  have hV : ∫ᵉ ω, ENNReal.log (V ω) ∂μ = ((∫⁻ ω, l ω ∂μ : ℝ≥0∞) : EReal) + ENNReal.log δ := by
    simp_rw [ENNReal.log_eq_toENNReal_log_div_add hδ0 (hδ _)]
    rw [eintegral_add_const hl.coe_ereal_ennreal.aemeasurable (by simpa using hδ0)
      (by simpa using hδtop), eintegral_coe_ennreal]
  -- Wald's identity, the unfinished round being the last one of the sum
  have hW : S + R = (∫⁻ ω, l ω ∂μ) * m := by
    have h := lintegral_sum_range_restartCount_add_one hσ hσm hσ1 Q hl n
    simp_rw [Finset.sum_range_succ] at h
    have hR : Measurable fun ω ↦ l ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) :=
      measurable_comp_shift_iterate (fun _ ↦ hl)
        (measurable_apply_of_countable (measurable_restartTime hσm)
          (measurable_restartCount hσm n)) measurable_id
    rwa [lintegral_add_right _ hR] at h
  calc ∫ᵉ ω, ENNReal.log (renewalBet σ V δ n ω) ∂μ + (R : EReal)
  _ = ((S + R : ℝ≥0∞) : EReal) + ENNReal.log δ * m := by
    rw [eintegral_log_renewalBet hσm hVm hδ0 hδtop hδ μ n, add_right_comm,
      EReal.coe_ennreal_add S R]
  _ = (m : EReal) * (((∫⁻ ω, l ω ∂μ : ℝ≥0∞) : EReal) + ENNReal.log δ) := by
    have hm : (m : EReal) ≠ ⊤ :=
      EReal.coe_ennreal_eq_top_iff.not.2 (one_add_lintegral_restartCount_ne_top μ n)
    rw [hW, EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg _) hm,
      EReal.coe_ennreal_mul, mul_comm (m : EReal), mul_comm (m : EReal)]
  _ = _ := by rw [hV]

/-- **The growth of the bet made of successive rounds** [EVR26, Note 61]. Let the duration `σ ≥ 1`
of a round be a stopping time and let its payoff be a measurable `V ≥ δ`, with `δ ≠ 0`. If
`𝔼 σ * r ≤ 𝔼 (log V)` under the i.i.d. law of a probability measure `Q`, with `r ≥ 0`, then the
expected logarithm of the bet on `n` observations under this law is at least `(n + 1) r - C`, with
the constant `C = (log (B / δ))⁺ + 𝔼 (σ (log (V / B))⁺)`, for any `B`. It does not depend on `n`.

The expected logarithms are Statlib's extended integrals. The expectations of `σ` and of `log V` may
be infinite, with `∞ * 0 = 0`, and the bound is `⊥` when `C = ∞`. The constant pays for the
unfinished round, which tends to be a long one: this is why it depends on `V` through
`𝔼 (σ (log (V / B))⁺)` and not `𝔼 (log (V / B))⁺`. -/
theorem add_one_mul_sub_le_eintegral_log_renewalBet (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) (hVm : Measurable V) (hσ1 : ∀ ω, 1 ≤ σ ω) (hδ0 : δ ≠ 0)
    (hδ : ∀ ω, δ ≤ V ω) (Q : Measure 𝓧) [IsProbabilityMeasure Q] {r : EReal} (hr0 : 0 ≤ r)
    (hr : ((∫⁻ ω, (σ ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) * r ≤
      ∫ᵉ ω, ENNReal.log (V ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) (B : ℝ≥0∞) (n : ℕ) :
    (n + 1) * r - (((ENNReal.log (B / δ)).toENNReal + ∫⁻ ω, σ ω *
        (ENNReal.log (V ω / B)).toENNReal ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (renewalBet σ V δ n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ Q)
  rcases eq_or_ne δ ∞ with rfl | hδtop
  · -- all the payoffs are infinite, and so is the bet
    have h (ω : ℕ → 𝓧) : renewalBet σ V ∞ n ω = ∞ := by
      rw [renewalBet_def, restartPayoff_eq_prod, ENNReal.mul_top]
      exact Finset.prod_ne_zero_iff.2 fun j _ ↦ by simp [top_le_iff.1 (hδ _)]
    simp [h, eintegral_const]
  set M := ∫⁻ ω, (σ ω : ℝ≥0∞) ∂μ
  set m := 1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂μ
  refine EReal.sub_le_of_le_add ?_
  calc (n + 1) * r
  _ ≤ ((M * m : ℝ≥0∞) : EReal) * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr0
    exact_mod_cast natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount hσ hσm hσ1 Q n
  _ = (m : EReal) * ((M : EReal) * r) := by
    rw [EReal.coe_ennreal_mul, mul_comm (M : EReal), mul_assoc]
  _ ≤ (m : EReal) * ∫ᵉ ω, ENNReal.log (V ω) ∂μ :=
    mul_le_mul_of_nonneg_left hr (EReal.coe_ennreal_nonneg _)
  _ = ∫ᵉ ω, ENNReal.log (renewalBet σ V δ n ω) ∂μ +
        ((∫⁻ ω, (ENNReal.log (V ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) /
          δ)).toENNReal ∂μ : ℝ≥0∞) : EReal) :=
    (eintegral_log_renewalBet_add_eq hσ hσm hVm hσ1 hδ0 hδtop hδ Q n).symm
  _ ≤ _ := by
    gcongr
    -- the unfinished round costs at most the constant
    set g : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ (ENNReal.log (V ω / B)).toENNReal
    have hg : Measurable g := (hVm.div_const B).ennreal_log.ereal_toENNReal
    calc ∫⁻ ω, (ENNReal.log (V ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) /
          δ)).toENNReal ∂μ
    _ ≤ ∫⁻ ω, ((ENNReal.log (B / δ)).toENNReal +
          g ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω)) ∂μ :=
      lintegral_mono fun ω ↦ ENNReal.toENNReal_log_div_le_add _ _ _
    _ = (ENNReal.log (B / δ)).toENNReal +
          ∫⁻ ω, g ((shift 𝓧)^[restartTime σ (restartCount σ n ω) ω] ω) ∂μ := by
      rw [lintegral_add_left measurable_const]
      simp
    _ ≤ _ := add_le_add_right
      (lintegral_comp_shift_iterate_restartTime_restartCount_le hσ hσm hσ1 Q hg n) _

/-- **The growth of the bet made of successive rounds, for a bounded payoff** [EVR26, Note 61]. Let
the duration `σ ≥ 1` of a round be a stopping time and let its payoff be a measurable `V ≥ δ`, with
`δ ≠ 0` and `V ≤ B` almost surely under the i.i.d. law of a probability measure `Q`. If
`𝔼 σ * r ≤ 𝔼 (log V)` under this law, with `r ≥ 0`, then the expected logarithm of the bet on `n`
observations is at least `(n + 1) r - (log (B / δ))⁺`. -/
theorem add_one_mul_sub_le_eintegral_log_renewalBet_of_ae_le (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) (hVm : Measurable V) (hσ1 : ∀ ω, 1 ≤ σ ω) (hδ0 : δ ≠ 0)
    (hδ : ∀ ω, δ ≤ V ω) (Q : Measure 𝓧) [IsProbabilityMeasure Q] {r : EReal} (hr0 : 0 ≤ r)
    (hr : ((∫⁻ ω, (σ ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) * r ≤
      ∫ᵉ ω, ENNReal.log (V ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) {B : ℝ≥0∞}
    (hB : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), V ω ≤ B) (n : ℕ) :
    (n + 1) * r - (ENNReal.log (B / δ)).toENNReal ≤
      ∫ᵉ ω, ENNReal.log (renewalBet σ V δ n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
  have h0 : ∫⁻ ω, σ ω * (ENNReal.log (V ω / B)).toENNReal ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hB] with ω hω
    have h1 : V ω / B ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
    simp [EReal.toENNReal_of_nonpos (ENNReal.log_le_zero_iff.2 h1)]
  simpa [h0] using
    add_one_mul_sub_le_eintegral_log_renewalBet hσ hσm hVm hσ1 hδ0 hδ Q hr0 hr B n

/-- **Bets of fixed length do as well as rounds of random duration** [EVR26, Note 61]. Let `S₁` be a
null of probability measures, let the duration `σ ≥ 1` of a round be a stopping time, and let its
payoff `V ≥ δ`, with `δ ≠ 0`, be known at time `σ` and be an e-variable for the i.i.d. null of `S₁`.
If `𝔼 σ * r ≤ 𝔼 (log V)` under the i.i.d. law of a probability measure `Q₁`, with `r ≥ 0`, then the
largest expected logarithm of an `n`-sample e-variable is at least `(n + 1) r - C`, with the
constant `C = (log (B / δ))⁺ + 𝔼 (σ (log (V / B))⁺)`, for any `B`. It does not depend on `n`. -/
theorem add_one_mul_sub_le_maxLogGrowth {S₁ : Set (Measure 𝓧)}
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hσ : DependsOnBefore σ σ)
    (hVσ : DependsOnBefore σ V) (hσm : Measurable σ) (hσ1 : ∀ ω, 1 ≤ σ ω) (hδ0 : δ ≠ 0)
    (hδ : ∀ ω, δ ≤ V ω) (hV : IsEVar V (iidNull S₁)) (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    {r : EReal} (hr0 : 0 ≤ r)
    (hr : ((∫⁻ ω, (σ ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) : ℝ≥0∞) : EReal) * r ≤
      ∫ᵉ ω, ENNReal.log (V ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)) (B : ℝ≥0∞) (n : ℕ) :
    (n + 1) * r - (((ENNReal.log (B / δ)).toENNReal + ∫⁻ ω, σ ω *
        (ENNReal.log (V ω / B)).toENNReal ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) : ℝ≥0∞) : EReal) ≤
      maxLogGrowth Q₁ S₁ n :=
  (add_one_mul_sub_le_eintegral_log_renewalBet hσ hσm hV.measurable hσ1 hδ0 hδ Q₁ hr0 hr B n).trans
    ((isEVar_renewalBet hσ hVσ hσm hσ1 hδ hV n).eintegral_log_le_maxLogGrowth Q₁ hS₁
      (Filtration.measurable_piLT_of_dependsOn (measurable_renewalBet hσm hV.measurable n)
        (dependsOn_renewalBet hσ hVσ hσ1 n)))

end ProbabilityTheory
