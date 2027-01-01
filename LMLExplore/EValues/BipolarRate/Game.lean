/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable

/-!
# The game between bets and a null hypothesis

Let `Q` be a probability measure on a measurable space `Ω` (the alternative) and `T` a null
hypothesis, a set of measures on `Ω`. In the game between a statistician and nature, the
statistician chooses a bounded measurable function `g`, that is the bet `exp g`, and nature a
member `P` of the null; the bet pays `betPayoff Q P g = ∫ g ∂Q - log ∫ exp g ∂P`, the expected
logarithm under `Q` of the bet divided by its mean under `P` [EVR26].

* The max–min value `⨆ g, ⨅ P ∈ T, betPayoff Q P g` is the largest e-power `maxEPower Q T`. A
  bet whose payoff is above `c` against every member of the null, divided by
  `exp (∫ g ∂Q - c)`, is an e-variable with expected logarithm `c` under `Q`
  (`ProbabilityTheory.isEVar_ofReal_exp_sub_add_of_lt_betPayoff`); conversely, the
  expected logarithm of an e-variable is approached by the means of bounded functions `g` with
  `exp g` an e-variable (`ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`),
  whose payoffs against the null are at least `∫ g ∂Q`.
* The min–max value `⨅ P ∈ T, ⨆ g, betPayoff Q P g` is the smallest relative entropy
  `klInf Q T`, by the Donsker–Varadhan formula for `klIntegral`
  (`ProbabilityTheory.iSup_betPayoff_eq_klIntegral`) for each member of the null.

For `n` observations, `T = sampleNull S₁ n` and `Q = Q₁ ^ n`, the values are
`maxLogGrowth Q₁ S₁ n` and `n * klInf Q₁ S₁`: the bipolar rate `bipolarRate Q₁ S₁` is the limit
of the max–min values divided by `n`, while the min–max values divided by `n` are all
`klInf Q₁ S₁`. Neither the supremum nor the infimum is attained in general.

## Main definitions

* `ProbabilityTheory.betPayoff Q P g`: the payoff `∫ g ∂Q - log ∫ exp g ∂P` of the bet `exp g`
  against `P`; it is at least `∫ g ∂Q` when `exp g` has mean at most one under `P`
  (`ProbabilityTheory.integral_le_betPayoff`).

## Main statements

* `ProbabilityTheory.iSup_betPayoff_eq_klIntegral`: the supremum of the payoffs of the bounded
  bets against one finite measure `P` is the relative entropy `klIntegral Q P`, and
  `ProbabilityTheory.betPayoff_le_klIntegral`: no bet `exp g`, with `g` integrable under `Q` and
  `exp g` integrable under `P`, pays more.
* `ProbabilityTheory.iSup_iInf_betPayoff_eq_maxEPower`: the max–min value is the largest
  e-power, for a null of measures of mass at most one.
* `ProbabilityTheory.iInf_iSup_betPayoff_eq_klInf`: the min–max value is the smallest relative
  entropy, for a null of finite measures.
* `ProbabilityTheory.iSup_iInf_betPayoff_sampleNull_eq_maxLogGrowth`,
  `ProbabilityTheory.tendsto_iSup_iInf_betPayoff_sampleNull_div_bipolarRate`: with `n`
  observations the max–min value is `maxLogGrowth Q₁ S₁ n`, and divided by `n` it tends to the
  bipolar rate.
* `ProbabilityTheory.iInf_iSup_betPayoff_sampleNull_eq_mul_klInf`: with `n ≠ 0` observations the
  min–max value is `n * klInf Q₁ S₁`, for a null of finite measures.

## Implementation notes

The payoff is real-valued, with Mathlib's `Real.log`, and the values of the game are taken in
`EReal`. The statements and proofs are adapted from `EValuesResearch/Results/RateGame.lean`
(commit `83205cb`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore, where they are stated for the `n`-sample nulls; here they are stated for every null,
and the `n`-sample nulls are instances.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The payoff of the bet `exp g` against the law `P` under the alternative `Q`:
`∫ g ∂Q - log ∫ exp g ∂P`, the expected logarithm under `Q` of the bet divided by its mean
under `P`. -/
noncomputable def betPayoff (Q P : Measure Ω) (g : Ω → ℝ) : ℝ :=
  ∫ x, g x ∂Q - Real.log (∫ x, Real.exp (g x) ∂P)

/-- The payoff of the bet `exp g`, unfolded. -/
lemma betPayoff_def (Q P : Measure Ω) (g : Ω → ℝ) :
    betPayoff Q P g = ∫ x, g x ∂Q - Real.log (∫ x, Real.exp (g x) ∂P) :=
  (rfl)

/-- A bet `exp g` with mean at most one under `P` pays at least the mean `∫ g ∂Q` against `P`:
the logarithm of its mean under `P` is nonpositive. -/
lemma integral_le_betPayoff (Q : Measure Ω) {P : Measure Ω} {g : Ω → ℝ} (hg : AEMeasurable g P)
    (hgP : ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂P ≤ 1) :
    ∫ x, g x ∂Q ≤ betPayoff Q P g := by
  have hle : ∫ x, Real.exp (g x) ∂P ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (Real.exp_pos _).le)
      (Real.measurable_exp.comp_aemeasurable hg).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hgP).trans_eq ENNReal.toReal_one
  have hlog : Real.log (∫ x, Real.exp (g x) ∂P) ≤ 0 :=
    Real.log_nonpos (integral_nonneg fun x ↦ (Real.exp_pos _).le) hle
  rw [betPayoff_def]
  linarith

/-- **No bet pays more than the relative entropy**: for a probability measure `Q`, a finite measure
`P` and a function `g` integrable under `Q` with `exp g` integrable under `P`, the payoff of the bet
`exp g` against `P` is at most `klIntegral Q P`, the easy part of the Donsker–Varadhan formula. -/
lemma betPayoff_le_klIntegral {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsFiniteMeasure P]
    {g : Ω → ℝ} (hg : Integrable g Q) (hexp : Integrable (fun x ↦ Real.exp (g x)) P) :
    (betPayoff Q P g : EReal) ≤ klIntegral Q P := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [klIntegral_zero_right]
    exact le_top
  have : NeZero P := ⟨hP⟩
  set c := Real.log (∫ x, Real.exp (g x) ∂P)
  -- the bet `exp (g - c)` has mean one under `P`
  have heq (x : Ω) : Real.exp (g x - c) = Real.exp (g x) * Real.exp (-c) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hmean : ∫ x, Real.exp (g x - c) ∂P = 1 := by
    simp_rw [heq]
    rw [integral_mul_const, Real.exp_neg, Real.exp_log (integral_exp_pos hexp),
      mul_inv_cancel₀ (integral_exp_pos hexp).ne']
  refine le_of_eq_of_le ?_ (integral_sub_integral_exp_add_le_klIntegral (f := fun x ↦ g x - c)
    (hg.sub (integrable_const c)) (by simpa only [heq] using hexp.mul_const _))
  rw [hmean, integral_sub hg (integrable_const c), betPayoff_def]
  simp [c]

/-- **The Donsker–Varadhan formula for `klIntegral`**: for a probability measure `Q` and a finite
measure `P`, the supremum over the bounded measurable functions `g` of the payoff
`∫ g ∂Q - log ∫ exp g ∂P` of the bet `exp g` is `klIntegral Q P`. -/
theorem iSup_betPayoff_eq_klIntegral (Q P : Measure Ω) [IsProbabilityMeasure Q]
    [IsFiniteMeasure P] :
    ⨆ (g : Ω → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C), (betPayoff Q P g : EReal) =
      klIntegral Q P := by
  refine le_antisymm (iSup₂_le fun g hg ↦ iSup_le fun ⟨C, hC⟩ ↦ betPayoff_le_klIntegral
    (LMLExplore.integrable_of_abs_le hg hC Q) (LMLExplore.integrable_exp_of_abs_le hg hC P)) ?_
  rcases eq_or_ne P 0 with rfl | hP
  · -- against the zero measure, the constant bets `exp c` pay any real number `c`
    refine EReal.ge_of_forall_gt_iff_ge.1 fun c _ ↦ ?_
    refine le_iSup₂_of_le (fun _ ↦ c) measurable_const (le_iSup_of_le ⟨|c|, fun _ ↦ le_rfl⟩ ?_)
    simp [betPayoff_def]
  have : NeZero P := ⟨hP⟩
  rw [klIntegral_eq_iSup_integral_sub_integral_exp_add]
  refine iSup₂_mono fun g hg ↦ iSup_mono fun ⟨C, hC⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  -- `log x ≤ x - 1` at the mean of the bet
  have h := Real.log_le_sub_one_of_pos
    (integral_exp_pos (LMLExplore.integrable_exp_of_abs_le hg hC P))
  rw [betPayoff_def, probReal_univ]
  linarith

/-- **A bet that beats `c` against the null, normalized, is an e-variable**: if the bounded bet
`exp g` pays more than `c` against every member of a null `T` of measures of mass at most one,
then `exp (g - ∫ g ∂Q + c)`, the bet divided by `exp (∫ g ∂Q - c)`, is an e-variable for `T`. This
is a converse of `integral_le_betPayoff`. -/
lemma isEVar_ofReal_exp_sub_add_of_lt_betPayoff (Q : Measure Ω) {T : Set (Measure Ω)}
    (hT : ∀ P ∈ T, P Set.univ ≤ 1) {g : Ω → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {c : ℝ} (hc : ∀ P ∈ T, c < betPayoff Q P g) :
    IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g x - ∫ y, g y ∂Q + c))) T := by
  set a := ∫ y, g y ∂Q
  have heq (x : Ω) : Real.exp (g x - a + c) = Real.exp (g x) * Real.exp (c - a) := by
    rw [← Real.exp_add]; ring_nf
  refine ⟨by fun_prop, fun P hP ↦ ?_⟩
  have : IsFiniteMeasure P := ⟨(hT P hP).trans_lt ENNReal.one_lt_top⟩
  have hexp : Integrable (fun x ↦ Real.exp (g x)) P := LMLExplore.integrable_exp_of_abs_le hg hC P
  rw [← ofReal_integral_eq_lintegral_ofReal (by simp_rw [heq]; exact hexp.mul_const _)
    (.of_forall fun x ↦ (Real.exp_pos _).le), ENNReal.ofReal_le_one]
  simp_rw [heq]
  rw [integral_mul_const]
  rcases (integral_nonneg fun x ↦ (Real.exp_pos (g x)).le : 0 ≤ ∫ x, Real.exp (g x) ∂P)
    |>.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact zero_le_one
  -- the payoff against `P` is above `c`
  have hcP := hc P hP
  rw [betPayoff_def] at hcP
  have hlt : ∫ x, Real.exp (g x) ∂P < Real.exp (a - c) :=
    (Real.log_lt_iff_lt_exp hpos).1 (by linarith)
  calc (∫ x, Real.exp (g x) ∂P) * Real.exp (c - a)
  _ ≤ Real.exp (a - c) * Real.exp (c - a) := by gcongr
  _ = 1 := by rw [← Real.exp_add]; simp

/-! ### The values of the game -/

/-- **The max–min value of the game is the largest e-power** [EVR26]. For a probability measure
`Q` and a null `T` of measures of mass at most one, the supremum over the bounded measurable
functions `g` of the infimum over the null of the payoff of the bet `exp g` is `maxEPower Q T`. -/
theorem iSup_iInf_betPayoff_eq_maxEPower (Q : Measure Ω) [IsProbabilityMeasure Q]
    (T : Set (Measure Ω)) (hT : ∀ P ∈ T, P Set.univ ≤ 1) :
    ⨆ (g : Ω → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
      ⨅ P ∈ T, (betPayoff Q P g : EReal) = maxEPower Q T := by
  refine le_antisymm (iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_) ?_
  · -- a bounded bet whose payoff is above `c`, normalized, is an e-variable
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hc not_top_lt
    | coe c =>
      have hX := isEVar_ofReal_exp_sub_add_of_lt_betPayoff Q hT hg hC fun P hP ↦
        EReal.coe_lt_coe_iff.1 (hc.trans_le (iInf₂_le P hP))
      have hgQ : Integrable g Q := LMLExplore.integrable_of_abs_le hg hC Q
      calc (c : EReal) = ∫ᵉ x, ((g x - ∫ y, g y ∂Q + c : ℝ) : EReal) ∂Q := by
            have h1 : Integrable (fun x ↦ g x - ∫ y, g y ∂Q) Q := hgQ.sub (integrable_const _)
            have h2 : Integrable (fun x ↦ g x - ∫ y, g y ∂Q + c) Q := h1.add (integrable_const c)
            rw [eintegral_eq_integral h2, integral_add h1 (integrable_const c),
              integral_sub hgQ (integrable_const _)]
            simp
      _ = ∫ᵉ x, ENNReal.log (ENNReal.ofReal (Real.exp (g x - ∫ y, g y ∂Q + c))) ∂Q := by
            refine eintegral_congr_ae (.of_forall fun x ↦ ?_)
            simp [ENNReal.log_ofReal_of_pos (Real.exp_pos _)]
      _ ≤ maxEPower Q T := hX.eintegral_log_le_maxEPower Q
  · -- the expected logarithm of an e-variable is approached by bounded bets
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hc not_top_lt
    | coe c =>
      obtain ⟨E, hE, hcE⟩ := lt_maxEPower_iff.1 hc
      obtain ⟨N, f, hfm, hfN, hfP, hcf⟩ :=
        hE.exists_bounded_lt_integral_of_lt_eintegral_log Q hT hcE
      refine le_iSup_of_le f (le_iSup_of_le hfm (le_iSup_of_le ⟨N, hfN⟩
        (le_iInf₂ fun P hP ↦ ?_)))
      -- `exp f` has mean at most one under `P`, so the payoff is at least `∫ f ∂Q`
      exact EReal.coe_le_coe_iff.2 (hcf.le.trans (integral_le_betPayoff Q hfm.aemeasurable
        (hfP P hP)))

/-- **The min–max value of the game is the smallest relative entropy** [EVR26]. For a probability
measure `Q` and a null `T` of finite measures, the infimum over the null of the supremum over
the bounded measurable functions `g` of the payoff of the bet `exp g` is `klInf Q T`. -/
theorem iInf_iSup_betPayoff_eq_klInf (Q : Measure Ω) [IsProbabilityMeasure Q]
    (T : Set (Measure Ω)) (hT : ∀ P ∈ T, IsFiniteMeasure P) :
    ⨅ P ∈ T, ⨆ (g : Ω → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
      (betPayoff Q P g : EReal) = klInf Q T := by
  rw [klInf_def]
  exact biInf_congr fun P hP ↦ have := hT P hP; iSup_betPayoff_eq_klIntegral Q P

/-! ### Blocks of `n` observations -/

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- **The max–min value with `n` observations is `maxLogGrowth Q₁ S₁ n`** [EVR26]: the case
`T = sampleNull S₁ n`, `Q = Q₁ ^ n` of `iSup_iInf_betPayoff_eq_maxEPower`. -/
theorem iSup_iInf_betPayoff_sampleNull_eq_maxLogGrowth (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (S₁ : Set (Measure 𝓧)) (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) (n : ℕ) :
    ⨆ (g : (Fin n → 𝓧) → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
      ⨅ μ ∈ sampleNull S₁ n, (betPayoff (Measure.pi fun _ : Fin n ↦ Q₁) μ g : EReal) =
        maxLogGrowth Q₁ S₁ n := by
  rw [maxLogGrowth_def]
  exact iSup_iInf_betPayoff_eq_maxEPower _ _ (measure_univ_le_one_of_mem_sampleNull hS₁ n)

/-- **The bipolar rate is the limit of the max–min values per observation** [EVR26]: the max–min
values of the games with `n` observations, divided by `n`, tend to `bipolarRate Q₁ S₁`. -/
theorem tendsto_iSup_iInf_betPayoff_sampleNull_div_bipolarRate (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (S₁ : Set (Measure 𝓧)) (hS₁ : ∀ P ∈ S₁, P Set.univ ≤ 1) :
    Tendsto (fun n : ℕ ↦ (⨆ (g : (Fin n → 𝓧) → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
      ⨅ μ ∈ sampleNull S₁ n, (betPayoff (Measure.pi fun _ : Fin n ↦ Q₁) μ g : EReal)) / n)
      atTop (𝓝 (bipolarRate Q₁ S₁)) :=
  (tendsto_maxLogGrowth_div_bipolarRate Q₁ hS₁).congr fun n ↦ by
    rw [iSup_iInf_betPayoff_sampleNull_eq_maxLogGrowth Q₁ S₁ hS₁ n]

/-- **The min–max value with `n` observations is `n * klInf Q₁ S₁`** [EVR26], for a probability
measure `Q₁`, a null `S₁` of finite measures and `n ≠ 0`: the case `T = sampleNull S₁ n`,
`Q = Q₁ ^ n` of `iInf_iSup_betPayoff_eq_klInf`. Divided by `n`, the min–max values are all
`klInf Q₁ S₁`. -/
theorem iInf_iSup_betPayoff_sampleNull_eq_mul_klInf (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (S₁ : Set (Measure 𝓧)) (hS₁ : ∀ P ∈ S₁, IsFiniteMeasure P) {n : ℕ} (hn : n ≠ 0) :
    ⨅ μ ∈ sampleNull S₁ n, ⨆ (g : (Fin n → 𝓧) → ℝ) (_ : Measurable g) (_ : ∃ C, ∀ x, |g x| ≤ C),
      (betPayoff (Measure.pi fun _ : Fin n ↦ Q₁) μ g : EReal) = n * klInf Q₁ S₁ := by
  rw [iInf_iSup_betPayoff_eq_klInf _ _ (forall_mem_sampleNull.2 fun P hP ↦
    have := hS₁ P hP; inferInstance),
    klInf_pi_sampleNull Q₁ hS₁ hn]

end ProbabilityTheory
