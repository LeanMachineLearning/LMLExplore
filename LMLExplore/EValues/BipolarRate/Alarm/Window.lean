/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.RenewalBet
public import LMLExplore.Probability.Process.Stopping
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Data.ENat.Basic
import LMLExplore.EValues.BipolarRate.StoppingTime
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat

/-!
# The bet that an alarm is raised within a window

Let `T` be a random time with values in `WithTop ℕ`, for instance the time of an alarm. For an
integer `n` and a real number `t`, `windowBet T n t = 1/2 + (1/2) e^t 𝟙{T ≤ n}` is the bet that `T`
is at most `n`, with half of the wealth kept in cash. It is an e-variable when `e^t P(T ≤ n) ≤ 1`
for every law `P` of the null, and if `t ≥ 0` and the mean of `T` under a law `Q` is at most `D`,
its expected logarithm under `Q` is at least `t (1 - D / (n + 1)) - log 2`, by Markov's inequality.

Let now `T` be a stopping time of i.i.d. observations, with mean at most `D` under the i.i.d. law of
`Q`. The bet is known at the time `min T n`. So if `e^t P^ℕ (T ≤ n) ≤ 1` for every `P` in a nonempty
set `S₁` of probability measures, the Wald inequality at the bipolar rate `d` of `Q` against `S₁`
gives `t (1 - D / (n + 1)) - log 2 ≤ D d` for `t ≥ 0`: an alarm that is rare under every law of the
null in one window of `n` observations, and quick on average under `Q`, needs a large rate. If
`T ≥ 1`, the bet can also be repeated: a round lasts until the alarm and at most `n` observations,
and the next round starts on fresh observations. This gives a bet on any fixed number `N` of
observations, with an expected logarithm of at least `(N + 1) r - (t + log 2)` under the i.i.d. law
of `Q` if `T ≥ 1`, `r D ≤ t (1 - D / (n + 1)) - log 2` and `r, t ≥ 0`.

These statements apply to the delay of an alarm after a given past. If `T` is a stopping time of the
observations and of auxiliary variables, the time `T - k` that it takes after given auxiliary
variables and `k` given observations is a stopping time of the fresh observations
(`MeasureTheory.isStoppingTime_appendSeq_sub`). In [EVR26, Note 61, Theorem 5], the past is that
of a detector with a large average run length, at a time from which false alarms are rare.

## Main definitions

* `ProbabilityTheory.windowBet T n t`: the bet `1/2 + (1/2) e^t 𝟙{T ≤ n}`.

## Main statements

* `ProbabilityTheory.isEVar_windowBet`,
  `ProbabilityTheory.mul_one_sub_div_sub_log_two_le_eintegral_log_windowBet`: the validity and the
  growth of the bet.
* `ProbabilityTheory.mul_measureReal_sub_log_two_le_lintegral_mul_bipolarRate`,
  `ProbabilityTheory.mul_one_sub_div_sub_log_two_le_mul_bipolarRate`: the information bound for one
  window, with the probability of an alarm under `Q` and with the mean of its time.
* `ProbabilityTheory.mul_one_sub_div_sub_log_two_le_mul_bipolarRate_of_appendSeq`: the same bound
  for the delay of an alarm after a given past.
* `MeasureTheory.IsStoppingTime.one_le_of_ofReal_exp_mul_measure_le_one`: an alarm of small
  probability in a window is at least `1`.
* `ProbabilityTheory.isEVar_renewalBet_windowBet`,
  `ProbabilityTheory.add_one_mul_sub_le_eintegral_log_renewalBet_windowBet`: the validity and the
  growth of the bet made of successive rounds.

## Implementation notes

The bet and the rounds are adapted from
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/Round.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where they are stated for the rounds after a
given past of a detector with auxiliary variables. The information bounds for one window, at the
bipolar rate, are not stated in Note 61: they follow from the bet of this note and from the Wald
inequality.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓢 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓢 : MeasurableSpace 𝓢}
  {m𝓧 : MeasurableSpace 𝓧} {n : ℕ} {t D : ℝ}

/-! ### The bet -/

/-- The bet that the random time `T` is at most `n`, with half of the wealth kept in cash:
`1/2 + (1/2) e^t 𝟙{T ≤ n}`. -/
noncomputable def windowBet (T : Ω → WithTop ℕ) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ≥0∞ :=
  2⁻¹ + 2⁻¹ * {ω | T ω ≤ n}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) ω

variable {T : Ω → WithTop ℕ}

lemma windowBet_def (T : Ω → WithTop ℕ) (n : ℕ) (t : ℝ) (ω : Ω) : windowBet T n t ω =
    2⁻¹ + 2⁻¹ * {ω | T ω ≤ n}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp t)) ω := (rfl)

/-- The bet that `T` is at most `n` pays at least `1/2`. -/
lemma inv_two_le_windowBet (T : Ω → WithTop ℕ) (n : ℕ) (t : ℝ) (ω : Ω) :
    2⁻¹ ≤ windowBet T n t ω := le_self_add

/-- For `t ≥ 0`, the bet that `T` is at most `n` pays at most `e^t`. -/
lemma windowBet_le (ht : 0 ≤ t) (T : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    windowBet T n t ω ≤ ENNReal.ofReal (Real.exp t) := by
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp t) := by simpa using ht
  calc windowBet T n t ω
  _ ≤ 2⁻¹ * ENNReal.ofReal (Real.exp t) + 2⁻¹ * ENNReal.ofReal (Real.exp t) := by
    rw [windowBet_def]
    gcongr
    · simpa using mul_le_mul_right h1 2⁻¹
    · exact Set.indicator_le_self' (fun _ _ ↦ zero_le) ω
  _ = ENNReal.ofReal (Real.exp t) := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

@[fun_prop]
lemma measurable_windowBet (hT : Measurable T) (n : ℕ) (t : ℝ) : Measurable (windowBet T n t) :=
  measurable_const.add ((measurable_const.indicator
    (measurableSet_le hT measurable_const)).const_mul _)

/-- The bet that a random time is at most `n` is jointly measurable in this time and in the outcome:
for a time `τ a` that is jointly measurable in a parameter `a` and in the outcome, and for an
outcome `x a` that is a measurable function of `a`. -/
lemma _root_.Measurable.windowBet {Θ : Type*} {mΘ : MeasurableSpace Θ} {τ : Θ → Ω → WithTop ℕ}
    {x : Θ → Ω} (hτ : Measurable (Function.uncurry τ)) (hx : Measurable x) (n : ℕ) (t : ℝ) :
    Measurable fun a ↦ ProbabilityTheory.windowBet (τ a) n t (x a) :=
  (measurable_windowBet hτ n t).comp (measurable_id.prodMk hx)

/-- For a stopping time `T` of a filtration, the bet that `T` is at most `n` is measurable for the
σ-algebra of the events known at the time `min T n`. -/
lemma measurable_windowBet_of_isStoppingTime {ℱ : Filtration ℕ mΩ} (hT : IsStoppingTime ℱ T)
    (n : ℕ) (t : ℝ) : Measurable[(hT.min_natCast n).measurableSpace] (windowBet T n t) := by
  have h : MeasurableSet[(hT.min_natCast n).measurableSpace] {ω | T ω ≤ n} := by
    simpa using hT.measurableSet_stopping_time_le (hT.min_natCast n)
  exact measurable_const.add ((measurable_const.indicator h).const_mul _)

/-- **Validity.** If `e^t P(T ≤ n) ≤ 1` for every member `P` of a set `S` of measures of mass at
most `1`, then the bet that `T` is at most `n` is an e-variable for `S`. -/
lemma isEVar_windowBet {S : Set (Measure Ω)} (hS : ∀ P ∈ S, P Set.univ ≤ 1) (hT : Measurable T)
    (hP : ∀ P ∈ S, ENNReal.ofReal (Real.exp t) * P {ω | T ω ≤ n} ≤ 1) :
    IsEVar (windowBet T n t) S :=
  isEVar_inv_two_add_inv_two_mul_indicator hS (measurableSet_le hT measurable_const) hP

/-- The expected logarithm under a probability measure `Q` of the bet that `T` is at most `n` is at
least `t Q(T ≤ n) - log 2`. -/
lemma mul_measureReal_sub_log_two_le_eintegral_log_windowBet (Q : Measure Ω)
    [IsProbabilityMeasure Q] (hT : Measurable T) (n : ℕ) (t : ℝ) :
    ((t * Q.real {ω | T ω ≤ n} - Real.log 2 : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (windowBet T n t ω) ∂Q :=
  sub_log_two_le_eintegral_log_inv_two_add_inv_two_mul_indicator Q
    (measurableSet_le hT measurable_const) t

/-- **Growth.** If `t ≥ 0` and the mean of `T` under a probability measure `Q` is at most `D ≥ 0`,
the expected logarithm under `Q` of the bet that `T` is at most `n` is at least
`t (1 - D / (n + 1)) - log 2`. -/
theorem mul_one_sub_div_sub_log_two_le_eintegral_log_windowBet (Q : Measure Ω)
    [IsProbabilityMeasure Q] (hT : Measurable T) (ht : 0 ≤ t) (hD₀ : 0 ≤ D)
    (hD : ∫⁻ ω, ENat.toENNReal (T ω) ∂Q ≤ ENNReal.ofReal D) (n : ℕ) :
    ((t * (1 - D / (n + 1)) - Real.log 2 : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (windowBet T n t ω) ∂Q := by
  refine le_trans (EReal.coe_le_coe_iff.2 ?_)
    (mul_measureReal_sub_log_two_le_eintegral_log_windowBet Q hT n t)
  gcongr
  exact one_sub_div_le_measureReal_le hT.aemeasurable hD₀ hD n

/-! ### Alarms on i.i.d. observations -/

section Alarm

variable {T : (ℕ → 𝓧) → WithTop ℕ} {S₁ : Set (Measure 𝓧)}

/-- For a stopping time `T`, the bet that `T` is at most `n` is known at the time `min T n`. -/
lemma dependsOnBefore_windowBet (hT : IsStoppingTime Filtration.piLT T) (n : ℕ) (t : ℝ) :
    DependsOnBefore (fun ω ↦ ENat.toNat (min (T ω) n : WithTop ℕ)) (windowBet T n t) :=
  dependsOnBefore_iff.2 fun _ _ _ h hu ↦
    (measurable_windowBet_of_isStoppingTime hT n t).eq_of_forall_lt_of_isStoppingTime
      (hT.min_natCast n) (ENat.natCast_toNat_min _ n).symm fun i hi ↦ h i (hi.trans_le hu)

/-- **The information bound for one window.** Let `T` be a stopping time with
`e^t P^ℕ (T ≤ n) ≤ 1` for every `P` in a nonempty set `S₁` of probability measures. For every
probability measure `Q`, `t Q^ℕ (T ≤ n) - log 2 ≤ 𝔼 (min T n) d`, where the mean is under the i.i.d.
law of `Q` and `d` is the bipolar rate of `Q` against `S₁`. -/
theorem mul_measureReal_sub_log_two_le_lintegral_mul_bipolarRate (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ne : S₁.Nonempty)
    (hT : IsStoppingTime Filtration.piLT T)
    (hP : ∀ P ∈ S₁, ENNReal.ofReal (Real.exp t) *
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ 1) :
    ((t * (Measure.infinitePi (fun _ : ℕ ↦ Q)).real {ω | T ω ≤ n} - Real.log 2 : ℝ) : EReal) ≤
      ((∫⁻ ω, ENat.toENNReal (min (T ω) n) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) *
        bipolarRate Q S₁ := by
  refine (mul_measureReal_sub_log_two_le_eintegral_log_windowBet _ hT.measurable' n t).trans
    (eintegral_log_le_lintegral_mul_bipolarRate Q hS₁ hS₁ne (hT.min_natCast n)
      (measurable_windowBet_of_isStoppingTime hT n t) (fun P hPS ↦ ?_)
      (ae_of_all _ fun ω ↦ ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right _ _)))
  exact (setLIntegral_le_lintegral _ _).trans <|
    (isEVar_windowBet (measure_univ_le_one_of_mem_iidNull S₁) hT.measurable'
      (forall_mem_iidNull.2 hP)).lintegral_le_one (infinitePi_mem_iidNull hPS)

/-- **The information bound for one window, with the mean of the alarm time.** Let `T` be a stopping
time with `e^t P^ℕ (T ≤ n) ≤ 1` for every `P` in a nonempty set `S₁` of probability measures, with
`t ≥ 0`, and with mean at most `D ≥ 0` under the i.i.d. law of a probability measure `Q`. Then
`t (1 - D / (n + 1)) - log 2 ≤ D d`, where `d` is the bipolar rate of `Q` against `S₁`. -/
theorem mul_one_sub_div_sub_log_two_le_mul_bipolarRate (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ne : S₁.Nonempty)
    (hT : IsStoppingTime Filtration.piLT T) (ht : 0 ≤ t)
    (hP : ∀ P ∈ S₁, ENNReal.ofReal (Real.exp t) *
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ 1) (hD₀ : 0 ≤ D)
    (hD : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ ENNReal.ofReal D) :
    ((t * (1 - D / (n + 1)) - Real.log 2 : ℝ) : EReal) ≤ (D : EReal) * bipolarRate Q S₁ := by
  have hd : 0 ≤ bipolarRate Q S₁ := bipolarRate_nonneg _ fun P hP ↦ (hS₁ P hP).measure_univ.le
  calc ((t * (1 - D / (n + 1)) - Real.log 2 : ℝ) : EReal)
  _ ≤ ((t * (Measure.infinitePi (fun _ : ℕ ↦ Q)).real {ω | T ω ≤ n} - Real.log 2 : ℝ) : EReal) := by
    refine EReal.coe_le_coe_iff.2 ?_
    gcongr
    exact one_sub_div_le_measureReal_le hT.measurable'.aemeasurable hD₀ hD n
  _ ≤ ((∫⁻ ω, ENat.toENNReal (min (T ω) n) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) *
        bipolarRate Q S₁ :=
    mul_measureReal_sub_log_two_le_lintegral_mul_bipolarRate Q hS₁ hS₁ne hT hP
  _ ≤ ((ENNReal.ofReal D : ℝ≥0∞) : EReal) * bipolarRate Q S₁ := by
    gcongr
    exact (lintegral_mono fun ω ↦ ENat.toENNReal_mono (min_le_left _ _)).trans hD
  _ = (D : EReal) * bipolarRate Q S₁ := by rw [EReal.coe_ennreal_ofReal, max_eq_left hD₀]

/-- **The information bound for the delay of an alarm.** Let `T` be a stopping time of the
observations and of auxiliary variables revealed along the filtration `𝓖`. After the auxiliary
variables `u` and the first `k` observations `x`, suppose that `e^t P^ℕ (T ≤ k + n) ≤ 1` for the
i.i.d. fresh observations of every law `P` in a nonempty set `S₁` of probability measures, with
`t ≥ 0`, and that the mean of `(T - k)⁺` is at most `D ≥ 0` for fresh observations of law `Q`. Then
`t (1 - D / (n + 1)) - log 2 ≤ D d`, where `d` is the bipolar rate of `Q` against `S₁`. -/
theorem mul_one_sub_div_sub_log_two_le_mul_bipolarRate_of_appendSeq (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ne : S₁.Nonempty)
    {𝓖 : Filtration ℕ m𝓢} {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) (u : 𝓢) {k : ℕ} (x : Fin k → 𝓧) (ht : 0 ≤ t)
    (hP : ∀ P ∈ S₁, ENNReal.ofReal (Real.exp t) * Measure.infinitePi (fun _ : ℕ ↦ P)
      {y | T (u, appendSeq x y) ≤ ((k + n : ℕ) : WithTop ℕ)} ≤ 1) (hD₀ : 0 ≤ D)
    (hD : ∫⁻ y, (ENat.toENNReal (T (u, appendSeq x y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      ENNReal.ofReal D) :
    ((t * (1 - D / (n + 1)) - Real.log 2 : ℝ) : EReal) ≤ (D : EReal) * bipolarRate Q S₁ :=
  mul_one_sub_div_sub_log_two_le_mul_bipolarRate Q hS₁ hS₁ne (isStoppingTime_appendSeq_sub hT u x)
    ht (by simpa only [tsub_le_iff_left, Nat.cast_add] using hP) hD₀
    (by simpa only [ENat.toENNReal_withTop_sub, ENat.toENNReal_withTop_natCast] using hD)

/-! ### The bet made of successive rounds of an alarm -/

/-- **Rounds of an alarm, validity** [EVR26, Note 61]. A round lasts until the alarm `T ≥ 1` and at
most `n ≥ 1` observations, and its payoff is the bet that `T` is at most `n`. If
`e^t P^ℕ (T ≤ n) ≤ 1` for every `P` in a set `S₁` of measures, the bet on `N` observations made of
successive rounds is an e-variable for the i.i.d. null of `S₁`. -/
theorem isEVar_renewalBet_windowBet (hT : IsStoppingTime Filtration.piLT T)
    (hT1 : ∀ ω, 1 ≤ T ω) (hn : 1 ≤ n)
    (hP : ∀ P ∈ S₁, ENNReal.ofReal (Real.exp t) *
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ 1) (N : ℕ) :
    IsEVar (renewalBet (fun ω ↦ ENat.toNat (min (T ω) n : WithTop ℕ)) (windowBet T n t) 2⁻¹ N)
      (iidNull S₁) := by
  obtain ⟨hσm, hσ⟩ := measurable_toNat_min_and_dependsOnBefore hT n
  exact isEVar_renewalBet hσ (dependsOnBefore_windowBet hT n t) hσm
    (fun ω ↦ ENat.one_le_toNat_min (hT1 ω) hn) (inv_two_le_windowBet T n t)
    (isEVar_windowBet (measure_univ_le_one_of_mem_iidNull S₁) hT.measurable'
      (forall_mem_iidNull.2 hP)) N

/-- **An alarm that is rare in a window is at least `1`.** Let `T` be a stopping time of a
filtration that knows nothing at time `0`, such as `Filtration.piLT`. If `e^t μ(T ≤ n) ≤ 1` for a
number `t > 0` and a probability measure `μ`, then `T` is at least `1` everywhere. -/
lemma _root_.MeasureTheory.IsStoppingTime.one_le_of_ofReal_exp_mul_measure_le_one
    {ℱ : Filtration ℕ mΩ} (h₀ : ℱ 0 = ⊥) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) (ht : 0 < t)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : ENNReal.ofReal (Real.exp t) * μ {ω | T ω ≤ n} ≤ 1) (ω : Ω) : 1 ≤ T ω := by
  have h0 : {ω | T ω ≤ (0 : ℕ)} ⊆ {ω | T ω ≤ n} := fun ω hω ↦
    (Set.mem_ofPred_eq.mp hω).trans (Nat.cast_le.2 n.zero_le)
  refine hT.one_le_of_measure_le_zero_lt h₀ (μ := μ) ?_ ω
  rw [measure_univ]
  refine (measure_mono h0).trans_lt (lt_of_not_ge fun h1 ↦ ?_)
  exact ((le_mul_of_one_le_right' h1).trans h).not_gt (by simpa using ht)

/-- If `r D ≤ t (1 - D / (n + 1)) - log 2` for real numbers `D ≥ 1` and `r, t ≥ 0`, then `n ≥ 1`:
the window of the bets below is not empty. -/
lemma one_le_of_mul_le_mul_one_sub_div_sub_log_two {r : ℝ} (hr₀ : 0 ≤ r) (ht : 0 ≤ t) (hD1 : 1 ≤ D)
    (hr : r * D ≤ t * (1 - D / (n + 1)) - Real.log 2) : 1 ≤ n := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_
  simp only [h0, Nat.cast_zero, zero_add, div_one] at hr
  nlinarith [Real.log_pos one_lt_two, mul_nonneg hr₀ (zero_le_one.trans hD1),
    mul_nonneg ht (sub_nonneg.2 hD1)]

/-- **Rounds of an alarm, growth** [EVR26, Note 61]. A round lasts until the alarm `T ≥ 1` and at
most `n` observations, and its payoff is the bet that `T` is at most `n`. If the mean of `T`
under the i.i.d. law of a probability measure `Q` is at most `D`, and
`r D ≤ t (1 - D / (n + 1)) - log 2` with `r ≥ 0` and `t ≥ 0`, the expected logarithm under this law
of the bet on `N` observations made of successive rounds is at least
`(N + 1) r - (t + log 2)`. -/
theorem add_one_mul_sub_le_eintegral_log_renewalBet_windowBet (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] (hT : IsStoppingTime Filtration.piLT T) (hT1 : ∀ ω, 1 ≤ T ω)
    (ht : 0 ≤ t) (hD : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      ENNReal.ofReal D)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r * D ≤ t * (1 - D / (n + 1)) - Real.log 2) (N : ℕ) :
    (((N + 1) * r - (t + Real.log 2) : ℝ) : EReal) ≤
      ∫ᵉ ω, ENNReal.log (renewalBet (fun ω ↦ ENat.toNat (min (T ω) n : WithTop ℕ))
        (windowBet T n t) 2⁻¹ N ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
  have hD1 : 1 ≤ D :=
    ENNReal.one_le_ofReal.1 ((one_le_lintegral_toENNReal (ae_of_all _ hT1)).trans hD)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD1
  have hn : 1 ≤ n := one_le_of_mul_le_mul_one_sub_div_sub_log_two hr₀ ht hD1 hr
  obtain ⟨hσm, hσ⟩ := measurable_toNat_min_and_dependsOnBefore hT n
  have h := add_one_mul_sub_le_eintegral_log_renewalBet_of_ae_le hσ hσm
    (measurable_windowBet hT.measurable' n t) (fun ω ↦ ENat.one_le_toNat_min (hT1 ω) hn)
    (by simp) (inv_two_le_windowBet T n t) Q (EReal.coe_nonneg.2 hr₀) ?_
    (ae_of_all _ (windowBet_le ht T n)) N
  · have h2 : ENNReal.log (ENNReal.ofReal (Real.exp t) / 2⁻¹) = ((t + Real.log 2 : ℝ) : EReal) := by
      simp [ENNReal.log_ofReal_exp_div]
    have h3 : 0 ≤ t + Real.log 2 := by positivity
    refine le_of_eq_of_le ?_ h
    rw [h2, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      EReal.coe_ennreal_ofReal, max_eq_left h3]
    norm_cast
  · calc ((∫⁻ ω, (ENat.toNat (min (T ω) n : WithTop ℕ) : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) * r
    _ ≤ ((ENNReal.ofReal D : ℝ≥0∞) : EReal) * r := by
      refine mul_le_mul_of_nonneg_right ?_ (EReal.coe_nonneg.2 hr₀)
      exact EReal.coe_ennreal_le_coe_ennreal_iff.2 <|
        (lintegral_mono fun ω ↦ ENat.natCast_toNat_min_le_toENNReal (T ω) n).trans hD
    _ = ((r * D : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hD₀, mul_comm, EReal.coe_mul]
    _ ≤ ((t * (1 - D / (n + 1)) - Real.log 2 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hr
    _ ≤ _ := mul_one_sub_div_sub_log_two_le_eintegral_log_windowBet _ hT.measurable' ht hD₀ hD n

end Alarm

end ProbabilityTheory
