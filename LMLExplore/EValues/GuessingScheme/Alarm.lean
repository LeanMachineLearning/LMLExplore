/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.GuessingScheme.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.EValues.BipolarRate.Alarm.Window
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.HasLaw
import LMLExplore.Probability.Process.StoppedValue
import LMLExplore.Probability.Process.Stopping
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# Guessing schemes from alarms

A guessing scheme for a law `Q` against a set `S₁` of laws of one observation
(`ProbabilityTheory.IsGuessingScheme`) reads a seed and some observations, and then chooses a bet on
the next ones. This file makes guessing schemes from alarms that are rare under the null and quick
under `Q`, and bounds the best rate `ProbabilityTheory.guessRate Q S₁` of a guessing scheme from
below [EVR26, Note 61].

Let the guess choose a stopping time `τ` of the next observations, and let `p` be the probability
that `τ ≤ n` under the i.i.d. law of `P ∈ S₁`. If `e^t p ≤ 1`, the bet that `τ` is at most `n`
(`ProbabilityTheory.windowBet`) is valid for `P`, and if `τ` has mean at most `D` under the i.i.d.
law of `Q`, its expected logarithm is at least `t (1 - D / (n + 1)) - log 2`. Played in successive
rounds (`ProbabilityTheory.renewalBet`), it is a bet on any number `N` of observations, whose
expected logarithm per observation is almost `(t (1 - D / (n + 1)) - log 2) / D` for a large `N`. So
if the two conditions hold with a probability bounded from below, uniformly over `P ∈ S₁`, then
`t (1 - D / (n + 1)) - log 2 ≤ D * guessRate Q S₁`.

This applies to a detector `T`, an alarm that reads the observations and auxiliary variables: the
stopping time is the time `T - k` that `T` takes after a past of `k` observations. The number `k`
can depend on the law `P ∈ S₁`, if it is bounded: the seed of the scheme also guesses this number.

## Main statements

* `ProbabilityTheory.exists_isGuessingScheme_of_isStoppingTime`: the guessing scheme with bets on
  `N` observations.
* `ProbabilityTheory.mul_one_sub_div_sub_log_two_le_mul_guessRate`: the bound on
  `guessRate Q S₁`, for a stopping time chosen after the guess.
* `ProbabilityTheory.mul_one_sub_div_sub_log_two_le_mul_guessRate_of_appendSeq`: the bound on
  `guessRate Q S₁`, for a detector.

## Implementation notes

The statements and the proofs are adapted from
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/Scheme.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the alarm is a detector, the numbers of
observations before the guess are the multiples `j n` with `j < K`, the auxiliary variables are in a
standard Borel space, and the conditions on a past are a predicate. Here the general statement is
for a stopping time chosen after a guess, and the conditions are written in the statements. Their
probability is that of a set of guesses, that is of pairs of a seed and of a finite number of
observations.

For a detector, there is no condition that the alarm is not raised before the guess. For `t > 0` it
follows from the bound on the probability of a false alarm
(`MeasureTheory.IsStoppingTime.one_le_of_mul_measure_le_one`), and for `t = 0` the bound on
`guessRate Q S₁` holds since it is nonnegative.

A guess that satisfies the conditions for no law of `S₁` can choose any alarm, with an infinite mean
under `Q` for instance. All the bets of a guessing scheme must have a large expected logarithm under
`Q`, so the proof replaces such an alarm by the constant time `1`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {π : Measure 𝓢}
  {Q : Measure 𝓧} {S₁ : Set (Measure 𝓧)} {k n : ℕ} {t D r : ℝ} {c : ℝ≥0∞}

/-! ### An alarm chosen after a guess -/

section Guess

variable {τ : 𝓢 × (Fin k → 𝓧) → (ℕ → 𝓧) → WithTop ℕ}

/-- The case of `ProbabilityTheory.exists_isGuessingScheme_of_isStoppingTime` in which every guess
chooses a stopping time that is at least `1` and has mean at most `D` under the i.i.d. law of `Q`,
and `n ≥ 1`. The bet on `N` observations is made of successive rounds, each of which lasts until the
alarm and at most `n` observations. -/
private lemma isGuessingScheme_renewalBet_windowBet [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hτm : Measurable (Function.uncurry τ))
    (hτ : ∀ h, IsStoppingTime Filtration.piLT (τ h)) (hτ1 : ∀ h y, 1 ≤ τ h y) (hn : 1 ≤ n)
    (ht : 0 ≤ t) (hD : ∀ h, ∫⁻ y, ENat.toENNReal (τ h y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
      ENNReal.ofReal D)
    (hr₀ : 0 ≤ r) (hr : r * D ≤ t * (1 - D / (n + 1)) - Real.log 2) (hc : c ≠ 0)
    (hP : ∀ P ∈ S₁, c ≤ (π.prod (Measure.pi fun _ : Fin k ↦ P)) {h | ENNReal.ofReal (Real.exp t) *
      Measure.infinitePi (fun _ : ℕ ↦ P) {y | τ h y ≤ n} ≤ 1})
    {N : ℕ} (hN : N ≠ 0) (x₀ : 𝓧) :
    IsGuessingScheme π Q S₁ k N c (((N + 1) * r - (t + Real.log 2)) / N) fun h x ↦
      renewalBet (fun y ↦ ENat.toNat (min (τ h y) n : WithTop ℕ)) (windowBet (τ h) n t) 2⁻¹ N
        (padSeq x₀ x) := by
  set F : 𝓢 × (Fin k → 𝓧) → (ℕ → 𝓧) → ℝ≥0∞ := fun h ↦
    renewalBet (fun y ↦ ENat.toNat (min (τ h y) n : WithTop ℕ)) (windowBet (τ h) n t) 2⁻¹ N
  -- the bets are jointly measurable
  have hEm : Measurable (Function.uncurry fun h (x : Fin N → 𝓧) ↦ F h (padSeq x₀ x)) := by
    have hτm' : Measurable (Function.uncurry fun p : (𝓢 × (Fin k → 𝓧)) × (Fin N → 𝓧) ↦ τ p.1) :=
      hτm.comp (measurable_fst.prodMap measurable_id)
    have hσ : Measurable (Function.uncurry fun (p : (𝓢 × (Fin k → 𝓧)) × (Fin N → 𝓧)) y ↦
        ENat.toNat (min (τ p.1 y) n : WithTop ℕ)) :=
      (Measurable.of_discrete (f := fun s : WithTop ℕ ↦ ENat.toNat (min s n : WithTop ℕ))).comp hτm'
    have hV : Measurable (Function.uncurry fun p : (𝓢 × (Fin k → 𝓧)) × (Fin N → 𝓧) ↦
        windowBet (τ p.1) n t) :=
      Measurable.windowBet (τ := fun q : ((𝓢 × (Fin k → 𝓧)) × (Fin N → 𝓧)) × (ℕ → 𝓧) ↦ τ q.1.1)
        (hτm'.comp (measurable_fst.prodMap measurable_id)) measurable_snd n t
    exact hσ.renewalBet hV (by fun_prop) N
  -- a bet is a function of the `N` observations
  have hF (h) (y : ℕ → 𝓧) : F h (padSeq x₀ (initSeg N y)) = F h y := by
    obtain ⟨-, hσ⟩ := measurable_toNat_min_and_dependsOnBefore (hτ h) n
    refine dependsOn_renewalBet hσ (dependsOnBefore_windowBet (hτ h) n t)
      (fun y ↦ ENat.one_le_toNat_min (hτ1 h y) hn) N fun i hi ↦ ?_
    rw [padSeq_of_lt x₀ _ (mem_Iio.1 hi), initSeg_apply]
  refine ⟨hN, hc, hEm, ⟨2⁻¹ ^ (N + 1), ENNReal.ofReal (Real.exp t) ^ N * 2⁻¹, by simp,
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (by simp), fun h x ↦
      ⟨pow_le_renewalBet (by simp) (inv_two_le_windowBet _ n t) N _,
        renewalBet_le_pow_mul (by simpa using ht) (windowBet_le ht _ n) N _⟩⟩, fun h ↦ ?_,
    fun P hPS ↦ ?_⟩
  · -- the rate
    rw [mul_div_cancel₀ _ (by exact_mod_cast hN),
      ← (measurePreserving_initSeg (fun _ ↦ Q) N).hasLaw.eintegral_comp
        (hEm.of_uncurry_left (x := h)).ennreal_log.aemeasurable]
    simp only [hF]
    exact add_one_mul_sub_le_eintegral_log_renewalBet_windowBet Q (hτ h) (hτ1 h) ht (hD h) hr₀ hr N
  · -- the confidence
    have := hS₁ P hPS
    refine (hP P hPS).trans (measure_mono fun h hh ↦ ?_)
    rw [mem_ofPred_eq, ← (measurePreserving_initSeg (fun _ ↦ P) N).lintegral_comp
      (hEm.of_uncurry_left (x := h))]
    simp only [hF]
    exact (isEVar_renewalBet_windowBet (S₁ := {P}) (hτ h) (hτ1 h) hn (by simpa using hh)
      N).lintegral_le_one (infinitePi_mem_iidNull rfl)

/-- **A guessing scheme from an alarm chosen after a guess** [EVR26, Note 61, Step 4 of the proof of
Theorem 5]. A guess `h` is made of a seed of law `π` and of `k` observations, and it chooses a
stopping time `τ h` of the next observations, jointly measurable in the guess and in these
observations. Suppose that `Q` and the laws `P ∈ S₁` are probability measures and that, for a number
`c > 0` and for every `P ∈ S₁`, the guess `h` satisfies the two following conditions with
probability at least `c` under `π ⊗ P ^ k`:
* `τ h` has mean at most `D` under the i.i.d. law of `Q`;
* `e^t p ≤ 1`, where `p` is the probability of `τ h ≤ n` under the i.i.d. law of `P`.

Then for `D, t, r ≥ 0` with `r D ≤ t (1 - D / (n + 1)) - log 2` and for every `N ≥ 1`, there is a
guessing scheme for `Q` against `S₁` with the same guesses, bets on `N` observations, confidence `c`
and rate `((N + 1) r - (t + log 2)) / N`. -/
theorem exists_isGuessingScheme_of_isStoppingTime [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hτm : Measurable (Function.uncurry τ))
    (hτ : ∀ h, IsStoppingTime Filtration.piLT (τ h)) (ht : 0 ≤ t) (hD₀ : 0 ≤ D) (hr₀ : 0 ≤ r)
    (hr : r * D ≤ t * (1 - D / (n + 1)) - Real.log 2) (hc : c ≠ 0)
    (hP : ∀ P ∈ S₁, c ≤ (π.prod (Measure.pi fun _ : Fin k ↦ P)) {h |
      ∫⁻ y, ENat.toENNReal (τ h y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ ENNReal.ofReal D ∧
      ENNReal.ofReal (Real.exp t) * Measure.infinitePi (fun _ : ℕ ↦ P) {y | τ h y ≤ n} ≤ 1})
    {N : ℕ} (hN : N ≠ 0) :
    ∃ E, IsGuessingScheme π Q S₁ k N c (((N + 1) * r - (t + Real.log 2)) / N) E := by
  classical
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · -- against the empty null, a constant bet has every rate
    exact ⟨_, isGuessingScheme_ofReal_exp hN hc (r := ((N + 1) * r - (t + Real.log 2)) / N)
      (v := fun _ _ ↦ N * (((N + 1) * r - (t + Real.log 2)) / N)) measurable_const
      (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ by simp) fun _ h ↦ absurd h (notMem_empty _)⟩
  have ht0 : 0 < t := by
    refine ht.lt_of_ne fun h ↦ ?_
    rw [← h, zero_mul, zero_sub] at hr
    linarith [mul_nonneg hr₀ hD₀, Real.log_pos one_lt_two]
  -- an alarm that is rare under a law of the null is at least `1`, so `1 ≤ D`
  have h1 {P : Measure 𝓧} (hPS : P ∈ S₁) {h : 𝓢 × (Fin k → 𝓧)} (hh : ENNReal.ofReal (Real.exp t) *
      Measure.infinitePi (fun _ : ℕ ↦ P) {y | τ h y ≤ n} ≤ 1) : ∀ y, 1 ≤ τ h y :=
    have := hS₁ P hPS
    (hτ h).one_le_of_mul_measure_le_one Filtration.piLT_zero (by simpa using ht0) hh
  obtain ⟨h₀, hh₀D, hh₀⟩ := nonempty_of_measure_ne_zero
    ((pos_iff_ne_zero.2 hc).trans_le (hP P₀ hP₀)).ne'
  have hD1 : 1 ≤ D := ENNReal.one_le_ofReal.1
    ((one_le_lintegral_toENNReal (ae_of_all _ (h1 hP₀ hh₀))).trans hh₀D)
  -- after a guess with another alarm or with a large mean, the alarm is replaced by the time `1`
  obtain ⟨x₀⟩ : Nonempty 𝓧 := Q.nonempty_of_neZero
  set G : Set (𝓢 × (Fin k → 𝓧)) := {h | 1 ≤ τ h (fun _ ↦ x₀) ∧
    ∫⁻ y, ENat.toENNReal (τ h y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ ENNReal.ofReal D}
  have hG : MeasurableSet G := by
    refine (measurableSet_le measurable_const (hτm.comp measurable_prodMk_right)).inter
      (measurableSet_le (Measurable.lintegral_prod_right ?_) measurable_const)
    exact Measurable.of_discrete.comp hτm
  refine ⟨_, isGuessingScheme_renewalBet_windowBet hS₁ (τ := fun h ↦ if h ∈ G then τ h else 1)
    ?_ (fun h ↦ ?_) (fun h ↦ ?_) (one_le_of_mul_le_mul_one_sub_div_sub_log_two hr₀ ht hD1 hr) ht
    (fun h ↦ ?_) hr₀ hr hc (fun P hPS ↦ (hP P hPS).trans (measure_mono fun h hh ↦ ?_)) hN x₀⟩
  · have h2 : (Function.uncurry fun h ↦ if h ∈ G then τ h else 1) =
        fun q ↦ if q.1 ∈ G then Function.uncurry τ q else 1 := by
      ext q
      by_cases hq : q.1 ∈ G <;> simp [Function.uncurry_def, hq]
    rw [h2]
    exact Measurable.ite (measurable_fst hG) hτm measurable_const
  · split_ifs
    exacts [hτ h, isStoppingTime_const _ 1]
  · split_ifs with h2
    · exact ((hτ h).eq_zero_or_one_le Filtration.piLT_zero).resolve_left fun h3 ↦ by
        simpa [h3] using h2.1
    · simp
  · split_ifs with h2
    · exact h2.2
    · simpa using hD1
  · have h2 : h ∈ G := ⟨h1 hPS hh.2 _, hh.1⟩
    simpa only [mem_ofPred_eq, ite_eq_left h2] using hh.2

/-- **An alarm chosen after a guess bounds the rate of the guessing schemes from below.** A guess
`h` is made of a seed of law `π` and of `k` observations, and it chooses a stopping time `τ h` of
the next observations, jointly measurable in the guess and in these observations. Suppose that `π`,
`Q` and the laws `P ∈ S₁` are probability measures and that, for a number `c > 0` and for every
`P ∈ S₁`, the guess `h` satisfies the two following conditions with probability at least `c` under
`π ⊗ P ^ k`:
* `τ h` has mean at most `D` under the i.i.d. law of `Q`;
* `e^t p ≤ 1`, where `p` is the probability of `τ h ≤ n` under the i.i.d. law of `P`.

Then `t (1 - D / (n + 1)) - log 2 ≤ D * guessRate Q S₁`, for `D > 0` and `t ≥ 0`. The bound
does not depend on `c`. -/
theorem mul_one_sub_div_sub_log_two_le_mul_guessRate [IsProbabilityMeasure π]
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hτm : Measurable (Function.uncurry τ)) (hτ : ∀ h, IsStoppingTime Filtration.piLT (τ h))
    (ht : 0 ≤ t) (hD₀ : 0 < D) (hc : c ≠ 0)
    (hP : ∀ P ∈ S₁, c ≤ (π.prod (Measure.pi fun _ : Fin k ↦ P)) {h |
      ∫⁻ y, ENat.toENNReal (τ h y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ ENNReal.ofReal D ∧
      ENNReal.ofReal (Real.exp t) * Measure.infinitePi (fun _ : ℕ ↦ P) {y | τ h y ≤ n} ≤ 1}) :
    ((t * (1 - D / (n + 1)) - Real.log 2 : ℝ) : EReal) ≤ (D : EReal) * guessRate Q S₁ := by
  set a := t * (1 - D / (n + 1)) - Real.log 2
  have hD : (0 : EReal) ≤ D := EReal.coe_nonneg.2 hD₀.le
  rcases le_total a 0 with ha | ha
  · exact (EReal.coe_nonpos.2 ha).trans (mul_nonneg hD (guessRate_nonneg Q S₁))
  -- the schemes with bets on `N` observations have rates that tend to `a / D`
  have hlim : Tendsto (fun N : ℕ ↦ (((N + 1) * (a / D) - (t + Real.log 2)) / N : ℝ)) atTop
      (𝓝 (a / D)) := by
    have h := (tendsto_const_nhds (x := a / D)).add
      (tendsto_const_div_atTop_nhds_zero_nat (a / D - (t + Real.log 2)))
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    field_simp
    ring
  have hle : ((a / D : ℝ) : EReal) ≤ guessRate Q S₁ := by
    refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp hlim) ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    obtain ⟨E, hE⟩ := exists_isGuessingScheme_of_isStoppingTime hS₁ hτm hτ ht hD₀.le
      (div_nonneg ha hD₀.le) (div_mul_cancel₀ a hD₀.ne').le hc hP hN
    exact hE.le_guessRate fun P hPS ↦ have := hS₁ P hPS; inferInstance
  calc (a : EReal)
  _ = (D : EReal) * ((a / D : ℝ) : EReal) := by
    rw [← EReal.coe_mul, mul_div_cancel₀ a hD₀.ne']
  _ ≤ (D : EReal) * guessRate Q S₁ := mul_le_mul_of_nonneg_left hle hD

end Guess

/-! ### An alarm on the observations and on auxiliary variables -/

/-- Let `u` have law `π`, let `i` be uniform in `{0, …, K}` and let `x` be `K` observations of law
`P`, all independent. For `j ≤ K`, the probability that `i = j` and that `u` and the first `j`
observations are in `B` is `1 / (K + 1)` times the probability that `u` and `j` observations are in
`B`. -/
private lemma prod_uniformOn_prod_pi_setOf_eq_and_mem [SFinite π] (P : Measure 𝓧)
    [IsProbabilityMeasure P] {K : ℕ} (j : Fin (K + 1)) {B : Set (𝓢 × (Fin j → 𝓧))}
    (hB : MeasurableSet B) :
    ((π.prod (uniformOn univ)).prod (Measure.pi fun _ : Fin K ↦ P))
        {h | h.1.2 = j ∧ (h.1.1, fun i ↦ h.2 (Fin.castLE j.is_le i)) ∈ B} =
      ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * π.prod (Measure.pi fun _ : Fin j ↦ P) B := by
  have h := ((MeasurePreserving.id (uniformOn (univ : Set (Fin (K + 1))))).prod
    ((MeasurePreserving.id π).prod (⟨by fun_prop, Measure.pi_map_comp_of_injective (fun _ ↦ P)
      (Fin.castLE_injective j.is_le)⟩ : MeasurePreserving
        (fun (x : Fin K → 𝓧) i ↦ x (Fin.castLE j.is_le i)) (Measure.pi fun _ ↦ P) _))).comp
    ((measurePreserving_prodAssoc _ π _).comp (Measure.measurePreserving_swap.prod (.id _)))
  have h1 : {h : (𝓢 × Fin (K + 1)) × (Fin K → 𝓧) | h.1.2 = j ∧
      (h.1.1, fun i ↦ h.2 (Fin.castLE j.is_le i)) ∈ B} =
        (fun h ↦ (h.1.2, (h.1.1, fun i ↦ h.2 (Fin.castLE j.is_le i)))) ⁻¹' ({j} ×ˢ B) := by
    ext
    simp
  rw [h1]
  refine (h.measure_preimage ((measurableSet_singleton j).prod hB).nullMeasurableSet).trans ?_
  rw [Measure.prod_prod]
  simp [uniformOn_univ]

/-- **From a detector to a guessing scheme** [EVR26, Note 61, Step 4 of the proof of Theorem 5]. Let
`T` be an alarm that reads the observations and auxiliary variables of law `π`: a stopping time of
`𝓖.prod Filtration.piLT`, for a filtration `𝓖` of the auxiliary variables. Suppose that `π`, `Q` and
the laws `P ∈ S₁` are probability measures and that, for numbers `c > 0` and `K`, every `P ∈ S₁` has
a time `k ≤ K` such that the auxiliary variables and the first `k` observations satisfy the two
following conditions with probability at least `c` under `π ⊗ P ^ k`:
* if the next observations are i.i.d. of law `Q`, the mean of the delay `(T - k)⁺` is at most `D`;
* `e^t p ≤ 1`, where `p` is the probability of `T ≤ k + n` if the next observations are i.i.d. of
  law `P`.

Then `t (1 - D / (n + 1)) - log 2 ≤ D * guessRate Q S₁`, for `D > 0` and `t ≥ 0`. The bound
does not depend on `c` nor on `K`. -/
theorem mul_one_sub_div_sub_log_two_le_mul_guessRate_of_appendSeq [IsProbabilityMeasure π]
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {𝓖 : Filtration ℕ m𝓢}
    {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) (ht : 0 ≤ t)
    (hD₀ : 0 < D) (hc : c ≠ 0) {K : ℕ}
    (hP : ∀ P ∈ S₁, ∃ k ≤ K, c ≤ (π.prod (Measure.pi fun _ : Fin k ↦ P)) {h |
      ∫⁻ y, (ENat.toENNReal (T (h.1, appendSeq h.2 y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
        ENNReal.ofReal D ∧
      ENNReal.ofReal (Real.exp t) * Measure.infinitePi (fun _ : ℕ ↦ P)
        {y | T (h.1, appendSeq h.2 y) ≤ ((k + n : ℕ) : WithTop ℕ)} ≤ 1}) :
    ((t * (1 - D / (n + 1)) - Real.log 2 : ℝ) : EReal) ≤ (D : EReal) * guessRate Q S₁ := by
  have hTm : Measurable T := hT.measurable'
  -- the guess is made of the auxiliary variables, of an index `j` uniform in `{0, …, K}` and of `K`
  -- observations, and the alarm is the time that `T` takes after the first `j` of them
  let past (j : Fin (K + 1)) (x : Fin K → 𝓧) : Fin j → 𝓧 := fun i ↦ x (Fin.castLE j.is_le i)
  let τ (h : (𝓢 × Fin (K + 1)) × (Fin K → 𝓧)) (y : ℕ → 𝓧) : WithTop ℕ :=
    T (h.1.1, appendSeq (past h.1.2 h.2) y) - ((h.1.2 : ℕ) : WithTop ℕ)
  have hτm : Measurable (Function.uncurry τ) := by
    refine measurable_apply_of_countable (ι := Fin (K + 1))
      (u := fun j p ↦ T (p.1.1.1, appendSeq (past j p.1.2) p.2) - ((j : ℕ) : WithTop ℕ))
      (fun j ↦ (Measurable.of_discrete (f := fun s : WithTop ℕ ↦ s - ((j : ℕ) : WithTop ℕ))).comp
        (hTm.comp ?_)) (measurable_snd.comp (measurable_fst.comp measurable_fst))
    fun_prop
  refine mul_one_sub_div_sub_log_two_le_mul_guessRate (π := π.prod (uniformOn univ)) (τ := τ) hS₁
    hτm (fun h ↦ isStoppingTime_appendSeq_sub hT _ _) ht hD₀ (c := ((K + 1 : ℕ) : ℝ≥0∞)⁻¹ * c)
    (by simp [hc]) fun P hPS ↦ ?_
  have := hS₁ P hPS
  obtain ⟨k, hkK, hk⟩ := hP P hPS
  -- the guess `j = k` is made with probability `1 / (K + 1)`
  grw [hk, ← prod_uniformOn_prod_pi_setOf_eq_and_mem (K := K) P ⟨k, Nat.lt_succ_of_le hkK⟩]
  · refine measure_mono ?_
    rintro ⟨⟨u, j⟩, x⟩ ⟨rfl, hx⟩
    simp only [τ, mem_ofPred_eq, ENat.toENNReal_withTop_sub, ENat.toENNReal_withTop_natCast,
      tsub_le_iff_left]
    simpa only [mem_ofPred_eq, Nat.cast_add] using hx
  · have h1 : Measurable fun p : (𝓢 × (Fin k → 𝓧)) × (ℕ → 𝓧) ↦ T (p.1.1, appendSeq p.1.2 p.2) := by
      fun_prop
    have h2 : Measurable fun p : (𝓢 × (Fin k → 𝓧)) × (ℕ → 𝓧) ↦
        ENat.toENNReal (T (p.1.1, appendSeq p.1.2 p.2)) - k := by
      fun_prop
    exact (measurableSet_le h2.lintegral_prod_right' measurable_const).inter (measurableSet_le
      ((measurable_measure_prodMk_left (measurableSet_le h1 measurable_const)).const_mul _)
        measurable_const)

end ProbabilityTheory
