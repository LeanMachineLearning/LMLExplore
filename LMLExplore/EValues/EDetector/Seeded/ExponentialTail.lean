/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.Seeded.Delay

import TauCeti.Probability.Process.Stopping

/-!
# The exponential tail of an alarm with a finite delay

Let `T` be an alarm that reads the observations and auxiliary variables of law `π`. If its delay of
Pollak `ProbabilityTheory.seededPollakDelay T π S₁ Q` is finite, then after any time `k` without an
alarm, observations of law `Q` raise an alarm soon, with a large probability. If moreover the sets
of small `P`-measure have a small `Q`-measure, uniformly over `P ∈ S₁`, observations of law `P` also
raise an alarm soon, with a probability bounded from below. So without a change, the alarm time has
an exponential tail `ℙ(T > k + m) ≤ q ℙ(T > k)`, `q < 1`, uniformly over `P ∈ S₁` and over `k`
[EVR26, Note 61, Step 1 of the proof of Theorem 5]. Hence the mean of `T - k` given `T > k` is
bounded, uniformly over `P ∈ S₁` and over `k`.

## Main statements

* `ProbabilityTheory.one_sub_div_mul_le_prod_changeLaw`: with a change after `k` observations, an
  alarm with a small delay is raised soon after the change, with a large probability.
* `ProbabilityTheory.measure_natCast_add_lt_le_mul`: the exponential tail for one law `P`, with
  explicit constants, if the sets of `P`-measure at most `θ` have `Q`-measure at most `η`.
* `ProbabilityTheory.exists_measure_natCast_add_lt_le_mul`: the exponential tail, uniformly over
  `P ∈ S₁`.
* `ProbabilityTheory.exists_lintegral_toENNReal_sub_le_mul`: without a change, the mean time that is
  left before the alarm is bounded, uniformly over `P ∈ S₁` and over the time.

## Implementation notes

The law `π` of the auxiliary variables is any finite measure: both sides of the inequalities are
multiplied by the same factor when `π` is. The docstrings call the measure of an event its
probability, as for a probability measure `π`.

The statements and the proofs are adapted from
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/ExponentialTail.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the constants are not explicit.
`ProbabilityTheory.exists_lintegral_toENNReal_sub_le_mul` is adapted from steps of proofs of
`RareFalseAlarms.lean` in the same folder at commit `d64e10e`.

The hypothesis of the uniform statement compares, for each `P ∈ S₁`, the `P`-measure and the
`Q`-measure of a set. It is not `MeasureTheory.UniformlyAC`, which only bounds the `Q`-measure of
the sets that are small under every law of `S₁`. By
`MeasureTheory.tendsto_iSup_measure_lt_likelihoodRatio_iff`, it says that `⨆ P ∈ S₁, Q {q / p > c}`
tends to `0` as `c → ∞`, where `q / p` is the likelihood ratio of `Q` against `P`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {𝓖 : Filtration ℕ m𝓢}
  {π : Measure 𝓢} {S₁ : Set (Measure 𝓧)} {P Q : Measure 𝓧} {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}

/-- **An alarm with a small delay is raised soon after a change, with a large probability.** Let `T`
be a stopping time of `𝓖.prod Filtration.piLT`, for auxiliary variables of law `π` and a filtration
`𝓖` of these variables. Let `P` and `Q` be probability measures and `π` a finite measure, and
suppose that the delay of Pollak of `T` for a change from `P` to `Q` is at most `D`. With a change
after `k` observations, the probability of `k < T ≤ k + m` is at least `1 - D / (m + 1)`, truncated
at `0`, times the probability of `T > k`, which is the same with and without a change. -/
theorem one_sub_div_mul_le_prod_changeLaw [IsFiniteMeasure π] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) {D : ℝ≥0∞}
    (hD : seededPollakDelay T π {P} Q ≤ D) (k m : ℕ) :
    (1 - D / (m + 1)) *
        π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | (k : WithTop ℕ) < T ω} ≤
      π.prod (changeLaw P Q k)
        ({ω | T ω ≤ ((k + m : ℕ) : WithTop ℕ)} ∩ {ω | (k : WithTop ℕ) < T ω}) := by
  have hTm : Measurable T := hT.measurable'
  set ν := π.prod (changeLaw P Q k)
  set A : Set (𝓢 × (ℕ → 𝓧)) := {ω | (k : WithTop ℕ) < T ω}
  have hνA : ν A = π.prod (Measure.infinitePi fun _ : ℕ ↦ P) A :=
    prod_changeLaw_apply_eq_prod_infinitePi (hT.measurableSet_gt k)
  -- Markov's inequality for the delay, on the event `A`
  have h1 := measure_univ_sub_lintegral_toENNReal_div_le (μ := ν.restrict A)
    (f := fun ω ↦ T ω - (k : WithTop ℕ))
    ((Measurable.of_discrete (f := fun s : WithTop ℕ ↦ s - (k : WithTop ℕ))).comp
      hTm).aemeasurable m
  simp only [ENat.toENNReal_withTop_sub, ENat.toENNReal_withTop_natCast, tsub_le_iff_left,
    ← Nat.cast_add, Measure.restrict_apply_univ,
    Measure.restrict_apply (measurableSet_le hTm measurable_const)] at h1
  refine le_trans ?_ (tsub_le_iff_left.2 h1)
  rw [← hνA, ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _, one_mul, ← ENNReal.mul_div_right_comm]
  gcongr
  exact (seededPollakDelay_le_iff (by simpa)).1 hD P rfl k

/-- **The exponential tail of an alarm with a finite delay, for one law.** Let `T` be a stopping
time of `𝓖.prod Filtration.piLT`, for auxiliary variables of law `π` and a filtration `𝓖` of these
variables. Let `P` and `Q` be probability measures and `π` a finite measure, and suppose that the
delay of Pollak of `T` for a change from `P` to `Q` is at most `D` and that the measurable sets of
`P`-measure at most `θ` have `Q`-measure at most `η`. Then for all `k` and `m`, without a change,
`ℙ(T > k + m) ≤ (1 - θ ^ m (1 - (D / (m + 1) + m η))) ℙ(T > k)`. The differences are truncated at
`0`, so the bound is useful if `D / (m + 1) + m η < 1` and `θ > 0`. -/
theorem measure_natCast_add_lt_le_mul [IsFiniteMeasure π] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) {D θ η : ℝ≥0∞}
    (hD : seededPollakDelay T π {P} Q ≤ D) (h : ∀ s, MeasurableSet s → P s ≤ θ → Q s ≤ η)
    (k m : ℕ) :
    π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | ((k + m : ℕ) : WithTop ℕ) < T ω} ≤
      (1 - θ ^ m * (1 - (D / (m + 1) + m * η))) *
        π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | (k : WithTop ℕ) < T ω} := by
  have hTm : Measurable T := hT.measurable'
  set μ := π.prod (Measure.infinitePi fun _ : ℕ ↦ P)
  set A : Set (𝓢 × (ℕ → 𝓧)) := {ω | (k : WithTop ℕ) < T ω}
  set E : Set (𝓢 × (ℕ → 𝓧)) := {ω | T ω ≤ ((k + m : ℕ) : WithTop ℕ)}
  have hEA : MeasurableSet (E ∩ A) :=
    (measurableSet_le hTm measurable_const).inter (measurableSet_lt measurable_const hTm)
  -- Step 1: the event `E ∩ A` is likely with a change after `k` observations, so also without it
  have h1 : (1 - D / (m + 1)) * μ A ≤ m * η * μ A + θ⁻¹ ^ m * μ (E ∩ A) :=
    (one_sub_div_mul_le_prod_changeLaw hT hD k m).trans (prod_changeLaw_inter_le h
      (hT.measurableSet_gt k) (hT.measurableSet_le_natCast (k + m)))
  -- Step 2: the conditional probability of `T ≤ k + m` given `k < T` is bounded from below
  have h2 : θ ^ m * (1 - (D / (m + 1) + m * η)) * μ A ≤ μ (E ∩ A) := by
    calc θ ^ m * (1 - (D / (m + 1) + m * η)) * μ A
    _ = θ ^ m * ((1 - D / (m + 1)) * μ A - m * η * μ A) := by
      rw [mul_assoc, ← tsub_tsub, ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _]
    _ ≤ θ ^ m * (θ⁻¹ ^ m * μ (E ∩ A)) := by
      gcongr
      exact tsub_le_iff_left.2 h1
    _ ≤ μ (E ∩ A) := by
      rw [← mul_assoc, ← mul_pow]
      exact mul_le_of_le_one_left' (pow_le_one (ENNReal.mul_inv_le_one θ) m)
  calc μ {ω | ((k + m : ℕ) : WithTop ℕ) < T ω}
  _ ≤ μ (A \ E) := measure_mono fun ω hω ↦ by
    simp only [mem_ofPred_eq, A, E, mem_sdiff, not_le] at hω ⊢
    exact ⟨(Nat.cast_le.2 (Nat.le_add_right k m)).trans_lt hω, hω⟩
  _ = μ A - μ (E ∩ A) := by
    rw [← measure_sdiff inter_subset_right hEA.nullMeasurableSet (measure_ne_top _ _),
      sdiff_inter_self_eq_sdiff]
  _ ≤ _ := by
    rw [ENNReal.sub_mul fun _ _ ↦ measure_ne_top _ _, one_mul]
    gcongr

/-- **The exponential tail of an alarm with a finite delay** [EVR26, Note 61, Step 1 of the proof of
Theorem 5]. Let `T` be a stopping time of `𝓖.prod Filtration.piLT`, for auxiliary variables of law
`π` and a filtration `𝓖` of these variables, with a finite delay of Pollak for changes from the laws
`P ∈ S₁` to the law `Q`. Here `π` is a finite measure, `Q` and the laws of `S₁` are probability
measures, and `Q` is absolutely continuous with respect to the laws of `S₁`, uniformly over them
(hypothesis `hQ`): for every `ε > 0` there is a `δ > 0` such that for every `P ∈ S₁`, the measurable
sets of `P`-measure at most `δ` have `Q`-measure at most `ε`. Then there are `m ≥ 1` and `q < 1`
such that without a change, `ℙ(T > k + m) ≤ q ℙ(T > k)` for every `P ∈ S₁` and every `k`. -/
theorem exists_measure_natCast_add_lt_le_mul [IsFiniteMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hQ : ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S₁, ∀ s, MeasurableSet s → P s ≤ δ → Q s ≤ ε)
    (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) (hD : seededPollakDelay T π S₁ Q ≠ ∞) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ q < 1, ∀ P ∈ S₁, ∀ k : ℕ,
      π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | ((k + m : ℕ) : WithTop ℕ) < T ω} ≤
        q * π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | (k : WithTop ℕ) < T ω} := by
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hD (by simp : (2⁻¹ : ℝ≥0∞) ≠ 0))
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hm0' : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hm0
  obtain ⟨δ, hδ, h⟩ := hQ (2⁻¹ / m) (ENNReal.div_pos (by simp) (ENNReal.natCast_ne_top m))
  -- with a change, `T` is at most `k + m` with a conditional probability larger than `1 / 2`
  have h1 : seededPollakDelay T π S₁ Q / (m + 1) + m * (2⁻¹ / m) < 1 := by
    rw [ENNReal.mul_div_cancel hm0' (ENNReal.natCast_ne_top m), ← ENNReal.inv_two_add_inv_two]
    refine ENNReal.add_lt_add_right (by simp) ?_
    refine (ENNReal.div_le_div_left le_self_add _).trans_lt ?_
    exact ENNReal.div_lt_of_lt_mul' (by rwa [ENNReal.div_lt_iff (by simp) (by simp)] at hm)
  refine ⟨m, hm0, _, ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    (mul_ne_zero (pow_ne_zero m hδ.ne') (tsub_pos_of_lt h1).ne'), fun P hP k ↦ ?_⟩
  have := hS₁ P hP
  exact measure_natCast_add_lt_le_mul hT (seededPollakDelay_mono_set (singleton_subset_iff.2 hP))
    (h P hP) k m

/-- **The mean time that is left before an alarm with a finite delay is bounded.** Let `T` be a
stopping time of `𝓖.prod Filtration.piLT`, for auxiliary variables of finite law `π` and a
filtration `𝓖` of these variables. Let `S₁` be a set of probability measures, and let `Q` be a
probability measure such that the sets of small `P`-measure have a small `Q`-measure, uniformly over
`P ∈ S₁`. If the delay of Pollak of `T` is finite, there is a finite `B` such that, without a
change, the integral of `(T - k)⁺` is at most `B` times the probability of `T > k`, for every
`P ∈ S₁` and every `k`. -/
theorem exists_lintegral_toENNReal_sub_le_mul [IsFiniteMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hQ : ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S₁, ∀ s, MeasurableSet s → P s ≤ δ → Q s ≤ ε)
    (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) (hD : seededPollakDelay T π S₁ Q ≠ ∞) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ P ∈ S₁, ∀ k : ℕ,
      ∫⁻ ω, (ENat.toENNReal (T ω) - k) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) ≤
        B * π.prod (Measure.infinitePi fun _ : ℕ ↦ P) {ω | (k : WithTop ℕ) < T ω} := by
  obtain ⟨m, hm, q, hq, h⟩ := exists_measure_natCast_add_lt_le_mul hS₁ hQ hT hD
  refine ⟨m / (1 - q), ENNReal.div_ne_top (ENNReal.natCast_ne_top m) (tsub_pos_of_lt hq).ne',
    fun P hP k ↦ ?_⟩
  refine (lintegral_toENNReal_sub_le_mul_div hT.measurable'.aemeasurable hm fun i ↦ ?_).trans_eq
    (ENNReal.mul_div_right_comm ..)
  rw [add_one_mul, ← add_assoc]
  exact h P hP _

end ProbabilityTheory
