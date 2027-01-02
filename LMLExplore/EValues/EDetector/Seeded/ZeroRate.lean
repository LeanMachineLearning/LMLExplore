/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Basic
public import LMLExplore.EValues.EDetector.Seeded.Delay
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LMLExplore.EValues.BipolarRate.Saturation
import LMLExplore.EValues.EDetector.AuxiliaryVariables
import LMLExplore.EValues.EDetector.Seeded.ExponentialTail
import LMLExplore.Probability.Process.Stopping

/-!
# The delay of an alarm when the bipolar rate is zero

Let `S₁` be a set of pre-change laws and `Q` a post-change law with `bipolarRate Q S₁ = 0`. Suppose
that the sets of small `P`-measure have a small `Q`-measure, uniformly over `P ∈ S₁`. Then the delay
of Pollak of an alarm is at least its robust average run length, even if the alarm reads auxiliary
variables that are independent of the observations [EVR26, Note 61, Theorem 5 (3)]. So the delay of
an alarm with average run length at least `γ` is at least `γ`.

This bound is attained without looking at the observations: for every real number `γ ≥ 1`, an alarm
that reads only its auxiliary variables has average run length `γ`, delay of Pollak `γ` and delay of
Lorden `γ`, whatever the pre-change laws and the post-change law.

## Main statements

* `ProbabilityTheory.lintegral_prod_infinitePi_le_of_bipolarRate_eq_zero`: if the bipolar rate is
  zero, a bound under all the laws of `S₁` on the integral of a function of finitely many
  observations and of the auxiliary variables also holds under `Q`.
* `ProbabilityTheory.robustARL_le_lintegral_of_bipolarRate_eq_zero`: the average run length is at
  most the mean of the alarm time under `Q`, if the delay of Pollak is finite.
* `ProbabilityTheory.robustARL_le_seededPollakDelay_of_bipolarRate_eq_zero`: the average run length
  is at most the delay of Pollak.
* `ProbabilityTheory.exists_isAlarm_comp_fst_robustARL_eq_and_seededPollakDelay_eq`: for
  every `γ ≥ 1`, an alarm that does not read the observations, with average run length, delay of
  Pollak and delay of Lorden equal to `γ`.

## Implementation notes

For the lower bound, `(N - T)⁺ + T = N + (T - N)⁺` and the integral of `(T - N)⁺` under the laws of
`S₁` tends to `0` as `N → ∞`, uniformly. So the integral of `(N - T)⁺`, which is known at the time
`N`, is almost at most `N - b` under the laws of `S₁`, where `b` is the average run length. This
bound holds under `Q` since the bipolar rate is zero, and it gives `𝔼[T] ≥ b` under `Q`.

The statements are adapted from `ZeroRate.lean` and `GeometricTime.lean` in
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/` and from
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound.lean`, in
`RemyDegenne/evalues_research` at commit `d64e10e`. There, and in [EVR26, Note 61], the alarm that
does not read the observations is a geometric time, the first `n ≥ 1` such that the `n`-th of a
sequence of independent uniform variables is at most `1 / γ`. Here it is the time `⌊γ⌋ + 1` with
probability `γ - ⌊γ⌋` and `⌊γ⌋` otherwise, which reads one uniform variable, at the time `⌊γ⌋`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, `results/61-change-detection-rate.md`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {𝓖 : Filtration ℕ m𝓢}
  {π : Measure 𝓢} {S₁ : Set (Measure 𝓧)} {Q : Measure 𝓧} {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}

/-- **If the bipolar rate is zero, bounds on the null hold under the alternative.** Let `S₁` be a
set of probability measures and `Q` a probability measure with `bipolarRate Q S₁ = 0`, and let `π`
be a probability measure. If a function of auxiliary variables of law `π` and of the first `n`
observations, with values in `[0, ∞]`, has integral at most `c` for i.i.d. observations of every law
`P ∈ S₁`, then it has integral at most `c` for i.i.d. observations of law `Q`. -/
theorem lintegral_prod_infinitePi_le_of_bipolarRate_eq_zero [IsProbabilityMeasure π]
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (h₀ : bipolarRate Q S₁ = 0)
    {n : ℕ} {f : 𝓢 × (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[(⊤ : Filtration ℕ m𝓢).prod Filtration.piLT n] f) {c : ℝ≥0∞}
    (h : ∀ P ∈ S₁, ∫⁻ ω, f ω ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) ≤ c) :
    ∫⁻ ω, f ω ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≤ c := by
  have hfm : Measurable f := hf.mono (Filtration.le _ n) le_rfl
  have hpairs (P : Measure 𝓧) [IsProbabilityMeasure P] :
      ∫⁻ ω, (f ∘ seedOfObs) ω ∂Measure.infinitePi (fun _ : ℕ ↦ π.prod P) =
        ∫⁻ ω, f ω ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) :=
    (measurePreserving_seedOfObs π fun _ ↦ P).lintegral_comp hfm
  have hle (P) (hP : P ∈ S₁) : P univ ≤ 1 := have := hS₁ P hP; prob_le_one
  have hS : ∀ R ∈ image2 Measure.prod {π} S₁, IsProbabilityMeasure R := by
    rintro _ ⟨_, rfl, P, hP, rfl⟩
    have := hS₁ P hP
    infer_instance
  rw [← bipolarRate_prod_left π Q hle, bipolarRate_eq_zero_iff_mem_iidSaturation _
    fun R hR ↦ have := hS R hR; prob_le_one] at h₀
  rw [← hpairs Q]
  refine lintegral_infinitePi_le_of_mem_iidSaturation hS h₀ (n := n + 1)
    ((hf.mono (Filtration.mono _ n.le_succ) le_rfl).comp
      (measurable_piLT_seedOfObs n.succ_ne_zero)) ?_
  rintro _ ⟨_, rfl, P, hP, rfl⟩
  have := hS₁ P hP
  exact (hpairs P).trans_le (h P hP)

/-- **If the bipolar rate is zero, an alarm is not raised earlier after the change.** Let `S₁` be a
set of probability measures, and let `Q` be a probability measure with `bipolarRate Q S₁ = 0` such
that the sets of small `P`-measure have a small `Q`-measure, uniformly over `P ∈ S₁`. Let `T` be a
stopping time of `𝓖.prod Filtration.piLT`, for auxiliary variables whose law `π` is a probability
measure and a filtration `𝓖` of these variables. If the delay of Pollak of `T` is finite, then the
mean of `T` for i.i.d. observations of law `Q` is at least the robust average run length of `T`
[EVR26, Note 61, Theorem 5 (3)]. -/
theorem robustARL_le_lintegral_of_bipolarRate_eq_zero [IsProbabilityMeasure π]
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hQ : ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S₁, ∀ s, MeasurableSet s → P s ≤ δ → Q s ≤ ε)
    (h₀ : bipolarRate Q S₁ = 0) (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T)
    (hD : seededPollakDelay T π S₁ Q ≠ ∞) :
    robustARL T (image2 Measure.prod {π} (iidNull S₁)) ≤
      ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
  have hTm : Measurable fun ω ↦ ENat.toENNReal (T ω) := Measurable.of_discrete.comp hT.measurable'
  obtain ⟨P₀, hP₀⟩ : S₁.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    simp [bipolarRate_empty] at h₀
  obtain ⟨B, hB, hres⟩ := exists_lintegral_toENNReal_sub_le_mul hS₁ hQ hT hD
  set b := robustARL T (image2 Measure.prod {π} (iidNull S₁))
  have hb (P) (hP : P ∈ S₁) :
      b ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) :=
    robustARL_le (mem_image2_of_mem rfl (infinitePi_mem_iidNull hP))
  have hmean (P) (hP : P ∈ S₁) :
      ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) ≤ B := by
    have := hS₁ P hP
    simpa using (hres P hP 0).trans (mul_le_of_le_one_right' prob_le_one)
  have hbtop : b ≠ ∞ := ne_top_of_le_ne_top hB ((hb P₀ hP₀).trans (hmean P₀ hP₀))
  -- Step 1: under the laws of the null, `(N - T)⁺ + T = N + (T - N)⁺` has mean at most
  -- `N + B ^ 2 / (N + 1)`
  have h1 (N : ℕ) (P) (hP : P ∈ S₁) :
      ∫⁻ ω, (N - ENat.toENNReal (T ω)) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) + b ≤
        N + B * (B / (N + 1)) := by
    have := hS₁ P hP
    grw [hb P hP, ← lintegral_add_right _ hTm]
    simp only [tsub_add_eq_max, ← add_tsub_eq_max]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    grw [hres P hP N, measure_natCast_lt_le_lintegral_toENNReal_div hT.measurable'.aemeasurable N,
      hmean P hP]
  -- Step 2: the bound on the mean of `(N - T)⁺`, which is known at the time `N`, holds under `Q`
  have h2 (N : ℕ) : b ≤ B * (B / (N + 1)) +
      ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) := by
    have hQN := lintegral_prod_infinitePi_le_of_bipolarRate_eq_zero hS₁ h₀
      ((hT.measurable_natCast_sub_toENNReal N).mono (Filtration.prod_mono le_top le_rfl N) le_rfl)
      fun P hP ↦ ENNReal.le_sub_of_add_le_right hbtop (h1 N P hP)
    refine (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top N)).1 ?_
    calc N + b
    _ ≤ ∫⁻ ω, (N - ENat.toENNReal (T ω) + ENat.toENNReal (T ω))
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) + b := by
      gcongr
      exact (by simp : (N : ℝ≥0∞) = ∫⁻ _, N ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)).trans_le
        (lintegral_mono fun ω ↦ le_tsub_add)
    _ ≤ _ := by
      grw [lintegral_add_right _ hTm, hQN, add_right_comm,
        tsub_add_cancel_of_le (le_add_self.trans (h1 N P₀ hP₀)), add_assoc]
  have hlim : Tendsto (fun N : ℕ ↦ B * (B / (N + 1))) atTop (𝓝 0) := by
    have h3 := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_nat_nhds_top
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_div h3 (.inr hB)) (.inr hB)
  simpa only [zero_add] using ge_of_tendsto' (hlim.add_const _) h2

/-- **If the bipolar rate is zero, the delay is at least the average run length.** Let `S₁` be a set
of probability measures, and let `Q` be a probability measure with `bipolarRate Q S₁ = 0` such that
the sets of small `P`-measure have a small `Q`-measure, uniformly over `P ∈ S₁`. Let `T` be a
stopping time of `𝓖.prod Filtration.piLT`, for auxiliary variables whose law `π` is a probability
measure and a filtration `𝓖` of these variables. Then the delay of Pollak of `T` is at least its
robust average run length [EVR26, Note 61, Theorem 5 (3)]. -/
theorem robustARL_le_seededPollakDelay_of_bipolarRate_eq_zero [IsProbabilityMeasure π]
    [IsProbabilityMeasure Q] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hQ : ∀ ε > 0, ∃ δ > 0, ∀ P ∈ S₁, ∀ s, MeasurableSet s → P s ≤ δ → Q s ≤ ε)
    (h₀ : bipolarRate Q S₁ = 0) (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) :
    robustARL T (image2 Measure.prod {π} (iidNull S₁)) ≤ seededPollakDelay T π S₁ Q := by
  rcases eq_or_ne (seededPollakDelay T π S₁ Q) ∞ with hD | hD
  · exact le_top.trans_eq hD.symm
  rcases S₁.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
  · simp [bipolarRate_empty] at h₀
  exact (robustARL_le_lintegral_of_bipolarRate_eq_zero hS₁ hQ h₀ hT hD).trans
    (lintegral_le_seededPollakDelay hP)

/-! ### Alarms that do not read the observations -/

/-- For every real number `γ ≥ 1` there are a filtration `𝓖` of `[0, 1]` and a stopping time
`τ ≥ 1` of `𝓖` such that, under the uniform law, `τ` has mean `γ` and, for every `k`, the integral
of `(τ - k)⁺` over an event of `𝓖 k` is at most `γ` times the probability of the event. -/
private theorem exists_isStoppingTime_lintegral_eq_and_setLIntegral_le {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ (𝓖 : Filtration ℕ (inferInstance : MeasurableSpace unitInterval))
      (τ : unitInterval → WithTop ℕ), IsStoppingTime 𝓖 τ ∧ (∀ u, 1 ≤ τ u) ∧
      ∫⁻ u, ENat.toENNReal (τ u) = ENNReal.ofReal γ ∧
      ∀ k : ℕ, ∀ A : Set unitInterval, MeasurableSet[𝓖 k] A →
        ∫⁻ u in A, (ENat.toENNReal (τ u) - k) ≤ ENNReal.ofReal γ * volume A := by
  classical
  -- Step 1: `τ` is `N + 1` with probability `γ - N`, and `N` otherwise, where `N = ⌊γ⌋`; this is
  -- decided at the time `N`
  set N := ⌊γ⌋₊
  have hNγ : (N : ℝ) ≤ γ := Nat.floor_le (zero_le_one.trans hγ)
  let x : unitInterval := ⟨γ - N, sub_nonneg.2 hNγ, by linarith [Nat.lt_floor_add_one γ]⟩
  let τ : unitInterval → WithTop ℕ := fun u ↦ ((if u < x then N + 1 else N : ℕ) : WithTop ℕ)
  let 𝓖 : Filtration ℕ (inferInstance : MeasurableSpace unitInterval) :=
    { seq k := if k < N then ⊥ else inferInstance
      mono' i j hij := by
        rcases lt_or_ge i N with hi | hi
        · simp [hi]
        · simp [hi.not_gt, (hi.trans hij).not_gt]
      le' k := by split_ifs <;> simp }
  -- the field `seq` of `𝓖` at `k`, by definition of `𝓖`
  have h𝓖 (k : ℕ) :
      𝓖 k = if k < N then ⊥ else (inferInstance : MeasurableSpace unitInterval) := rfl
  have hτN (u) : (N : WithTop ℕ) ≤ τ u := by simp only [τ]; split_ifs <;> simp
  have hmean : ∫⁻ u, ENat.toENNReal (τ u) = ENNReal.ofReal γ := by
    have h1 (u) : ENat.toENNReal (τ u) = N + (Iio x).indicator 1 u := by
      by_cases hu : u < x <;> simp [τ, hu]
    have h2 : ENNReal.ofReal γ = N + ENNReal.ofReal (γ - N) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add N.cast_nonneg (sub_nonneg.2 hNγ),
        add_sub_cancel]
    simp_rw [h1]
    rw [lintegral_add_left measurable_const, lintegral_indicator_one measurableSet_Iio,
      unitInterval.volume_Iio, h2]
    simp [x]
  refine ⟨𝓖, τ, fun n ↦ ?_, fun u ↦ (Nat.cast_one.symm.trans_le
    (Nat.cast_le.2 ((Nat.one_le_floor_iff _).2 hγ))).trans (hτN u), hmean, fun k A hA ↦ ?_⟩
  · -- Step 2: `τ` is a stopping time
    rcases lt_or_ge n N with hn | hn
    · refine MeasurableSet.congr (MeasurableSpace.measurableSet_empty _) (Eq.symm ?_)
      exact eq_empty_of_forall_notMem fun ω hω ↦ (Nat.cast_lt.2 hn).not_ge ((hτN _).trans hω)
    · have hτ : Measurable τ := Measurable.of_discrete.comp
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
      rw [h𝓖, ite_eq_right hn.not_gt]
      exact hτ measurableSet_Iic
  -- Step 3: the bound on the mean of `(τ - k)⁺` over an event of the time `k`
  rcases lt_or_ge k N with hk | hk
  · -- nothing is known of `u` at the time `k`
    rw [h𝓖, ite_eq_left hk] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.1 hA with rfl | rfl
    · simp
    · simpa [← hmean] using lintegral_mono fun u ↦ tsub_le_self
  · -- `τ - k` is at most `1`
    have hle (u) : ENat.toENNReal (τ u) - k ≤ ENNReal.ofReal γ := by
      have hτN' : ENat.toENNReal (τ u) ≤ N + 1 := by simp only [τ]; split_ifs <;> simp
      grw [hτN', hk, ENNReal.add_sub_cancel_left (ENNReal.natCast_ne_top k), ← hγ]
      simp
    calc ∫⁻ u in A, (ENat.toENNReal (τ u) - k)
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal γ := lintegral_mono hle
    _ = ENNReal.ofReal γ * volume A := setLIntegral_const A _

/-- **Every average run length `γ ≥ 1` is attained with a delay `γ`, without reading the
observations.** For every real number `γ ≥ 1` there is an alarm that reads only one uniform
variable, revealed along a filtration `𝓖`, and whose robust average run length, delay of Pollak and
delay of Lorden are equal to `γ`, for every nonempty set `S₁` of probability measures and every
probability measure `Q`. -/
theorem exists_isAlarm_comp_fst_robustARL_eq_and_seededPollakDelay_eq (𝓧 : Type*)
    [MeasurableSpace 𝓧] {γ : ℝ} (hγ : 1 ≤ γ) :
    ∃ (𝓖 : Filtration ℕ (inferInstance : MeasurableSpace unitInterval))
      (τ : unitInterval → WithTop ℕ),
      IsAlarm (fun ω : unitInterval × (ℕ → 𝓧) ↦ τ ω.1) (𝓖.prod Filtration.piLT) ∧
      ∀ S₁ : Set (Measure 𝓧), S₁.Nonempty → (∀ P ∈ S₁, IsProbabilityMeasure P) →
        ∀ Q : Measure 𝓧, IsProbabilityMeasure Q →
          robustARL (fun ω : unitInterval × (ℕ → 𝓧) ↦ τ ω.1)
            (image2 Measure.prod {volume} (iidNull S₁)) = ENNReal.ofReal γ ∧
          seededPollakDelay (fun ω ↦ τ ω.1) volume S₁ Q = ENNReal.ofReal γ ∧
          seededLordenDelay (fun ω ↦ τ ω.1) 𝓖 volume S₁ Q = ENNReal.ofReal γ := by
  obtain ⟨𝓖, τ, hstop, hτ1, hmean, h⟩ :=
    exists_isStoppingTime_lintegral_eq_and_setLIntegral_le hγ
  have hτ : Measurable τ := hstop.measurable'
  refine ⟨𝓖, τ, ⟨hstop.comp (𝓖.measurable_prod_fst Filtration.piLT), fun ω ↦ hτ1 ω.1⟩,
    fun S₁ hS₁_ne hS₁ Q _ ↦ ?_⟩
  rw [← hmean] at h ⊢
  refine ⟨?_, seededPollakDelay_comp_fst_eq hS₁ hS₁_ne hτ fun k ↦ h k _ (hstop.measurableSet_gt k),
    seededLordenDelay_comp_fst_eq hS₁ hS₁_ne hτ h⟩
  rw [robustARL_comp_fst (isProbabilityMeasure_of_mem_iidNull hS₁)
    (iidNull_nonempty_iff.2 hS₁_ne) hτ]
  simp [robustARL_def]

end ProbabilityTheory
