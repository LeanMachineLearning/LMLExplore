/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.ProductMeasure

/-!
# Alarms with auxiliary variables, and the delays of Lorden and of Pollak

An alarm may read auxiliary variables that are independent of the observations [EVR26, Notes 60 and
61]. They are a point `u` of a space `𝓢`, of law `π`, and a filtration `𝓖` of `𝓢` says what is
revealed of `u` at each time. The alarms are the times `T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ` with
`IsAlarm T (𝓖.prod Filtration.piLT)`: at the time `n`, they know the events of `𝓖 n` and the first
`n` observations. For `𝓖 n = m𝓢`, all the auxiliary variables are known at the start.

Without a change, the observations are i.i.d. with a law `P ∈ S₁`, so that the null is
`image2 Measure.prod {π} (iidNull S₁)`. The average run length `ProbabilityTheory.robustARL` and the
validity notions `ProbabilityTheory.IsOptionallyARLValid` and
`ProbabilityTheory.IsFixedHorizonARLValid` are for any filtration and any null, and they apply as
they are. For an alarm that does not read `u`, the average run length does not change when the
auxiliary variables are added (`ProbabilityTheory.robustARL_comp_snd`), and an alarm that is valid
without them remains valid with them (`ProbabilityTheory.IsOptionallyARLValid.comp_snd` and
`ProbabilityTheory.IsFixedHorizonARLValid.comp_snd`).

This file defines the law `changeLaw P Q k` of the observations with a change after `k` of them, the
first `k` of law `P` and the next ones of law `Q`, and two delays, for the pre-change laws `S₁` and
the post-change law `Q`. The **delay of Lorden** [Lor71] is the worst mean of `(T - k)⁺` given an
event of the time `k`, over the events, the numbers `k` of observations before the change and the
laws `P ∈ S₁`. The **delay of Pollak** [Pol85] only conditions on the event `{k < T}` that there is
no alarm before the change, so it is at most the delay of Lorden. For an alarm that does not read
the auxiliary variables, the first one is the robust Lorden delay `ProbabilityTheory.lordenDelay` of
[Ram26, (4.6)], the worst essential supremum of the conditional expected delay given the `k`
observations before the change.

## Main definitions

* `ProbabilityTheory.changeLaw P Q k`: the law of independent observations, the first `k` of law `P`
  and the next ones of law `Q`.
* `ProbabilityTheory.seededLordenDelay T 𝓖 π S₁ Q`: the delay of Lorden of an alarm `T` that reads
  auxiliary variables of law `π`, revealed along `𝓖`.
* `ProbabilityTheory.seededPollakDelay T π S₁ Q`: the delay of Pollak of `T`.

## Main statements

* `ProbabilityTheory.setLIntegral_prod_changeLaw`: over an event of time `k`, the integral with a
  change after `k` observations is the one without a change, where the observations after the first
  `k` are replaced by an independent i.i.d. sequence of law `Q`.
* `ProbabilityTheory.prod_changeLaw_apply_eq_prod_infinitePi`: an event of time `k` has the same
  probability with and without a change after `k` observations.
* `ProbabilityTheory.prod_changeLaw_inter_le`: if the sets of small `P`-measure have a small
  `Q`-measure, at one scale, an event of time `k + m` of a small conditional probability given an
  event of time `k` keeps a small conditional probability with a change after `k` observations, with
  explicit constants.
* `ProbabilityTheory.seededLordenDelay_le_iff`, `ProbabilityTheory.seededPollakDelay_le_iff`: the
  bounds on the delays, as bounds on integrals over events.
* `ProbabilityTheory.seededLordenDelay_mono_filtration`: the delay of Lorden does not decrease when
  the auxiliary variables are revealed earlier.
* `ProbabilityTheory.seededPollakDelay_le_seededLordenDelay`: the delay of Pollak is at most that of
  Lorden.
* `ProbabilityTheory.lintegral_le_seededPollakDelay`,
  `ProbabilityTheory.lintegral_le_seededLordenDelay`: the delays are at least the expected alarm
  time when all the observations have law `Q`.
* `ProbabilityTheory.seededLordenDelay_le_iff_ae`: the delay of Lorden is at most `c` exactly when
  the conditional expected delays, given the auxiliary variables and the observations before the
  change, are almost surely at most `c`, if they are known at the time of the change;
  `ProbabilityTheory.seededLordenDelay_top_le_iff`: this holds for the auxiliary variables that are
  known at the start.
* `ProbabilityTheory.seededPollakDelay_comp_prodMap`,
  `ProbabilityTheory.seededLordenDelay_top_comp_prodMap`: the delay of Pollak, and that of Lorden
  for auxiliary variables known at the start, only depend on the law of what the alarm reads of the
  auxiliary variables.
* `ProbabilityTheory.seededLordenDelay_comp_snd`: for an alarm that does not read the auxiliary
  variables, the delay of Lorden is `ProbabilityTheory.lordenDelay`.
* `ProbabilityTheory.seededLordenDelay_comp_fst_le`: a bound on the delay of Lorden of a time that
  does not read the observations.
* `ProbabilityTheory.seededLordenDelay_comp_fst_eq`,
  `ProbabilityTheory.seededPollakDelay_comp_fst_eq`: for a time that does not read the observations,
  if the mean time that is left before the alarm is never larger than at the start, given an event
  of the time of the change for the delay of Lorden, and given that there is no alarm yet for that
  of Pollak, then the delay is the mean of the alarm time. So is its average run length, by
  `ProbabilityTheory.robustARL_comp_fst`.

## Implementation notes

The mean of `f` given an event `A` under `μ` is `∫⁻ ω, f ω ∂μ[|A]`. If `A` has probability `0`, then
`μ[|A]` is the measure `0`, so that `A` does not contribute to the suprema that define the delays.

The definitions are for any measures. The statements that compare or bound the integrals with a
change assume that the pre-change laws (hypothesis `hS₁`) and the post-change law are probability
measures.

The definitions and proofs are adapted from
`EValuesResearch/ForLMLExplore/EValues/EDetector/Seeded.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`, and `ProbabilityTheory.seededPollakDelay_comp_prodMap` from a step of a proof of
`SeedReduction.lean` in the same folder. `ProbabilityTheory.prod_changeLaw_inter_le` is adapted from
a step of a proof of
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/ExponentialTail.lean` in the same
repository, at the same commit. `ProbabilityTheory.seededLordenDelay_comp_fst_le` and
`ProbabilityTheory.seededLordenDelay_comp_fst_eq` are adapted from `GeometricTime.lean` in that
folder at commit `d64e10e`, where the time is a geometric time.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Notes 60 and 61.
* [Lor71] G. Lorden, *Procedures for reacting to a change in distribution*, Ann. Math. Statist. 42
  (1971), 1897–1908.
* [Pol85] M. Pollak, *Optimal detection of a change in distribution*, Ann. Statist. 13 (1985),
  206–227.
* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2, §4.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {𝓖 : Filtration ℕ m𝓢}
  {π : Measure 𝓢} {S₁ T₁ : Set (Measure 𝓧)} {P Q : Measure 𝓧} {k : ℕ}

/-! ### The law of the observations with a change -/

/-- The law of the observations with a **change after `k` observations**: they are independent, the
first `k` of law `P` and the next ones of law `Q`. -/
noncomputable def changeLaw (P Q : Measure 𝓧) (k : ℕ) : Measure (ℕ → 𝓧) :=
  Measure.infinitePi fun i ↦ if i < k then P else Q

/-- The law with a change after `k` observations is a product measure. -/
theorem changeLaw_def (P Q : Measure 𝓧) (k : ℕ) :
    changeLaw P Q k = Measure.infinitePi fun i ↦ if i < k then P else Q :=
  (rfl)

/-- The law of the observations with a change between two probability measures is a probability
measure. -/
instance [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (changeLaw P Q k) := by
  rw [changeLaw_def]
  infer_instance

/-- With a change before the first observation, all the observations have law `Q`. -/
@[simp]
theorem changeLaw_zero (P Q : Measure 𝓧) : changeLaw P Q 0 = Measure.infinitePi fun _ : ℕ ↦ Q := by
  simp [changeLaw_def]

/-- A change from `P` to `P` is no change. -/
@[simp]
theorem changeLaw_self (P : Measure 𝓧) (k : ℕ) :
    changeLaw P P k = Measure.infinitePi fun _ : ℕ ↦ P := by
  simp [changeLaw_def]

/-- The `k` observations before the change, i.i.d. of law `P`, followed by an independent i.i.d.
sequence of law `Q`, are observations with a change after `k` of them. -/
theorem measurePreserving_appendSeq_changeLaw (P Q : Measure 𝓧) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (k : ℕ) :
    MeasurePreserving (fun p : (Fin k → 𝓧) × (ℕ → 𝓧) ↦ appendSeq p.1 p.2)
      ((Measure.pi fun _ : Fin k ↦ P).prod (Measure.infinitePi fun _ : ℕ ↦ Q))
      (changeLaw P Q k) := by
  simpa [← changeLaw_def] using measurePreserving_appendSeq (fun i ↦ if i < k then P else Q) k

/-- **A change replaces the observations after the first `k`.** Let `u` have law `π` and let the
observations `x` be i.i.d. of law `P`. If the observations after the first `k` are replaced by an
independent i.i.d. sequence `y` of law `Q`, the result is `u` with observations that have a change
from `P` to `Q` after `k` of them. -/
theorem measurePreserving_appendSeq_initSeg_changeLaw (π : Measure 𝓢) [SFinite π] (P Q : Measure 𝓧)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (k : ℕ) :
    MeasurePreserving
      (fun p : (𝓢 × (ℕ → 𝓧)) × (ℕ → 𝓧) ↦ (p.1.1, appendSeq (initSeg k p.1.2) p.2))
      ((π.prod (Measure.infinitePi fun _ : ℕ ↦ P)).prod (Measure.infinitePi fun _ : ℕ ↦ Q))
      (π.prod (changeLaw P Q k)) :=
  ((MeasurePreserving.id π).prod ((measurePreserving_appendSeq_changeLaw P Q k).comp
    ((measurePreserving_initSeg (fun _ ↦ P) k).prod (.id _)))).comp
    (measurePreserving_prodAssoc _ _ _)

/-- **Integrals over an event of time `k`, with a change after `k` observations.** For an event `A`
of the auxiliary variables of `𝓖 k` and of the first `k` observations, the integral of `f` over `A`
with a change from `P` to `Q` after `k` observations is the integral over `ω ∈ A`, without a change,
and over an independent i.i.d. sequence `y` of law `Q`, of the value of `f` at the point `ω` whose
observations after the first `k` are replaced by `y`. -/
theorem setLIntegral_prod_changeLaw [SFinite π] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Set (𝓢 × (ℕ → 𝓧))} (hA : MeasurableSet[𝓖.prod Filtration.piLT k] A)
    {f : 𝓢 × (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f ω ∂π.prod (changeLaw P Q k) =
      ∫⁻ ω in A, ∫⁻ y, f (ω.1, appendSeq (initSeg k ω.2) y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) := by
  have hmp := measurePreserving_appendSeq_initSeg_changeLaw π P Q k
  -- the event `A` does not depend on the observations after the first `k`
  have hpre : (fun p : (𝓢 × (ℕ → 𝓧)) × (ℕ → 𝓧) ↦ (p.1.1, appendSeq (initSeg k p.1.2) p.2)) ⁻¹' A =
      A ×ˢ univ := by
    ext ⟨⟨u, x⟩, y⟩
    have hu := 𝓖.measurable_prod_prodMk_left Filtration.piLT k u hA
    simpa using hu.dependsOn_of_piLT (ω := appendSeq (initSeg k x) y) (ω' := x) fun i hi ↦ by
      rw [appendSeq_of_lt _ _ hi, initSeg_apply]
  rw [← hmp.setLIntegral_comp_preimage ((𝓖.prod Filtration.piLT).le k _ hA) hf, hpre]
  refine (setLIntegral_prod _ (hf.comp hmp.measurable).aemeasurable).trans ?_
  simp only [Function.comp_apply, Measure.restrict_univ]

/-- **An event of time `k` does not see a change after `k` observations**: it has the same
probability with and without the change. -/
theorem prod_changeLaw_apply_eq_prod_infinitePi [SFinite π] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A : Set (𝓢 × (ℕ → 𝓧))}
    (hA : MeasurableSet[𝓖.prod Filtration.piLT k] A) :
    π.prod (changeLaw P Q k) A = π.prod (Measure.infinitePi fun _ : ℕ ↦ P) A := by
  simpa using setLIntegral_prod_changeLaw (π := π) (P := P) (Q := Q) hA
    (measurable_const (a := (1 : ℝ≥0∞)))

/-- **An event after an event of time `k`, with a change after `k` observations.** For an event `A`
of the auxiliary variables of `𝓖 k` and of the first `k` observations, the probability of `B ∩ A`
with a change from `P` to `Q` after `k` observations is the integral over `ω ∈ A`, without a change,
of the probability under the i.i.d. law of `Q` that the point `ω`, with other observations after the
first `k`, is in `B`. -/
theorem prod_changeLaw_inter_eq_setLIntegral [SFinite π] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {A B : Set (𝓢 × (ℕ → 𝓧))}
    (hA : MeasurableSet[𝓖.prod Filtration.piLT k] A) (hB : MeasurableSet B) :
    π.prod (changeLaw P Q k) (B ∩ A) =
      ∫⁻ ω in A, Measure.infinitePi (fun _ : ℕ ↦ Q) {y | (ω.1, appendSeq (initSeg k ω.2) y) ∈ B}
        ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) := by
  rw [← Measure.restrict_apply hB, ← lintegral_indicator_one hB,
    setLIntegral_prod_changeLaw hA (measurable_one.indicator hB)]
  exact lintegral_congr fun ω ↦ lintegral_indicator_one
    (hB.preimage (by fun_prop : Measurable fun y ↦ (ω.1, appendSeq (initSeg k ω.2) y)))

/-- **An event that is likely with a change is likely without it.** Let the measurable sets of
`P`-measure at most `θ` have `Q`-measure at most `η`. For an event `A` of time `k` and an event `B`
of time `k + m`, the probability of `B ∩ A` with a change from `P` to `Q` after `k` observations is
at most `m η a + (θ⁻¹) ^ m b`, where `a` and `b` are the probabilities of `A` and of `B ∩ A` without
a change. -/
theorem prod_changeLaw_inter_le [SFinite π] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {θ η : ℝ≥0∞} (h : ∀ s, MeasurableSet s → P s ≤ θ → Q s ≤ η) {m : ℕ}
    {A B : Set (𝓢 × (ℕ → 𝓧))} (hA : MeasurableSet[𝓖.prod Filtration.piLT k] A)
    (hB : MeasurableSet[𝓖.prod Filtration.piLT (k + m)] B) :
    π.prod (changeLaw P Q k) (B ∩ A) ≤
      m * η * π.prod (Measure.infinitePi fun _ : ℕ ↦ P) A +
        θ⁻¹ ^ m * π.prod (Measure.infinitePi fun _ : ℕ ↦ P) (B ∩ A) := by
  have hB' : MeasurableSet B := (𝓖.prod Filtration.piLT).le _ _ hB
  have hm (ω : 𝓢 × (ℕ → 𝓧)) :
      MeasurableSet[Filtration.piLT m] {y | (ω.1, appendSeq (initSeg k ω.2) y) ∈ B} :=
    ((𝓖.measurable_prod_prodMk_left Filtration.piLT (k + m) ω.1).comp
      ((measurable_piLT_appendSeq k m).comp (measurable_const.prodMk measurable_id))) hB
  calc π.prod (changeLaw P Q k) (B ∩ A)
  _ ≤ ∫⁻ ω in A, (m * η + θ⁻¹ ^ m * Measure.infinitePi (fun _ : ℕ ↦ P)
        {y | (ω.1, appendSeq (initSeg k ω.2) y) ∈ B})
          ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) := by
    rw [prod_changeLaw_inter_eq_setLIntegral hA hB']
    refine lintegral_mono fun ω ↦ ?_
    simpa using infinitePi_le_sum_add_prod_inv_mul_infinitePi_of_piLT (θ := fun _ ↦ θ)
      (η := fun _ ↦ η) (fun _ _ ↦ h) (hm ω)
  _ = _ := by
    have hBm : Measurable fun ω : 𝓢 × (ℕ → 𝓧) ↦ Measure.infinitePi (fun _ : ℕ ↦ P)
        {y | (ω.1, appendSeq (initSeg k ω.2) y) ∈ B} :=
      measurable_measure_prodMk_left (hB'.preimage (f := fun p : (𝓢 × (ℕ → 𝓧)) × (ℕ → 𝓧) ↦
        (p.1.1, appendSeq (initSeg k p.1.2) p.2)) (by fun_prop))
    rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ hBm,
      ← prod_changeLaw_inter_eq_setLIntegral hA hB', changeLaw_self]

/-! ### The delays of Lorden and of Pollak -/

variable {T T' : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} {c : ℝ≥0∞}

/-- The **delay of Lorden** [Lor71] of a time `T` that reads auxiliary variables of law `π`,
revealed along `𝓖`, for the pre-change laws `S₁` and the post-change law `Q`: the supremum, over
`P ∈ S₁`, over the number `k` of observations before the change and over the events `A` of the time
`k`, of the mean of `(T - k)⁺` given `A` when the change happens after `k` observations. The events
of probability `0` contribute `0`. -/
noncomputable def seededLordenDelay (T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ) (𝓖 : Filtration ℕ m𝓢)
    (π : Measure 𝓢) (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) : ℝ≥0∞ :=
  ⨆ P ∈ S₁, ⨆ k : ℕ, ⨆ (A : Set (𝓢 × (ℕ → 𝓧))) (_ : MeasurableSet[𝓖.prod Filtration.piLT k] A),
    ∫⁻ ω, (ENat.toENNReal (T ω) - k) ∂(π.prod (changeLaw P Q k))[|A]

/-- The delay of Lorden is the worst mean of `(T - k)⁺` given an event of the time `k`. -/
theorem seededLordenDelay_def (T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ) (𝓖 : Filtration ℕ m𝓢) (π : Measure 𝓢)
    (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) :
    seededLordenDelay T 𝓖 π S₁ Q = ⨆ P ∈ S₁, ⨆ k : ℕ, ⨆ (A : Set (𝓢 × (ℕ → 𝓧)))
      (_ : MeasurableSet[𝓖.prod Filtration.piLT k] A),
        ∫⁻ ω, (ENat.toENNReal (T ω) - k) ∂(π.prod (changeLaw P Q k))[|A] :=
  (rfl)

/-- The **delay of Pollak** [Pol85] of a time `T` that reads auxiliary variables of law `π`, for the
pre-change laws `S₁` and the post-change law `Q`: the supremum, over `P ∈ S₁` and over the number
`k` of observations before the change, of the mean of `T - k` given `k < T` when the change happens
after `k` observations. The `k` for which `k < T` has probability `0` contribute `0`. -/
noncomputable def seededPollakDelay (T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ) (π : Measure 𝓢)
    (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧) : ℝ≥0∞ :=
  ⨆ P ∈ S₁, ⨆ k : ℕ, ∫⁻ ω, (ENat.toENNReal (T ω) - k)
    ∂(π.prod (changeLaw P Q k))[|{ω | (k : WithTop ℕ) < T ω}]

/-- The delay of Pollak is the worst mean of `T - k` given `k < T`. -/
theorem seededPollakDelay_def (T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ) (π : Measure 𝓢) (S₁ : Set (Measure 𝓧))
    (Q : Measure 𝓧) :
    seededPollakDelay T π S₁ Q = ⨆ P ∈ S₁, ⨆ k : ℕ, ∫⁻ ω, (ENat.toENNReal (T ω) - k)
      ∂(π.prod (changeLaw P Q k))[|{ω | (k : WithTop ℕ) < T ω}] :=
  (rfl)

/-- The delay of Lorden is at most `c` exactly when, for every pre-change law `P ∈ S₁` and every
number `k` of observations before the change, the integral of `(T - k)⁺` over each event of the time
`k` is at most `c` times the probability of the event. -/
theorem seededLordenDelay_le_iff [IsFiniteMeasure π] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    [IsProbabilityMeasure Q] :
    seededLordenDelay T 𝓖 π S₁ Q ≤ c ↔ ∀ P ∈ S₁, ∀ k : ℕ, ∀ A : Set (𝓢 × (ℕ → 𝓧)),
      MeasurableSet[𝓖.prod Filtration.piLT k] A →
        ∫⁻ ω in A, (ENat.toENNReal (T ω) - k) ∂π.prod (changeLaw P Q k) ≤
          c * π.prod (changeLaw P Q k) A := by
  simp only [seededLordenDelay_def, iSup_le_iff]
  refine forall₂_congr fun P hP ↦ forall_congr' fun k ↦ forall₂_congr fun A _ ↦ ?_
  have := hS₁ P hP
  exact lintegral_cond_le_iff (measure_ne_top _ _)

/-- The delay of Pollak is at most `c` exactly when, for every pre-change law `P ∈ S₁` and every
number `k` of observations before the change, the integral of `T - k` over the event `{k < T}` is at
most `c` times the probability of this event. -/
theorem seededPollakDelay_le_iff [IsFiniteMeasure π] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    [IsProbabilityMeasure Q] :
    seededPollakDelay T π S₁ Q ≤ c ↔ ∀ P ∈ S₁, ∀ k : ℕ,
      ∫⁻ ω in {ω | (k : WithTop ℕ) < T ω}, (ENat.toENNReal (T ω) - k) ∂π.prod (changeLaw P Q k) ≤
        c * π.prod (changeLaw P Q k) {ω | (k : WithTop ℕ) < T ω} := by
  simp only [seededPollakDelay_def, iSup_le_iff]
  refine forall₂_congr fun P hP ↦ forall_congr' fun k ↦ ?_
  have := hS₁ P hP
  exact lintegral_cond_le_iff (measure_ne_top _ _)

/-- The delay of Lorden is monotone in the set of pre-change laws. -/
@[gcongr]
theorem seededLordenDelay_mono_set (hST : S₁ ⊆ T₁) :
    seededLordenDelay T 𝓖 π S₁ Q ≤ seededLordenDelay T 𝓖 π T₁ Q := by
  simp only [seededLordenDelay_def]
  exact biSup_mono hST

/-- The delay of Pollak is monotone in the set of pre-change laws. -/
@[gcongr]
theorem seededPollakDelay_mono_set (hST : S₁ ⊆ T₁) :
    seededPollakDelay T π S₁ Q ≤ seededPollakDelay T π T₁ Q := by
  simp only [seededPollakDelay_def]
  exact biSup_mono hST

/-- The delay of Lorden is monotone in the alarm. -/
@[gcongr]
theorem seededLordenDelay_mono (hTT' : T ≤ T') :
    seededLordenDelay T 𝓖 π S₁ Q ≤ seededLordenDelay T' 𝓖 π S₁ Q := by
  simp only [seededLordenDelay_def]
  gcongr with P _ k A _ ω
  exact ENat.toENNReal_le.2 (hTT' ω)

/-- The delay of Lorden is monotone in the filtration of the auxiliary variables: it does not
decrease when they are revealed earlier. -/
@[gcongr]
theorem seededLordenDelay_mono_filtration {𝓖' : Filtration ℕ m𝓢} (h𝓖 : 𝓖 ≤ 𝓖') :
    seededLordenDelay T 𝓖 π S₁ Q ≤ seededLordenDelay T 𝓖' π S₁ Q := by
  simp only [seededLordenDelay_def]
  gcongr with P _ k A
  exact iSup_const_mono fun hA ↦ Filtration.prod_mono h𝓖 le_rfl k _ hA

/-- **The delay of Pollak is at most the delay of Lorden**, for a stopping time `T` of the
auxiliary variables revealed along `𝓖` and of the observations. -/
theorem seededPollakDelay_le_seededLordenDelay
    (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) :
    seededPollakDelay T π S₁ Q ≤ seededLordenDelay T 𝓖 π S₁ Q := by
  simp only [seededPollakDelay_def, seededLordenDelay_def]
  gcongr with P _ k
  exact le_iSup₂_of_le _ (hT.measurableSet_gt k) le_rfl

/-- **The delay of Pollak bounds the expected alarm time** under the post-change law: for a nonempty
`S₁`, the mean of `T` when all the observations have law `Q` is at most the delay of Pollak. -/
theorem lintegral_le_seededPollakDelay [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hP : P ∈ S₁) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≤
      seededPollakDelay T π S₁ Q := by
  rw [seededPollakDelay_def]
  refine le_iSup₂_of_le P hP (le_iSup_of_le 0 ?_)
  simp only [changeLaw_zero, Nat.cast_zero, tsub_zero]
  set μ := π.prod (Measure.infinitePi fun _ : ℕ ↦ Q)
  -- `T` vanishes outside the event `{0 < T}`, whose probability is at most `1`
  have hsupp : (fun ω ↦ ENat.toENNReal (T ω)).support ⊆ {ω | 0 < T ω} := by
    intro ω hω
    rw [mem_ofPred_eq]
    by_contra! h
    exact hω (by simp [nonpos_iff_eq_zero.1 h])
  rw [← setLIntegral_eq_of_support_subset hsupp, cond, lintegral_smul_measure]
  exact le_mul_of_one_le_left' (ENNReal.one_le_inv.2 prob_le_one)

/-- **The delay of Lorden bounds the expected alarm time** under the post-change law: for a nonempty
`S₁`, the mean of `T` when all the observations have law `Q` is at most the delay of Lorden, of
which it is the term of a change before the first observation. -/
theorem lintegral_le_seededLordenDelay [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hP : P ∈ S₁) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ Q) ≤
      seededLordenDelay T 𝓖 π S₁ Q := by
  rw [seededLordenDelay_def]
  refine le_iSup₂_of_le P hP (le_iSup_of_le 0 (le_iSup₂_of_le univ .univ ?_))
  simp

/-- **The delay of Lorden as an almost everywhere bound.** For `k` observations before the change,
the conditional expected delay given the auxiliary variables `u` and the first `k` observations `x`
is the mean of `(T (u, appendSeq x y) - k)⁺` over an i.i.d. sequence `y` of law `Q`. Suppose that,
for every `k`, it is a measurable function of what `𝓖 k` reveals of `u` and of `x`. Then the delay
of Lorden of a measurable time `T` is at most `c` exactly when, for every pre-change law `P ∈ S₁`
and every `k`, the conditional expected delay is at most `c` for almost all `u` and `x`. -/
theorem seededLordenDelay_le_iff_ae [IsFiniteMeasure π] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    [IsProbabilityMeasure Q] (hT : Measurable T)
    (hTk : ∀ k : ℕ, Measurable[(𝓖 k).prod MeasurableSpace.pi] fun p : 𝓢 × (Fin k → 𝓧) ↦
      ∫⁻ y, (ENat.toENNReal (T (p.1, appendSeq p.2 y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q) :
    seededLordenDelay T 𝓖 π S₁ Q ≤ c ↔ ∀ P ∈ S₁, ∀ k : ℕ,
      ∀ᵐ p ∂π.prod (Measure.pi fun _ : Fin k ↦ P),
        ∫⁻ y, (ENat.toENNReal (T (p.1, appendSeq p.2 y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          c := by
  rw [seededLordenDelay_le_iff hS₁]
  refine forall₂_congr fun P hP ↦ forall_congr' fun k ↦ ?_
  have := hS₁ P hP
  set g : 𝓢 × (Fin k → 𝓧) → ℝ≥0∞ := fun p ↦
    ∫⁻ y, (ENat.toENNReal (T (p.1, appendSeq p.2 y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q
  have hle : (𝓖 k).prod MeasurableSpace.pi ≤
      m𝓢.prod (MeasurableSpace.pi (X := fun _ : Fin k ↦ 𝓧)) :=
    MeasurableSpace.prod_mono (𝓖.le k) le_rfl
  have hmp : MeasurePreserving (Prod.map id (initSeg k)) (π.prod (Measure.infinitePi fun _ : ℕ ↦ P))
      (π.prod (Measure.pi fun _ : Fin k ↦ P)) :=
    (MeasurePreserving.id π).prod (measurePreserving_initSeg (fun _ : ℕ ↦ P) k)
  -- the events of the time `k` are the events `D` of what `𝓖 k` reveals and of `k` observations
  have hD_iff {D : Set (𝓢 × (Fin k → 𝓧))}
      (hD : MeasurableSet[(𝓖 k).prod MeasurableSpace.pi] D)
      (hB : MeasurableSet[𝓖.prod Filtration.piLT k] (Prod.map id (initSeg k) ⁻¹' D)) :
      ∫⁻ ω in Prod.map id (initSeg k) ⁻¹' D, (ENat.toENNReal (T ω) - k) ∂π.prod (changeLaw P Q k) ≤
          c * π.prod (changeLaw P Q k) (Prod.map id (initSeg k) ⁻¹' D) ↔
        ∫⁻ p in D, g p ∂π.prod (Measure.pi fun _ : Fin k ↦ P) ≤
          ∫⁻ p in D, c ∂π.prod (Measure.pi fun _ : Fin k ↦ P) := by
    rw [setLIntegral_prod_changeLaw hB (by fun_prop), prod_changeLaw_apply_eq_prod_infinitePi hB,
      hmp.measure_preimage (hle _ hD).nullMeasurableSet, setLIntegral_const,
      ← hmp.setLIntegral_comp_preimage (hle _ hD) ((hTk k).mono hle le_rfl)]
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
  refine ⟨fun h ↦ ?_, fun h B hB ↦ ?_⟩
  · -- bounds on the integrals over the events of a σ-algebra give a bound almost everywhere
    refine ae_of_ae_trim hle
      (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hTk k) fun D hD _ ↦ ?_)
    rw [setLIntegral_trim hle (hTk k) hD, setLIntegral_trim hle measurable_const hD]
    have hB : MeasurableSet[𝓖.prod Filtration.piLT k] (Prod.map id (initSeg k) ⁻¹' D) := by
      rw [Filtration.prod_apply, Filtration.prod_piLT_eq_comap]
      exact ⟨D, hD, rfl⟩
    exact (hD_iff hD hB).1 (h _ hB)
  · have hB' := hB
    rw [Filtration.prod_apply, Filtration.prod_piLT_eq_comap] at hB'
    obtain ⟨D, hD, rfl⟩ := hB'
    exact (hD_iff hD hB).2 (lintegral_mono_ae (ae_restrict_of_ae h))

/-- **The delay of Lorden when the auxiliary variables are known at the start.** For a measurable
time `T` whose auxiliary variables are all revealed at the time `0`, the delay of Lorden is at most
`c` exactly when, for every pre-change law `P ∈ S₁`, every number `k` of observations before the
change and almost all auxiliary variables `u` and first `k` observations `x`, the conditional
expected delay given `u` and `x` is at most `c`. -/
theorem seededLordenDelay_top_le_iff [IsFiniteMeasure π] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    [IsProbabilityMeasure Q] (hT : Measurable T) :
    seededLordenDelay T ⊤ π S₁ Q ≤ c ↔ ∀ P ∈ S₁, ∀ k : ℕ,
      ∀ᵐ p ∂π.prod (Measure.pi fun _ : Fin k ↦ P),
        ∫⁻ y, (ENat.toENNReal (T (p.1, appendSeq p.2 y)) - k) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          c :=
  seededLordenDelay_le_iff_ae hS₁ hT fun k ↦ by
    rw [Filtration.top_apply]
    fun_prop

section Map

variable {𝓢' : Type*} {m𝓢' : MeasurableSpace 𝓢'} {q : 𝓢 → 𝓢'} {T : 𝓢' × (ℕ → 𝓧) → WithTop ℕ}

/-- **The delay of Pollak depends only on the law of what the alarm reads.** If a measurable time
`T` reads the image `q u` of the auxiliary variables `u` by a measurable map `q`, its delay of
Pollak is that for auxiliary variables of the law of `q u`. -/
theorem seededPollakDelay_comp_prodMap [SFinite π] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    [IsProbabilityMeasure Q] (hT : Measurable T) (hq : Measurable q) :
    seededPollakDelay (T ∘ Prod.map q id) π S₁ Q = seededPollakDelay T (π.map q) S₁ Q := by
  simp only [seededPollakDelay_def]
  refine iSup_congr fun P ↦ iSup_congr fun hP ↦ iSup_congr fun k ↦ ?_
  have := hS₁ P hP
  have h := (hq.measurePreserving π).prod (.id (changeLaw P Q k))
  rw [← h.map_eq, cond_map (by fun_prop) (measurableSet_lt measurable_const hT),
    lintegral_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_apply, preimage_ofPred_eq]

/-- **The delay of Lorden depends only on the law of what the alarm reads**, for auxiliary variables
that are known at the start: if a measurable time `T` reads the image `q u` of the auxiliary
variables `u` by a measurable map `q`, its delay of Lorden is that for auxiliary variables of the
law of `q u`. -/
theorem seededLordenDelay_top_comp_prodMap [IsFiniteMeasure π]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) [IsProbabilityMeasure Q] (hT : Measurable T)
    (hq : Measurable q) :
    seededLordenDelay (T ∘ Prod.map q id) ⊤ π S₁ Q = seededLordenDelay T ⊤ (π.map q) S₁ Q := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [seededLordenDelay_top_le_iff hS₁ hT, seededLordenDelay_top_le_iff hS₁ (by fun_prop)]
  refine forall₂_congr fun P hP ↦ forall_congr' fun k ↦ ?_
  have := hS₁ P hP
  have hg : Measurable fun p : 𝓢' × (Fin k → 𝓧) ↦
      ∫⁻ y, (ENat.toENNReal (T (p.1, appendSeq p.2 y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
    fun_prop
  have h := (hq.measurePreserving π).prod (.id (Measure.pi fun _ : Fin k ↦ P))
  rw [← h.map_eq, ae_map_iff (by fun_prop) (measurableSet_le hg measurable_const)]
  simp only [Function.comp_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd, id_eq]

end Map

/-- **Without auxiliary variables, the delay of Lorden is the robust Lorden delay.** For a time `A`
of the observations only, the supremum over the events of the time `k` is the essential supremum of
the conditional expected delay given the first `k` observations, whatever the auxiliary variables
and their filtration are. -/
theorem seededLordenDelay_comp_snd {A : (ℕ → 𝓧) → WithTop ℕ} (hA : Measurable A)
    (𝓖 : Filtration ℕ m𝓢) (π : Measure 𝓢) [IsProbabilityMeasure π]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) [IsProbabilityMeasure Q] :
    seededLordenDelay (fun ω : 𝓢 × (ℕ → 𝓧) ↦ A ω.2) 𝓖 π S₁ Q = lordenDelay A S₁ Q := by
  have hg (k : ℕ) : Measurable fun x : Fin k → 𝓧 ↦
      ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q := by
    fun_prop
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [seededLordenDelay_le_iff_ae (T := fun ω ↦ A ω.2) hS₁ (hA.comp measurable_snd)
    fun k ↦ (hg k).comp measurable_snd, lordenDelay_le_iff]
  refine forall₂_congr fun P hP ↦ forall_congr' fun k ↦ ?_
  have := hS₁ P hP
  -- the conditional expected delay does not depend on the auxiliary variables
  have h := ae_map_iff (μ := π.prod (Measure.pi fun _ : Fin k ↦ P)) measurable_snd.aemeasurable
    (measurableSet_le (hg k) (measurable_const (a := c)))
  rw [measurePreserving_snd.map_eq] at h
  exact h.symm.trans ⟨essSup_le_of_ae_le c, fun hc ↦
    (ENNReal.ae_le_essSup _).mono fun x hx ↦ hx.trans hc⟩

/-- **The delay of Lorden of a time that does not read the observations.** Let `τ` be a measurable
time of auxiliary variables, whose law `π` is a finite measure, and let `S₁` be a set of probability
measures and `Q` a probability measure. If, for every `k` and every event `A` of `𝓖 k`, the integral
of `(τ - k)⁺` over `A` is at most `c * π A`, then the delay of Lorden of `τ` is at most `c`. -/
theorem seededLordenDelay_comp_fst_le [IsFiniteMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {τ : 𝓢 → WithTop ℕ} (hτ : Measurable τ) {c : ℝ≥0∞}
    (h : ∀ k : ℕ, ∀ A : Set 𝓢, MeasurableSet[𝓖 k] A →
      ∫⁻ u in A, (ENat.toENNReal (τ u) - k) ∂π ≤ c * π A) :
    seededLordenDelay (fun ω : 𝓢 × (ℕ → 𝓧) ↦ τ ω.1) 𝓖 π S₁ Q ≤ c := by
  refine (seededLordenDelay_le_iff hS₁).2 fun P hP k A hA ↦ ?_
  have := hS₁ P hP
  have hAm : MeasurableSet A := Filtration.le _ k _ hA
  rw [Measure.prod_apply_symm hAm, ← lintegral_const_mul _ (measurable_measure_prodMk_right hAm),
    ← lintegral_indicator hAm, lintegral_prod_symm _ (by fun_prop)]
  refine lintegral_mono fun x ↦ ?_
  -- for fixed observations `x`, the section of `A` is an event of `𝓖 k`
  rw [Filtration.prod_apply] at hA
  have hx : MeasurableSet[𝓖 k] ((·, x) ⁻¹' A) :=
    (measurable_prodMk_right : Measurable[𝓖 k, (𝓖 k).prod (Filtration.piLT k)] (·, x)) hA
  refine Eq.trans_le ?_ (h k _ hx)
  rw [← lintegral_indicator (𝓖.le k _ hx)]
  exact lintegral_congr fun u ↦ (indicator_comp_right (·, x)).symm

/-- **The delay of Lorden of a time that does not read the observations, as a mean.** Let `τ` be a
measurable time of auxiliary variables, whose law `π` is a probability measure. If, for every `k`
and every event `A` of `𝓖 k`, the integral of `(τ - k)⁺` over `A` is at most `π A` times the mean of
`τ`, then the delay of Lorden of `τ` is the mean of `τ`, for every nonempty set `S₁` of probability
measures and every probability measure `Q`. -/
theorem seededLordenDelay_comp_fst_eq [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁_ne : S₁.Nonempty) {τ : 𝓢 → WithTop ℕ}
    (hτ : Measurable τ)
    (h : ∀ k : ℕ, ∀ A : Set 𝓢, MeasurableSet[𝓖 k] A →
      ∫⁻ u in A, (ENat.toENNReal (τ u) - k) ∂π ≤ (∫⁻ u, ENat.toENNReal (τ u) ∂π) * π A) :
    seededLordenDelay (fun ω : 𝓢 × (ℕ → 𝓧) ↦ τ ω.1) 𝓖 π S₁ Q =
      ∫⁻ u, ENat.toENNReal (τ u) ∂π := by
  obtain ⟨P, hP⟩ := hS₁_ne
  refine (seededLordenDelay_comp_fst_le hS₁ hτ h).antisymm
    (Eq.trans_le ?_ (lintegral_le_seededLordenDelay hP))
  exact (lintegral_toENNReal_comp_fst _ hτ).symm

/-- **The delay of Pollak of a time that does not read the observations, as a mean.** Let `τ` be a
measurable time of auxiliary variables, whose law `π` is a probability measure. If, for every `k`,
the integral of `τ - k` over the event `{k < τ}` is at most the probability of this event times the
mean of `τ`, then the delay of Pollak of `τ` is the mean of `τ`, for every nonempty set `S₁` of
probability measures and every probability measure `Q`. -/
theorem seededPollakDelay_comp_fst_eq [IsProbabilityMeasure π] [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁_ne : S₁.Nonempty) {τ : 𝓢 → WithTop ℕ}
    (hτ : Measurable τ)
    (h : ∀ k : ℕ, ∫⁻ u in {u | (k : WithTop ℕ) < τ u}, (ENat.toENNReal (τ u) - k) ∂π ≤
      (∫⁻ u, ENat.toENNReal (τ u) ∂π) * π {u | (k : WithTop ℕ) < τ u}) :
    seededPollakDelay (fun ω : 𝓢 × (ℕ → 𝓧) ↦ τ ω.1) π S₁ Q = ∫⁻ u, ENat.toENNReal (τ u) ∂π := by
  refine le_antisymm ((seededPollakDelay_le_iff hS₁).2 fun P hP k ↦ ?_) ?_
  · have := hS₁ P hP
    have hs : MeasurableSet {u | (k : WithTop ℕ) < τ u} := measurableSet_lt measurable_const hτ
    -- the event `{k < τ}` of the product is the inverse image of the one of the auxiliary variables
    have hmp := measurePreserving_fst (μ := π) (ν := changeLaw P Q k)
    have hint := hmp.setLIntegral_comp_preimage hs (f := fun u ↦ ENat.toENNReal (τ u) - k)
      (by fun_prop)
    have hmeas := hmp.measure_preimage hs.nullMeasurableSet
    rw [preimage_ofPred_eq] at hint hmeas
    rw [hint, hmeas]
    exact h k
  · obtain ⟨P, hP⟩ := hS₁_ne
    exact (lintegral_toENNReal_comp_fst _ hτ).symm.trans_le (lintegral_le_seededPollakDelay hP)

end ProbabilityTheory
