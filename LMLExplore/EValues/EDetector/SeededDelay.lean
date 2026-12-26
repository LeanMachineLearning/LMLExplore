/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import Mathlib.Probability.ConditionalProbability
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.Process.Stopping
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
* `ProbabilityTheory.seededLordenDelay_le_iff`, `ProbabilityTheory.seededPollakDelay_le_iff`: the
  bounds on the delays, as bounds on integrals over events.
* `ProbabilityTheory.seededLordenDelay_mono_filtration`: the delay of Lorden does not decrease when
  the auxiliary variables are revealed earlier.
* `ProbabilityTheory.seededPollakDelay_le_seededLordenDelay`: the delay of Pollak is at most that of
  Lorden.
* `ProbabilityTheory.lintegral_le_seededPollakDelay`,
  `ProbabilityTheory.lintegral_le_seededLordenDelay`: the delays are at least the expected alarm
  time when all the observations have law `Q`.
* `ProbabilityTheory.seededLordenDelay_comp_snd`: for an alarm that does not read the auxiliary
  variables, the delay of Lorden is `ProbabilityTheory.lordenDelay`.

## Implementation notes

The mean of `f` given an event `A` under `μ` is `∫⁻ ω, f ω ∂μ[|A]`. If `A` has probability `0`, then
`μ[|A]` is the measure `0`, so that `A` does not contribute to the suprema that define the delays.

The definitions are for any measures. The statements that compare or bound the integrals with a
change assume that the pre-change laws (hypothesis `hS₁`) and the post-change law are probability
measures.

The definitions and proofs are adapted from
`EValuesResearch/ForLMLExplore/EValues/EDetector/Seeded.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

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
  exact le_iSup₂_of_le _ (hT.measurableSet_natCast_lt k) le_rfl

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

/-- **Without auxiliary variables, the delay of Lorden is the robust Lorden delay.** For a time `A`
of the observations only, the supremum over the events of the time `k` is the essential supremum of
the conditional expected delay given the first `k` observations, whatever the auxiliary variables
and their filtration are. -/
theorem seededLordenDelay_comp_snd {A : (ℕ → 𝓧) → WithTop ℕ} (hA : Measurable A)
    (𝓖 : Filtration ℕ m𝓢) (π : Measure 𝓢) [IsProbabilityMeasure π]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) [IsProbabilityMeasure Q] :
    seededLordenDelay (fun ω : 𝓢 × (ℕ → 𝓧) ↦ A ω.2) 𝓖 π S₁ Q = lordenDelay A S₁ Q := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  rw [seededLordenDelay_le_iff hS₁, lordenDelay_le_iff]
  refine forall₂_congr fun P hP ↦ forall_congr' fun k ↦ ?_
  have := hS₁ P hP
  have hAm : Measurable fun x ↦ ENat.toENNReal (A x) - k := by fun_prop
  -- the conditional expected delay `g x` given the first `k` observations `x`
  set g : (Fin k → 𝓧) → ℝ≥0∞ := fun x ↦
    ∫⁻ y, (ENat.toENNReal (A (appendSeq x y)) - k) ∂Measure.infinitePi fun _ : ℕ ↦ Q
  have hg : Measurable g := (hAm.comp (measurable_appendSeq k)).lintegral_prod_right'
  have hmp : MeasurePreserving (fun ω : 𝓢 × (ℕ → 𝓧) ↦ initSeg k ω.2)
      (π.prod (Measure.infinitePi fun _ : ℕ ↦ P)) (Measure.pi fun _ : Fin k ↦ P) :=
    (measurePreserving_initSeg (fun _ : ℕ ↦ P) k).comp measurePreserving_snd
  have hB_iff {B : Set (𝓢 × (ℕ → 𝓧))} (hB : MeasurableSet[𝓖.prod Filtration.piLT k] B) :
      ∫⁻ ω in B, (ENat.toENNReal (A ω.2) - k) ∂π.prod (changeLaw P Q k) ≤
          c * π.prod (changeLaw P Q k) B ↔
        ∫⁻ ω in B, g (initSeg k ω.2) ∂π.prod (Measure.infinitePi fun _ : ℕ ↦ P) ≤
          c * π.prod (Measure.infinitePi fun _ : ℕ ↦ P) B := by
    rw [setLIntegral_prod_changeLaw (f := fun ω ↦ ENat.toENNReal (A ω.2) - k) hB
      (hAm.comp measurable_snd), prod_changeLaw_apply_eq_prod_infinitePi hB]
  refine ⟨fun h ↦ ?_, fun h B hB ↦ ?_⟩
  · refine essSup_le_of_ae_le _ (ae_le_of_forall_setLIntegral_le_of_sigmaFinite hg fun D hD _ ↦ ?_)
    -- the event that the first `k` observations are in `D`
    have hB : MeasurableSet[𝓖.prod Filtration.piLT k]
        ((fun ω : 𝓢 × (ℕ → 𝓧) ↦ initSeg k ω.2) ⁻¹' D) :=
      𝓖.measurable_prod_snd Filtration.piLT k (Filtration.measurable_piLT_initSeg le_rfl hD)
    have h1 := (hB_iff hB).1 (h _ hB)
    rwa [hmp.setLIntegral_comp_preimage hD hg, hmp.measure_preimage hD.nullMeasurableSet,
      ← setLIntegral_const] at h1
  · rw [hB_iff hB, ← setLIntegral_const]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    exact (hmp.quasiMeasurePreserving.ae (ENNReal.ae_le_essSup g)).mono fun ω hω ↦ hω.trans h

end ProbabilityTheory
