/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.ProductMeasure
import LMLExplore.MeasureTheory.MeasurableSpace.CountablyGenerated
import LMLExplore.Probability.ProductMeasure
import LMLExplore.Probability.Process.HittingTime
import LMLExplore.Probability.Process.Stopping
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Kernel.Representation

/-!
# Stopping times with auxiliary variables

A stopping time may read auxiliary variables: a point `u` of a space `𝓢`, of law `π`, independent of
the data. If a filtration `𝒢` of `𝓢` says what is revealed of `u` at each time, and `ℱ` is the
filtration of the data on `Ω`, then the stopping times `T : 𝓢 × Ω → WithTop ℕ` with auxiliary
variables are those of the filtration `𝒢.prod ℱ`. For `𝒢 = ⊤`, all the auxiliary variables are known
at the start. The spaces `𝓢` and `Ω` are arbitrary measurable spaces.

**One uniform variable is enough.** The events `{T ≤ n}` read `u` through countably many Boolean
functions of `u`, whose joint law is that of a function of one uniform variable `v` on `[0, 1]`.
This gives a stopping time `T' : [0, 1] × Ω → WithTop ℕ` that reads `v` at the start and that has,
for every fixed point `ω` of `Ω`, the same law as `T`.

**At the start.** If nothing is known of the data at the time `0`, whether `T = 0` depends only on
the auxiliary variables.

**Given the observations.** If the data are a sequence of observations, the probability of `{T ≤ n}`
given the observations is a function of the first `n` observations.

## Main statements

* `MeasureTheory.IsStoppingTime.exists_eq_comp_prodMap_bool`: a stopping time with auxiliary
  variables `u` is a stopping time of `q u` and of the data, for a measurable `q : 𝓢 → ℕ → ℕ → Bool`
  and with `q u` known at the start.
* `MeasureTheory.IsStoppingTime.exists_unitInterval`: one uniform variable known at the start
  replaces the auxiliary variables of a stopping time.
* `MeasureTheory.IsStoppingTime.exists_setOf_le_zero_eq_prod_univ`: if the data are unknown at the
  time `0`, the event that a stopping time with auxiliary variables is `0` is an event of these
  variables.
* `MeasureTheory.IsStoppingTime.exists_measurable_lintegral_pi_eq_measure_le`: the probability given
  the observations that a stopping time with auxiliary variables is at most `n` is a function of the
  first `n` observations, whose mean is the probability that it is at most `n`, for every law of
  independent observations.

## Implementation notes

The statements are adapted from `SeedReduction.lean` and `SeededTest.lean` in
`EValuesResearch/ForLMLExplore/EValues/EDetector/` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, where the data are sequences of observations and the first statement is for alarms.
-/

public section

open ProbabilityTheory Set unitInterval
open scoped ENNReal

namespace MeasureTheory

variable {𝓢 Ω 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {mΩ : MeasurableSpace Ω}
  {m𝓧 : MeasurableSpace 𝓧} {𝒢 : Filtration ℕ m𝓢} {ℱ : Filtration ℕ mΩ}

/-- **A stopping time reads its auxiliary variables through Boolean functions.** If `T` is a
stopping time of the auxiliary variables `u`, revealed along a filtration `𝒢`, and of the data, then
`T (u, ω) = T' (q u, ω)` for a measurable map `q : 𝓢 → ℕ → ℕ → Bool` and a stopping time `T'` of
`q u`, known at the start, and of the data. -/
theorem IsStoppingTime.exists_eq_comp_prodMap_bool {T : 𝓢 × Ω → WithTop ℕ}
    (hT : IsStoppingTime (𝒢.prod ℱ) T) :
    ∃ (q : 𝓢 → ℕ → ℕ → Bool) (T' : (ℕ → ℕ → Bool) × Ω → WithTop ℕ), Measurable q ∧
      IsStoppingTime ((⊤ : Filtration ℕ MeasurableSpace.pi).prod ℱ) T' ∧
      T = T' ∘ Prod.map q id := by
  have hTn (n : ℕ) : MeasurableSet[m𝓢.prod (ℱ n)] {p | T p ≤ n} := by
    have h := hT.measurableSet_le_natCast n
    rw [Filtration.prod_apply] at h
    exact MeasurableSpace.prod_mono (𝒢.le n) le_rfl _ h
  -- the event `{T ≤ n}` reads the auxiliary variables through Boolean functions `q n`
  choose q A hq hA hTA using fun n ↦ (hTn n).exists_eq_preimage_prodMap_bool
  let B (n : ℕ) : Set ((ℕ → ℕ → Bool) × Ω) := Prod.map (fun z ↦ z n) id ⁻¹' A n
  have hB (n : ℕ) : MeasurableSet[(⊤ : Filtration ℕ MeasurableSpace.pi).prod ℱ n] (B n) :=
    Filtration.measurable_prod_prodMap (ℱ := (⊤ : Filtration ℕ MeasurableSpace.pi)) (ℱ' := ⊤)
      (𝒢 := ℱ) (𝒢' := ℱ) (measurable_pi_apply n) measurable_id
      (by rw [Filtration.prod_apply]; exact hA n)
  -- `T'` is the first time `n` at which the event `B n` occurs
  refine ⟨fun u n ↦ q n u, hittingAfter (fun n ↦ (B n).indicator fun _ ↦ (1 : ℝ)) {1} 0,
    .of_eval hq, Adapted.isStoppingTime_hittingAfter (fun n ↦ measurable_const.indicator (hB n))
      (measurableSet_singleton _), funext fun ω ↦ ?_⟩
  refine (hittingAfter_apply_eq_of_forall_mem_iff (by simp) fun n _ ↦ ?_).symm
  have h : T ω ≤ n ↔ Prod.map (q n) id ω ∈ A n := Set.ext_iff.1 (hTA n) ω
  by_cases hn : (q n ω.1, ω.2) ∈ A n <;> simp [h, B, hn, Prod.map]

/-- **One uniform variable known at the start replaces any auxiliary variables.** Let `T` be a
stopping time that reads auxiliary variables of law `π`, revealed along a filtration `𝒢`. Then some
stopping time `T'` reads, instead, one variable known at the start and uniform on `[0, 1]`, and has
the same law as `T` for every fixed point `ω` of the space of the data. -/
theorem IsStoppingTime.exists_unitInterval {T : 𝓢 × Ω → WithTop ℕ}
    (hT : IsStoppingTime (𝒢.prod ℱ) T) (π : Measure 𝓢) [IsProbabilityMeasure π] :
    ∃ T' : I × Ω → WithTop ℕ,
      IsStoppingTime ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod ℱ) T' ∧
        ∀ ω, volume.map (fun v ↦ T' (v, ω)) = π.map fun u ↦ T (u, ω) := by
  obtain ⟨q, T', hq, hT', rfl⟩ := hT.exists_eq_comp_prodMap_bool
  -- the Boolean functions of `u` have the law of a function `r` of a uniform variable
  obtain ⟨r, hr, hrq⟩ := (π.map q).exists_measurable_map_eq
  refine ⟨T' ∘ Prod.map r id,
    hT'.comp fun n ↦ Filtration.measurable_prod_prodMap hr measurable_id, fun ω ↦ ?_⟩
  have hident : IdentDistrib r q volume π := ⟨hr.aemeasurable, hq.aemeasurable, hrq⟩
  exact (hident.comp (hT'.measurable'.comp (measurable_prodMk_right (y := ω)))).map_eq

/-- **Whether a stopping time with auxiliary variables stops at the time `0` depends only on the
auxiliary variables**, if nothing is known of the data at the time `0`: the event `{T ≤ 0}` is
`A ×ˢ univ`, for an event `A` of the time `0` of the filtration `𝒢` along which the auxiliary
variables are revealed. -/
theorem IsStoppingTime.exists_setOf_le_zero_eq_prod_univ {T : 𝓢 × Ω → WithTop ℕ}
    (hT : IsStoppingTime (𝒢.prod ℱ) T) (hℱ : ℱ 0 = ⊥) :
    ∃ A : Set 𝓢, MeasurableSet[𝒢 0] A ∧ {p | T p ≤ 0} = A ×ˢ univ := by
  have h := hT.measurableSet_le_natCast 0
  -- the σ-algebra of the time `0` is that of the first coordinate
  rw [Filtration.prod_apply, hℱ, MeasurableSpace.prod] at h
  rw [MeasurableSpace.comap_bot, sup_bot_eq, Nat.cast_zero] at h
  obtain ⟨A, hA, hAT⟩ := h
  exact ⟨A, hA, hAT.symm.trans prod_univ.symm⟩

/-- **Given the observations, a stopping time with auxiliary variables is at most `n` with a
probability that is a function of the first `n` observations.** Let `τ` be a stopping time of
auxiliary variables of law `π`, revealed along a filtration `𝒢`, and of a sequence of observations.
Some measurable function `φ ≤ 1` of `n` observations is, at the first `n` terms of every sequence
`x`, the probability of `{u | τ (u, x) ≤ n}`. For every law of independent observations that are
independent of the auxiliary variables, its mean is the probability of `{τ ≤ n}`. -/
theorem IsStoppingTime.exists_measurable_lintegral_pi_eq_measure_le {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsStoppingTime (𝒢.prod Filtration.piLT) τ) (π : Measure 𝓢) [IsZeroOrProbabilityMeasure π]
    (n : ℕ) :
    ∃ φ : (Fin n → 𝓧) → ℝ≥0∞, Measurable φ ∧ φ ≤ 1 ∧
      (∀ x : ℕ → 𝓧, φ (initSeg n x) = π {u | τ (u, x) ≤ n}) ∧
      ∀ (μ : ℕ → Measure 𝓧) [∀ k, IsProbabilityMeasure (μ k)],
        ∫⁻ x, φ x ∂Measure.pi (fun i : Fin n ↦ μ i) =
          π.prod (Measure.infinitePi μ) {ω | τ ω ≤ n} := by
  have h := hτ.measurableSet_le_natCast n
  rw [Filtration.prod_apply] at h
  exact exists_measurable_lintegral_pi_eq_prod_infinitePi π
    (MeasurableSpace.prod_mono (𝒢.le n) le_rfl _ h)

end MeasureTheory
