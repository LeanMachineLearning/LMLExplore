/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.Seeded.Delay
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import LMLExplore.Probability.Process.AuxiliaryVariables
import LMLExplore.Probability.ProductMeasure
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Kernel.Representation

/-!
# Reducing the auxiliary variables of an alarm

An alarm `T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ` may read a point `u` of a measurable space `𝓢`, of law `π`,
that is independent of the observations and revealed along a filtration `𝓖` of `𝓢`:
`IsAlarm T (𝓖.prod Filtration.piLT)` [EVR26, Notes 60 and 61]. This file proves two reductions, for
arbitrary measurable spaces `𝓢` and `𝓧`.

**One uniform variable is enough.** Some alarm that reads one variable, uniform on `[0, 1]` and
known at the start, has the same law as `T` for every fixed sequence of observations. For every set
`S₁` of pre-change laws and every post-change law `Q`, it has the same robust average run length
`ProbabilityTheory.robustARL` and the same delay of Pollak `ProbabilityTheory.seededPollakDelay`.
The delay of Lorden `ProbabilityTheory.seededLordenDelay` also depends on the times at which the
auxiliary variables are revealed: the new alarm has the delay that `T` has when all its auxiliary
variables are known at the start. This is an upper bound on the delay of `T` for the filtration `𝓖`,
by `ProbabilityTheory.seededLordenDelay_mono_filtration`.

**The auxiliary variables can be part of the observations.** Let the observations be the pairs
`(U_i, X_i)`, where the `U_i` are i.i.d. of law `π` and independent of the `X_i`. An alarm that
reads its auxiliary variables in `U_0` does not need auxiliary variables: no alarm is raised at the
time `0`, before the first observation. The bipolar rate does not change when the laws `P` are
replaced by `π.prod P` (`ProbabilityTheory.bipolarRate_prod_left`), so a bound on the alarms without
auxiliary variables that depends on the bipolar rate only holds with auxiliary variables.

## Main definitions

* `ProbabilityTheory.seedOfObs`: for a sequence of pairs, the first coordinate of its first term and
  the sequence of the second coordinates.

## Main statements

* `ProbabilityTheory.IsAlarm.exists_unitInterval`: one uniform variable known at the start replaces
  the auxiliary variables of an alarm.
* `ProbabilityTheory.measurePreserving_seedOfObs`: the law of `seedOfObs` for independent pairs with
  first coordinates of law `π`, independent of the second ones.
* `ProbabilityTheory.lintegral_comp_seedOfObs`: a random time with auxiliary variables has the same
  mean when it reads them in the first of independent pairs.
* `ProbabilityTheory.mapNull_seedOfObs_iidNull`: the image by `seedOfObs` of the null of the i.i.d.
  laws of the pairs is the null of the alarms with auxiliary variables.
* `ProbabilityTheory.IsAlarm.comp_seedOfObs`: an alarm with auxiliary variables is, through
  `seedOfObs`, an alarm of the pairs without auxiliary variables.

## Implementation notes

The definition and the statements are adapted from `SeedReduction.lean` and
`SeedInObservations.lean` in `EValuesResearch/ForLMLExplore/EValues/EDetector/` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the delay of Lorden is not considered and
the second reduction is for i.i.d. observations.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Notes 60 and 61.
-/

public section

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓧 : MeasurableSpace 𝓧} {𝓖 : Filtration ℕ m𝓢}
  {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ}

/-! ### One uniform variable -/

/-- **One uniform variable known at the start replaces the auxiliary variables of an alarm.** Let
`T` be an alarm that reads auxiliary variables of law `π`, a probability measure, revealed along a
filtration `𝓖`. Then some alarm `T'` reads, instead, one variable known at the start and uniform on
`[0, 1]`, with the following properties.

* It has the same law as `T` for every fixed sequence `x` of observations.
* For every set `S₁` of probability measures, it has the same robust average run length as `T` under
  the i.i.d. laws of `S₁`.
* For every such `S₁` and every probability measure `Q`, it has the same delay of Pollak as `T`, and
  the delay of Lorden that `T` has when all its auxiliary variables are known at the start. -/
theorem IsAlarm.exists_unitInterval (hT : IsAlarm T (𝓖.prod Filtration.piLT)) (π : Measure 𝓢)
    [IsProbabilityMeasure π] :
    ∃ T' : I × (ℕ → 𝓧) → WithTop ℕ,
      IsAlarm T' ((⊤ : Filtration ℕ Subtype.instMeasurableSpace).prod Filtration.piLT) ∧
      (∀ x, volume.map (fun v ↦ T' (v, x)) = π.map fun u ↦ T (u, x)) ∧
      ∀ S₁ : Set (Measure 𝓧), (∀ P ∈ S₁, IsProbabilityMeasure P) →
        robustARL T' (image2 Measure.prod {volume} (iidNull S₁)) =
            robustARL T (image2 Measure.prod {π} (iidNull S₁)) ∧
          ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
            seededPollakDelay T' volume S₁ Q = seededPollakDelay T π S₁ Q ∧
              seededLordenDelay T' ⊤ volume S₁ Q = seededLordenDelay T ⊤ π S₁ Q := by
  obtain ⟨q, A, hq, hA, hTA⟩ := hT.isStoppingTime.exists_eq_comp_prodMap_bool
  -- the maximum of `A` and `1` is an alarm, through which `T` reads `q u`
  have hB : IsAlarm (fun ω ↦ max (A ω) 1)
      ((⊤ : Filtration ℕ MeasurableSpace.pi).prod Filtration.piLT) := hA.isAlarm_max_one
  obtain rfl : T = (fun ω ↦ max (A ω) 1) ∘ Prod.map q id := funext fun ω ↦ by
    simpa [hTA] using hT.one_le ω
  set B : (ℕ → ℕ → Bool) × (ℕ → 𝓧) → WithTop ℕ := fun ω ↦ max (A ω) 1
  have hBm : Measurable B := hB.isStoppingTime.measurable'
  -- the Boolean functions of `u` have the law of a function `r` of a uniform variable
  obtain ⟨r, hr, hrq⟩ := (π.map q).exists_measurable_map_eq
  refine ⟨B ∘ Prod.map r id,
    hB.comp fun n ↦ Filtration.measurable_prod_prodMap hr measurable_id, fun x ↦ ?_,
    fun S₁ hS₁ ↦ ⟨?_, fun Q _ ↦ ⟨?_, ?_⟩⟩⟩
  · have hident : IdentDistrib r q volume π := ⟨hr.aemeasurable, hq.aemeasurable, hrq⟩
    exact (hident.comp (hBm.comp (measurable_prodMk_right (y := x)))).map_eq
  · have hS (μ) (hμ : μ ∈ iidNull S₁) : SFinite μ :=
      have := isProbabilityMeasure_of_mem_iidNull hS₁ μ hμ
      inferInstance
    rw [robustARL_comp_prodMap (by rintro _ rfl; infer_instance) hS hBm hr,
      robustARL_comp_prodMap (by rintro _ rfl; infer_instance) hS hBm hq, mapNull_singleton,
      mapNull_singleton, hrq]
  · rw [seededPollakDelay_comp_prodMap hS₁ hBm hr, seededPollakDelay_comp_prodMap hS₁ hBm hq, hrq]
  · rw [seededLordenDelay_top_comp_prodMap hS₁ hBm hr,
      seededLordenDelay_top_comp_prodMap hS₁ hBm hq, hrq]

/-! ### Auxiliary variables in the observations -/

/-- For a sequence of pairs `(u i, x i)`, the pair of `u 0` and of the sequence `x`: an alarm with
auxiliary variables reads them in the first observation. -/
def seedOfObs (ω : ℕ → 𝓢 × 𝓧) : 𝓢 × (ℕ → 𝓧) := ((ω 0).1, fun i ↦ (ω i).2)

/-- `seedOfObs ω` is the first coordinate of `ω 0` and the sequence of the second coordinates. -/
@[simp]
theorem seedOfObs_apply (ω : ℕ → 𝓢 × 𝓧) : seedOfObs ω = ((ω 0).1, fun i ↦ (ω i).2) :=
  (rfl)

/-- Reading the auxiliary variables in the first observation is measurable. -/
@[fun_prop]
theorem measurable_seedOfObs : Measurable (seedOfObs : (ℕ → 𝓢 × 𝓧) → 𝓢 × (ℕ → 𝓧)) := by
  unfold seedOfObs
  fun_prop

/-- **The law of the auxiliary variables of the first observation and of the observations.** For
independent pairs, the `i`-th one of law `π.prod (μ i)` with `π` and `μ i` probability measures, the
first coordinate of the first pair has law `π` and is independent of the sequence of the second
coordinates, which are independent of laws `μ i`. -/
theorem measurePreserving_seedOfObs (π : Measure 𝓢) [IsProbabilityMeasure π] (μ : ℕ → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving seedOfObs (Measure.infinitePi fun i ↦ π.prod (μ i))
      (π.prod (Measure.infinitePi μ)) :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ π) 0).prod (.id _)).comp
    (measurePreserving_arrowProdEquivProdArrow_infinitePi (fun _ ↦ π) μ)

/-- A random time with auxiliary variables has the same mean when it reads them in the first of
independent pairs. -/
theorem lintegral_comp_seedOfObs (π : Measure 𝓢) [IsProbabilityMeasure π] (μ : ℕ → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] (hT : Measurable T) :
    ∫⁻ ω, ENat.toENNReal (T (seedOfObs ω)) ∂Measure.infinitePi (fun i ↦ π.prod (μ i)) =
      ∫⁻ ω, ENat.toENNReal (T ω) ∂π.prod (Measure.infinitePi μ) :=
  (measurePreserving_seedOfObs π μ).lintegral_comp
    (f := fun ω ↦ ENat.toENNReal (T ω)) (Measurable.of_discrete.comp hT)

/-- For sets `S₀` and `S₁` of probability measures, the image by `seedOfObs` of the i.i.d. laws of
the pairs of law `π.prod P`, for `π ∈ S₀` and `P ∈ S₁`, is the set of the laws of auxiliary
variables of law `π` and of independent i.i.d. observations of law `P`. -/
theorem mapNull_seedOfObs_iidNull {S₀ : Set (Measure 𝓢)} {S₁ : Set (Measure 𝓧)}
    (hS₀ : ∀ π ∈ S₀, IsProbabilityMeasure π) (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    mapNull seedOfObs (iidNull (image2 Measure.prod S₀ S₁)) =
      image2 Measure.prod S₀ (iidNull S₁) := by
  rw [iidNull_def, iidNull_def, image2_image_right, image_image2, ← image_uncurry_prod,
    ← image_uncurry_prod]
  refine mapNull_image ?_
  rintro ⟨π, P⟩ ⟨hπ, hP⟩
  have := hS₀ π hπ
  have := hS₁ P hP
  exact (measurePreserving_seedOfObs π fun _ ↦ P).map_eq

/-- What an alarm knows at a time `n ≠ 0`, with all its auxiliary variables known at the start, is
known after `n` observations of pairs when it reads the auxiliary variables in the first one. -/
theorem measurable_piLT_seedOfObs {n : ℕ} (hn : n ≠ 0) :
    Measurable[Filtration.piLT n, (⊤ : Filtration ℕ m𝓢).prod Filtration.piLT n]
      (seedOfObs : (ℕ → 𝓢 × 𝓧) → 𝓢 × (ℕ → 𝓧)) := by
  have hobs (i : ℕ) (hi : i < n) : Measurable[Filtration.piLT n] fun ω : ℕ → 𝓢 × 𝓧 ↦ ω i :=
    Filtration.measurable_piLT_apply hi
  rw [Filtration.prod_apply]
  exact (measurable_fst.comp (hobs 0 (Nat.pos_of_ne_zero hn))).prodMk
    (Filtration.measurable_piLT_iff.2 fun i hi ↦ measurable_snd.comp (hobs i hi))

/-- **An alarm with auxiliary variables is an alarm of the observations to which auxiliary variables
are added**: it reads its auxiliary variables in the first observation. -/
theorem IsAlarm.comp_seedOfObs (hT : IsAlarm T (𝓖.prod Filtration.piLT)) :
    IsAlarm (T ∘ seedOfObs) Filtration.piLT := by
  refine ⟨fun n ↦ ?_, fun ω ↦ hT.one_le _⟩
  rcases eq_or_ne n 0 with rfl | hn
  · -- no alarm is raised at the time `0`
    refine MeasurableSet.congr (MeasurableSpace.measurableSet_empty _) (Eq.symm ?_)
    exact eq_empty_of_forall_notMem fun ω hω ↦
      (zero_lt_one.trans_le (hT.one_le (seedOfObs ω))).not_ge hω
  · exact measurable_piLT_seedOfObs hn
      (Filtration.prod_mono le_top le_rfl n _ (hT.isStoppingTime n))

end ProbabilityTheory
