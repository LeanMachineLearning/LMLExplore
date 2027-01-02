/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.MeasureTheory.Measure.UniformlyAC
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Regular
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The weak closure of a set of measures

Let `𝓨` be a topological space whose open sets are measurable. The weak closure of a set `S` of
measures on `𝓨` is the closure of the set of its finite members in the space of the finite measures,
with the topology of weak convergence: the convergence of the integrals of the bounded continuous
functions. The total mass is weakly continuous, so the members of the weak closure of a set of
probability measures are probability measures. On a compact Hausdorff space with its Borel
σ-algebra, the weak closure of a set of measures of bounded mass is compact. The weak closure of a
set of measures that is uniformly absolutely continuous with respect to an outer regular measure has
the same property, for instance on a pseudo-metrizable space with its Borel σ-algebra.

The pointwise closure of `LMLExplore.EValues.Null.PointwiseClosure` is for countable spaces, and
asks only for the convergence of the masses of the points: mass can escape to infinity. Along a
continuous map to a discrete space, the masses of the fibers are weakly continuous, and the images
of the members of the weak closure of `S` are in the pointwise closure of the image of `S`.

## Main definitions

* `ProbabilityTheory.weakClosure S`: the closure of the set of the finite members of `S`, for the
  topology of weak convergence.

## Main statements

* `ProbabilityTheory.forall_mem_weakClosure_of_isClosed`: a property of the members of `S` that
  defines a closed set of finite measures holds for the members of the weak closure.
* `ProbabilityTheory.coe_mem_weakClosure_iff_exists_seq`: on a separable pseudo-metrizable space,
  the members of the weak closure are the weak limits of the sequences of finite members of `S`.
* `ProbabilityTheory.measure_univ_le_of_mem_weakClosure`,
  `ProbabilityTheory.measure_univ_eq_of_mem_weakClosure`,
  `ProbabilityTheory.isProbabilityMeasure_of_mem_weakClosure`: the members of the weak closure of a
  set of measures of mass at most `c`, of mass `c`, or of probability measures, are such measures.
* `ProbabilityTheory.isCompact_setOfPred_mem_weakClosure`: on a compact Hausdorff space with its
  Borel σ-algebra, the weak closure of a set of measures of mass at most `c < ∞` is compact.
* `MeasureTheory.UniformlyAC.weakClosure`: on a space with Mathlib's property
  `HasOuterApproxClosed`, the weak closure of a set of measures that is uniformly absolutely
  continuous with respect to an outer regular measure has the same property.
* `ProbabilityTheory.map_mem_pointwiseClosure_of_mem_weakClosure`: along a continuous map to a
  discrete space with measurable singletons, the images of the members of the weak closure of `S`
  are in the pointwise closure of the image of `S`.

## Implementation notes

The weak closure is a set of measures, as the nulls and `ProbabilityTheory.pointwiseClosure`, and
not a set of `FiniteMeasure`s. The members of `S` that are not finite measures do not contribute to
it.

Adapted from `EValuesResearch/Results/ExplicitEProcesses/Refining.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the closure is taken among the probability
measures on the product of the sets of cells of a sequence of finite partitions.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} [TopologicalSpace 𝓨] [OpensMeasurableSpace 𝓨]
  {S : Set (Measure 𝓨)} {R : Measure 𝓨}

/-- The **weak closure** of a set `S` of measures: the closure, in the space of the finite measures
with the topology of weak convergence, of the set of the finite members of `S`. -/
noncomputable def weakClosure (S : Set (Measure 𝓨)) : Set (Measure 𝓨) :=
  (fun R : FiniteMeasure 𝓨 ↦ (R : Measure 𝓨)) '' closure {R | (R : Measure 𝓨) ∈ S}

/-- The members of the weak closure of `S` are the finite measures in the closure of the set of the
finite members of `S`. -/
theorem mem_weakClosure_iff : R ∈ weakClosure S ↔
    ∃ R' ∈ closure {P : FiniteMeasure 𝓨 | (P : Measure 𝓨) ∈ S}, (R' : Measure 𝓨) = R :=
  Iff.rfl

/-- A finite measure is in the weak closure of `S` exactly when it is in the closure of the set of
the finite members of `S`, for the topology of weak convergence. -/
@[simp]
theorem coe_mem_weakClosure_iff {R : FiniteMeasure 𝓨} : (R : Measure 𝓨) ∈ weakClosure S ↔
    R ∈ closure {P : FiniteMeasure 𝓨 | (P : Measure 𝓨) ∈ S} :=
  FiniteMeasure.toMeasure_injective.mem_set_image

/-- The members of the weak closure are finite measures. -/
theorem isFiniteMeasure_of_mem_weakClosure (hR : R ∈ weakClosure S) : IsFiniteMeasure R := by
  obtain ⟨R, -, rfl⟩ := mem_weakClosure_iff.1 hR
  infer_instance

/-- **Closed conditions pass to the weak closure.** A property of the members of `S` that defines a
closed set of finite measures, for the topology of weak convergence, holds for the members of the
weak closure of `S`. -/
theorem forall_mem_weakClosure_of_isClosed {p : Measure 𝓨 → Prop}
    (hp : IsClosed {R : FiniteMeasure 𝓨 | p R}) (h : ∀ P ∈ S, p P) : ∀ R ∈ weakClosure S, p R := by
  intro R hR
  obtain ⟨R', hR', rfl⟩ := mem_weakClosure_iff.1 hR
  exact closure_minimal (t := {R : FiniteMeasure 𝓨 | p R}) (fun P hP ↦ h P hP) hp hR'

/-- A set of finite measures is contained in its weak closure. -/
theorem subset_weakClosure (hS : ∀ P ∈ S, IsFiniteMeasure P) : S ⊆ weakClosure S :=
  fun P hP ↦ mem_weakClosure_iff.2 ⟨⟨P, hS P hP⟩, subset_closure hP, rfl⟩

/-- The weak closure is monotone. -/
@[gcongr]
theorem weakClosure_mono {T : Set (Measure 𝓨)} (h : S ⊆ T) : weakClosure S ⊆ weakClosure T :=
  image_mono (closure_mono fun _ hR ↦ h hR)

/-- The weak closure of the empty set is empty. -/
@[simp]
theorem weakClosure_empty : weakClosure (∅ : Set (Measure 𝓨)) = ∅ := by
  ext R
  simp [mem_weakClosure_iff]

/-- The weak closure is closed for the weak closure. -/
@[simp]
theorem weakClosure_weakClosure : weakClosure (weakClosure S) = weakClosure S :=
  Subset.antisymm
    (forall_mem_weakClosure_of_isClosed (by simp [isClosed_closure]) fun _ hP ↦ hP)
    (subset_weakClosure fun _ ↦ isFiniteMeasure_of_mem_weakClosure)

/-- On a separable pseudo-metrizable space, a finite measure is in the weak closure of `S` exactly
when it is the weak limit of a sequence of finite members of `S`. -/
theorem coe_mem_weakClosure_iff_exists_seq [TopologicalSpace.PseudoMetrizableSpace 𝓨]
    [TopologicalSpace.SeparableSpace 𝓨] {R : FiniteMeasure 𝓨} :
    (R : Measure 𝓨) ∈ weakClosure S ↔
      ∃ P : ℕ → FiniteMeasure 𝓨, (∀ k, (P k : Measure 𝓨) ∈ S) ∧ Tendsto P atTop (𝓝 R) := by
  simp only [coe_mem_weakClosure_iff, mem_closure_iff_seq_limit, mem_ofPred_eq]

/-- The members of the weak closure of a set of measures of mass at most `c` have mass at most
`c`. -/
theorem measure_univ_le_of_mem_weakClosure {c : ℝ≥0∞} (hS : ∀ P ∈ S, P univ ≤ c)
    (hR : R ∈ weakClosure S) : R univ ≤ c :=
  forall_mem_weakClosure_of_isClosed (p := fun R ↦ R univ ≤ c)
    (isClosed_le (FiniteMeasure.continuous_measure_of_isClopen isClopen_univ) continuous_const)
    hS R hR

/-- The members of the weak closure of a set of measures of mass `c` have mass `c`. -/
theorem measure_univ_eq_of_mem_weakClosure {c : ℝ≥0∞} (hS : ∀ P ∈ S, P univ = c)
    (hR : R ∈ weakClosure S) : R univ = c :=
  forall_mem_weakClosure_of_isClosed (p := fun R ↦ R univ = c)
    (isClosed_eq (FiniteMeasure.continuous_measure_of_isClopen isClopen_univ) continuous_const)
    hS R hR

/-- The weak closure of a set of probability measures consists of probability measures. -/
theorem isProbabilityMeasure_of_mem_weakClosure (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hR : R ∈ weakClosure S) : IsProbabilityMeasure R :=
  ⟨measure_univ_eq_of_mem_weakClosure (fun P hP ↦ (hS P hP).measure_univ) hR⟩

/-- **Compactness of the weak closure.** On a compact Hausdorff space with its Borel σ-algebra, for
measures of mass at most `c < ∞`, the weak closure is a compact set of finite measures. -/
theorem isCompact_setOfPred_mem_weakClosure [CompactSpace 𝓨] [T2Space 𝓨] [BorelSpace 𝓨] {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ c) :
    IsCompact {R : FiniteMeasure 𝓨 | (R : Measure 𝓨) ∈ weakClosure S} := by
  simp only [coe_mem_weakClosure_iff, ofPred_mem_eq]
  refine (isCompact_setOfPred_finiteMeasure_le_of_compactSpace 𝓨 c.toNNReal).of_isClosed_subset
    isClosed_closure (closure_minimal (fun P hP ↦ ?_)
      (isClosed_le FiniteMeasure.continuous_mass continuous_const))
  rw [mem_ofPred_eq, ← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal hc]
  exact hS P hP

/-- **Uniform absolute continuity passes to the weak closure.** Let `m` be an outer regular measure
on a space with the property `HasOuterApproxClosed`, for instance a finite measure on a
pseudo-metrizable space with its Borel σ-algebra. If a set of measures is uniformly absolutely
continuous with respect to `m`, then so is its weak closure. -/
theorem _root_.MeasureTheory.UniformlyAC.weakClosure [HasOuterApproxClosed 𝓨] {m : Measure 𝓨}
    [m.OuterRegular] (h : UniformlyAC S {m}) : UniformlyAC (weakClosure S) {m} := by
  rw [uniformlyAC_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := h ε hε
  obtain ⟨δ', hδ', hδδ'⟩ := exists_between hδ
  refine ⟨δ', hδ', fun s _ hms R hR ↦ ?_⟩
  -- an open set of small measure that contains `s`, whose mass under `R` is at most `ε`
  obtain ⟨U, hsU, hU, hmU⟩ := s.exists_isOpen_lt_of_lt δ ((hms m rfl).trans_lt hδδ')
  refine (measure_mono hsU).trans (forall_mem_weakClosure_of_isClosed (p := fun R ↦ R U ≤ ε)
    ((FiniteMeasure.lowerSemicontinuous_apply_of_isOpen hU).isClosed_preimage ε)
    (h U hU.measurableSet ?_) R hR)
  rintro _ rfl
  exact hmU.le

/-- Let `g` be a continuous map to a discrete space. The image by `g` of a member of the weak
closure of `S` is in the pointwise closure of the image of `S`. -/
theorem map_mem_pointwiseClosure_of_mem_weakClosure {ι : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {g : 𝓨 → ι}
    (hg : Continuous g) (hR : R ∈ weakClosure S) : R.map g ∈ pointwiseClosure (mapNull g S) := by
  have hgm : Measurable g := fun s _ ↦ ((isOpen_discrete s).preimage hg).measurableSet
  have h (P : Measure 𝓨) (a : ι) : P.map g {a} = P (g ⁻¹' {a}) :=
    Measure.map_apply hgm (measurableSet_singleton a)
  refine forall_mem_weakClosure_of_isClosed (p := fun R ↦ R.map g ∈ pointwiseClosure (mapNull g S))
    ?_ (fun P hP ↦ subset_pointwiseClosure (map_mem_mapNull hP)) R hR
  simp only [mem_pointwiseClosure_iff, h]
  exact isClosed_closure.preimage (continuous_pi fun a ↦
    FiniteMeasure.continuous_measure_of_isClopen ((isClopen_discrete {a}).preimage hg))

end ProbabilityTheory
