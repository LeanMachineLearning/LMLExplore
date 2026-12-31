/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.Probability.Kernel.ClosedClass.Basic
public import TauCeti.Probability.Process.MarkovChain

import LMLExplore.Probability.Process.Filtration
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Ergodicity of the shift for a stationary Markov chain

Let `κ` be a Markov kernel with a finite invariant measure `π`. The shift of the sequences preserves
the law `markovChainLaw π κ` of the chain started from `π`
(`ProbabilityTheory.Kernel.Invariant.measurePreserving_shift_markovChainLaw` in Tau Ceti). This file
characterizes the chains for which the shift is ergodic.

On any measurable space, the shift is ergodic if and only if every measurable closed set of states
is null or of full measure for `π`. On a countable space with measurable singletons and for `π ≠ 0`,
the condition is that the states charged by `π` form one communicating class. The states of mass `0`
play no role: the chain may have other classes, transient or recurrent. The chain may be periodic.

## Main statements

In the namespace `ProbabilityTheory.Kernel.Invariant`:

* `ae_eq_integral_markovChainLaw_dirac_of_comp_shift_ae_eq`: an integrable function `f` of the path
  that is almost everywhere invariant by the shift is a function of the initial state: at almost
  every path `ω`, it is the mean of `f` for the chain started at `ω 0`.
* `ae_mem_iff_ae_mem_markovChainLaw_dirac`: for a measurable set `A` of paths that is almost
  everywhere invariant by the shift, almost every path `ω` lies in `A` if and only if the chain
  started at `ω 0` lies almost surely in `A`.
* `ergodic_shift_markovChainLaw_iff_forall_isClosedSet`: the shift is ergodic if and only if every
  measurable closed set of states is null or of full measure.
* `ergodic_shift_markovChainLaw_iff_forall_reaches`: on a countable space with measurable
  singletons, the shift is ergodic if and only if every state of nonzero mass reaches every state of
  nonzero mass.
* `ergodic_shift_markovChainLaw_iff_exists_communicatingClass_eq`: on a countable space with
  measurable singletons and for `π ≠ 0`, the shift is ergodic if and only if the states of nonzero
  mass form one communicating class.

## Implementation notes

By the Markov property, the conditional mean of an invariant function `f` given the first `n + 1`
states is `h (ω n)`, where `h x` is the mean of `f` for the chain started at `x`. As the chain is
stationary, the distance in `L¹` from `h (ω n)` to `f` does not depend on `n`, and it tends to `0`
by Lévy's upward theorem, so it is `0`. An invariant event `A` is then almost surely the event that
the chain starts in the set of the states from which `A` is almost sure, and this set is closed.

This file is adapted from `EValuesResearch/ForLMLExplore/Probability/MarkovChain/ErgodicShift.lean`
in `RemyDegenne/evalues_research` at commit `6db2ef6`, which proves that the shift is ergodic for a
chain that is irreducible on the whole space.
-/

public section

open Filter MeasureTheory TauCeti.Probability
open scoped Topology

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
  [IsFiniteMeasure π]

/-- **The invariant functions of a stationary Markov chain are functions of the initial state.** Let
`f` be a function of the path that is integrable for the law of the chain started from a finite
invariant measure `π`. If `f` is almost everywhere invariant by the shift, then at almost every path
`ω` it is equal to the mean of `f` for the chain started at `ω 0`. -/
theorem Invariant.ae_eq_integral_markovChainLaw_dirac_of_comp_shift_ae_eq (hπ : κ.Invariant π)
    {f : (ℕ → S) → ℝ} (hf : Integrable f (markovChainLaw π κ))
    (hfs : f ∘ shift S =ᵐ[markovChainLaw π κ] f) :
    f =ᵐ[markovChainLaw π κ] fun ω ↦ ∫ ω', f ω' ∂markovChainLaw (Measure.dirac (ω 0)) κ := by
  set P := markovChainLaw π κ
  set h : (ℕ → S) → ℝ := fun ω ↦ ∫ ω', f ω' ∂markovChainLaw (Measure.dirac (ω 0)) κ
  have hT : MeasurePreserving (shift S) P P := hπ.measurePreserving_shift_markovChainLaw
  have hfn (n : ℕ) : f ∘ (shift S)^[n] =ᵐ[P] f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ, ← Function.comp_assoc]
      exact (hT.quasiMeasurePreserving.ae_eq_comp ih).trans hfs
  -- Step 1: the conditional mean of `f` given the states up to time `n` is `h` at the shifted path
  have hcond (n : ℕ) : P[f | Filtration.piLE n] =ᵐ[P] h ∘ (shift S)^[n] := by
    have hint : Integrable f (markovChainLaw ((κ ^ n : Kernel S S) ∘ₘ π) κ) := by
      rwa [(hπ.pow n).def]
    refine (condExp_congr_ae (hfn n).symm).trans ?_
    simpa [h, Function.comp_def] using Measure.condExp_shift_iterate_markovChainLaw π κ n hint
  -- Step 2: the distance in `L¹` from this conditional mean to `f` does not depend on `n`
  have hhf : AEStronglyMeasurable (h - f) P :=
    (integrable_condExp.aestronglyMeasurable.congr (hcond 0)).sub hf.aestronglyMeasurable
  have hnorm (n : ℕ) : eLpNorm (P[f | Filtration.piLE n] - f) 1 P = eLpNorm (h - f) 1 P := by
    rw [← eLpNorm_comp_measurePreserving hhf (hT.iterate n)]
    exact eLpNorm_congr_ae ((hcond n).sub (hfn n).symm)
  -- Step 3: this distance tends to `0`, so that `h = f` almost everywhere
  have hlim := tendsto_eLpNorm_condExp (μ := P) (ℱ := Filtration.piLE) f
  have hlim' : Tendsto (fun _ : ℕ ↦ eLpNorm (h - f) 1 P) atTop (𝓝 0) := by
    refine hlim.congr fun n ↦ ?_
    rw [← hnorm n, Filtration.iSup_piLE]
    exact eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub
      (condExp_of_aestronglyMeasurable' le_rfl hf.aestronglyMeasurable hf))
  have h0 := tendsto_nhds_unique tendsto_const_nhds hlim'
  exact ((sub_ae_eq_zero _ _).1 ((eLpNorm_eq_zero_iff one_ne_zero).1 h0)).symm

/-- **The invariant events of a stationary Markov chain are determined by the initial state.** If a
measurable set `A` of paths is almost everywhere invariant by the shift, for the law of the chain
started from a finite invariant measure `π`, then almost every path `ω` lies in `A` if and only if
the chain started at `ω 0` lies almost surely in `A`. -/
theorem Invariant.ae_mem_iff_ae_mem_markovChainLaw_dirac (hπ : κ.Invariant π) {A : Set (ℕ → S)}
    (hA : MeasurableSet A) (hAs : shift S ⁻¹' A =ᵐ[markovChainLaw π κ] A) :
    ∀ᵐ ω ∂markovChainLaw π κ, ω ∈ A ↔ ∀ᵐ ω' ∂markovChainLaw (Measure.dirac (ω 0)) κ, ω' ∈ A := by
  have hinv : A.indicator (1 : (ℕ → S) → ℝ) ∘ shift S =ᵐ[markovChainLaw π κ] A.indicator 1 := by
    filter_upwards [indicator_ae_eq_of_ae_eq_set (f := (1 : (ℕ → S) → ℝ)) hAs] with ω hω
    rwa [Function.comp_apply, ← Set.indicator_comp_right, Pi.one_comp]
  filter_upwards [hπ.ae_eq_integral_markovChainLaw_dirac_of_comp_shift_ae_eq
    ((integrable_const (1 : ℝ)).indicator hA) hinv] with ω hω
  have hreal : (markovChainLaw (Measure.dirac (ω 0)) κ).real A = A.indicator 1 ω :=
    (integral_indicator_one hA).symm.trans hω.symm
  refine Iff.trans ?_ (mem_ae_iff_prob_eq_one hA).symm
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, hreal, Set.indicator_eq_one_iff_mem]

omit [IsFiniteMeasure π] in
/-- The states from which the chain lies almost surely in a measurable set `A` of paths invariant by
the shift form a closed set. -/
private lemma isClosedSet_setOf_ae_mem {A : Set (ℕ → S)} (hA : MeasurableSet A)
    (hAs : shift S ⁻¹' A = A) :
    κ.IsClosedSet {x | ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∈ A} := by
  refine (isClosedSet_def _ _).2 fun x hx ↦ ?_
  -- the path shifted by one step is almost surely in `A`, and it is the chain started from `κ x`
  have h : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac x) κ).map (shift S), ω ∈ A := by
    rw [Set.mem_ofPred_eq, ← hAs] at hx
    exact (mem_ae_map_iff measurable_shift.aemeasurable hA).2 hx
  have hshift := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) κ 1
  rw [Function.iterate_one, pow_one, Measure.dirac_bind κ.measurable] at hshift
  rw [hshift, Measure.markovChainLaw_eq_comp] at h
  refine mem_ae_iff.1 ?_
  filter_upwards [Measure.ae_ae_of_ae_comp h] with y hy
  simpa only [markovChainKernel_apply] using hy

/-- **Ergodicity of a stationary Markov chain, on any measurable space.** For a Markov kernel with a
finite invariant measure `π`, the shift is ergodic for the law of the chain started from `π` if and
only if every measurable closed set of states is null or of full measure for `π`. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_forall_isClosedSet (hπ : κ.Invariant π) :
    Ergodic (shift S) (markovChainLaw π κ) ↔
      ∀ s, MeasurableSet s → κ.IsClosedSet s → π s = 0 ∨ π sᶜ = 0 := by
  set P := markovChainLaw π κ
  have hP0 : MeasurePreserving (fun ω : ℕ → S ↦ ω 0) P π :=
    ⟨measurable_pi_apply 0, markovChainLaw_map_eval_zero π κ⟩
  refine ⟨fun herg s hs hcl ↦ ?_, fun H ↦ ?_⟩
  · -- the event that the chain starts in `s` is almost surely included in its preimage
    set E := (fun ω : ℕ → S ↦ ω 0) ⁻¹' s
    have hE : E ≤ᵐ[P] shift S ⁻¹' E := by
      -- `E \ shift S ⁻¹' E` is by definition the event `ω 0 ∈ s`, `ω 1 ∈ sᶜ`
      refine ae_subset.2 ((Measure.markovChainLaw_inter_preimage_eval_add π κ 0 1
        (Filtration.measurable_piLE_apply le_rfl hs) hs.compl).trans ?_)
      rw [pow_one]
      exact setLIntegral_eq_zero (hP0.measurable hs) fun ω hω ↦ (isClosedSet_def κ s).1 hcl _ hω
    have h := herg.ae_empty_or_univ_of_ae_le_preimage (hP0.measurable hs).nullMeasurableSet hE
    rw [← hP0.measure_preimage hs.nullMeasurableSet,
      ← hP0.measure_preimage hs.compl.nullMeasurableSet]
    simpa using h
  · refine .of_preimage_eq hπ.measurePreserving_shift_markovChainLaw fun A hA hAs ↦ ?_
    -- an invariant event `A` is almost surely the event that the chain starts in `s`
    set s := {x | ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω ∈ A} with hs_def
    have hs : MeasurableSet s := by
      simp only [hs_def, ae_iff, ← markovChainKernel_apply]
      exact κ.markovChainKernel.measurable_coe hA.compl (measurableSet_singleton 0)
    have hAE : ∀ᵐ ω ∂P, ω ∈ A ↔ ω 0 ∈ s := by
      simpa only [hs_def, Set.mem_ofPred_eq] using
        hπ.ae_mem_iff_ae_mem_markovChainLaw_dirac hA (.of_eq hAs)
    rw [eventuallyEmptyOrUniv_iff]
    rcases H s hs (isClosedSet_setOf_ae_mem hA hAs) with h | h
    · right
      filter_upwards [hAE, hP0.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 h)]
        with ω hω hωs using mt hω.1 hωs
    · left
      filter_upwards [hAE, hP0.quasiMeasurePreserving.ae (mem_ae_iff.2 h)]
        with ω hω hωs using hω.2 hωs

section Countable

variable [Countable S] [MeasurableSingletonClass S]

/-- **Ergodicity of a stationary Markov chain on a countable space**, state by state: for a Markov
kernel on a countable space with measurable singletons, with a finite invariant measure `π`, the
shift is ergodic for the law of the chain started from `π` if and only if every state of nonzero
mass for `π` reaches every state of nonzero mass. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_forall_reaches (hπ : κ.Invariant π) :
    Ergodic (shift S) (markovChainLaw π κ) ↔
      ∀ x y, π {x} ≠ 0 → π {y} ≠ 0 → κ.Reaches x y := by
  rw [hπ.ergodic_shift_markovChainLaw_iff_forall_isClosedSet]
  refine ⟨fun H x y hx hy ↦ ?_, fun H s hs hcl ↦ ?_⟩
  · -- the states that `x` reaches form a closed set, which contains `x`
    have hcl : κ.IsClosedSet {z | κ.Reaches x z} :=
      isClosedSet_iff_forall_reaches_mem.2 fun _ hz _ hzw ↦ hz.trans hzw
    have h := (H _ (Set.to_countable _).measurableSet hcl).resolve_left fun h ↦
      hx (measure_mono_null (Set.singleton_subset_iff.2 (Reaches.refl x)) h)
    exact ae_iff_of_countable.1 (mem_ae_iff.2 h) y hy
  · by_cases hxs : ∃ x ∈ s, π {x} ≠ 0
    · obtain ⟨x, hxs, hx⟩ := hxs
      exact .inr (mem_ae_iff.1 (ae_iff_of_countable.2 fun y hy ↦
        hcl.mem_of_reaches hs hxs (H x y hx hy)))
    · exact .inl (measure_eq_zero_iff_ae_notMem.2 (ae_iff_of_countable.2 fun x hx hxs' ↦
        hxs ⟨x, hxs', hx⟩))

/-- **Ergodicity of a stationary Markov chain on a countable space.** For a Markov kernel on a
countable space with measurable singletons, with a nonzero finite invariant measure `π`, for
instance an invariant probability measure, the shift is ergodic for the law of the chain started
from `π` if and only if the states of nonzero mass for `π` form one communicating class. -/
theorem Invariant.ergodic_shift_markovChainLaw_iff_exists_communicatingClass_eq [NeZero π]
    (hπ : κ.Invariant π) :
    Ergodic (shift S) (markovChainLaw π κ) ↔
      ∃ x, κ.communicatingClass x = {y | π {y} ≠ 0} := by
  rw [hπ.ergodic_shift_markovChainLaw_iff_forall_reaches]
  refine ⟨fun H ↦ ?_, fun ⟨x, hx⟩ y z hy hz ↦ ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, π {x} ≠ 0 := by
      by_contra! h
      exact NeZero.ne π (Measure.ext_of_singleton (by simpa using h))
    refine ⟨x, Set.ext fun y ↦ ?_⟩
    rw [mem_communicatingClass_iff, communicates_def]
    exact ⟨fun h ↦ (hπ.apply_singleton_pos_of_reaches (pos_iff_ne_zero.2 hx) h.1).ne',
      fun hy ↦ ⟨H x y hx hy, H y x hy hx⟩⟩
  · have hxy : κ.Communicates x y := (mem_communicatingClass_iff x y).1 (hx ▸ hy)
    have hxz : κ.Communicates x z := (mem_communicatingClass_iff x z).1 (hx ▸ hz)
    exact ((communicates_def y z).1 (hxy.symm.trans hxz)).1

end Countable

end ProbabilityTheory.Kernel
