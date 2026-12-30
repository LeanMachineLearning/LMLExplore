/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
import LMLExplore.EValues.EProcess.Closure
import LMLExplore.MeasureTheory.Measure.WithDensity

/-!
# E-processes that are exact at a time

Let `E` be an e-process for a null `S`, and `P ∈ S` a law under which its value at a time `N` has
expectation at least `1`, hence equal to `1`. The value at the stopping time equal to `n ≤ N` on an
event `A` of `ℱ n` and to `N` off `A` has expectation at most `1`, so that `∫ E n ≤ ∫ E N` on `A`:
`E n` is at most the conditional expectation of `E N`.

If moreover `E N` is at least the likelihood ratio of a probability measure `Q` to `P` on `ℱ N`,
and `1 / E n` has mean at most `1` under `Q`, as when `E n` is a numeraire against `Q`, then `E n`
is the likelihood ratio of `Q` to `P` on `ℱ n`. Here `P` can be a mixture of members of the null,
which has the same e-processes, and an equality of the integrals of `E n` and `E N` on `A` under the
mixture is an equality under almost every component.

## Main statements

* `ProbabilityTheory.IsEProcess.setLIntegral_le_of_one_le_lintegral`: `∫⁻ E n ≤ ∫⁻ E N` on the
  events of `ℱ n`, under a member of the null with `1 ≤ ∫⁻ E N`.
* `ProbabilityTheory.IsEProcess.setLIntegral_eq_of_forall_le`: if `E N` is at least the likelihood
  ratio of `Q` at the time `N`, and `1 / E n` has mean at most `1` under `Q`, then `E n` is the
  likelihood ratio of `Q` at the time `n`.
* `ProbabilityTheory.IsEProcess.ae_setLIntegral_eq_of_bind`: from an equality under a mixture to
  almost every component.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory.IsEProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}
  {E : ℕ → Ω → ℝ≥0∞} {n N : ℕ} {P Q : Measure Ω} {A : Set Ω}

/-- **An e-process that is exact at the time `N`.** Let `E` be an e-process for a null `S`, and let
`P ∈ S` satisfy `1 ≤ ∫⁻ E N ∂P`. Then `∫⁻ E n ∂P ≤ ∫⁻ E N ∂P` on every event of `ℱ n`, for
`n ≤ N`. -/
theorem setLIntegral_le_of_one_le_lintegral (hE : IsEProcess E ℱ S) (hP : P ∈ S)
    (hN : 1 ≤ ∫⁻ ω, E N ω ∂P) (hnN : n ≤ N) (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, E n ω ∂P ≤ ∫⁻ ω in A, E N ω ∂P := by
  classical
  have hA' : MeasurableSet A := ℱ.le n A hA
  -- the stopping time equal to `n` on `A` and to `N` off `A`
  set τ : Ω → WithTop ℕ := A.piecewise (fun _ ↦ n) fun _ ↦ N with hτ
  have hE1 : ∫⁻ ω, stoppedValue E τ ω ∂P ≤ 1 :=
    (hE.isEVar_stoppedValue_of_le (isStoppingTime_piecewise_const (mod_cast hnN) hA) (N := N)
      fun ω ↦ by by_cases hω : ω ∈ A <;> simp [hω, hnN]).lintegral_le_one hP
  rw [← lintegral_add_compl _ hA',
    setLIntegral_congr_fun hA' (g := E n) fun ω hω ↦ by simp [stoppedValue, hτ, hω],
    setLIntegral_congr_fun hA'.compl (g := E N) fun ω hω ↦ by
      simp [stoppedValue, hτ, notMem_of_mem_compl hω]] at hE1
  have hfin : ∫⁻ ω in Aᶜ, E N ω ∂P ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((setLIntegral_le_lintegral _ _).trans ((hE.isEVar N).lintegral_le_one hP))
  exact (ENNReal.add_le_add_iff_right hfin).1
    (hE1.trans (hN.trans_eq (lintegral_add_compl _ hA').symm))

/-- **From a likelihood ratio at the time `N` to one at the time `n ≤ N`.** Let `E` be an e-process
for a null `S`, let `P ∈ S` and `Q` be probability measures, with `Q B ≤ ∫⁻ E N ∂P` on every event
`B` of `ℱ N`. If `P ≪ Q` on `ℱ n`, and `E n` is `Q`-almost surely finite with
`∫⁻ (E n)⁻¹ ∂Q ≤ 1`, then `E n` is the likelihood ratio of `Q` to `P` on `ℱ n`:
`∫⁻ E n ∂P = Q A` on every event `A` of `ℱ n`. -/
theorem setLIntegral_eq_of_forall_le [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hE : IsEProcess E ℱ S) (hP : P ∈ S) (hPQ : P.trim (ℱ.le n) ≪ Q.trim (ℱ.le n))
    (hN : ∀ B, MeasurableSet[ℱ N] B → Q B ≤ ∫⁻ ω in B, E N ω ∂P) (hnN : n ≤ N)
    (h_top : ∀ᵐ ω ∂Q, E n ω ≠ ∞) (h_inv : ∫⁻ ω, (E n ω)⁻¹ ∂Q ≤ 1) (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, E n ω ∂P = Q A := by
  have hEn : Measurable[ℱ n] (E n) := hE.adapted n
  -- the inequality at the time `N` is an equality, since the masses of `B` and `Bᶜ` sum to one
  have hNQ {B : Set Ω} (hB : MeasurableSet[ℱ N] B) : ∫⁻ ω in B, E N ω ∂P ≤ Q B := by
    have hB' : MeasurableSet B := ℱ.le N B hB
    refine (ENNReal.add_le_add_iff_right (measure_ne_top Q Bᶜ)).1 ?_
    calc ∫⁻ ω in B, E N ω ∂P + Q Bᶜ
    _ ≤ ∫⁻ ω in B, E N ω ∂P + ∫⁻ ω in Bᶜ, E N ω ∂P := by gcongr; exact hN _ hB.compl
    _ ≤ 1 := by
      rw [lintegral_add_compl _ hB']
      exact (hE.isEVar N).lintegral_le_one hP
    _ = Q B + Q Bᶜ := (prob_add_prob_compl hB').symm
  -- so on `ℱ n` the measure of density `E n` is at most `Q`, and `1 / E n` gives the equality
  have key : (P.trim (ℱ.le n)).withDensity (E n) = Q.trim (ℱ.le n) := by
    refine withDensity_eq_of_le_of_lintegral_inv_le hPQ hEn.aemeasurable ?_ ?_ ?_
    · rwa [ae_iff, trim_measurableSet_eq]
      exact (hEn (measurableSet_singleton ∞)).compl.compl
    · refine Measure.le_iff.2 fun B hB ↦ ?_
      rw [withDensity_apply _ hB, setLIntegral_trim _ hEn hB, trim_measurableSet_eq _ hB]
      exact (hE.setLIntegral_le_of_one_le_lintegral hP
        (by simpa using hN univ MeasurableSet.univ) hnN hB).trans (hNQ (ℱ.mono hnN _ hB))
    · rwa [lintegral_trim _ (f := fun ω ↦ (E n ω)⁻¹) hEn.inv,
        trim_measurableSet_eq _ MeasurableSet.univ, measure_univ]
  rw [← setLIntegral_trim (ℱ.le n) hEn hA, ← withDensity_apply _ hA, key,
    trim_measurableSet_eq _ hA]

/-- **Almost every component of a mixture.** Let `E` be an e-process for a null `S`, `κ` a
measurable family of measures and `π` a probability measure with `κ θ ∈ S` for `π`-almost every
`θ`, such that `E N` has expectation at least `1` under the mixture `π.bind κ`. If
`∫⁻ E N ≤ ∫⁻ E n` on an event `A` of `ℱ n` under the mixture, for `n ≤ N`, then the two integrals
are equal under `κ θ` for `π`-almost every `θ`. -/
theorem ae_setLIntegral_eq_of_bind {Θ : Type*} {mΘ : MeasurableSpace Θ} {π : Measure Θ}
    [IsProbabilityMeasure π] {κ : Θ → Measure Ω} (hE : IsEProcess E ℱ S) (hκ : Measurable κ)
    (hκS : ∀ᵐ θ ∂π, κ θ ∈ S) (hN : 1 ≤ ∫⁻ ω, E N ω ∂(π.bind κ)) (hnN : n ≤ N)
    (hA : MeasurableSet[ℱ n] A)
    (h : ∫⁻ ω in A, E N ω ∂(π.bind κ) ≤ ∫⁻ ω in A, E n ω ∂(π.bind κ)) :
    ∀ᵐ θ ∂π, ∫⁻ ω in A, E n ω ∂(κ θ) = ∫⁻ ω in A, E N ω ∂(κ θ) := by
  have hA' : MeasurableSet A := ℱ.le n A hA
  have hmeas (k : ℕ) : Measurable (A.indicator (E k)) := (hE.measurable k).indicator hA'
  have hκm (k : ℕ) : Measurable fun θ ↦ ∫⁻ ω in A, E k ω ∂(κ θ) := by
    simp only [← lintegral_indicator hA']
    exact (Measure.measurable_lintegral (hmeas k)).comp hκ
  have hcomp (k : ℕ) : ∫⁻ ω in A, E k ω ∂(π.bind κ) = ∫⁻ θ, ∫⁻ ω in A, E k ω ∂(κ θ) ∂π := by
    simp only [← lintegral_indicator hA']
    exact Measure.lintegral_bind hκ.aemeasurable (hmeas k).aemeasurable
  -- the expectation of `E N` is one under almost every component
  have h1 : (fun θ ↦ ∫⁻ ω, E N ω ∂(κ θ)) =ᵐ[π] fun _ ↦ 1 := by
    have hle : (fun θ ↦ ∫⁻ ω, E N ω ∂(κ θ)) ≤ᵐ[π] fun _ ↦ 1 :=
      hκS.mono fun θ hθ ↦ (hE.isEVar N).lintegral_le_one hθ
    rw [Measure.lintegral_bind hκ.aemeasurable (hE.measurable N).aemeasurable] at hN
    exact ae_eq_of_ae_le_of_lintegral_le hle
      (ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae hle).trans (by simp)))
      aemeasurable_const (by simpa using hN)
  have hle : (fun θ ↦ ∫⁻ ω in A, E n ω ∂(κ θ)) ≤ᵐ[π] fun θ ↦ ∫⁻ ω in A, E N ω ∂(κ θ) := by
    filter_upwards [hκS, h1] with θ hθ h1θ
    exact hE.setLIntegral_le_of_one_le_lintegral hθ h1θ.ge hnN hA
  refine ae_eq_of_ae_le_of_lintegral_le hle ?_ (hκm N).aemeasurable (by rwa [← hcomp, ← hcomp])
  rw [← hcomp]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top ((setLIntegral_le_lintegral _ _).trans
    (((hE.singleton_comp (κ := ⟨κ, hκ⟩) hκS).isEVar n).lintegral_le_one rfl))

end ProbabilityTheory.IsEProcess
