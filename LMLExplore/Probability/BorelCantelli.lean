/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.BorelCantelli

/-!
# The second Borel–Cantelli lemma for independent random variables

Mathlib's second Borel–Cantelli lemma `ProbabilityTheory.measure_limsup_eq_one` is about
independent measurable sets `s n` with `∑' n, μ (s n) = ∞`, and gives the measure of their upper
limit. This file states it for events `{X n ∈ s n}` of independent random variables, which need
only be almost everywhere measurable, with a conclusion that holds almost surely.

## Main statements

* `ProbabilityTheory.iIndepFun.ae_frequently_mem_of_tsum_eq_top`: if the random variables `X n` are
  independent and `∑' n, P (X n ∈ s n) = ∞`, then almost surely `X n ∈ s n` for infinitely many `n`.

## Implementation notes

Adapted from `EValuesResearch/ForLMLExplore/Probability/Independence/IteratedLogarithm.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the variables are the sums over the blocks
of an i.i.d. sequence.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-- **The second Borel–Cantelli lemma for independent random variables.** If the almost everywhere
measurable random variables `X n` are independent, the sets `s n` are measurable and
`∑' n, P (X n ⁻¹' s n) = ∞`, then almost surely `X n ω ∈ s n` for infinitely many `n`. -/
theorem iIndepFun.ae_frequently_mem_of_tsum_eq_top {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {X : ∀ n, Ω → β n}
    (hX : iIndepFun X P) (mX : ∀ n, AEMeasurable (X n) P) {s : ∀ n, Set (β n)}
    (hs : ∀ n, MeasurableSet (s n)) (hsum : ∑' n, P (X n ⁻¹' s n) = ∞) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω ∈ s n := by
  have := hX.isProbabilityMeasure
  -- the events of the measurable versions `Y n` of the variables
  set Y : ∀ n, Ω → β n := fun n ↦ (mX n).mk (X n)
  have hXY (n : ℕ) : X n =ᵐ[P] Y n := (mX n).ae_eq_mk
  have hms (n : ℕ) : MeasurableSet (Y n ⁻¹' s n) := (mX n).measurable_mk (hs n)
  have hind : iIndepSet (fun n ↦ Y n ⁻¹' s n) P :=
    (iIndepSet_iff_meas_biInter hms).2 fun _ ↦
      (hX.congr hXY).meas_biInter fun n _ ↦ ⟨s n, hs n, rfl⟩
  have hsum' : ∑' n, P (Y n ⁻¹' s n) = ∞ := by
    rw [← hsum]
    exact tsum_congr fun n ↦ measure_congr ((hXY n).symm.preimage (s n))
  have hlim : ∀ᵐ ω ∂P, ω ∈ limsup (fun n ↦ Y n ⁻¹' s n) atTop :=
    (mem_ae_iff_prob_eq_one (.measurableSet_limsup hms)).2 (measure_limsup_eq_one hms hind hsum')
  filter_upwards [hlim, ae_all_iff.2 hXY] with ω hω hXYω
  simpa only [mem_limsup_iff_frequently_mem, Set.mem_preimage, hXYω] using hω

end ProbabilityTheory
