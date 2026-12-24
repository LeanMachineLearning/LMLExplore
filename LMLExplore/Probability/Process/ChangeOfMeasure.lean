/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppedValue

/-!
# Change of measure at a stopping time

Let `μ` and `ν` be measures on a space with a filtration `ℱ` indexed by a countable partial order,
and let `Z` be a process such that, on the σ-algebra `ℱ i` of every time `i`, the measure of density
`Z i` with respect to `ν` is `μ`. Then for a stopping time `τ`, which may be infinite, the value
`Z_τ` of `Z` at `τ` is a density of `μ` with respect to `ν` on the σ-algebra of `τ` and the event
`{τ ≠ ⊤}`. If on every `ℱ i` the measure of density `Z i` is only at most `μ`, as for the
Radon–Nikodym derivatives of the restrictions of `μ` and `ν` to the `ℱ i`, without absolute
continuity, then the measure of density `Z_τ` is at most `μ` on the σ-algebra of `τ` and the event
`{τ ≠ ⊤}`.

With `MeasureTheory.lintegral_mul_le_lintegral_of_trim_withDensity_le` and
`MeasureTheory.lintegral_mul_eq_lintegral_of_trim_withDensity_eq`, these comparisons of measures
give `∫⁻ ω in {τ ≠ ⊤}, Y ω * Z_τ ω ∂ν ≤ ∫⁻ ω in {τ ≠ ⊤}, Y ω ∂μ`, or the equality, for the functions
`Y : Ω → ℝ≥0∞` that are measurable for the σ-algebra of `τ`.

Statlib's `MeasureTheory.trim_stoppingTime_eq_withDensity` is the equality for a stopping time with
values in `ℕ`.

## Main statements

* `MeasureTheory.IsStoppingTime.trim_withDensity_stoppedValue_le`: the inequality.
* `MeasureTheory.IsStoppingTime.trim_withDensity_stoppedValue_eq`: the equality.

## Implementation notes

The decomposition over the values of the stopping time is adapted from the proof of
`setLIntegral_stoppedValue_mul_wordProb_div_le` in
`EValuesResearch/ForLMLExplore/Probability/Process/WordProb.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which is about the probabilities of the first
letters of a sequence.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.IsStoppingTime

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [PartialOrder ι] [Countable ι] [Nonempty ι]
  {ℱ : Filtration ι mΩ} {μ ν : Measure Ω} {Z : ι → Ω → ℝ≥0∞} {τ : Ω → WithTop ι}

/-- For an event `s` of the σ-algebra of a stopping time `τ`, the measure of `s ∩ {τ ≠ ⊤}` with
density the value at `τ` of a process `Z` is the sum over `i` of the measures of `s ∩ {τ = i}` with
density `Z i`, where `s ∩ {τ = i}` is an event of time `i`. -/
private lemma trim_withDensity_stoppedValue_apply (hτ : IsStoppingTime ℱ τ) (ν : Measure Ω)
    (Z : ι → Ω → ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet[hτ.measurableSpace] s) :
    ((ν.restrict {ω | τ ω ≠ ⊤}).withDensity (stoppedValue Z τ)).trim hτ.measurableSpace_le s =
      ∑' i, (ν.withDensity (Z i)).trim (ℱ.le i) (s ∩ {ω | τ ω = i}) := by
  have hsi (i : ι) : MeasurableSet[ℱ i] (s ∩ {ω | τ ω = i}) := by
    have h := (((hτ.measurableSet s).1 hs).2 i).inter (hτ.measurableSet_eq_of_countable i)
    have h_eq : {ω | τ ω ≤ i} ∩ {ω | τ ω = i} = {ω | τ ω = i} :=
      inter_eq_self_of_subset_right fun ω hω ↦ le_of_eq hω
    rwa [inter_assoc, h_eq] at h
  have hsi' (i : ι) : MeasurableSet (s ∩ {ω | τ ω = i}) := ℱ.le i _ (hsi i)
  have h_union : s ∩ {ω | τ ω ≠ ⊤} = ⋃ i : ι, s ∩ {ω | τ ω = i} := by
    ext ω
    simp [WithTop.ne_top_iff_exists, eq_comm]
  have h_disj : Pairwise (Function.onFun Disjoint fun i : ι ↦ s ∩ {ω | τ ω = i}) := fun i j hij ↦
    disjoint_left.2 fun ω hi hj ↦ hij (WithTop.coe_injective (hi.2.symm.trans hj.2))
  rw [trim_measurableSet_eq _ hs, withDensity_apply _ (hτ.measurableSpace_le _ hs),
    Measure.restrict_restrict (hτ.measurableSpace_le _ hs)]
  rw [h_union, lintegral_iUnion hsi' h_disj]
  refine tsum_congr fun i ↦ ?_
  rw [trim_measurableSet_eq _ (hsi i), withDensity_apply _ (hsi' i)]
  exact setLIntegral_congr_fun (hsi' i) fun ω hω ↦ stoppedValue_of_eq hω.2

/-- For an event `s` of the σ-algebra of a stopping time `τ`, the measure of `s ∩ {τ ≠ ⊤}` is the
sum over `i` of the measures of the events `s ∩ {τ = i}` of time `i`. -/
private lemma trim_restrict_ne_top_apply (hτ : IsStoppingTime ℱ τ) (μ : Measure Ω) {s : Set Ω}
    (hs : MeasurableSet[hτ.measurableSpace] s) :
    (μ.restrict {ω | τ ω ≠ ⊤}).trim hτ.measurableSpace_le s =
      ∑' i, μ.trim (ℱ.le i) (s ∩ {ω | τ ω = i}) := by
  -- the case `Z = 1` of `trim_withDensity_stoppedValue_apply`
  have h1 : stoppedValue (fun _ : ι ↦ (1 : Ω → ℝ≥0∞)) τ = 1 := by
    ext ω
    simp [stoppedValue]
  simpa only [h1, withDensity_one] using
    trim_withDensity_stoppedValue_apply hτ μ (fun _ ↦ 1) hs

/-- **Change of measure at a stopping time, without absolute continuity.** Let `Z` be a process
such that, on the σ-algebra `ℱ i` of every time `i`, the measure of density `Z i` with respect to
`ν` is at most `μ`. Then for a stopping time `τ`, on the σ-algebra of `τ` and the event `{τ ≠ ⊤}`,
the measure of density the value of `Z` at `τ` with respect to `ν` is at most `μ`. -/
theorem trim_withDensity_stoppedValue_le (hτ : IsStoppingTime ℱ τ)
    (h : ∀ i, (ν.withDensity (Z i)).trim (ℱ.le i) ≤ μ.trim (ℱ.le i)) :
    ((ν.restrict {ω | τ ω ≠ ⊤}).withDensity (stoppedValue Z τ)).trim hτ.measurableSpace_le ≤
      (μ.restrict {ω | τ ω ≠ ⊤}).trim hτ.measurableSpace_le := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [trim_withDensity_stoppedValue_apply hτ ν Z hs, trim_restrict_ne_top_apply hτ μ hs]
  exact tsum_le_tsum fun i ↦ h i _

/-- **Change of measure at a stopping time.** Let `Z` be a process such that, on the σ-algebra `ℱ i`
of every time `i`, the measure of density `Z i` with respect to `ν` is `μ`. Then for a stopping time
`τ`, on the σ-algebra of `τ` and the event `{τ ≠ ⊤}`, the measure of density the value of `Z` at
`τ` with respect to `ν` is `μ`. -/
theorem trim_withDensity_stoppedValue_eq (hτ : IsStoppingTime ℱ τ)
    (h : ∀ i, (ν.withDensity (Z i)).trim (ℱ.le i) = μ.trim (ℱ.le i)) :
    ((ν.restrict {ω | τ ω ≠ ⊤}).withDensity (stoppedValue Z τ)).trim hτ.measurableSpace_le =
      (μ.restrict {ω | τ ω ≠ ⊤}).trim hτ.measurableSpace_le := by
  refine @Measure.ext _ hτ.measurableSpace _ _ fun s hs ↦ ?_
  simp_rw [trim_withDensity_stoppedValue_apply hτ ν Z hs, trim_restrict_ne_top_apply hτ μ hs, h]

end MeasureTheory.IsStoppingTime
