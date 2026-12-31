/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Probability.ProductMeasure

/-!
# An alarm with infinite robust average run length and finite delay

On a space `𝓧` with measurable diagonal, let the pre-change laws be the point masses, so that the
observations are constant before the change. The alarm raised at the first observation that differs
from the previous one is almost surely never raised without a change, and its robust average run
length is infinite. If the post-change law `Q` is not a point mass, the alarm is raised as soon as
a pair of successive post-change observations differ, after at most `2 / Q ^ 2 {y | y 0 ≠ y 1}`
observations in expectation. A comparison of the delay of an alarm with its own robust average run
length is therefore vacuous for this alarm: the detectability of a change is a statement on the
alarms that are valid at a scale `γ`, as `γ → ∞`.

## Main definitions

* `ProbabilityTheory.valueChangeAlarm ω`: the number of observations up to the first one that
  differs from the previous one, this one included.

## Main statements

* `ProbabilityTheory.isAlarm_valueChangeAlarm`: it is an alarm.
* `ProbabilityTheory.robustARL_valueChangeAlarm_eq_top`: its robust average run length over the
  i.i.d. null of the point masses is infinite.
* `ProbabilityTheory.lordenDelay_valueChangeAlarm_le`,
  `ProbabilityTheory.lordenDelay_valueChangeAlarm_lt_top`: its robust Lorden delay is at most
  `2 / Q ^ 2 {y | y 0 ≠ y 1}` for every pre-change null, and is finite when `Q` is not a point mass.

## Implementation notes

The example is adapted from `Ramdas2026Complete/Ram2026/Example4_18.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `8021b21f454e6fbeca5799b3fe91e6641be177b9`, where it is
stated for `𝓧 = [0, 1]`. The probability `Q ^ 2 {y | y 0 ≠ y 1}` is positive exactly when `Q` is not
a point mass (`MeasureTheory.Measure.pi_setOf_ne_ne_zero_iff`).

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {ω : ℕ → 𝓧}

/-- The number of observations up to the first one that differs from the previous one, this one
included, and `⊤` for a constant sequence [Ram26, Example 4.18]. -/
noncomputable def valueChangeAlarm (ω : ℕ → 𝓧) : WithTop ℕ :=
  Function.hittingAfter (fun n ↦ (ω (n - 1), ω n)) (diagonal 𝓧)ᶜ 1 + 1

/-- The alarm is one plus the first index `n ≥ 1` with `ω (n - 1) ≠ ω n`. -/
theorem valueChangeAlarm_def (ω : ℕ → 𝓧) : valueChangeAlarm ω =
    Function.hittingAfter (fun n ↦ (ω (n - 1), ω n)) (diagonal 𝓧)ᶜ 1 + 1 :=
  (rfl)

/-- The alarm is never raised exactly when successive observations are equal. -/
theorem valueChangeAlarm_eq_top_iff : valueChangeAlarm ω = ⊤ ↔ ∀ n, ω n = ω (n + 1) := by
  rw [valueChangeAlarm_def, WithTop.add_eq_top, or_iff_left WithTop.one_ne_top,
    Function.hittingAfter_eq_top_iff]
  refine ⟨fun h n ↦ by simpa using h (n + 1) (Nat.le_add_left 1 n), fun h n hn ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using h n

/-- If the observations `n` and `n + 1`, counted from `0`, differ, the alarm is raised at the latest
at the second one. -/
theorem valueChangeAlarm_le_of_ne {n : ℕ} (h : ω n ≠ ω (n + 1)) :
    valueChangeAlarm ω ≤ (n + 2 : ℕ) := by
  rw [valueChangeAlarm_def]
  exact add_le_add_left (Function.hittingAfter_le_of_mem (Nat.le_add_left 1 n) (by simpa using h)) 1

variable [MeasurableSpace 𝓧] [MeasurableEq 𝓧]

/-- The number of observations up to the first one that differs from the previous one is an
alarm. -/
theorem isAlarm_valueChangeAlarm :
    IsAlarm (valueChangeAlarm (𝓧 := 𝓧)) Filtration.piLT where
  isStoppingTime := (isStoppingTime_add_one_iff Filtration.piLT_add_one).2
    (Adapted.isStoppingTime_hittingAfter (f := Filtration.piLE)
      (fun n ↦ (Filtration.measurable_piLE_apply (Nat.sub_le n 1)).prodMk
        (Filtration.measurable_piLE_apply le_rfl)) measurableSet_diagonal.compl)
  one_le ω := by
    rw [valueChangeAlarm_def]
    exact le_add_self

/-- **An infinite robust average run length** [Ram26, Example 4.18]: over the i.i.d. null of the
point masses, the alarm raised at the first change of value has infinite robust average run
length. -/
theorem robustARL_valueChangeAlarm_eq_top :
    robustARL valueChangeAlarm (iidNull (range (Measure.dirac : 𝓧 → Measure 𝓧))) = ⊤ := by
  rw [robustARL_iidNull, iInf_range]
  refine iInf_eq_top.2 fun x ↦ ?_
  -- under the i.i.d. law of a point mass, the observations are almost surely constant
  have hT : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac x),
      ENat.toENNReal (valueChangeAlarm ω) = ⊤ :=
    (Measure.ae_forall_apply_infinitePi (fun _ : ℕ ↦ Measure.dirac x) (p := fun _ y ↦ y = x)
      fun _ ↦ (ae_dirac_iff (measurableSet_singleton x)).2 rfl).mono fun ω hω ↦
        ENat.toENNReal_eq_top.2 (valueChangeAlarm_eq_top_iff.2 fun n ↦
          (hω n).trans (hω (n + 1)).symm)
  rw [lintegral_congr_ae hT, lintegral_const, measure_univ, mul_one]

/-- **The delay of the alarm raised at the first change of value** [Ram26, Example 4.18]: for every
pre-change null, its robust Lorden delay under a probability measure `Q` is at most `2 / β`, where
`β` is the probability that two independent draws from `Q` differ. -/
theorem lordenDelay_valueChangeAlarm_le (S₁ : Set (Measure 𝓧)) (Q : Measure 𝓧)
    [IsProbabilityMeasure Q] :
    lordenDelay valueChangeAlarm S₁ Q ≤
      2 / Measure.pi (fun _ : Fin 2 ↦ Q) {y | y 0 ≠ y 1} :=
  lordenDelay_le_iff.2 fun P _ k ↦ essSup_le_of_ae_le _ (ae_of_all _ fun x ↦
    lintegral_toENNReal_appendSeq_sub_le_div Q two_ne_zero
      (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
      fun q y hq ↦ (valueChangeAlarm_le_of_ne (n := k + q * 2) (by
        rw [add_assoc, appendSeq_add, appendSeq_add]
        simpa [seqBlock_apply] using hq)).trans_eq (congrArg _ (by ring)))

/-- **A finite delay** [Ram26, Example 4.18]: the robust Lorden delay of the alarm raised at the
first change of value is finite under every probability measure that is not a point mass. -/
theorem lordenDelay_valueChangeAlarm_lt_top (S₁ : Set (Measure 𝓧)) {Q : Measure 𝓧}
    [IsProbabilityMeasure Q] (hQ : ∀ x, Q ≠ Measure.dirac x) :
    lordenDelay valueChangeAlarm S₁ Q < ⊤ :=
  (lordenDelay_valueChangeAlarm_le S₁ Q).trans_lt
    (ENNReal.div_lt_top ENNReal.ofNat_ne_top ((Measure.pi_setOf_ne_ne_zero_iff Q).2 hQ))

end ProbabilityTheory
