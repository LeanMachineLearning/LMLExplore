/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.BrownianMotion.WienerMeasure
import TauCeti.Probability.Process.PathLaw.Continuous

/-!
# Brownian motions and Wiener measure, and the Markov property at a fixed time

A real Brownian motion `B` on a probability space has almost surely continuous paths, but its path
need not be a random element of the space `C(ℝ≥0, ℝ)`. We show that it is almost surely equal to
one, whose law is Wiener measure `TauCeti.wienerMeasure`. The probability of an event of the path
of `B` is thus computed on `C(ℝ≥0, ℝ)`, where the events of the path at uncountably many times are
measurable.

We also give the Markov property at a fixed time `s` in terms of Wiener measure: under it, the path
`t ↦ w (s + t) - w s` after the time `s` is, as an element of `C(ℝ≥0, ℝ)`, independent of the path
until `s`, and the pair of `w s` and of this path has the law `N(0, s) ⊗ W`, for `W` the Wiener
measure.

## Main statements

* `ProbabilityTheory.IsBrownianReal.exists_hasLaw_wienerMeasure`: a real Brownian motion is almost
  surely equal to a random continuous path whose law is Wiener measure.
* `TauCeti.indepFun_shift_wienerMeasure`: the path after `s` is independent of the path until `s`.
* `TauCeti.hasLaw_prodMk_shift_wienerMeasure`: the joint law of the value at `s` and of the path
  after `s`.

## Implementation notes

`ProbabilityTheory.IsPreBrownianReal.indepFun_shift` of Mathlib is the independence for the path
after `s` seen in `ℝ≥0 → ℝ` with the product σ-algebra, for any pre-Brownian motion.
`TauCeti.map_shift_wienerMeasure` is the law of the path after `s`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A real Brownian motion is almost surely equal, at all times, to a random continuous path whose
law is Wiener measure. -/
theorem ProbabilityTheory.IsBrownianReal.exists_hasLaw_wienerMeasure {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∃ F : Ω → C(ℝ≥0, ℝ), HasLaw F TauCeti.wienerMeasure P ∧ ∀ᵐ ω ∂P, ∀ t, F ω t = B t ω := by
  obtain ⟨F, -, hF⟩ := TauCeti.exists_measurable_continuousMap_ae_eq hB.aemeasurable hB.cont
  exact ⟨F, TauCeti.hasLaw_wienerMeasure_iff.2 (hB.toIsPreBrownianReal.congr fun t ↦
    hF.mono fun ω hω ↦ (hω t).symm), hF⟩

namespace TauCeti

/-- **Markov property of Wiener measure at a fixed time.** The path `t ↦ w (s + t) - w s` after the
time `s`, in `C(ℝ≥0, ℝ)`, is independent of the values `w t`, `t ≤ s`. -/
theorem indepFun_shift_wienerMeasure (s : ℝ≥0) :
    IndepFun (fun w : C(ℝ≥0, ℝ) ↦ (⟨fun t ↦ w (s + t) - w s, by fun_prop⟩ : C(ℝ≥0, ℝ)))
      (fun w (t : Set.Iic s) ↦ w t) wienerMeasure := by
  have h := isPreBrownianReal_eval_wienerMeasure.indepFun_shift s
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left h ?_
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact ((measurable_pi_apply t).comp
    (comap_measurable fun (w : C(ℝ≥0, ℝ)) t ↦ w (s + t) - w s)).comap_le

/-- **Markov property of Wiener measure at a fixed time**, in terms of laws. Under Wiener measure,
the pair of the value `w s` and of the path `t ↦ w (s + t) - w s` after the time `s` has the law
`N(0, s) ⊗ W`, for `W` the Wiener measure. -/
theorem hasLaw_prodMk_shift_wienerMeasure (s : ℝ≥0) :
    HasLaw (fun w : C(ℝ≥0, ℝ) ↦ (w s, (⟨fun t ↦ w (s + t) - w s, by fun_prop⟩ : C(ℝ≥0, ℝ))))
      ((gaussianReal 0 s).prod wienerMeasure) wienerMeasure := by
  have hshift : Measurable
      fun w : C(ℝ≥0, ℝ) ↦ (⟨fun t ↦ w (s + t) - w s, by fun_prop⟩ : C(ℝ≥0, ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  exact ((indepFun_shift_wienerMeasure s).comp measurable_id
    (measurable_pi_apply (⟨s, Set.mem_Iic.2 le_rfl⟩ : Set.Iic s))).symm.hasLaw_prod
    (hasLaw_eval_wienerMeasure s) ⟨hshift.aemeasurable, map_shift_wienerMeasure s⟩

end TauCeti
