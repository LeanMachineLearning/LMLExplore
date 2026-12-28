/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Measures on a space with one more point

The space `Option α` is `α` with one more point `none`. A measure of mass at most one on `α` is
completed into a probability measure on `Option α`.

## Main statements

* `MeasureTheory.exists_isProbabilityMeasure_comap_some_eq`: a measure of mass at most one on `α` is
  the restriction to `α` of a probability measure on `Option α`.
-/

public section

namespace MeasureTheory

/-- **Completing the mass with one more point.** Every measure `P` of mass at most one on `α` is the
restriction to `α` of a probability measure on `Option α`. -/
theorem exists_isProbabilityMeasure_comap_some_eq {α : Type*} {mα : MeasurableSpace α}
    {P : Measure α} (hP : P Set.univ ≤ 1) :
    ∃ P' : Measure (Option α), IsProbabilityMeasure P' ∧ P'.comap some = P := by
  have hsome := Option.measurableEmbedding_some (X := α)
  -- the missing mass goes to `none`
  refine ⟨P.map some + (1 - P Set.univ) • Measure.dirac none, ⟨?_⟩, ?_⟩
  · simp [Measure.map_apply hsome.measurable MeasurableSet.univ, add_tsub_cancel_of_le hP]
  · have hdirac : (Measure.dirac (none : Option α)).comap some = 0 := by
      ext s hs
      rw [hsome.comap_apply, Measure.dirac_apply' _ (hsome.measurableSet_image' hs)]
      simp
    rw [hsome.comap_add, hsome.comap_map, Measure.comap_smul, hdirac, smul_zero, add_zero]

end MeasureTheory
