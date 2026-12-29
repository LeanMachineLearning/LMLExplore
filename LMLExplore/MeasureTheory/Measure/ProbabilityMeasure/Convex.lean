/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Weak continuity of convex combinations of probability measures

For weights `a + b = 1`, the convex combination `a • P + b • Q` of two probability measures
(`MeasureTheory.ProbabilityMeasure.convexComb`) is a continuous function of `(P, Q)` for the
topology of weak convergence.

## Main statements

* `Continuous.probabilityMeasure_convexComb`: the convex combinations of two weakly continuous
  families of probability measures form a weakly continuous family.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- The convex combinations, with fixed weights, of two weakly continuous families of probability
measures form a weakly continuous family. -/
@[fun_prop]
theorem Continuous.probabilityMeasure_convexComb {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y] {a b : ℝ≥0∞}
    (hab : a + b = 1) {p q : Y → ProbabilityMeasure X} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun y ↦ ProbabilityMeasure.convexComb hab (p y) (q y) := by
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.1 (hab.trans_ne ENNReal.one_ne_top)
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_lintegral] at hp hq ⊢
  intro f
  simp only [ProbabilityMeasure.toMeasure_convexComb, lintegral_add_measure, lintegral_smul_measure,
    smul_eq_mul]
  exact ((ENNReal.continuous_const_mul ha).comp (hp f)).add
    ((ENNReal.continuous_const_mul hb).comp (hq f))
