/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# A lower bound of measures that implies weak convergence

If the probability measures `P i` are at least `c i • ν`, for a probability measure `ν` and
constants `c i` that tend to `1`, then they converge weakly to `ν`. The mixtures
`(1 - w i) • ν + w i • R i` with weights `w i` that tend to `0` are an example, for any probability
measures `R i`.

## Main statements

* `MeasureTheory.tendsto_of_eventually_smul_le`: probability measures that are eventually at least
  `c i • ν`, with `c i → 1` along a countably generated filter, converge weakly to the probability
  measure `ν`.
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- Probability measures that are eventually at least `c i • ν`, for a probability measure `ν` and
constants `c i` that tend to `1` along a countably generated filter, converge weakly to `ν`. -/
theorem tendsto_of_eventually_smul_le {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → ProbabilityMeasure Ω} {ν : ProbabilityMeasure Ω} {c : ι → ℝ≥0∞}
    (hc : Tendsto c l (𝓝 1)) (h : ∀ᶠ i in l, c i • (ν : Measure Ω) ≤ P i) :
    Tendsto P l (𝓝 ν) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  refine tendsto_of_forall_isOpen_le_liminf' fun G _ ↦ ?_
  have hlim : Tendsto (fun i ↦ c i * (ν : Measure Ω) G) l (𝓝 ((ν : Measure Ω) G)) := by
    simpa using ENNReal.Tendsto.mul_const hc (.inr (measure_ne_top _ G))
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (h.mono fun i hi ↦ by simpa using hi G)

end MeasureTheory
