/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Analytic sets as images of the Baire space

Mathlib characterizes the analytic sets as the continuous images of Polish spaces
(`MeasureTheory.analyticSet_iff_exists_polishSpace_range`). This file parametrizes a nonempty
analytic set by the Baire space `ℕ → ℕ` itself. Separation theorems for analytic sets use this
parametrization, through the cylinders of the Baire space.

## Main statements

* `MeasureTheory.AnalyticSet.exists_continuous_range_eq`: a nonempty analytic set is the range of a
  continuous map from the Baire space.
-/

public section

open Set

namespace MeasureTheory

variable {α : Type*} [TopologicalSpace α]

/-- A nonempty analytic set is the range of a continuous map from the Baire space. -/
theorem AnalyticSet.exists_continuous_range_eq {s : Set α} (hs : AnalyticSet s)
    (hne : s.Nonempty) : ∃ f : (ℕ → ℕ) → α, Continuous f ∧ range f = s := by
  obtain ⟨β, _, _, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hs
  have : Nonempty β := range_nonempty_iff_nonempty.1 hne
  obtain ⟨g, hg, hgs⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  exact ⟨f ∘ g, hf.comp hg, hgs.range_comp f⟩

end MeasureTheory
