/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

/-!
# Isomorphism of atomless standard Borel probability spaces

Any two probability measures on standard Borel spaces that give mass `0` to singletons are
isomorphic up to null sets, in the sense of Tau Ceti's `TauCeti.Mod0MeasureIso`: there are
measurable maps in both directions that carry one measure to the other and are inverse to each other
almost everywhere.

## Main statements

* `MeasureTheory.Measure.nonempty_mod0MeasureIso`: the isomorphism.

## Implementation notes

Both spaces are isomorphic to the unit interval, by Tau Ceti's
`MeasureTheory.Measure.exists_mpModNull_equiv_unitInterval`.
-/

public section

open Filter TauCeti

namespace MeasureTheory.Measure

/-- **Two atomless standard Borel probability spaces are isomorphic up to null sets.** The measures
`μ` and `ν` are probability measures that give mass `0` to singletons. -/
theorem nonempty_mod0MeasureIso {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (ν : Measure Y) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Nonempty (Mod0MeasureIso X Y μ ν) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := μ.exists_mpModNull_equiv_unitInterval
  obtain ⟨f', g', hf', hg', hgf', hfg'⟩ := ν.exists_mpModNull_equiv_unitInterval
  exact ⟨Mod0MeasureIso.trans ⟨f, g, hf.measurable, hg.measurable, hf.map_eq, hg.map_eq, hgf, hfg⟩
    ⟨g', f', hg'.measurable, hf'.measurable, hg'.map_eq, hf'.map_eq, hfg', hgf'⟩⟩

end MeasureTheory.Measure
