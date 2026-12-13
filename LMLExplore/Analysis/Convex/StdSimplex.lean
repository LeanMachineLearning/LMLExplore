/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import LMLExplore.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Analysis.Convex.Combination

/-!
# The convex hull of an image through finitely supported probability measures

Mathlib describes the convex hull of a set `s` as the set of the means of the finitely supported
probability measures on the subtype `s` (`Set.convexHull_eq_range_iConvexComb`). For the convex hull
of an image `f '' s`, it is convenient to take the mean of `f` under a finitely supported
probability measure `w` on the domain of `f`, an element of `Convexity.StdSimplex R ι` with support
in `s`: the weights are then attached to the points of `s` and not to their images, so that another
function can be averaged with the same weights.

## Main statements

* `LMLExplore.mem_convexHull_image_iff`: the convex hull of `f '' s` is the set of the means of `f`
  under the finitely supported probability measures with support in `s`.
-/

public section

open Convexity

namespace LMLExplore

/-- A point is in the convex hull of `f '' s` exactly when it is the mean `∑ i, w i • f i` of `f`
under a finitely supported probability measure `w` with support in `s`. -/
theorem mem_convexHull_image_iff {R E ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup E] [Module R E] {f : ι → E} {s : Set ι} {x : E} :
    x ∈ convexHull R (f '' s) ↔ ∃ w : StdSimplex R ι, ↑w.weights.support ⊆ s ∧
      Finsupp.linearCombination R f w.weights = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine convexHull_min (t := {x | ∃ w : StdSimplex R ι, ↑w.weights.support ⊆ s ∧
      Finsupp.linearCombination R f w.weights = x}) ?_ ?_ hx
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨.single i, by simpa using hi, by simp⟩
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ a b ha hb hab
      exact ⟨convexCombPair a b ha hb hab w w',
        (StdSimplex.support_weights_convexCombPair_subset a b ha hb hab w w').trans
          (Set.union_subset hw hw'), by simp⟩
  · rintro ⟨w, hw, rfl⟩
    rw [Finsupp.linearCombination_apply]
    exact (convex_convexHull R _).sum_mem (fun i _ ↦ w.nonneg i)
      w.sum_support_weights_eq_one fun i hi ↦ subset_convexHull R _ (Set.mem_image_of_mem f (hw hi))

end LMLExplore
