/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.CountableInter
import Mathlib.Data.Rat.Encodable

/-!
# Lower bounds by extended reals along filters closed under countable intersections

Along a filter closed under countable intersections, such as the almost everywhere filter of a
measure, a lower bound by an extended real `D` holds eventually as soon as each real below `D` is
eventually a lower bound: the rationals below `D` are countably many, and they approach `D`.

This is the form in which almost sure lower bounds on growth rates are assembled from almost sure
lower bounds at each fixed rate.

## Main statements

* `EReal.eventually_le_of_forall_coe_lt`: if every real `a < D` is eventually at most `u x`, then
  eventually `D ≤ u x`.
-/

public section

open Filter

namespace EReal

/-- Along a filter closed under countable intersections, an extended real `D` is eventually at
most `u x` when every real below `D` eventually is. -/
theorem eventually_le_of_forall_coe_lt {α : Type*} {l : Filter α} [CountableInterFilter l]
    {u : α → EReal} {D : EReal} (h : ∀ a : ℝ, (a : EReal) < D → ∀ᶠ x in l, (a : EReal) ≤ u x) :
    ∀ᶠ x in l, D ≤ u x := by
  -- the bound at every rational below `D`, at once
  have hq (q : ℚ) : ∀ᶠ x in l, ((q : ℝ) : EReal) < D → ((q : ℝ) : EReal) ≤ u x := by
    by_cases hqD : ((q : ℝ) : EReal) < D
    · exact (h q hqD).mono fun x hx _ ↦ hx
    · exact .of_forall fun x h ↦ absurd h hqD
  filter_upwards [eventually_countable_forall.2 hq] with x hx
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  obtain ⟨q, hbq, hqD⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
  exact hbq.le.trans (hx q hqD)

end EReal
