/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# One threshold between two sets along a filter closed under countable intersections

Let `l` be a filter closed under countable intersections, such as the almost everywhere filter of a
measure, and let `f` be a function with values in a densely ordered complete linear order whose
order topology is first-countable. Suppose that for every `r < r'`, eventually `r ≤ f` on a set
`{p}`, or eventually `f ≤ r'` on a set `{q}`. Then one threshold `c` separates the values of `f` on
the two sets: eventually `c ≤ f` on `{p}` and `f ≤ c` on `{q}`.

## Main statements

* `Filter.exists_eventually_imp_le_and_eventually_imp_ge`: the existence of the threshold.
-/

public section

open Set
open scoped Topology

namespace Filter

/-- Let `l` be a filter closed under countable intersections and `f` a function with values in a
densely ordered complete linear order with a first-countable order topology. If for every `r < r'`,
eventually `r ≤ f x` whenever `p x`, or eventually `f x ≤ r'` whenever `q x`, then there is a
threshold `c` such that eventually `c ≤ f x` whenever `p x`, and eventually `f x ≤ c` whenever
`q x`. -/
theorem exists_eventually_imp_le_and_eventually_imp_ge {α β : Type*} [CompleteLinearOrder β]
    [DenselyOrdered β] [TopologicalSpace β] [OrderTopology β] [FirstCountableTopology β]
    {l : Filter α} [CountableInterFilter l] {f : α → β} {p q : α → Prop}
    (h : ∀ r r', r < r' → (∀ᶠ x in l, p x → r ≤ f x) ∨ ∀ᶠ x in l, q x → f x ≤ r') :
    ∃ c, (∀ᶠ x in l, p x → c ≤ f x) ∧ ∀ᶠ x in l, q x → f x ≤ c := by
  -- the threshold is the inferior limit of `f` along `{p}`
  have hle : limsup f (l ⊓ 𝓟 {x | q x}) ≤ liminf f (l ⊓ 𝓟 {x | p x}) := by
    refine le_of_forall_gt_imp_ge_of_dense fun r' hr' ↦ ?_
    obtain ⟨r, hr, hrr'⟩ := exists_between hr'
    refine limsup_le_of_le (by isBoundedDefault)
      (eventually_inf_principal.2 ((h r r' hrr').resolve_left fun hl ↦ hr.not_ge ?_))
    exact le_liminf_of_le (by isBoundedDefault) (eventually_inf_principal.2 hl)
  exact ⟨_, eventually_inf_principal.1 eventually_liminf_le,
    eventually_inf_principal.1 ((eventually_le_limsup).mono fun _ hx ↦ hx.trans hle)⟩

end Filter
