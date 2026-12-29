/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Topology.Bases

/-!
# Properties that hold locally uniformly, almost everywhere, at all the points at once

Let `p x i θ` be a property of a point `x` of a measure space, of an index `i` and of a parameter
`θ` in a second-countable space. Suppose that each parameter `θ` has a neighbourhood such that, for
almost every `x`, `p x i` holds on the whole neighbourhood for all large `i`. The null set depends
on `θ`. Since countably many of these neighbourhoods cover the space, one null set is enough for all
the parameters.

## Main statements

* `MeasureTheory.ae_forall_mem_eventually_prod_nhds`: the statement above, for the parameters in a
  given set and a filter on the indices.
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- Let `μ` be a measure or an outer measure on `α`, `l` a filter on `ι` and `V` a set of points of
a second-countable space `Θ`. If each point `θ` of `V` has a neighbourhood `U` such that, for almost
every `x`, eventually in `i` along `l`, `p x i` holds at every point of `U`, then for almost every
`x`, for every `θ` in `V`, `p x i θ'` holds eventually in `i` along `l` and `θ'` near `θ`. -/
theorem ae_forall_mem_eventually_prod_nhds {α F ι Θ : Type*} [FunLike F (Set α) ℝ≥0∞]
    [OuterMeasureClass F α] {μ : F} {l : Filter ι} [TopologicalSpace Θ]
    [SecondCountableTopology Θ] {V : Set Θ} {p : α → ι → Θ → Prop}
    (h : ∀ θ ∈ V, ∃ U ∈ 𝓝 θ, ∀ᵐ x ∂μ, ∀ᶠ i in l, ∀ θ' ∈ U, p x i θ') :
    ∀ᵐ x ∂μ, ∀ θ ∈ V, ∀ᶠ q in l ×ˢ 𝓝 θ, p x q.1 q.2 := by
  choose! U hU h using h
  obtain ⟨t, htV, ht, hVt⟩ := TopologicalSpace.countable_cover_nhdsWithin
    fun θ hθ ↦ mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hU θ hθ))
  filter_upwards [(ae_ball_iff ht).2 fun θ hθ ↦ h θ (htV hθ)] with x hx θ hθ
  obtain ⟨θ₀, hθ₀, hθU⟩ := Set.mem_iUnion₂.1 (hVt hθ)
  exact ((hx θ₀ hθ₀).prod_mk (mem_interior_iff_mem_nhds.1 hθU)).mono fun q hq ↦ hq.1 _ hq.2

end MeasureTheory
