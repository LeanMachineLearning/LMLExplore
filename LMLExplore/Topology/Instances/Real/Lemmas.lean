/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Margins between finitely many reals

Strict inequalities between finitely many reals hold with a common margin `r > 0`, and they keep a
margin for points close to these reals. This is used for instance for the means of the arms of a
bandit and their empirical estimates.

## Main statements

* `LMLExplore.exists_pos_eventually_forall_ne_add_le_of_tendsto`: if finitely many real functions
  have limits along a filter and the limit of index `i` is larger than all the others, then for some
  `r > 0`, eventually the function of index `i` exceeds all the others by at least `r`.
  `LMLExplore.eventually_forall_ne_lt_of_tendsto` is the version without the margin, in linear
  orders.
* `LMLExplore.eventually_forall_ne_add_le_of_mem_Ioo`: for all small `r > 0`, two points within `r`
  of two different reals among finitely many pairwise distinct ones differ by at least `r`.
-/

public section

open Filter Set Topology

namespace LMLExplore

variable {ι : Type*} [Finite ι]

/-- Let `f j` be finitely many real functions with limits `y j` along a filter. If `y i` is larger
than all the other limits, then for some `r > 0`, eventually `f i` exceeds all the other functions
by at least `r`. -/
lemma exists_pos_eventually_forall_ne_add_le_of_tendsto {γ : Type*} {l : Filter γ}
    {f : ι → γ → ℝ} {y : ι → ℝ} {i : ι} (hf : ∀ j, Tendsto (f j) l (𝓝 (y j)))
    (hy : ∀ j ≠ i, y j < y i) : ∃ r > (0 : ℝ), ∀ᶠ x in l, ∀ j ≠ i, f j x + r ≤ f i x := by
  have h_gap (j : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), j ≠ i → y j + r < y i :=
    eventually_imp_distrib_left.2 fun hj ↦ by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hy j hj))] with r hr
      linarith [hr.2]
  obtain ⟨r, h_lt, hr⟩ := ((eventually_all.2 h_gap).and self_mem_nhdsWithin).exists
  refine ⟨r, hr, eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun hj ↦ ?_⟩
  exact (((hf j).add_const r).eventually_lt (hf i) (h_lt j hj)).mono fun _ h ↦ h.le

/-- For finitely many pairwise distinct reals `y j` and all small `r > 0`, a point within `r` of
`y i` that is smaller than a point within `r` of `y j`, for `i ≠ j`, is smaller by at least `r`. -/
lemma eventually_forall_ne_add_le_of_mem_Ioo {y : ι → ℝ} (hy : Function.Injective y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → ∀ a ∈ Ioo (y i - r) (y i + r),
      ∀ b ∈ Ioo (y j - r) (y j + r), a < b → a + r ≤ b := by
  have h_sep (i j : ι) : ∀ᶠ r in 𝓝[>] (0 : ℝ), y i < y j → y i + 3 * r ≤ y j :=
    eventually_imp_distrib_left.2 fun hij ↦ by
      filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.2 hij) three_pos)] with r hr
      linarith [hr.2]
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 (h_sep i)] with r hr i j hij a ha b hb _
  rcases (hy.ne hij).lt_or_gt with h | h
  · linarith [hr i j h, ha.2, hb.1]
  · linarith [hr j i h, ha.1, hb.2]

end LMLExplore
