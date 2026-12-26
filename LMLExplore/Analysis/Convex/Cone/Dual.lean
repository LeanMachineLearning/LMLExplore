/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Data.Finsupp.Defs
import LMLExplore.Algebra.Order.BigOperators.Ring.Finset
import LMLExplore.Geometry.Convex.Cone.Pointed
import LMLExplore.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import LMLExplore.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Convex sets close to a cone, and convex cones of functions

Let `C` be a convex set and `K` a convex cone in a locally convex space. If every continuous linear
functional that is nonnegative on `K` takes a nonnegative value on `C`, then `C` has points
arbitrarily close to `K`. The other results of this file are on cones of functions: separation by
finitely many coordinates, and domination.

On `ι → ℝ` with the product topology, the continuous linear functionals are the finite combinations
`u ↦ ∑ i, w i * u i` of coordinates, for a finitely supported `w : ι →₀ ℝ`. So Mathlib's
separation of a point from a closed convex cone, `ProperCone.hyperplane_separation_point`, gives
finitely supported weights. This is the bipolar theorem for the pairing of the functions on `ι` with
the finitely supported signed measures on `ι`, `⟪u, w⟫ = ∑ i, w i * u i`. A closed convex cone that
contains a set `G` and the nonpositive functions then contains every function with a nonpositive
mean under every finitely supported probability law under which the members of `G` have nonpositive
means.

Let `K` be a pointed convex cone (containing `0`) of real functions on a set `X`, where `X → ℝ`
carries the topology of pointwise convergence, and let `G ⊆ K`. If the *box*
`{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` is compact for a finite set `A₀`, every function `φ : X → ℝ` with a
nonpositive mean under every finitely supported probability law under which the members of `G` have
nonpositive means is at most some `κ ∈ K` at every point. This is a form of Farkas' lemma.

The box is compact when the members of `K` are the values of a continuous map and those in the box
have their parameters in a compact set.

## Main statements

* `PointedCone.zero_mem_closure_sub_of_forall_exists_nonneg`: a convex set `C` on which no
  functional nonnegative on `K` is everywhere negative satisfies `0 ∈ closure (C - K)`.
* `ProperCone.hyperplane_separation_point_finsupp`: a point outside a closed convex cone of
  `ι → ℝ` is separated from it by a finitely supported `w`, nonnegative against the cone and
  negative against the point.
* `ProperCone.mem_of_forall_sum_mul_nonpos`: a closed convex cone of `ι → ℝ` that contains `G` and
  the nonpositive functions contains every function with nonpositive means under the finitely
  supported laws of `G` [EVR26, Note 56, proof of Proposition 1 (a)].
* `PointedCone.isCompact_setOf_neg_one_le`: the box of a cone parametrized by a continuous map
  is compact when its members have their parameters in a compact set.
* `PointedCone.exists_le_of_forall_sum_mul_nonpos`: **domination of real functions from a compact
  box** [EVR26, Note 56, proof of Theorem 2].

## Implementation notes

The separating weights of a function outside a closed convex cone `C` that contains the nonpositive
functions are nonpositive, since `C` contains the functions `-𝟙{i}`. Their opposites, normalized
(`Finset.sum_mul_nonpos_of_forall_sum_eq_one`), give a law under which the members of `C` have
nonpositive means and the function a positive mean. This proves
`ProperCone.mem_of_forall_sum_mul_nonpos`.

The functions below a member of `K` form the convex cone `K ⊔ -PointedCone.positive ℝ (X → ℝ)`. It
is closed, because lower bounds on `A₀` confine the dominating members of `K` to multiples of the
compact box (`LMLExplore.isClosed_setOf_exists_le`), and it contains `G` and the nonpositive
functions, so `ProperCone.mem_of_forall_sum_mul_nonpos` gives
`PointedCone.exists_le_of_forall_sum_mul_nonpos`. The proof of [EVR26, Note 56, Theorem 2]
separates instead in `ℝ^A` for each finite set `A ⊇ A₀`, and then finds one `κ` for all points by
the finite intersection property in the compact box. Separation by finitely supported weights in
`X → ℝ` makes this second step unnecessary.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*.
-/

public section

open Set
open scoped Pointwise

namespace ProperCone

variable {ι : Type*}

/-- **Separation by finitely many coordinates.** For the product topology on `ι → ℝ`, a point `u`
outside a closed convex cone `C` is separated from it by finitely supported weights `w`:
`∑ i, w i * v i` is nonnegative for every `v ∈ C` and `∑ i, w i * u i` is negative. -/
theorem hyperplane_separation_point_finsupp (C : ProperCone ℝ (ι → ℝ)) {u : ι → ℝ} (hu : u ∉ C) :
    ∃ w : ι →₀ ℝ, (∀ v ∈ C, 0 ≤ w.sum fun i a ↦ a * v i) ∧ (w.sum fun i a ↦ a * u i) < 0 := by
  classical
  obtain ⟨φ, hφC, hφu⟩ := C.hyperplane_separation_point hu
  obtain ⟨A, hA⟩ := φ.exists_finset_apply_eq_sum_smul_apply_single
  -- the weights of `φ` at the coordinate vectors of `A`
  have hw (v : ι → ℝ) :
      (Finsupp.indicator A fun i _ ↦ φ (Pi.single i 1)).sum (fun i a ↦ a * v i) = φ v := by
    rw [Finsupp.sum_indicator_index _ fun _ _ ↦ zero_mul _, hA]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  refine ⟨Finsupp.indicator A fun i _ ↦ φ (Pi.single i 1), fun v hv ↦ ?_, ?_⟩
  · rw [hw]
    exact hφC v hv
  · rwa [hw]

/-- **Membership in a closed convex cone from finitely supported laws**
[EVR26, Note 56, proof of Proposition 1 (a)]. Let `C` be a closed convex cone of `ι → ℝ`, for the
product topology, that contains a set `G` and the nonpositive functions. Then `C` contains every
function `u` with a nonpositive mean under every finitely supported probability law under which the
members of `G` have nonpositive means. -/
theorem mem_of_forall_sum_mul_nonpos (C : ProperCone ℝ (ι → ℝ)) {G : Set (ι → ℝ)}
    (hGC : G ⊆ C) (hC : ∀ v : ι → ℝ, v ≤ 0 → v ∈ C) {u : ι → ℝ}
    (hu : ∀ (A : Finset ι) (w : ι → ℝ), (∀ i ∈ A, 0 ≤ w i) → ∑ i ∈ A, w i = 1 →
      (∀ g ∈ G, ∑ i ∈ A, w i * g i ≤ 0) → ∑ i ∈ A, w i * u i ≤ 0) :
    u ∈ C := by
  classical
  by_contra huC
  obtain ⟨p, hpC, hpu⟩ := C.hyperplane_separation_point_finsupp huC
  -- the separating weights are nonpositive, since the nonpositive functions `-𝟙{i}` are in `C`
  have hp0 (i : ι) : p i ≤ 0 := by
    have h := hpC _ (hC (-Pi.single i 1) (neg_nonpos.2 (Pi.single_nonneg.2 zero_le_one)))
    rcases eq_or_ne (p i) 0 with hi | hi
    · exact hi.le
    · simpa [Finsupp.sum, Pi.single_apply, hi] using h
  -- their opposites are nonnegative weights under which `u` has a positive mean
  have h := Finset.sum_mul_nonpos_of_forall_sum_eq_one (hu p.support) (w := fun i ↦ -p i)
    (fun i _ ↦ neg_nonneg.2 (hp0 i)) fun g hg ↦ by simpa [Finsupp.sum] using hpC g (hGC hg)
  simp only [neg_mul, Finset.sum_neg_distrib, Left.neg_nonpos_iff] at h
  exact h.not_gt hpu

end ProperCone

namespace PointedCone

/-- **Convex sets close to a cone.** Let `C` be a convex set and `K` a convex cone that contains
`0`, in a locally convex space. If every continuous linear functional that is nonnegative
on `K` takes a nonnegative value on `C`, then `0` is in the closure of `C - K`: there are points of
`C` arbitrarily close to `K`. -/
theorem zero_mem_closure_sub_of_forall_exists_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (K : PointedCone ℝ E) {C : Set E} (hC : Convex ℝ C)
    (h : ∀ ℓ : StrongDual ℝ E, (∀ p ∈ K, 0 ≤ ℓ p) → ∃ c ∈ C, 0 ≤ ℓ c) :
    (0 : E) ∈ closure (C - (K : Set E)) := by
  by_contra h0
  obtain ⟨ℓ, u, hu0, hu⟩ := geometric_hahn_banach_point_closed
    (hC.sub K.convex).closure isClosed_closure h0
  rw [map_zero] at hu0
  have hsub {c p : E} (hc : c ∈ C) (hp : p ∈ K) : u < ℓ c - ℓ p := by
    rw [← map_sub]
    exact hu _ (subset_closure (sub_mem_sub hc hp))
  have hpos {c : E} (hc : c ∈ C) : u < ℓ c := by simpa using hsub hc K.zero_mem
  obtain ⟨c₀, hc₀, -⟩ := h 0 fun _ _ ↦ le_rfl
  -- a positive value at a point of the cone is impossible, by scaling
  have hK (p : E) (hp : p ∈ K) : ℓ p ≤ 0 := by
    by_contra! hp0
    have hr : 0 ≤ ℓ c₀ / ℓ p := div_nonneg (hu0.trans (hpos hc₀)).le hp0.le
    have := hsub hc₀ (K.smul_mem hr hp)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp0.ne', sub_self] at this
    exact this.not_gt hu0
  obtain ⟨c, hc, hc0⟩ := h (-ℓ) fun p hp ↦ by simpa using hK p hp
  have := hpos hc
  rw [neg_apply] at hc0
  linarith

variable {X : Type*} {G : Set (X → ℝ)} {K : PointedCone ℝ (X → ℝ)} {A₀ : Finset X}

/-- **Compactness of the box of a parametrized cone.** Let the members of `K` be the functions
`F θ`, for a map `F` continuous for the topology of pointwise convergence, and let a compact set `S`
contain every parameter `θ` with `F θ ≥ -1` on the finite set `A₀`. Then the box
`{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` is compact. -/
theorem isCompact_setOf_neg_one_le {Θ : Type*} [TopologicalSpace Θ] {F : Θ → X → ℝ} {S : Set Θ}
    (hK : ∀ κ, κ ∈ K ↔ ∃ θ, F θ = κ) (hF : Continuous F) (hS : IsCompact S)
    (h : ∀ θ, (∀ x ∈ A₀, -1 ≤ F θ x) → θ ∈ S) :
    IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x} := by
  -- the box is the image of a closed subset of `S`
  have heq : {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x} =
      F '' {θ | ∀ x ∈ A₀, -1 ≤ F θ x} := by
    ext κ
    simp only [SetLike.mem_coe, hK, mem_ofPred_eq, mem_image]
    grind
  rw [heq]
  refine (hS.of_isClosed_subset ?_ fun θ hθ ↦ h θ (mem_ofPred.1 hθ)).image hF
  simp only [ofPred_forall]
  exact isClosed_biInter fun x _ ↦ isClosed_le continuous_const ((continuous_apply x).comp hF)

/-- Lower bounds on a finite set `A₀` put the members of `K` in a multiple of the compact box. -/
private lemma isCompact_setOf_neg_le
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) {R : ℝ} (hR : 1 ≤ R) :
    IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -R ≤ κ x} := by
  have hR0 : 0 < R := by linarith
  have heq : {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -R ≤ κ x} =
      (fun κ ↦ R • κ) '' {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x} := by
    ext κ
    constructor
    · rintro ⟨hκ, hκA⟩
      refine ⟨R⁻¹ • κ, ⟨K.smul_mem (inv_nonneg.2 hR0.le) hκ, fun x hx ↦ ?_⟩, ?_⟩
      · have := hκA x hx
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [le_inv_mul_iff₀ hR0]
        linarith
      · simp [smul_smul, hR0.ne']
    · rintro ⟨β, ⟨hβ, hβA⟩, rfl⟩
      refine ⟨K.smul_mem hR0.le hβ, fun x hx ↦ ?_⟩
      have := hβA x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      nlinarith
  rw [heq]
  exact hbox.image (continuous_const_smul R)

/-- When the box of `K` is compact, the functions below a member of `K` form a closed set. -/
private lemma isClosed_sup_neg_positive
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) :
    IsClosed ((K ⊔ -positive ℝ (X → ℝ) : PointedCone ℝ (X → ℝ)) : Set (X → ℝ)) := by
  have heq : ((K ⊔ -positive ℝ (X → ℝ) : PointedCone ℝ (X → ℝ)) : Set (X → ℝ)) =
      {v : X → ℝ | ∃ κ : (K : Set (X → ℝ)), v ≤ κ} := by
    ext v
    rw [SetLike.mem_coe, mem_sup_neg_positive_iff]
    exact ⟨fun ⟨κ, hκ, h⟩ ↦ ⟨⟨κ, hκ⟩, h⟩, fun ⟨κ, h⟩ ↦ ⟨κ, κ.property, h⟩⟩
  rw [heq]
  -- lower bounds on `A₀` put the dominating members of `K` in a multiple of the compact box
  refine LMLExplore.isClosed_setOf_exists_le continuous_subtypeVal (s := A₀) fun R ↦ ?_
  refine ⟨Subtype.val ⁻¹' {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -max R 1 ≤ κ x},
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_setOf_neg_le hbox (le_max_right R 1)) (fun κ hκ ↦ ⟨⟨κ, hκ.1⟩, rfl⟩),
    fun κ v hv hκ ↦ ⟨κ.property, fun x hx ↦ ?_⟩⟩
  linarith [neg_le_of_abs_le (hv x hx), hκ x, le_max_left R 1]

/-- **Domination of real functions from a compact box** [EVR26, Note 56, proof of Theorem 2]. Let
`K ⊇ G` be a pointed convex cone (containing `0`) whose box `{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` is
compact for the topology of pointwise convergence, for a finite set `A₀`. Then every function
`φ : X → ℝ` with a nonpositive mean under every finitely supported probability law under which the
members of `G` have nonpositive means is at most some `κ ∈ K` at every point. -/
theorem exists_le_of_forall_sum_mul_nonpos (hGK : G ⊆ K)
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) {φ : X → ℝ}
    (hφ : ∀ (A : Finset X) (w : X → ℝ), (∀ x ∈ A, 0 ≤ w x) → ∑ x ∈ A, w x = 1 →
      (∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) → ∑ x ∈ A, w x * φ x ≤ 0) :
    ∃ κ ∈ K, ∀ x, φ x ≤ κ x := by
  -- `φ` is in the closed convex cone of the functions below a member of `K`
  set C : ProperCone ℝ (X → ℝ) := ⟨K ⊔ -positive ℝ (X → ℝ), isClosed_sup_neg_positive hbox⟩
  obtain ⟨κ, hκ, hφκ⟩ := mem_sup_neg_positive_iff.1 <| C.mem_of_forall_sum_mul_nonpos
    (fun g hg ↦ Submodule.mem_sup_left (hGK hg))
    (fun v hv ↦ Submodule.mem_sup_right (by simpa using hv)) hφ
  exact ⟨κ, hκ, fun x ↦ hφκ x⟩

end PointedCone
