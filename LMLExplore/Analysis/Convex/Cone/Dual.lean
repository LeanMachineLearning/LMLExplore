/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import LMLExplore.Algebra.Order.BigOperators.Ring.Finset
import LMLExplore.LinearAlgebra.Pi
import LMLExplore.Topology.Order.Compact
import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Domination of functions by a convex cone with a compact box

Let `K` be a pointed convex cone (containing `0`) of real functions on a set `X`, where `X → ℝ`
carries the topology of pointwise convergence, and let `G ⊆ K`. If the *box*
`{κ ∈ K | ∀ x ∈ A₀, -1 ≤ κ x}` is compact for a finite set `A₀`, every function `φ : X → ℝ` with a
nonpositive mean under every finitely supported probability law under which the members of `G` have
nonpositive means is at most some `κ ∈ K` at every point. This is a form of Farkas' lemma.

The box is compact when the members of `K` are the values of a continuous map and those in the box
have their parameters in a compact set.

## Main statements

* `PointedCone.isCompact_setOf_neg_one_le`: the box of a cone parametrized by a continuous map
  is compact when its members have their parameters in a compact set.
* `PointedCone.exists_le_of_forall_sum_mul_nonpos`: **domination of real functions from a compact
  box** [EVR26, Note 56, proof of Theorem 2].

## Implementation notes

On a finite set `A ⊇ A₀`, the restrictions to `A` of the members of `K`, minus the nonnegative
vectors, form a pointed convex cone, closed because lower bounds on `A₀` confine the members to
multiples of the compact box (`LMLExplore.isClosed_setOf_exists_le`). If the restriction of `φ` is
not in it, Mathlib's `ProperCone.hyperplane_separation_point` gives a separating functional, whose
weights at the points of `A` are nonnegative, and after normalization
(`Finset.sum_mul_nonpos_of_forall_sum_eq_one`) a law under which the members of `G` have nonpositive
means and `φ` a positive mean. The finite intersection property in a multiple of the compact box,
large enough for the values of `φ` on `A₀`, then gives one `κ` for all points.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 56 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 56, *Finitary complete classes for constraint nulls*.
-/

public section

open Set

namespace PointedCone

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

/-- On a finite set `A`, the restrictions of the members of `K` minus the nonnegative vectors
form a closed pointed convex cone, when the box of `K` on `A₀ ⊆ A` is compact. -/
private noncomputable def boxCone (K : PointedCone ℝ (X → ℝ)) (A : Finset X) :
    PointedCone ℝ (A → ℝ) where
  carrier := {v | ∃ κ ∈ K, ∀ i, v i ≤ κ i}
  add_mem' := by
    rintro v₁ v₂ ⟨κ₁, hκ₁, h₁⟩ ⟨κ₂, hκ₂, h₂⟩
    exact ⟨κ₁ + κ₂, K.add_mem hκ₁ hκ₂, fun i ↦ add_le_add (h₁ i) (h₂ i)⟩
  zero_mem' := ⟨0, K.zero_mem, fun _ ↦ le_rfl⟩
  smul_mem' := by
    rintro c v ⟨κ, hκ, h⟩
    refine ⟨c • κ, K.smul_mem' c hκ, fun i ↦ ?_⟩
    simp only [← Nonneg.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h i) c.property

private lemma mem_boxCone_iff {A : Finset X} {v : A → ℝ} :
    v ∈ boxCone K A ↔ ∃ κ ∈ K, ∀ i, v i ≤ κ i :=
  Iff.rfl

private lemma isClosed_boxCone
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) {A : Finset X}
    (hA : A₀ ⊆ A) : IsClosed (boxCone K A : Set (A → ℝ)) := by
  have heq : (boxCone K A : Set (A → ℝ)) =
      {v : A → ℝ | ∃ κ : (K : Set (X → ℝ)), v ≤ fun i : A ↦ (κ : X → ℝ) i} := by
    ext v
    exact ⟨fun ⟨κ, hκ, h⟩ ↦ ⟨⟨κ, hκ⟩, h⟩, fun ⟨κ, h⟩ ↦ ⟨κ, κ.property, h⟩⟩
  rw [heq]
  refine LMLExplore.isClosed_setOf_exists_le
    (continuous_pi fun i : A ↦ (continuous_apply (i : X)).comp continuous_subtypeVal) fun R ↦ ?_
  refine ⟨Subtype.val ⁻¹' {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -max R 1 ≤ κ x},
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (isCompact_setOf_neg_le hbox (le_max_right R 1)) (fun κ hκ ↦ ⟨⟨κ, hκ.1⟩, rfl⟩),
    fun κ v hv hκ ↦ ⟨κ.property, fun x hx ↦ ?_⟩⟩
  have h1 := neg_le_of_abs_le (hv ⟨x, hA hx⟩)
  have h2 := hκ ⟨x, hA hx⟩
  have h3 := le_max_left R 1
  simp only at h2
  linarith

/-- **Separation on a finite set.** On a finite set `A ⊇ A₀`, a function with a nonpositive mean
under every finitely supported probability law under which the members of `G` have nonpositive means
is at most some `κ ∈ K`. -/
private lemma exists_le_on_finset (hGK : G ⊆ K)
    (hbox : IsCompact {κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -1 ≤ κ x}) {φ : X → ℝ}
    (hφ : ∀ (A : Finset X) (w : X → ℝ), (∀ x ∈ A, 0 ≤ w x) → ∑ x ∈ A, w x = 1 →
      (∀ g ∈ G, ∑ x ∈ A, w x * g x ≤ 0) → ∑ x ∈ A, w x * φ x ≤ 0)
    {A : Finset X} (hA : A₀ ⊆ A) :
    ∃ κ ∈ K, ∀ x ∈ A, φ x ≤ κ x := by
  classical
  set C : ProperCone ℝ (A → ℝ) := ⟨boxCone K A, isClosed_boxCone hbox hA⟩
  by_cases hv : (fun i : A ↦ φ i) ∈ C
  · obtain ⟨κ, hκ, h⟩ := hv
    exact ⟨κ, hκ, fun x hx ↦ h ⟨x, hx⟩⟩
  exfalso
  obtain ⟨ψ, hψC, hψv⟩ := C.hyperplane_separation_point hv
  -- the weights `w x = -ψ (Pi.single x 1)` of the separating functional at the points of `A`
  set w : X → ℝ := fun x ↦ if hx : x ∈ A then -ψ (Pi.single ⟨x, hx⟩ 1) else 0 with hw
  have hψsum (κ : X → ℝ) : ψ (fun i : A ↦ κ i) = -∑ x ∈ A, w x * κ x := by
    have h := LinearMap.apply_eq_sum_smul_apply_single (ψ : (A → ℝ) →ₗ[ℝ] ℝ) fun i : A ↦ κ i
    rw [ContinuousLinearMap.coe_coe] at h
    rw [h, ← Finset.sum_coe_sort A, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [hw, mul_comm]
  have hw0 : ∀ x ∈ A, 0 ≤ w x := fun x hx ↦ by
    have h := hψC (x := -Pi.single ⟨x, hx⟩ 1) ⟨0, K.zero_mem, fun j ↦ by
      simp only [Pi.neg_apply, Pi.zero_apply, neg_nonpos, Pi.single_apply]
      split_ifs <;> norm_num⟩
    simpa [hw, hx] using h
  -- every member of `K`, hence of `G`, has a nonpositive mean under the weights
  have hwK : ∀ κ ∈ K, ∑ x ∈ A, w x * κ x ≤ 0 := fun κ hκ ↦ by
    have h := hψC (x := fun i : A ↦ κ i) ⟨κ, hκ, fun _ ↦ le_rfl⟩
    linarith [hψsum κ]
  -- and `φ` has a positive mean, which the hypothesis on `φ` rules out
  have hpos : 0 < ∑ x ∈ A, w x * φ x := by linarith [hψsum φ]
  exact hpos.not_ge
    (Finset.sum_mul_nonpos_of_forall_sum_eq_one (hφ A) hw0 fun g hg ↦ hwK g (hGK hg))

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
  classical
  -- the box at a level `c` below the values of `φ` on `A₀` is compact
  set c := 1 + ∑ x ∈ A₀, |φ x|
  have hboxc := isCompact_setOf_neg_le hbox
    (le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ abs_nonneg (φ x)) : 1 ≤ c)
  set t : X → Set (X → ℝ) := fun x ↦ {κ | φ x ≤ κ x}
  have ht : ∀ x, IsClosed (t x) := fun x ↦ isClosed_le continuous_const (continuous_apply x)
  have hfip : ∀ u : Finset X,
      ({κ ∈ (K : Set (X → ℝ)) | ∀ x ∈ A₀, -c ≤ κ x} ∩ ⋂ x ∈ u, t x).Nonempty := by
    intro u
    obtain ⟨κ, hκ, h⟩ := exists_le_on_finset hGK hbox hφ (Finset.subset_union_left (s₂ := u))
    refine ⟨κ, ⟨hκ, fun x hx ↦ ?_⟩, mem_iInter₂.2 fun x hx ↦ h x (Finset.mem_union_right _ hx)⟩
    have h1 : |φ x| ≤ ∑ y ∈ A₀, |φ y| :=
      Finset.single_le_sum (f := fun y ↦ |φ y|) (fun _ _ ↦ abs_nonneg _) hx
    linarith [h x (Finset.mem_union_left _ hx), neg_abs_le (φ x)]
  obtain ⟨κ, ⟨hκ, -⟩, hκt⟩ := hboxc.inter_iInter_nonempty t ht hfip
  exact ⟨κ, hκ, fun x ↦ mem_iInter.1 hκt x⟩

end PointedCone
