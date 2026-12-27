/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finitely many points detect the combinations vanishing on a set

Let `a i : 𝓧 → K`, for `i` in a finite type, be functions on a type `𝓧` with values in a field
`K`, and let `Y` be a set in `𝓧`. The vectors `(a i x)_i`, for `x ∈ Y`, span a finite-dimensional
subspace of `ι → K`, so finitely many of them already span it: a combination `∑ i, ρ i * a i`
vanishing at finitely many well chosen points of `Y` vanishes on `Y`.

In an ordered ring, two combinations, one at most the other on `Y`, whose sums over these
finitely many points are in the opposite order, are then equal on `Y`.

Conversely, a space of functions whose members are determined by their values at finitely many
points is finite-dimensional, and the value of its members at any other point is a linear
combination of these values.

## Main statements

* `exists_finset_forall_sum_mul_eq_zero`: finitely many points of `Y` detect the combinations of
  the functions `a i` that vanish on `Y`.
* `forall_sum_mul_eq_of_forall_le_of_sum_le`: two combinations, one at most the other on `Y`, with
  sums over the detecting points in the opposite order, are equal on `Y`.
* `Submodule.ker_funLeft_coe_comp_subtype_eq_bot`: on a space of functions in which only `0`
  vanishes on a set, the restriction to this set has a trivial kernel.
* `Submodule.finiteDimensional_of_forall_eq_zero`: a space of functions in which only `0` vanishes
  at given finitely many points is finite-dimensional.
* `Submodule.exists_forall_apply_eq_sum_mul`: in such a space, the value at a point is a linear
  combination of the values at the given points.

## Implementation notes

`Submodule.finiteDimensional_of_forall_eq_zero` is adapted from
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Finitary/Completion.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

/-- On a space `L` of functions in which only `0` vanishes on a set `A`, the restriction to `A` has
a trivial kernel. -/
theorem Submodule.ker_funLeft_coe_comp_subtype_eq_bot {X K : Type*} [Semiring K]
    {L : Submodule K (X → K)} {A : Set X} (hL : ∀ ℓ ∈ L, (∀ x ∈ A, ℓ x = 0) → ℓ = 0) :
    LinearMap.ker (LinearMap.funLeft K K ((↑) : A → X) ∘ₗ L.subtype) = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun ℓ hℓ ↦
    Subtype.ext (hL ℓ ℓ.property fun x hx ↦ congrFun hℓ ⟨x, hx⟩)

section DivisionRing

variable {X K : Type*} [DivisionRing K] {L : Submodule K (X → K)}

/-- A space `L` of functions in which only `0` vanishes at the points of a finite set `A` is
finite-dimensional. -/
theorem Submodule.finiteDimensional_of_forall_eq_zero {A : Set X} (hA : A.Finite)
    (hL : ∀ ℓ ∈ L, (∀ x ∈ A, ℓ x = 0) → ℓ = 0) : FiniteDimensional K L :=
  have := hA.to_subtype
  .of_injective _ (LinearMap.ker_eq_bot.1 (ker_funLeft_coe_comp_subtype_eq_bot hL))

/-- If only `0` vanishes at the points of a finite set `A` in a space `L` of functions, then the
value at a point `x` of the functions of `L` is a fixed linear combination of their values on
`A`. -/
theorem Submodule.exists_forall_apply_eq_sum_mul {A : Finset X}
    (hL : ∀ ℓ ∈ L, (∀ x ∈ A, ℓ x = 0) → ℓ = 0) (x : X) :
    ∃ c : X → K, ∀ ℓ ∈ L, ℓ x = ∑ y ∈ A, ℓ y * c y := by
  classical
  -- a left inverse `g` of the restriction to `A` gives the values of `ℓ` from those on `A`
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (ker_funLeft_coe_comp_subtype_eq_bot (A := (A : Set X)) hL)
  refine ⟨fun y ↦ (g fun z ↦ if y = z then 1 else 0 : X → K) x, fun ℓ hℓ ↦ ?_⟩
  have h := congrFun (congrArg Subtype.val (LinearMap.congr_fun hg ⟨ℓ, hℓ⟩)) x
  rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ g] at h
  rw [Finset.sum_subtype A (p := (· ∈ (A : Set X))) fun _ ↦ Finset.mem_coe.symm]
  simpa only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, LinearMap.comp_apply, LinearMap.funLeft_apply, Submodule.subtype_apply,
    Subtype.ext_iff, LinearMap.id_apply] using h.symm

end DivisionRing

namespace LMLExplore

variable {𝓧 ι K : Type*} [Fintype ι] {a : ι → 𝓧 → K} {Y : Set 𝓧}

/-- Finitely many points of `Y` detect the combinations of the functions `a i` that vanish on
`Y`. -/
theorem exists_finset_forall_sum_mul_eq_zero [Field K] (a : ι → 𝓧 → K) (Y : Set 𝓧) :
    ∃ F : Finset 𝓧, ↑F ⊆ Y ∧ ∀ ρ : ι → K, (∀ x ∈ F, ∑ i, ρ i * a i x = 0) →
      ∀ x ∈ Y, ∑ i, ρ i * a i x = 0 := by
  classical
  set v : 𝓧 → ι → K := fun x i ↦ a i x
  obtain ⟨t, htY, -, hspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (v '' Y)
  obtain ⟨F, hFY, rfl⟩ := Finset.subset_set_image_iff.1 htY
  refine ⟨F, hFY, fun ρ hρ x hx ↦ ?_⟩
  let ℓ : (ι → K) →ₗ[K] K := Fintype.linearCombination K ρ
  have hℓ : ∀ y, ℓ (v y) = ∑ i, ρ i * a i y := fun y ↦ by
    simp [ℓ, Fintype.linearCombination_apply, v, mul_comm]
  have hb : ↑(F.image v) ⊆ (LinearMap.ker ℓ : Set (ι → K)) := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
    simp [LinearMap.mem_ker, hℓ, hρ y hy]
  have h1 : v x ∈ Submodule.span K (↑(F.image v) : Set (ι → K)) :=
    hspan ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  simpa [LinearMap.mem_ker, hℓ] using Submodule.span_le.2 hb h1

/-- If finitely many points `F ⊆ Y` detect the combinations of the functions `a i` that vanish on
`Y`, then two combinations, one at most the other on `Y`, whose sums over `F` are in the opposite
order, are equal on `Y`. -/
theorem forall_sum_mul_eq_of_forall_le_of_sum_le [Ring K] [PartialOrder K]
    [IsOrderedAddMonoid K] {F : Finset 𝓧} (hFY : ↑F ⊆ Y)
    (hF : ∀ ρ : ι → K, (∀ x ∈ F, ∑ i, ρ i * a i x = 0) → ∀ x ∈ Y, ∑ i, ρ i * a i x = 0)
    {ρ ρ' : ι → K} (hle : ∀ x ∈ Y, ∑ i, ρ i * a i x ≤ ∑ i, ρ' i * a i x)
    (hsum : ∑ x ∈ F, ∑ i, ρ' i * a i x ≤ ∑ x ∈ F, ∑ i, ρ i * a i x) :
    ∀ x ∈ Y, ∑ i, ρ i * a i x = ∑ i, ρ' i * a i x := by
  -- the sums over `F` are equal, so the two combinations agree on `F`
  have hF0 := (Finset.sum_eq_sum_iff_of_le fun x hx ↦ hle x (hFY hx)).1
    (le_antisymm (Finset.sum_le_sum fun x hx ↦ hle x (hFY hx)) hsum)
  intro x hx
  have := hF (ρ' - ρ) (fun y hy ↦ by
    simp [sub_mul, Finset.sum_sub_distrib, hF0 y hy]) x hx
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at this
  exact this.symm

end LMLExplore
