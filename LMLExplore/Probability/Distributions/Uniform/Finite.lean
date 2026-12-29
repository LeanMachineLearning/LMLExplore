/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Uniform laws on products of sets and on finite subgroups

Mathlib's `ProbabilityTheory.uniformOn s` is the uniform law on a finite set `s`, and `0` if `s` is
infinite or empty. This file proves that the uniform law on a product of two sets is the product of
the uniform laws, and that a group homomorphism sends the uniform law on a finite subgroup `A` to
the uniform law on the image of `A`: all the points of the image have the same number of preimages
in `A`. All the types have measurable singletons, and no other measurability is assumed.

## Main statements

* `ProbabilityTheory.uniformOn_apply_eq_ncard_div`: for a finite set `s`, `uniformOn s t` is the
  proportion of the points of `s` that are in `t`.
* `ProbabilityTheory.uniformOn_prod`: `uniformOn (s ×ˢ t) = (uniformOn s).prod (uniformOn t)`.
* `MonoidHom.map_uniformOn_univ`, `AddMonoidHom.map_uniformOn_univ`: the image of the uniform law on
  a finite group by a homomorphism `φ` is `uniformOn (Set.range φ)`.
* `MonoidHom.map_uniformOn_coe_subgroup`, `AddMonoidHom.map_uniformOn_coe_addSubgroup`: for a
  homomorphism `φ` and a finite subgroup `A`, the image of `uniformOn A` by `φ` is
  `uniformOn (A.map φ)`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β]

/-- The uniform law on a finite set `s` gives to every set `t` the proportion of the points of `s`
that are in `t`. -/
lemma uniformOn_apply_eq_ncard_div {s : Set α} (hs : s.Finite) (t : Set α) :
    uniformOn s t = (s ∩ t).ncard / s.ncard := by
  rw [uniformOn, cond_apply hs.measurableSet, Measure.count_apply hs.measurableSet,
    Measure.count_apply (hs.inter_of_left t).measurableSet, ← hs.cast_ncard_eq,
    ← (hs.inter_of_left t).cast_ncard_eq, ENNReal.div_eq_inv_mul]
  simp

/-- **The uniform law on a product of two sets** is the product of the uniform laws. Both sides are
`0` when one of the sets is infinite or empty. -/
theorem uniformOn_prod (s : Set α) (t : Set β) :
    uniformOn (s ×ˢ t) = (uniformOn s).prod (uniformOn t) := by
  by_cases hs : s.Finite
  swap
  · rw [uniformOn_eq_zero.2 (.inl hs), Measure.zero_prod, uniformOn_eq_zero, Set.infinite_prod]
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    · exact .inl (.inl ⟨hs, ht⟩)
  by_cases ht : t.Finite
  swap
  · rw [uniformOn_eq_zero.2 (.inl ht), Measure.prod_zero, uniformOn_eq_zero, Set.infinite_prod]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact .inl (.inr ⟨ht, hs⟩)
  refine (Measure.prod_eq fun a b ha hb ↦ ?_).symm
  rw [uniformOn_apply_eq_ncard_div (hs.prod ht), uniformOn_apply_eq_ncard_div hs,
    uniformOn_apply_eq_ncard_div ht, Set.prod_inter_prod]
  simp only [Set.ncard_prod, Nat.cast_mul]
  exact ENNReal.mul_div_mul_comm (.inr (by finiteness)) (.inl (by finiteness))

end ProbabilityTheory

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace H] [MeasurableSingletonClass H]

/-- **The image of the uniform law on a finite group** by a group homomorphism `φ` is the uniform
law on the range of `φ`. -/
@[to_additive /-- **The image of the uniform law on a finite additive group** by a homomorphism `φ`
of additive groups is the uniform law on the range of `φ`. -/]
theorem MonoidHom.map_uniformOn_univ [Finite G] (φ : G →* H) :
    (uniformOn Set.univ).map φ = uniformOn (Set.range φ) := by
  classical
  have := Fintype.ofFinite G
  ext t ht
  rw [Measure.map_apply (measurable_of_countable _) ht,
    uniformOn_apply_eq_ncard_div Set.finite_univ, uniformOn_apply_eq_ncard_div (Set.finite_range φ)]
  -- all the fibres of `φ` over its range have the cardinality of the fibre of `1`
  have hcard (t : Set H) : (Set.univ ∩ φ ⁻¹' t).ncard =
      (Set.range φ ∩ t).ncard * (Finset.univ.filter fun g ↦ φ g = 1).card := by
    have h1 : Set.univ ∩ φ ⁻¹' t = (Finset.univ.filter fun g ↦ φ g ∈ t : Finset G) := by
      ext g
      simp
    have h2 : Set.range φ ∩ t = ((Finset.univ.image φ).filter (· ∈ t) : Finset H) := by
      ext y
      simp
    rw [h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset,
      Finset.card_eq_sum_card_fiberwise (f := φ) (t := (Finset.univ.image φ).filter (· ∈ t))
        fun g hg ↦ by simpa using hg]
    refine Finset.sum_const_nat fun y hy ↦ ?_
    obtain ⟨hy, hyt⟩ := Finset.mem_filter.1 hy
    rw [← card_fiber_eq_of_mem_range φ (x := y) (by simpa using hy) ⟨1, map_one φ⟩,
      Finset.filter_filter]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl
    exact hyt
  have h0 : ((Finset.univ.filter fun g ↦ φ g = 1).card : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp⟩)
  have h1 := hcard Set.univ
  rw [Set.preimage_univ, Set.inter_univ, Set.inter_univ] at h1
  rw [hcard t, h1, Nat.cast_mul, Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ h0 (by simp)

/-- **The image of the uniform law on a finite subgroup** `A` by a group homomorphism `φ` is the
uniform law on the image of `A`. -/
@[to_additive /-- **The image of the uniform law on a finite additive subgroup** `A` by a
homomorphism `φ` of additive groups is the uniform law on the image of `A`. -/]
theorem MonoidHom.map_uniformOn_coe_subgroup (φ : G →* H) (A : Subgroup G) [Finite A] :
    (uniformOn (A : Set G)).map φ = uniformOn (A.map φ : Set H) := by
  have hA : Set.BijOn (Subtype.val : A → G) Set.univ A :=
    ⟨fun a _ ↦ a.property, Subtype.val_injective.injOn, fun a ha ↦ ⟨⟨a, ha⟩, Set.mem_univ _, rfl⟩⟩
  have hφ : AEMeasurable φ ((uniformOn (Set.univ : Set A)).map Subtype.val) := by
    rw [hA.map_uniformOn, ← (Set.toFinite (A : Set G)).coe_toFinset]
    exact Finset.aemeasurable_uniformOn_finset _ φ
  rw [← hA.map_uniformOn, AEMeasurable.map_map_of_aemeasurable hφ (by fun_prop)]
  have h := (φ.comp A.subtype).map_uniformOn_univ
  rw [MonoidHom.coe_comp, Subgroup.coe_subtype, Set.range_comp, Subtype.range_coe] at h
  rw [h, Subgroup.coe_map]
