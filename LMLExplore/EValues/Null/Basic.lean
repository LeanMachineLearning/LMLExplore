/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.PVariable
public import LMLExplore.Probability.ProductMeasure
public import TauCeti.MeasureTheory.MeasurableSpace.Option
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Map
import LMLExplore.MeasureTheory.Measure.Option
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Operations on nulls

A null hypothesis is a set `S : Set (Measure Ω)` of measures, with no dominating measure and no
convexity. This file names the operations that build new nulls from old ones, so that inclusions
between nulls, such as `iidNull S₁ ⊆ indepNull S₁`, can be stated and used:

* `ProbabilityTheory.mapNull φ S`, the image of a null by a map: the laws of `φ` under the members
  of `S`;
* `ProbabilityTheory.piNull S`, the null of independent observations indexed by a finite type, the
  `i`-th with a law in `S i`;
* `ProbabilityTheory.sampleNull S₁ n`, the null of `n` independent observations with one law in
  `S₁`, on `Fin n → 𝓧`;
* `ProbabilityTheory.iidNull S₁`, the null of an i.i.d. sequence with law in `S₁`, on `ℕ → 𝓧`;
* `ProbabilityTheory.indepNull S₁`, the null of a sequence of independent observations, each with
  a law in `S₁` that may depend on the index.

The product of two nulls is Statlib's `Set.image2 Measure.prod S T`, the form of
`ProbabilityTheory.IsEVar.prod` and `ProbabilityTheory.maxEPower_prod_eq_add`. Its membership,
monotonicity and singleton lemmas are Mathlib's `Set.mem_image2`, `Set.image2_subset` and
`Set.image2_singleton`, and this file adds the masses of its members. The null
`ProbabilityTheory.piNull S` is Statlib's `Measure.pi '' Set.univ.pi S`, the form of
`ProbabilityTheory.isNumeraire_pi_numeraire`.

For each operation the file gives the membership lemma, monotonicity, the singleton and empty
cases, and the masses of the members: probability measures when those of the argument are, mass
at most one when those of the argument have mass at most one. The members of `iidNull S₁` and of
`indepNull S₁` have mass at most one for every `S₁`, since Mathlib's `Measure.infinitePi` is `0`
unless every factor is a probability measure.

## Main statements

* `ProbabilityTheory.mapNull_image`: the image by `φ` of a null `f '' I` is `g '' I` when `φ`
  carries `f i` to `g i` for every `i ∈ I`.
* `ProbabilityTheory.isEVar_mapNull_iff`, `ProbabilityTheory.isPVar_mapNull_iff`: for measurable
  `φ` and `X`, `X` is an e-variable (a p-variable) for the image of `S` by `φ` exactly when
  `X ∘ φ` is one for `S`.
* `ProbabilityTheory.isEVar_mapNull_id_iff`: the e-variables of the null trimmed to a
  sub-σ-algebra `m`, its image by the identity of `Ω` into `(Ω, m)`, are the `m`-measurable
  e-variables of the null.
* `ProbabilityTheory.IsEVar.comp_measurableEmbedding`, `ProbabilityTheory.IsEVar.extend_zero`: for a
  measurable embedding `φ`, an e-variable for `S` composed with `φ` is an e-variable for the
  restrictions `P.comap φ`, `P ∈ S`, and an e-variable for these restrictions, extended by `0`
  outside the range of `φ`, is an e-variable for `S`.
* `ProbabilityTheory.IsTest.extend_zero`: the same extension by `0` for a test of level `α`.
* `ProbabilityTheory.exists_isProbabilityMeasure_image_comap_some_eq`: a null of measures of mass at
  most one on `Ω` is the set of the restrictions of a null of probability measures on `Option Ω`;
  `ProbabilityTheory.exists_isProbabilityMeasure_image_pi_comap_some_eq` is the same for a set of
  families of measures.
* `MeasurableEmbedding.image_comap_mapNull`, `MeasurableEmbedding.sampleNull_image_comap`: the
  restrictions of the members of the image of `S` by `φ` are the members of `S`, and the samples of
  the restrictions of the members of `S` are the restrictions of the samples of `S`.
* `ProbabilityTheory.IsEVar.pi`, `ProbabilityTheory.IsExactEVar.pi`: for nulls of σ-finite
  measures, the product `x ↦ ∏ i, E i (x i)` of (exact) e-variables for the `S i` is an (exact)
  e-variable for `piNull S`.
* `ProbabilityTheory.sampleNull_subset_piNull`, `ProbabilityTheory.sampleNull_one_eq_piNull`: an
  i.i.d. sample is a family of independent observations, and for one observation there are no
  others.
* `ProbabilityTheory.IsEVar.prod_sampleNull`: the product of `n` copies of an e-variable for a null
  `S₁` of σ-finite measures is an e-variable for `sampleNull S₁ n`.
* `ProbabilityTheory.mapNull_arrowProdEquivProdArrow_sampleNull`: for nulls of σ-finite measures,
  the samples of the product of two nulls are the products of their samples.
* `ProbabilityTheory.iidNull_subset_indepNull`: an i.i.d. sequence is an independent sequence.
* `ProbabilityTheory.isEVar_iidNull_iff`: the e-variables for the i.i.d. null need only be checked
  under the i.i.d. laws of the probability measures of the null.
* `ProbabilityTheory.mapNull_initSeg_iidNull`: for a null of probability measures, the first `n`
  terms of the sequences of `iidNull S₁` have the laws of `sampleNull S₁ n`.
* `ProbabilityTheory.IsEVar.comp_initSeg`: for any `S₁`, an e-variable for `sampleNull S₁ n`,
  read at the first `n` terms, is an e-variable for `iidNull S₁`.
* `ProbabilityTheory.mapNull_shift_iterate_iidNull`: the i.i.d. null is invariant under the shift.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, Definition 3.1.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6, Definition 1.2.

The definitions follow the prototypes of `notes/book/Suggested.lean` (commit `88fb487`) in the
paper project `RemyDegenne/evalues_research` (Apache 2.0). `IsEVar.prod_sampleNull` is adapted
from the lemma of the same name in the file
`EValuesResearch/ForLMLExplore/EValues/ConstraintNull/Numeraire.lean` of that project. The
statements on measurable embeddings are adapted from
`EValuesResearch/ForLMLExplore/EValues/BipolarRate/MeasurableEmbedding.lean` of that project (commit
`6db2ef6`), where the measures are finite.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω Ω' Ω'' 𝓧 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ω'] [MeasurableSpace Ω'']
  {m𝓧 : MeasurableSpace 𝓧}

/-! ### The image of a null by a map -/

section MapNull

variable {φ : Ω → Ω'} {S T : Set (Measure Ω)} {P : Measure Ω} {μ : Measure Ω'}

/-- The image of a null by a map: the laws `P.map φ` of `φ` under the members `P` of `S`. The
σ-algebra of the target is an instance argument: `φ` and `S` do not determine it. -/
noncomputable def mapNull (φ : Ω → Ω') (S : Set (Measure Ω)) : Set (Measure Ω') :=
  Measure.map φ '' S

/-- The null `mapNull φ S` as the set `{P.map φ | P ∈ S}`, the spelling of Statlib's
`IsEVar.comp` and `maxUtility_map_le`. -/
theorem mapNull_def (φ : Ω → Ω') (S : Set (Measure Ω)) : mapNull φ S = {P.map φ | P ∈ S} :=
  (rfl)

@[simp]
theorem mem_mapNull : μ ∈ mapNull φ S ↔ ∃ P ∈ S, P.map φ = μ :=
  Iff.rfl

theorem map_mem_mapNull (hP : P ∈ S) : P.map φ ∈ mapNull φ S :=
  mem_image_of_mem _ hP

@[gcongr]
theorem mapNull_mono (hST : S ⊆ T) : mapNull φ S ⊆ mapNull φ T :=
  image_mono hST

@[simp]
theorem mapNull_empty : mapNull φ (∅ : Set (Measure Ω)) = ∅ :=
  image_empty _

@[simp]
theorem mapNull_singleton : mapNull φ {P} = {P.map φ} :=
  image_singleton

theorem mapNull_union : mapNull φ (S ∪ T) = mapNull φ S ∪ mapNull φ T :=
  image_union _ _ _

/-- If a map `φ` carries the measure `f i` to `g i` for every `i ∈ I`, then the image by `φ` of the
null `f '' I` is the null `g '' I`. -/
theorem mapNull_image {ι : Type*} {f : ι → Measure Ω} {g : ι → Measure Ω'} {I : Set ι}
    (h : ∀ i ∈ I, (f i).map φ = g i) : mapNull φ (f '' I) = g '' I := by
  rw [mapNull, image_image]
  exact image_congr h

@[simp]
theorem mapNull_id : mapNull id S = S := by
  simp [mapNull]

/-- The image of the image of a null is the image by the composition. -/
theorem mapNull_mapNull {ψ : Ω' → Ω''} (hψ : Measurable ψ) (hφ : Measurable φ) :
    mapNull ψ (mapNull φ S) = mapNull (ψ ∘ φ) S := by
  simp only [mapNull, image_image, Measure.map_map hψ hφ]

/-- The image by any map of a null of probability measures is a null of probability measures:
Mathlib's `Measure.map` along a map that is not almost everywhere measurable is a Dirac mass. -/
theorem isProbabilityMeasure_of_mem_mapNull (hS : ∀ P ∈ S, IsProbabilityMeasure P) :
    ∀ μ ∈ mapNull φ S, IsProbabilityMeasure μ := by
  rintro _ ⟨P, hP, rfl⟩
  have := hS P hP
  infer_instance

/-- The image by any map of a null of measures of mass at most one has members of mass at most
one. -/
theorem measure_univ_le_one_of_mem_mapNull (hS : ∀ P ∈ S, P univ ≤ 1) :
    ∀ μ ∈ mapNull φ S, μ univ ≤ 1 := by
  rintro _ ⟨P, hP, rfl⟩
  by_cases hφ : AEMeasurable φ P
  · rw [Measure.map_apply_of_aemeasurable hφ MeasurableSet.univ, preimage_univ]
    exact hS P hP
  · rcases eq_or_ne P 0 with rfl | hP0
    · simp
    · simp [Measure.map_of_not_aemeasurable_of_ne_zero hφ hP0]

/-- A measurable `X` is an e-variable for the image of `S` by a measurable map `φ` exactly when
`X ∘ φ` is an e-variable for `S`. Statlib's `IsEVar.comp` is the forward direction. -/
theorem isEVar_mapNull_iff (hφ : Measurable φ) {X : Ω' → ℝ≥0∞} (hX : Measurable X) :
    IsEVar X (mapNull φ S) ↔ IsEVar (X ∘ φ) S := by
  refine ⟨IsEVar.comp hφ, fun h ↦ ⟨hX, ?_⟩⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [lintegral_map hX hφ]
  exact h.lintegral_le_one hP

/-- **The null trimmed to a sub-σ-algebra.** For a sub-σ-algebra `m ≤ mΩ`, the e-variables on
`(Ω, m)` of the image `mapNull id S` of `S` by the identity of `Ω` into `(Ω, m)`, whose members
are the restrictions `P.trim hm` of the members of `S`, are the e-variables for `S` that are
`m`-measurable. -/
theorem isEVar_mapNull_id_iff {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ≥0∞} :
    IsEVar (m𝓧 := m) X (@mapNull _ _ _ m id S) ↔ IsEVar X S ∧ Measurable[m] X := by
  have hid : Measurable[mΩ, m] id := measurable_id'' hm
  refine ⟨fun h ↦ ⟨?_, h.measurable⟩, fun h ↦ ?_⟩
  · exact (@isEVar_mapNull_iff _ _ _ m _ _ hid _ h.measurable).1 h
  · exact (@isEVar_mapNull_iff _ _ _ m _ _ hid _ h.2).2 h.1

/-- A measurable `p` is a p-variable for the image of `S` by a measurable map `φ` exactly when
`p ∘ φ` is a p-variable for `S`. `IsPVar.comp` is the forward direction. -/
theorem isPVar_mapNull_iff (hφ : Measurable φ) {p : Ω' → ℝ≥0∞} (hp : Measurable p) :
    IsPVar p (mapNull φ S) ↔ IsPVar (p ∘ φ) S := by
  refine ⟨IsPVar.comp hφ, fun h ↦ ⟨hp, ?_⟩⟩
  rintro _ ⟨P, hP, rfl⟩ α
  rw [Measure.map_apply hφ (measurableSet_le hp measurable_const)]
  exact h.measure_le_le P hP α

/-- For a measurable embedding `φ`, the restrictions `μ.comap φ` of the members `μ` of the image of
`S` by `φ` are the members of `S`. -/
@[simp]
theorem _root_.MeasurableEmbedding.image_comap_mapNull (hφ : MeasurableEmbedding φ)
    (S : Set (Measure Ω)) : Measure.comap φ '' mapNull φ S = S := by
  simp [mapNull, image_image, hφ.comap_map]

/-- **Restriction of an e-variable.** For a measurable embedding `φ`, if `X` is an e-variable for a
null `S`, then `X ∘ φ` is an e-variable for the restrictions `P.comap φ` of the members `P` of
`S`. -/
theorem IsEVar.comp_measurableEmbedding {S : Set (Measure Ω')} {X : Ω' → ℝ≥0∞} (hX : IsEVar X S)
    (hφ : MeasurableEmbedding φ) : IsEVar (X ∘ φ) (Measure.comap φ '' S) := by
  refine ⟨hX.measurable.comp hφ.measurable, forall_mem_image.2 fun P hP ↦ ?_⟩
  simp_rw [Function.comp_apply]
  rw [← hφ.lintegral_map, hφ.map_comap]
  exact (setLIntegral_le_lintegral _ _).trans (hX.lintegral_le_one hP)

/-- **Extension of an e-variable by zero.** For a measurable embedding `φ`, an e-variable for the
restrictions `P.comap φ` of the members `P` of a null `S`, extended by `0` outside the range of `φ`,
is an e-variable for `S`. -/
theorem IsEVar.extend_zero {S : Set (Measure Ω')} {X : Ω → ℝ≥0∞}
    (hX : IsEVar X (Measure.comap φ '' S)) (hφ : MeasurableEmbedding φ) :
    IsEVar (Function.extend φ X 0) S := by
  refine ⟨hφ.measurable_extend hX.measurable measurable_const, fun P hP ↦ ?_⟩
  rw [hφ.lintegral_extend_zero]
  exact hX.lintegral_le_one (mem_image_of_mem _ hP)

/-- **Extension of a test by zero.** For a measurable embedding `φ`, a test of level `α` for the
restrictions `P.comap φ` of the members `P` of a null `S`, extended by `0` outside the range of `φ`,
is a test of level `α` for `S`. -/
theorem IsTest.extend_zero {S : Set (Measure Ω')} {ψ : Ω → ℝ≥0∞} {α : ℝ≥0∞}
    (hψ : IsTest ψ (Measure.comap φ '' S) α) (hφ : MeasurableEmbedding φ) :
    IsTest (Function.extend φ ψ 0) S α where
  measurable := hφ.measurable_extend hψ.measurable measurable_const
  le_one y := by
    rcases em (∃ x, φ x = y) with ⟨x, rfl⟩ | hy
    · exact (hφ.injective.extend_apply ψ 0 x).trans_le (hψ.le_one x)
    · rw [Function.extend_apply' _ _ _ hy]
      exact zero_le_one
  lintegral_le P hP := by
    rw [hφ.lintegral_extend_zero]
    exact hψ.lintegral_le _ (mem_image_of_mem _ hP)

/-- Every null of measures of mass at most one is the set of the restrictions to `Ω` of a null of
probability measures on `Option Ω`, which has one more point. -/
theorem exists_isProbabilityMeasure_image_comap_some_eq (hS : ∀ P ∈ S, P univ ≤ 1) :
    ∃ T : Set (Measure (Option Ω)), (∀ P ∈ T, IsProbabilityMeasure P) ∧
      Measure.comap some '' T = S := by
  refine ⟨{P | IsProbabilityMeasure P ∧ P.comap some ∈ S}, fun P hP ↦ hP.1, ?_⟩
  refine Subset.antisymm (image_subset_iff.2 fun P hP ↦ hP.2) fun P hP ↦ ?_
  obtain ⟨P', hP', h⟩ := exists_isProbabilityMeasure_comap_some_eq (hS P hP)
  exact ⟨P', ⟨hP', by rwa [h]⟩, h⟩

/-- Every set of families of measures of mass at most one on `Ω` is the set of the restrictions to
`Ω` of a set of families of probability measures on `Option Ω`, which has one more point. -/
theorem exists_isProbabilityMeasure_image_pi_comap_some_eq {ι : Type*} {Λ : Set (ι → Measure Ω)}
    (hΛ : ∀ ν ∈ Λ, ∀ i, ν i univ ≤ 1) :
    ∃ T : Set (ι → Measure (Option Ω)), (∀ ν ∈ T, ∀ i, IsProbabilityMeasure (ν i)) ∧
      (fun ν i ↦ (ν i).comap some) '' T = Λ := by
  choose! f hf using fun (P : Measure Ω) (hP : P univ ≤ 1) ↦
    exists_isProbabilityMeasure_comap_some_eq hP
  refine ⟨(fun ν i ↦ f (ν i)) '' Λ, forall_mem_image.2 fun ν hν i ↦ (hf _ (hΛ ν hν i)).1, ?_⟩
  rw [image_image]
  exact (image_congr fun ν hν ↦ funext fun i ↦ (hf _ (hΛ ν hν i)).2).trans (image_id' Λ)

end MapNull

/-! ### The product of two nulls -/

section Prod

variable {S : Set (Measure Ω)} {T : Set (Measure Ω')}

/-- The product of two nulls of probability measures is a null of probability measures. -/
theorem isProbabilityMeasure_of_mem_image2_prod (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hT : ∀ Q ∈ T, IsProbabilityMeasure Q) :
    ∀ μ ∈ image2 Measure.prod S T, IsProbabilityMeasure μ := by
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  have := hS P hP
  have := hT Q hQ
  infer_instance

/-- The product of two nulls of measures of mass at most one has members of mass at most one. -/
theorem measure_univ_le_one_of_mem_image2_prod (hS : ∀ P ∈ S, P univ ≤ 1)
    (hT : ∀ Q ∈ T, Q univ ≤ 1) : ∀ μ ∈ image2 Measure.prod S T, μ univ ≤ 1 := by
  rintro _ ⟨P, hP, Q, hQ, rfl⟩
  have : IsFiniteMeasure Q := ⟨(hT Q hQ).trans_lt ENNReal.one_lt_top⟩
  rw [← univ_prod_univ, Measure.prod_prod]
  exact mul_le_one (hS P hP) (hT Q hQ)

end Prod

/-! ### Finite products of nulls -/

section Pi

variable {ι : Type*} [Fintype ι] {𝓨 : ι → Type*} [∀ i, MeasurableSpace (𝓨 i)]
  {S T : ∀ i, Set (Measure (𝓨 i))} {P : ∀ i, Measure (𝓨 i)}

/-- The null of independent observations indexed by a finite type, the `i`-th with a law in
`S i`: the products `Measure.pi P` for `P i ∈ S i`. -/
noncomputable def piNull (S : ∀ i, Set (Measure (𝓨 i))) : Set (Measure (∀ i, 𝓨 i)) :=
  Measure.pi '' univ.pi S

/-- The null `piNull S` as the image under `Measure.pi` of the families of members of the `S i`,
the spelling of Statlib's `isNumeraire_pi_numeraire`. -/
theorem piNull_def (S : ∀ i, Set (Measure (𝓨 i))) : piNull S = Measure.pi '' univ.pi S :=
  (rfl)

@[simp]
theorem mem_piNull {μ : Measure (∀ i, 𝓨 i)} :
    μ ∈ piNull S ↔ ∃ P : ∀ i, Measure (𝓨 i), (∀ i, P i ∈ S i) ∧ Measure.pi P = μ := by
  simp only [piNull_def, mem_image, mem_univ_pi]

theorem pi_mem_piNull (hP : ∀ i, P i ∈ S i) : Measure.pi P ∈ piNull S :=
  mem_image_of_mem _ (mem_univ_pi.2 hP)

/-- A property holds for every member of `piNull S` exactly when it holds for the product
`Measure.pi P` of every family `P` of members of the `S i`. -/
theorem forall_mem_piNull {p : Measure (∀ i, 𝓨 i) → Prop} :
    (∀ μ ∈ piNull S, p μ) ↔ ∀ P : ∀ i, Measure (𝓨 i), (∀ i, P i ∈ S i) → p (Measure.pi P) := by
  simp only [piNull_def, forall_mem_image, mem_univ_pi]

@[gcongr]
theorem piNull_mono (hST : ∀ i, S i ⊆ T i) : piNull S ⊆ piNull T :=
  image_mono (pi_mono fun i _ ↦ hST i)

/-- The null `piNull S` is empty exactly when one of the `S i` is. -/
@[simp]
theorem piNull_eq_empty_iff : piNull S = ∅ ↔ ∃ i, S i = ∅ := by
  simp [piNull_def]

@[simp]
theorem piNull_singleton (P : ∀ i, Measure (𝓨 i)) : piNull (fun i ↦ {P i}) = {Measure.pi P} := by
  rw [piNull_def, univ_pi_singleton, image_singleton]

/-- The products of nulls of probability measures are probability measures. -/
theorem isProbabilityMeasure_of_mem_piNull (hS : ∀ i, ∀ P ∈ S i, IsProbabilityMeasure P) :
    ∀ μ ∈ piNull S, IsProbabilityMeasure μ :=
  forall_mem_piNull.2 fun P hP ↦
    have := fun i ↦ hS i (P i) (hP i)
    inferInstance

/-- The products of nulls of measures of mass at most one have mass at most one. -/
theorem measure_univ_le_one_of_mem_piNull (hS : ∀ i, ∀ P ∈ S i, P univ ≤ 1) :
    ∀ μ ∈ piNull S, μ univ ≤ 1 :=
  forall_mem_piNull.2 fun P hP ↦ by
    have (i : ι) : IsFiniteMeasure (P i) := ⟨(hS i (P i) (hP i)).trans_lt ENNReal.one_lt_top⟩
    rw [Measure.pi_univ]
    exact Finset.prod_le_one fun i _ ↦ hS i (P i) (hP i)

/-- The product `x ↦ ∏ i, E i (x i)` of e-variables `E i` for nulls `S i` of σ-finite measures is
an e-variable for the null `piNull S` of their products. -/
theorem IsEVar.pi {E : ∀ i, 𝓨 i → ℝ≥0∞} (hS : ∀ i, ∀ P ∈ S i, SigmaFinite P)
    (hE : ∀ i, IsEVar (E i) (S i)) : IsEVar (fun x ↦ ∏ i, E i (x i)) (piNull S) where
  measurable :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hE i).measurable.comp (measurable_pi_apply i)
  lintegral_le_one := forall_mem_piNull.2 fun P hP ↦ by
    have := fun i ↦ hS i (P i) (hP i)
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun i ↦ (hE i).measurable]
    exact Finset.prod_le_one fun i _ ↦ (hE i).lintegral_le_one (hP i)

/-- The product `x ↦ ∏ i, E i (x i)` of exact e-variables `E i` for nulls `S i` of σ-finite
measures is an exact e-variable for the null `piNull S` of their products. -/
theorem IsExactEVar.pi {E : ∀ i, 𝓨 i → ℝ≥0∞} (hS : ∀ i, ∀ P ∈ S i, SigmaFinite P)
    (hE : ∀ i, IsExactEVar (E i) (S i)) : IsExactEVar (fun x ↦ ∏ i, E i (x i)) (piNull S) where
  toIsEVar := IsEVar.pi hS fun i ↦ (hE i).toIsEVar
  lintegral_eq_one := forall_mem_piNull.2 fun P hP ↦ by
    have := fun i ↦ hS i (P i) (hP i)
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun i ↦ (hE i).measurable]
    exact Finset.prod_eq_one fun i _ ↦ (hE i).lintegral_eq_one (hP i)

end Pi

/-! ### Samples, i.i.d. sequences and independent sequences -/

section Sample

variable {S₁ T₁ : Set (Measure 𝓧)} {P : Measure 𝓧} {n : ℕ}

/-- The null of `n` independent observations with one law in `S₁`: the product laws
`Measure.pi fun _ : Fin n ↦ P` for `P ∈ S₁`. -/
noncomputable def sampleNull (S₁ : Set (Measure 𝓧)) (n : ℕ) : Set (Measure (Fin n → 𝓧)) :=
  (fun P ↦ Measure.pi fun _ : Fin n ↦ P) '' S₁

/-- The null `sampleNull S₁ n` as the image of `S₁` under `P ↦ Measure.pi fun _ : Fin n ↦ P`. -/
theorem sampleNull_def (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    sampleNull S₁ n = (fun P ↦ Measure.pi fun _ : Fin n ↦ P) '' S₁ :=
  (rfl)

@[simp]
theorem mem_sampleNull {μ : Measure (Fin n → 𝓧)} :
    μ ∈ sampleNull S₁ n ↔ ∃ P ∈ S₁, (Measure.pi fun _ : Fin n ↦ P) = μ :=
  Iff.rfl

theorem pi_mem_sampleNull (hP : P ∈ S₁) : (Measure.pi fun _ : Fin n ↦ P) ∈ sampleNull S₁ n :=
  mem_image_of_mem _ hP

/-- A property holds for every member of `sampleNull S₁ n` exactly when it holds for the product
law `Measure.pi fun _ : Fin n ↦ P` of every `P ∈ S₁`. -/
theorem forall_mem_sampleNull {p : Measure (Fin n → 𝓧) → Prop} :
    (∀ μ ∈ sampleNull S₁ n, p μ) ↔ ∀ P ∈ S₁, p (Measure.pi fun _ : Fin n ↦ P) :=
  forall_mem_image

/-- If a map `φ` carries the `n`-sample law of `f i` to `g i` for every `i ∈ I`, then the image
by `φ` of the samples of the null `f '' I` is the null `g '' I`. -/
theorem mapNull_sampleNull_image {ι : Type*} {f : ι → Measure 𝓧} {g : ι → Measure Ω'} {I : Set ι}
    {φ : (Fin n → 𝓧) → Ω'} (h : ∀ i ∈ I, (Measure.pi fun _ : Fin n ↦ f i).map φ = g i) :
    mapNull φ (sampleNull (f '' I) n) = g '' I := by
  rw [sampleNull_def, image_image]
  exact mapNull_image h

/-- If a map `φ`, applied to each observation, carries the `n`-sample law of every member `P` of
`S₁` to the `n`-sample law of `P.map φ`, then the samples of the image of `S₁` by `φ` are the images
of the samples of `S₁`. -/
theorem sampleNull_mapNull {φ : 𝓧 → Ω'}
    (h : ∀ P ∈ S₁, (Measure.pi fun _ : Fin n ↦ P).map (fun x i ↦ φ (x i)) =
      Measure.pi fun _ : Fin n ↦ P.map φ) :
    sampleNull (mapNull φ S₁) n = mapNull (fun x i ↦ φ (x i)) (sampleNull S₁ n) := by
  rw [sampleNull_def, sampleNull_def, mapNull_image h]
  simp only [mapNull, image_image]

/-- **Samples of pairs.** For two nulls of σ-finite measures, the null of `n` independent pairs with
one law `P.prod R`, for `P ∈ S₁` and `R ∈ S₂`, is, up to the order of the coordinates, the product
of the null of `n` observations with one law in `S₁` and of that with one law in `S₂`. -/
theorem mapNull_arrowProdEquivProdArrow_sampleNull {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    {S₂ : Set (Measure 𝓨)} (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hS₂ : ∀ R ∈ S₂, SigmaFinite R)
    (n : ℕ) :
    mapNull (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓨 (Fin n))
        (sampleNull (image2 Measure.prod S₁ S₂) n) =
      image2 Measure.prod (sampleNull S₁ n) (sampleNull S₂ n) := by
  simp only [mapNull, sampleNull_def, image_image2, image2_image_left, image2_image_right]
  refine image2_congr fun P hP R hR ↦ ?_
  have := hS₁ P hP
  have := hS₂ R hR
  exact (measurePreserving_arrowProdEquivProdArrow 𝓧 𝓨 (Fin n) (fun _ ↦ P) fun _ ↦ R).map_eq

@[gcongr]
theorem sampleNull_mono (hST : S₁ ⊆ T₁) (n : ℕ) : sampleNull S₁ n ⊆ sampleNull T₁ n :=
  image_mono hST

@[simp]
theorem sampleNull_empty (n : ℕ) : sampleNull (∅ : Set (Measure 𝓧)) n = ∅ :=
  image_empty _

/-- The null `sampleNull S₁ n` is nonempty exactly when `S₁` is. -/
@[simp]
theorem sampleNull_nonempty_iff : (sampleNull S₁ n).Nonempty ↔ S₁.Nonempty :=
  image_nonempty

@[simp]
theorem sampleNull_singleton (P : Measure 𝓧) (n : ℕ) :
    sampleNull {P} n = {Measure.pi fun _ : Fin n ↦ P} :=
  image_singleton

@[simp]
theorem sampleNull_insert (P : Measure 𝓧) (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    sampleNull (insert P S₁) n = insert (Measure.pi fun _ : Fin n ↦ P) (sampleNull S₁ n) :=
  image_insert_eq

/-- For a measurable embedding `φ`, the samples of the restrictions `P.comap φ` of the members `P`
of `S` are the restrictions of the samples of `S` along `φ` applied to each observation. -/
theorem _root_.MeasurableEmbedding.sampleNull_image_comap {φ : 𝓧 → Ω'}
    (hφ : MeasurableEmbedding φ) (S : Set (Measure Ω')) (n : ℕ) :
    sampleNull (Measure.comap φ '' S) n =
      Measure.comap (Pi.map fun _ ↦ φ) '' sampleNull S n := by
  simp only [sampleNull_def, image_image, Measure.pi_comap_piMap _ fun _ ↦ hφ]

/-- A sample of `n` i.i.d. observations with law in `S₁` is a family of `n` independent
observations with laws in `S₁`. -/
theorem sampleNull_subset_piNull (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    sampleNull S₁ n ⊆ piNull fun _ : Fin n ↦ S₁ := by
  rintro _ ⟨P, hP, rfl⟩
  exact pi_mem_piNull fun _ ↦ hP

/-- A sample of one observation is a family of one independent observation. -/
theorem sampleNull_one_eq_piNull (S₁ : Set (Measure 𝓧)) :
    sampleNull S₁ 1 = piNull fun _ : Fin 1 ↦ S₁ := by
  refine (sampleNull_subset_piNull S₁ 1).antisymm fun μ hμ ↦ ?_
  obtain ⟨P, hP, rfl⟩ := mem_piNull.1 hμ
  have hP0 : P = fun _ ↦ P 0 := funext fun i ↦ congrArg P (Subsingleton.elim i 0)
  rw [hP0]
  exact pi_mem_sampleNull (hP 0)

/-- The samples of a null of probability measures have probability laws. -/
theorem isProbabilityMeasure_of_mem_sampleNull (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (n : ℕ) :
    ∀ μ ∈ sampleNull S₁ n, IsProbabilityMeasure μ := fun μ hμ ↦
  isProbabilityMeasure_of_mem_piNull (fun _ ↦ hS₁) μ (sampleNull_subset_piNull S₁ n hμ)

/-- The samples of a null of measures of mass at most one have laws of mass at most one. -/
theorem measure_univ_le_one_of_mem_sampleNull (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (n : ℕ) :
    ∀ μ ∈ sampleNull S₁ n, μ univ ≤ 1 := fun μ hμ ↦
  measure_univ_le_one_of_mem_piNull (fun _ ↦ hS₁) μ (sampleNull_subset_piNull S₁ n hμ)

/-- The product `x ↦ ∏ k, E (x k)` of copies of an e-variable `E` for a null `S₁` of σ-finite
measures is an e-variable for the `n`-sample null `sampleNull S₁ n`. -/
theorem IsEVar.prod_sampleNull {E : 𝓧 → ℝ≥0∞} (hS₁ : ∀ P ∈ S₁, SigmaFinite P)
    (hE : IsEVar E S₁) (n : ℕ) :
    IsEVar (fun x : Fin n → 𝓧 ↦ ∏ k, E (x k)) (sampleNull S₁ n) :=
  (IsEVar.pi (fun _ ↦ hS₁) fun _ ↦ hE).anti_set (sampleNull_subset_piNull S₁ n)

/-- The null of an i.i.d. sequence with law in `S₁`: the laws
`Measure.infinitePi fun _ : ℕ ↦ P` for `P ∈ S₁`. -/
noncomputable def iidNull (S₁ : Set (Measure 𝓧)) : Set (Measure (ℕ → 𝓧)) :=
  (fun P ↦ Measure.infinitePi fun _ : ℕ ↦ P) '' S₁

/-- The null `iidNull S₁` as the image of `S₁` under `P ↦ Measure.infinitePi fun _ : ℕ ↦ P`. -/
theorem iidNull_def (S₁ : Set (Measure 𝓧)) :
    iidNull S₁ = (fun P ↦ Measure.infinitePi fun _ : ℕ ↦ P) '' S₁ :=
  (rfl)

@[simp]
theorem mem_iidNull {μ : Measure (ℕ → 𝓧)} :
    μ ∈ iidNull S₁ ↔ ∃ P ∈ S₁, (Measure.infinitePi fun _ : ℕ ↦ P) = μ :=
  Iff.rfl

theorem infinitePi_mem_iidNull (hP : P ∈ S₁) : (Measure.infinitePi fun _ : ℕ ↦ P) ∈ iidNull S₁ :=
  mem_image_of_mem _ hP

/-- A property holds for every member of `iidNull S₁` exactly when it holds for the law
`Measure.infinitePi fun _ : ℕ ↦ P` of every `P ∈ S₁`. -/
theorem forall_mem_iidNull {p : Measure (ℕ → 𝓧) → Prop} :
    (∀ μ ∈ iidNull S₁, p μ) ↔ ∀ P ∈ S₁, p (Measure.infinitePi fun _ : ℕ ↦ P) :=
  forall_mem_image

@[gcongr]
theorem iidNull_mono (hST : S₁ ⊆ T₁) : iidNull S₁ ⊆ iidNull T₁ :=
  image_mono hST

@[simp]
theorem iidNull_empty : iidNull (∅ : Set (Measure 𝓧)) = ∅ :=
  image_empty _

/-- The null `iidNull S₁` is nonempty exactly when `S₁` is. -/
@[simp]
theorem iidNull_nonempty_iff : (iidNull S₁).Nonempty ↔ S₁.Nonempty :=
  image_nonempty

@[simp]
theorem iidNull_singleton (P : Measure 𝓧) :
    iidNull {P} = {Measure.infinitePi fun _ : ℕ ↦ P} :=
  image_singleton

@[simp]
theorem iidNull_insert (P : Measure 𝓧) (S₁ : Set (Measure 𝓧)) :
    iidNull (insert P S₁) = insert (Measure.infinitePi fun _ : ℕ ↦ P) (iidNull S₁) :=
  image_insert_eq

theorem iidNull_union (S₁ T₁ : Set (Measure 𝓧)) :
    iidNull (S₁ ∪ T₁) = iidNull S₁ ∪ iidNull T₁ :=
  image_union _ _ _

/-- The members of the i.i.d. null of a null of probability measures are probability measures. -/
theorem isProbabilityMeasure_of_mem_iidNull (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    ∀ μ ∈ iidNull S₁, IsProbabilityMeasure μ := by
  rintro _ ⟨P, hP, rfl⟩
  have := hS₁ P hP
  infer_instance

/-- The null of a sequence of independent observations, each with a law in `S₁`: the laws
`Measure.infinitePi P` for `P : ℕ → Measure 𝓧` with `P i ∈ S₁` for every `i`. -/
noncomputable def indepNull (S₁ : Set (Measure 𝓧)) : Set (Measure (ℕ → 𝓧)) :=
  Measure.infinitePi '' {P : ℕ → Measure 𝓧 | ∀ i, P i ∈ S₁}

/-- The null `indepNull S₁` as the image under `Measure.infinitePi` of the sequences of members
of `S₁`. -/
theorem indepNull_def (S₁ : Set (Measure 𝓧)) :
    indepNull S₁ = Measure.infinitePi '' {P : ℕ → Measure 𝓧 | ∀ i, P i ∈ S₁} :=
  (rfl)

@[simp]
theorem mem_indepNull {μ : Measure (ℕ → 𝓧)} :
    μ ∈ indepNull S₁ ↔ ∃ P : ℕ → Measure 𝓧, (∀ i, P i ∈ S₁) ∧ Measure.infinitePi P = μ :=
  Iff.rfl

theorem infinitePi_mem_indepNull {P : ℕ → Measure 𝓧} (hP : ∀ i, P i ∈ S₁) :
    Measure.infinitePi P ∈ indepNull S₁ :=
  mem_image_of_mem _ hP

/-- A property holds for every member of `indepNull S₁` exactly when it holds for the law
`Measure.infinitePi P` of every sequence `P` of members of `S₁`. -/
theorem forall_mem_indepNull {p : Measure (ℕ → 𝓧) → Prop} :
    (∀ μ ∈ indepNull S₁, p μ) ↔
      ∀ P : ℕ → Measure 𝓧, (∀ i, P i ∈ S₁) → p (Measure.infinitePi P) :=
  forall_mem_image

@[gcongr]
theorem indepNull_mono (hST : S₁ ⊆ T₁) : indepNull S₁ ⊆ indepNull T₁ :=
  image_mono fun _ hP i ↦ hST (hP i)

@[simp]
theorem indepNull_empty : indepNull (∅ : Set (Measure 𝓧)) = ∅ := by
  simp [indepNull]

@[simp]
theorem indepNull_singleton (P : Measure 𝓧) :
    indepNull {P} = {Measure.infinitePi fun _ : ℕ ↦ P} := by
  ext μ
  simp only [mem_indepNull, mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨fun _ ↦ P, fun _ ↦ rfl, h.symm⟩⟩
  rintro ⟨Q, hQ, rfl⟩
  rw [show Q = fun _ ↦ P from funext hQ]

/-- The members of the independent null of a null of probability measures are probability
measures. -/
theorem isProbabilityMeasure_of_mem_indepNull (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) :
    ∀ μ ∈ indepNull S₁, IsProbabilityMeasure μ := by
  rintro _ ⟨P, hP, rfl⟩
  have := fun i ↦ hS₁ (P i) (hP i)
  infer_instance

/-- Every member of the independent null of any null has mass at most one: the infinite product
is a probability measure when every factor is one, and `0` otherwise. -/
theorem measure_univ_le_one_of_mem_indepNull (S₁ : Set (Measure 𝓧)) :
    ∀ μ ∈ indepNull S₁, μ univ ≤ 1 := by
  rintro _ ⟨P, -, rfl⟩
  by_cases h : ∀ i, IsProbabilityMeasure (P i)
  · exact prob_le_one
  · obtain ⟨i, hi⟩ := not_forall.1 h
    simp [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure hi]

/-- An i.i.d. sequence with law in `S₁` is an independent sequence with laws in `S₁`. -/
theorem iidNull_subset_indepNull (S₁ : Set (Measure 𝓧)) : iidNull S₁ ⊆ indepNull S₁ := by
  rintro _ ⟨P, hP, rfl⟩
  exact infinitePi_mem_indepNull fun _ ↦ hP

/-- Every member of the i.i.d. null of any null has mass at most one. -/
theorem measure_univ_le_one_of_mem_iidNull (S₁ : Set (Measure 𝓧)) :
    ∀ μ ∈ iidNull S₁, μ univ ≤ 1 :=
  fun μ hμ ↦ measure_univ_le_one_of_mem_indepNull S₁ μ (iidNull_subset_indepNull S₁ hμ)

/-- Every member of the i.i.d. null of any null is a finite measure. -/
theorem isFiniteMeasure_of_mem_iidNull (S₁ : Set (Measure 𝓧)) :
    ∀ μ ∈ iidNull S₁, IsFiniteMeasure μ :=
  fun μ hμ ↦ ⟨(measure_univ_le_one_of_mem_iidNull S₁ μ hμ).trans_lt ENNReal.one_lt_top⟩

/-- The e-variables for the i.i.d. null are the measurable functions with expectation at most `1`
under the i.i.d. law of every probability measure of `S₁`: the i.i.d. law of any other measure is
`0`. -/
theorem isEVar_iidNull_iff {X : (ℕ → 𝓧) → ℝ≥0∞} :
    IsEVar X (iidNull S₁) ↔ Measurable X ∧ ∀ P ∈ S₁, IsProbabilityMeasure P →
      ∫⁻ ω, X ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.measurable, fun P hP _ ↦ h.lintegral_le_one (infinitePi_mem_iidNull hP)⟩,
    fun ⟨hX, h⟩ ↦ ⟨hX, forall_mem_iidNull.2 fun P hP ↦ ?_⟩⟩
  by_cases hPp : IsProbabilityMeasure P
  · exact h P hP hPp
  · simp [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ P) (i := 0) hPp]

/-- For a null of probability measures, the first `n` terms `initSeg n` of the sequences of
`iidNull S₁` have the laws of `sampleNull S₁ n`. Without the probability measures this fails: the
i.i.d. law of a measure of mass `2` is `0`, while its product law on `Fin n → 𝓧` has mass
`2 ^ n`. -/
theorem mapNull_initSeg_iidNull (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (n : ℕ) :
    mapNull (initSeg n) (iidNull S₁) = sampleNull S₁ n := by
  rw [iidNull, mapNull, image_image]
  refine image_congr fun P hP ↦ ?_
  have := hS₁ P hP
  exact (measurePreserving_initSeg (fun _ ↦ P) n).map_eq

/-- An e-variable for the `n`-sample null, read at the first `n` terms of a sequence, is an
e-variable for the i.i.d. null. Unlike `ProbabilityTheory.mapNull_initSeg_iidNull`, this holds
for any `S₁`: the i.i.d. law of a measure that is not a probability measure is `0`. -/
theorem IsEVar.comp_initSeg {n : ℕ} {X : (Fin n → 𝓧) → ℝ≥0∞} (hX : IsEVar X (sampleNull S₁ n)) :
    IsEVar (fun ω ↦ X (initSeg n ω)) (iidNull S₁) :=
  isEVar_iidNull_iff.2 ⟨hX.measurable.comp (measurable_initSeg n), fun P hP _ ↦ by
    rw [(measurePreserving_initSeg (fun _ ↦ P) n).lintegral_comp hX.measurable]
    exact hX.lintegral_le_one ⟨P, hP, rfl⟩⟩

/-- **The i.i.d. null is invariant under the shift.** The sequences of `iidNull S₁` shifted by `n`
terms have the laws of `iidNull S₁`, for any `S₁`: the shift preserves the i.i.d. law of a
probability measure, and the i.i.d. law of any other measure is `0`. -/
theorem mapNull_shift_iterate_iidNull (S₁ : Set (Measure 𝓧)) (n : ℕ) :
    mapNull (TauCeti.Probability.shift 𝓧)^[n] (iidNull S₁) = iidNull S₁ := by
  rw [iidNull, mapNull, image_image]
  refine image_congr fun P _ ↦ ?_
  by_cases hP : IsProbabilityMeasure P
  · exact (measurePreserving_shift_iterate P n).map_eq
  · simp [Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure (μ := fun _ : ℕ ↦ P) (i := 0) hP]

end Sample

end ProbabilityTheory
