/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.EValues.PartitionDivergence
public import LMLExplore.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import LMLExplore.Analysis.Subadditive
import Statlib.Divergence.KullbackLeibler.CondKL
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.MeasureTheory.SetAlgebra

/-!
# The generalized null laws of a null

Let `S₁` be a null hypothesis on `𝓧`, a set of measures. The laws of the blocks of a measure `P`
are the family `k ↦ P ^ (k + 1)` of set functions on `Fin (k + 1) → 𝓧`, the laws of `k + 1`
independent observations of law `P` (`ProbabilityTheory.blockLaws`). The **generalized null laws**
of `S₁` are the closure of the families of the members of `S₁` for the convergence on every set of
every block, that is, for the product topology on the families of set functions
`(k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞` [EVR26, Note 43, Section 3]. The closure is compact, as a
closed set of a product of copies of `[0, ∞]`.

For a null of probability measures:

* each block of a generalized null law vanishes on `∅` and is additive on the measurable sets: it
  is an additive content on the measurable sets (`ProbabilityTheory.blockContent`), that is, a
  finitely additive measure, of mass one and with values at most one;
* each block is symmetric under the permutations of the coordinates;
* the family is a product on rectangles: the block of `a + b` observations gives to the set of the
  concatenations of a point of `A` (of `a` observations) and of a point of `B` (of `b`
  observations) the product of the masses of `A` and `B`. With `B` the whole space, the family is
  consistent: the first `k + 1` observations of the block of `k + 2` have the law of the block of
  `k + 1`. On the points, the block of `k + 1` observations gives to a point the product of the
  masses that the block of one observation gives to its terms;
* the countably additive part of each block (`MeasureTheory.countablyAdditivePart`, from the
  Yosida–Hewitt decomposition) is in the effective null of the sample null, and so is every
  measure below the block on the measurable sets. With measurable singletons, it agrees with the
  block on the points: the countably additive part of the block of one observation is in the
  pointwise closure of the null, and on a countable space the countably additive part of each
  block is the power of that of the block of one observation;
* for a probability measure `Q₁`, the divergence `H(Q₁ ^ (k + 1) | ν k)` over finite measurable
  partitions (`ProbabilityTheory.partitionDivergence`) is superadditive in the number of
  observations, so that `H(Q₁ ^ (k + 1) | ν k) / (k + 1)` tends to its supremum.

## Main definitions

* `ProbabilityTheory.blockLaws P`: the laws of the blocks of `P`, `k ↦ P ^ (k + 1)`.
* `ProbabilityTheory.generalizedNullLaws S₁`: the closure of the laws of the blocks of the members
  of `S₁`.
* `ProbabilityTheory.blockContent hν k`: the block of `k + 1` observations of a generalized null
  law `ν`, as an additive content on the measurable sets.

## Main statements

* `ProbabilityTheory.generalizedNullLaws_subset_of_isClosed`: a closed set that contains the laws
  of the blocks of every member of `S₁` contains every generalized null law.
* `ProbabilityTheory.isCompact_generalizedNullLaws`: the generalized null laws form a compact set.
* `ProbabilityTheory.apply_univ_of_mem_generalizedNullLaws`,
  `ProbabilityTheory.apply_le_one_of_mem_generalizedNullLaws`,
  `ProbabilityTheory.apply_ne_top_of_mem_generalizedNullLaws`: for a null of probability measures,
  each block has mass one, and for a null of measures of mass at most one, its values are at most
  one, hence finite.
* `ProbabilityTheory.apply_preimage_comp_perm_of_mem_generalizedNullLaws`: for a null of σ-finite
  measures, each block is symmetric under the permutations of the coordinates.
* `ProbabilityTheory.apply_piFinAppend_image_prod_of_mem_generalizedNullLaws`: for a null of
  measures of mass at most one, the generalized null laws are products on rectangles.
* `ProbabilityTheory.apply_preimage_init_of_mem_generalizedNullLaws`: the generalized null laws of a
  null of probability measures are consistent.
* `ProbabilityTheory.apply_singleton_of_mem_generalizedNullLaws`: for a null of measures of mass at
  most one, the generalized null laws are products on points.
* `ProbabilityTheory.mem_effectiveSet_sampleNull_of_le_of_mem_generalizedNullLaws`,
  `ProbabilityTheory.countablyAdditivePart_mem_effectiveSet_sampleNull`: a measure below a block,
  in particular the countably additive part of the block, is in the effective null of the sample
  null.
* `ProbabilityTheory.map_countablyAdditivePart_mem_pointwiseClosure`: on a space with measurable
  singletons, for a null of σ-finite measures, the countably additive part of the block of one
  observation, read on `𝓧`, is in the pointwise closure of the null.
* `ProbabilityTheory.countablyAdditivePart_eq_pi_of_mem_generalizedNullLaws`: on a countable space
  with measurable singletons, for a null of measures of mass at most one, the countably additive
  part of the block of `k + 1` observations is the `(k + 1)`-th power of that of the block of one
  observation, read on `𝓧`.
* `partitionDivergence_eq_klIntegral_countablyAdditivePart_of_mem_generalizedNullLaws` (in
  `ProbabilityTheory`): for a null of measures of mass at most one, the divergence to a block is
  `klIntegral` to its countably additive part.
* `ProbabilityTheory.lowerSemicontinuousOn_klIntegral_cellMeasure_generalizedNullLaws`: the
  divergence on one finite partition of a block is lower semicontinuous on the generalized null
  laws.
* `ProbabilityTheory.partitionDivergence_add_le_of_mem_generalizedNullLaws`,
  `ProbabilityTheory.tendsto_partitionDivergence_div_of_mem_generalizedNullLaws`: for a null of
  probability measures, the divergence to a generalized null law is superadditive in the number
  of observations, and the divergence rate is a limit [DS26, Theorem 4.16, last sentence].

## Implementation notes

The blocks are indexed by `k` with `k + 1` observations, as in `ProbabilityTheory.bipolarRate_def`,
so that a block is never empty; the block of `j + 1 + (k + 1)` observations is the one of index
`j + 1 + k`. The generalized null laws are families of functions of all the sets of the blocks,
with the product topology of `ℝ≥0∞`-valued functions: only their
values on measurable sets enter the contents and the divergences.

A condition on finitely many values of a family that defines a closed set, and that holds for the
laws of the blocks of every member of `S₁`, holds for every generalized null law. This gives the
additivity, the masses, the symmetry and the cell masses. For the product on rectangles, the
condition `ν (j + 1 + k) (A × B) = min (ν j A) 1 * min (ν k B) 1` is closed, the product being
continuous where the factors are finite. A measure below a block is below the limits of the laws
of the blocks of members of the null, and the effective null is closed under such limits
(`ProbabilityTheory.mem_effectiveSet_of_measure_le_liminf`). The countably additive part of a
block agrees with it on the points (`MeasureTheory.countablyAdditivePart_apply_singleton`), and on
a countable space a measure is determined by the masses of its points, so that the products on
points give the powers. For the superadditivity, the product
of two finite partitions of the first `j + 1` and of the last `k + 1` observations of a block is a
finite partition of the block (`ProbabilityTheory.finPartitionProd`), on which the cell masses of
`ν` are the product of the cell masses on the two partitions, and the relative entropy of products
is the sum (`ProbabilityTheory.klDiv_prod_two`); Fekete's lemma
(`EReal.tendsto_div_iSup_of_superadditive`) gives the limit.

The statements and proofs are adapted from `EValuesResearch/Results/Saturation.lean` and
`EValuesResearch/Results/RateComplements.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, which formalize [DS26, Definition 4.15, Theorem 4.16],
rewritten on the API of LMLExplore; the symmetry, the consistency and the lower semicontinuity are
proved here.

## References

* [DS26] R. Degenne and G. Serré, *The optimal rates of sequential testing and bandit
  identification*, arXiv:2612.05673v1.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
-/

public section

open MeasureTheory InformationTheory Filter Set Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {P : Measure 𝓧} {S₁ T₁ : Set (Measure 𝓧)}
  {ν : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞}

/-! ### The generalized null laws -/

/-- The laws of the blocks of a measure `P` on `𝓧`: the family `k ↦ P ^ (k + 1)` of set functions
on `Fin (k + 1) → 𝓧`, whose value at `k` is the law of `k + 1` independent observations of law
`P`. -/
noncomputable def blockLaws (P : Measure 𝓧) : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞ :=
  fun k A ↦ Measure.pi (fun _ : Fin (k + 1) ↦ P) A

/-- The block of `k + 1` observations of the laws of the blocks of `P` is `P ^ (k + 1)`. -/
@[simp]
theorem blockLaws_apply (P : Measure 𝓧) (k : ℕ) (A : Set (Fin (k + 1) → 𝓧)) :
    blockLaws P k A = Measure.pi (fun _ : Fin (k + 1) ↦ P) A :=
  (rfl)

/-- The **generalized null laws** of a null `S₁`: the closure of the laws of the blocks
`blockLaws P` of the members `P` of `S₁`, for the convergence on every set of every block, that is,
for the product topology on the families of set functions
`(k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞` [DS26, Definition 4.15]. -/
noncomputable def generalizedNullLaws (S₁ : Set (Measure 𝓧)) :
    Set ((k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞) :=
  closure (blockLaws '' S₁)

/-- The definition of the generalized null laws, as a closure. -/
theorem generalizedNullLaws_def (S₁ : Set (Measure 𝓧)) :
    generalizedNullLaws S₁ = closure (blockLaws '' S₁) :=
  (rfl)

/-- The laws of the blocks of a member of the null are a generalized null law. -/
theorem blockLaws_mem_generalizedNullLaws (hP : P ∈ S₁) : blockLaws P ∈ generalizedNullLaws S₁ :=
  subset_closure (mem_image_of_mem _ hP)

/-- **Closed conditions pass to the generalized null laws**: a closed set of families that contains
the laws of the blocks of every member of `S₁` contains every generalized null law of `S₁`. -/
theorem generalizedNullLaws_subset_of_isClosed
    {C : Set ((k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞)} (hC : IsClosed C)
    (h : ∀ P ∈ S₁, blockLaws P ∈ C) : generalizedNullLaws S₁ ⊆ C :=
  closure_minimal (image_subset_iff.2 h) hC

/-- The generalized null laws form a closed set. -/
theorem isClosed_generalizedNullLaws (S₁ : Set (Measure 𝓧)) :
    IsClosed (generalizedNullLaws S₁) :=
  isClosed_closure

/-- The generalized null laws form a compact set. -/
theorem isCompact_generalizedNullLaws (S₁ : Set (Measure 𝓧)) :
    IsCompact (generalizedNullLaws S₁) :=
  (isClosed_generalizedNullLaws S₁).isCompact

/-- The generalized null laws are monotone in the null. -/
@[gcongr]
theorem generalizedNullLaws_mono (h : S₁ ⊆ T₁) :
    generalizedNullLaws S₁ ⊆ generalizedNullLaws T₁ :=
  closure_mono (image_mono h)

/-- The empty null has no generalized null law. -/
@[simp]
theorem generalizedNullLaws_empty : generalizedNullLaws (∅ : Set (Measure 𝓧)) = ∅ := by
  simp [generalizedNullLaws_def]

/-- A null has a generalized null law exactly when it is nonempty. -/
@[simp]
theorem generalizedNullLaws_nonempty_iff : (generalizedNullLaws S₁).Nonempty ↔ S₁.Nonempty := by
  simp [generalizedNullLaws_def]

/-! ### Additivity and mass -/

/-- A generalized null law vanishes on the empty set of each block. -/
theorem apply_empty_of_mem_generalizedNullLaws (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) :
    ν k ∅ = 0 :=
  generalizedNullLaws_subset_of_isClosed (C := {φ | φ k ∅ = 0})
    (isClosed_eq (by fun_prop) continuous_const)
    (fun _ _ ↦ by rw [mem_ofPred_eq, blockLaws_apply, measure_empty]) hν

/-- A generalized null law is additive on the measurable sets of each block:
`ν k (s ∪ t) = ν k s + ν k t` for disjoint `s` and `t`, with `t` measurable. -/
theorem apply_union_of_mem_generalizedNullLaws (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ)
    {s t : Set (Fin (k + 1) → 𝓧)} (ht : MeasurableSet t) (hst : Disjoint s t) :
    ν k (s ∪ t) = ν k s + ν k t :=
  generalizedNullLaws_subset_of_isClosed (C := {φ | φ k (s ∪ t) = φ k s + φ k t})
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ _ ↦ by
      simp only [mem_ofPred_eq, blockLaws_apply]
      exact measure_union hst ht) hν

/-- The block of `k + 1` observations of a generalized null law `ν`, as an additive content on the
measurable sets of `Fin (k + 1) → 𝓧` (a finitely additive measure): the set function `ν k`. For
a null of probability measures, it has mass one
(`ProbabilityTheory.apply_univ_of_mem_generalizedNullLaws`). -/
noncomputable def blockContent (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) :
    AddContent ℝ≥0∞ {s : Set (Fin (k + 1) → 𝓧) | MeasurableSet s} :=
  isSetRing_measurableSet.addContent_of_union (ν k) (apply_empty_of_mem_generalizedNullLaws hν k)
    fun _ ht hst ↦ apply_union_of_mem_generalizedNullLaws hν k ht hst

/-- The additive content of a block of a generalized null law is the block itself. -/
@[simp]
theorem coe_blockContent (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) :
    ⇑(blockContent hν k) = ν k :=
  (rfl)

/-- The values of a generalized null law of a null of measures of mass at most one are at most
one. -/
theorem apply_le_one_of_mem_generalizedNullLaws (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) (A : Set (Fin (k + 1) → 𝓧)) : ν k A ≤ 1 := by
  refine generalizedNullLaws_subset_of_isClosed (C := {φ | φ k A ≤ 1})
    (isClosed_le (by fun_prop) continuous_const) (fun P hP ↦ ?_) hν
  have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  rw [mem_ofPred_eq, blockLaws_apply]
  calc Measure.pi (fun _ : Fin (k + 1) ↦ P) A ≤ Measure.pi (fun _ : Fin (k + 1) ↦ P) univ :=
        measure_mono (subset_univ A)
    _ = P univ ^ (k + 1) := by simp [Measure.pi_univ]
    _ ≤ 1 := pow_le_one₀ (by positivity) (hS₁ P hP)

/-- The values of a generalized null law of a null of measures of mass at most one are finite. -/
theorem apply_ne_top_of_mem_generalizedNullLaws (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) (A : Set (Fin (k + 1) → 𝓧)) : ν k A ≠ ∞ :=
  ((apply_le_one_of_mem_generalizedNullLaws hS₁ hν k A).trans_lt ENNReal.one_lt_top).ne

/-- **The blocks of a generalized null law of a null of probability measures have mass one.** -/
theorem apply_univ_of_mem_generalizedNullLaws (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) : ν k univ = 1 :=
  generalizedNullLaws_subset_of_isClosed (C := {φ | φ k univ = 1})
    (isClosed_eq (by fun_prop) continuous_const) (fun P hP ↦ by
      have := hS₁ P hP
      rw [mem_ofPred_eq, blockLaws_apply, measure_univ]) hν

/-! ### Symmetry, products and consistency -/

/-- **The generalized null laws of a null of σ-finite measures are symmetric**: each block is
invariant under the permutations of the coordinates, on every set. -/
theorem apply_preimage_comp_perm_of_mem_generalizedNullLaws (hS₁ : ∀ P ∈ S₁, SigmaFinite P)
    (hν : ν ∈ generalizedNullLaws S₁) {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (A : Set (Fin (k + 1) → 𝓧)) :
    ν k ((fun x ↦ x ∘ σ) ⁻¹' A) = ν k A := by
  refine generalizedNullLaws_subset_of_isClosed (C := {φ | φ k ((fun x ↦ x ∘ σ) ⁻¹' A) = φ k A})
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun P hP ↦ ?_) hν
  have := hS₁ P hP
  have hσ : (fun x : Fin (k + 1) → 𝓧 ↦ x ∘ σ) =
      MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl 𝓧) := by
    ext x i
    simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
  rw [mem_ofPred_eq, blockLaws_apply, blockLaws_apply, hσ]
  exact (measurePreserving_arrowCongr' (fun _ ↦ P) (fun _ ↦ P) σ.symm (MeasurableEquiv.refl 𝓧)
    fun _ ↦ MeasurePreserving.id P).measure_preimage_equiv A

/-- **The generalized null laws of a null of measures of mass at most one are products on
rectangles**: the block of `a + b` observations gives to the set of the concatenations of a point
of `A`, of `a` observations, and of a point of `B`, of `b` observations, the product of the masses
of `A` and `B`. With `a = j + 1` and `b = k + 1`, the block of `a + b` observations has the index
`j + 1 + k`. -/
theorem apply_piFinAppend_image_prod_of_mem_generalizedNullLaws (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hν : ν ∈ generalizedNullLaws S₁) (j k : ℕ) (A : Set (Fin (j + 1) → 𝓧))
    (B : Set (Fin (k + 1) → 𝓧)) :
    ν (j + 1 + k) (MeasurableEquiv.piFinAppend 𝓧 (j + 1) (k + 1) '' (A ×ˢ B)) =
      ν j A * ν k B := by
  set e := MeasurableEquiv.piFinAppend 𝓧 (j + 1) (k + 1)
  -- the condition with the masses truncated at one is closed
  have hC : IsClosed {φ : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞ |
      φ (j + 1 + k) (e '' (A ×ˢ B)) = min (φ j A) 1 * min (φ k B) 1} :=
    isClosed_eq (by fun_prop) ((Continuous.min (by fun_prop) continuous_const).ennreal_mul
      (Continuous.min (by fun_prop) continuous_const)
      (fun _ ↦ .inr (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)))
      fun _ ↦ .inr (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)))
  have h := generalizedNullLaws_subset_of_isClosed hC (fun P hP ↦ ?_) hν
  · rwa [mem_ofPred_eq, min_eq_left (apply_le_one_of_mem_generalizedNullLaws hS₁ hν j A),
      min_eq_left (apply_le_one_of_mem_generalizedNullLaws hS₁ hν k B)] at h
  -- the laws of the blocks of a measure of mass at most one
  have : IsFiniteMeasure P := ⟨(hS₁ P hP).trans_lt ENNReal.one_lt_top⟩
  have hA := apply_le_one_of_mem_generalizedNullLaws hS₁ (blockLaws_mem_generalizedNullLaws hP) j A
  have hB := apply_le_one_of_mem_generalizedNullLaws hS₁ (blockLaws_mem_generalizedNullLaws hP) k B
  rw [blockLaws_apply] at hA hB
  simp only [mem_ofPred_eq, blockLaws_apply, min_eq_left hA, min_eq_left hB]
  -- `Fin (j + 1 + k + 1)` is `Fin (j + 1 + (k + 1))` by definition of the addition
  exact measure_piFinAppend_image_prod P A B

/-- **The generalized null laws of a null of probability measures are consistent**: the first
`k + 1` observations of the block of `k + 2` observations have the law of the block of `k + 1`
observations, on every set. -/
theorem apply_preimage_init_of_mem_generalizedNullLaws (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) (A : Set (Fin (k + 1) → 𝓧)) :
    ν (k + 1) (Fin.init ⁻¹' A) = ν k A := by
  -- the product on rectangles with the whole space as second factor, of mass one
  have h := apply_piFinAppend_image_prod_of_mem_generalizedNullLaws
    (fun P hP ↦ (hS₁ P hP).measure_univ.le) hν k 0 A univ
  rw [apply_univ_of_mem_generalizedNullLaws hS₁ hν 0, mul_one] at h
  have hset : MeasurableEquiv.piFinAppend 𝓧 (k + 1) (0 + 1) '' (A ×ˢ univ) = Fin.init ⁻¹' A := by
    ext x
    simp only [MeasurableEquiv.image_eq_preimage_symm, mem_preimage,
      MeasurableEquiv.piFinAppend_symm_apply, mem_prod, mem_univ, and_true, Fin.init_def]
    -- `Fin.castSucc` is `Fin.castAdd 1` by definition
    exact Iff.rfl
  -- the block of index `k + 1 + 0` is the block of index `k + 1` by definition of the addition
  rw [← h, hset]

/-- **The generalized null laws of a null of measures of mass at most one are products on points**:
the block of `k + 1` observations gives to a point `x` the product of the masses that the block of
one observation gives to the points `x i`. -/
theorem apply_singleton_of_mem_generalizedNullLaws (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) (x : Fin (k + 1) → 𝓧) :
    ν k {x} = ∏ i, ν 0 {fun _ ↦ x i} := by
  induction k with
  | zero =>
    rw [Fin.prod_univ_one]
    congr
    exact funext fun i ↦ by rw [Fin.fin_one_eq_zero i]
  | succ k ih =>
    -- `x` is the concatenation of its first `k + 1` terms and of its last term
    have h := apply_piFinAppend_image_prod_of_mem_generalizedNullLaws hS₁ hν k 0 {Fin.init x}
      {fun _ ↦ x (Fin.last (k + 1))}
    have hx : MeasurableEquiv.piFinAppend 𝓧 (k + 1) (0 + 1) ''
        ({Fin.init x} ×ˢ {fun _ ↦ x (Fin.last (k + 1))}) = {x} := by
      simp [Fin.append_right_eq_snoc]
    rw [hx, ih] at h
    -- the block of index `k + 1 + 0` is the block of index `k + 1` by definition of the addition
    rw [h, Fin.prod_univ_castSucc fun i ↦ ν 0 {fun _ ↦ x i}]
    simp only [Fin.init_def]

/-! ### The countably additive parts of the blocks -/

/-- The countably additive part of a block of a generalized null law of a null of measures of mass
at most one is a finite measure. -/
theorem isFiniteMeasure_countablyAdditivePart_of_mem_generalizedNullLaws
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) :
    IsFiniteMeasure (countablyAdditivePart (ν k)) := by
  have h := isFiniteMeasure_countablyAdditivePart (m := blockContent hν k) (by
    rw [coe_blockContent]
    exact apply_ne_top_of_mem_generalizedNullLaws hS₁ hν k univ)
  rwa [coe_blockContent] at h

/-- On a space with measurable singletons, the countably additive part of the first block of a
generalized null law, read on `𝓧`, gives to a point `a` the mass that the block gives to the
constant tuple `fun _ ↦ a`. -/
theorem map_countablyAdditivePart_apply_singleton_of_mem_generalizedNullLaws
    [MeasurableSingletonClass 𝓧] (hν : ν ∈ generalizedNullLaws S₁) (a : 𝓧) :
    (countablyAdditivePart (ν 0)).map (fun x ↦ x 0) {a} = ν 0 {fun _ ↦ a} := by
  have hpre : (fun x : Fin (0 + 1) → 𝓧 ↦ x 0) ⁻¹' {a} = {fun _ ↦ a} := by
    ext x
    simp [funext_iff, Fin.forall_fin_one]
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton a), hpre]
  simpa using countablyAdditivePart_apply_singleton (blockContent hν 0) fun _ ↦ a

/-- **On a countable space, the countably additive parts of the blocks are powers**: on a countable
space with measurable singletons, for a null of measures of mass at most one, the countably
additive part of the block `ν k` of a generalized null law is the `(k + 1)`-th power of the
countably additive part of `ν 0`, read on `𝓧`. -/
theorem countablyAdditivePart_eq_pi_of_mem_generalizedNullLaws [Countable 𝓧]
    [MeasurableSingletonClass 𝓧] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) (hν : ν ∈ generalizedNullLaws S₁)
    (k : ℕ) :
    countablyAdditivePart (ν k) =
      Measure.pi fun _ : Fin (k + 1) ↦ (countablyAdditivePart (ν 0)).map fun x ↦ x 0 := by
  have := isFiniteMeasure_countablyAdditivePart_of_mem_generalizedNullLaws hS₁ hν 0
  -- both measures give to a point the product of the masses of its terms
  refine Measure.ext_iff_singleton.2 fun x ↦ ?_
  have h := countablyAdditivePart_apply_singleton (blockContent hν k) x
  rw [coe_blockContent] at h
  rw [h, apply_singleton_of_mem_generalizedNullLaws hS₁ hν, Measure.pi_singleton]
  simp_rw [map_countablyAdditivePart_apply_singleton_of_mem_generalizedNullLaws hν]

/-- **The countably additive part of the first block of a generalized null law is in the pointwise
closure of the null**: on a space with measurable singletons, for a null of σ-finite measures, the
countably additive part of `ν 0` of a generalized null law `ν`, read on `𝓧`, is in the pointwise
closure of the null. -/
theorem map_countablyAdditivePart_mem_pointwiseClosure [MeasurableSingletonClass 𝓧]
    (hS₁ : ∀ P ∈ S₁, SigmaFinite P) (hν : ν ∈ generalizedNullLaws S₁) :
    (countablyAdditivePart (ν 0)).map (fun x ↦ x 0) ∈ pointwiseClosure S₁ := by
  rw [mem_pointwiseClosure_iff]
  simp_rw [map_countablyAdditivePart_apply_singleton_of_mem_generalizedNullLaws hν]
  -- the masses of the constant tuples under the block of one observation depend continuously on
  -- the family, and are the masses of the points for the laws of the blocks of a measure
  rw [generalizedNullLaws_def] at hν
  refine map_mem_closure (f := fun φ : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞ ↦
    fun a ↦ φ 0 {fun _ ↦ a}) (by fun_prop) hν ?_
  rintro _ ⟨P, hP, rfl⟩
  have := hS₁ P hP
  exact ⟨P, hP, funext fun a ↦ by simp⟩

/-- **A measure below a block of a generalized null law is in the effective null of the sample
null**: if `μ s ≤ ν k s` for every measurable `s`, then `μ` is in the effective null of the
`(k + 1)`-sample null. -/
theorem mem_effectiveSet_sampleNull_of_le_of_mem_generalizedNullLaws
    (hν : ν ∈ generalizedNullLaws S₁) {k : ℕ} {μ : Measure (Fin (k + 1) → 𝓧)}
    (hμ : ∀ s, MeasurableSet s → μ s ≤ ν k s) :
    μ ∈ effectiveSet (sampleNull S₁ (k + 1)) := by
  -- `μ` is below the limits of the laws of the blocks of members of the null, along the filter
  -- of the neighbourhoods of `ν` restricted to these laws
  set l := comap ((↑) : blockLaws '' S₁ → ((k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞)) (𝓝 ν)
  have : l.NeBot := mem_closure_iff_comap_neBot.1 hν
  choose P hP hPeq using fun φ : blockLaws '' S₁ ↦ φ.property
  refine mem_effectiveSet_of_measure_le_liminf (l := l)
    (μs := fun φ ↦ Measure.pi fun _ : Fin (k + 1) ↦ P φ)
    (Eventually.of_forall fun φ ↦ subset_effectiveSet (pi_mem_sampleNull (hP φ)))
    fun s hs ↦ ?_
  have htend : Tendsto (fun φ : blockLaws '' S₁ ↦
      (φ : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞) k s) l (𝓝 (ν k s)) :=
    (((continuous_apply s).comp (continuous_apply k)).tendsto ν).comp tendsto_comap
  have heq (φ : blockLaws '' S₁) : (Measure.pi fun _ : Fin (k + 1) ↦ P φ) s =
      (φ : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞) k s := by
    rw [← hPeq φ, blockLaws_apply]
  simp_rw [heq]
  rw [htend.liminf_eq]
  exact hμ s hs

/-- **The countably additive part of a block of a generalized null law is in the effective null of
the sample null** [EVR26, Note 43, proof of Corollary 5]. -/
theorem countablyAdditivePart_mem_effectiveSet_sampleNull (hν : ν ∈ generalizedNullLaws S₁)
    (k : ℕ) : countablyAdditivePart (ν k) ∈ effectiveSet (sampleNull S₁ (k + 1)) :=
  mem_effectiveSet_sampleNull_of_le_of_mem_generalizedNullLaws hν fun _ hs ↦ by
    simpa using countablyAdditivePart_apply_le (blockContent hν k) hs

/-- **The divergence to a block of a generalized null law is the divergence to its countably
additive part**: for a finite measure `R` and a null of measures of mass at most one,
`H(R | ν k) = klIntegral R (ν k)_c`. -/
theorem partitionDivergence_eq_klIntegral_countablyAdditivePart_of_mem_generalizedNullLaws
    {k : ℕ} (R : Measure (Fin (k + 1) → 𝓧)) [IsFiniteMeasure R] (hS₁ : ∀ P ∈ S₁, P univ ≤ 1)
    (hν : ν ∈ generalizedNullLaws S₁) :
    partitionDivergence R (ν k) = klIntegral R (countablyAdditivePart (ν k)) := by
  have h := partitionDivergence_eq_klIntegral_countablyAdditivePart R (m := blockContent hν k) (by
    rw [coe_blockContent]
    exact apply_ne_top_of_mem_generalizedNullLaws hS₁ hν k univ)
  rwa [coe_blockContent] at h

/-! ### Cell masses -/

/-- The cell measure of the laws of the blocks of `P`, on a partition of the block of `k + 1`
observations that is almost everywhere measurable, is the image of `P ^ (k + 1)`. -/
theorem cellMeasure_blockLaws (P : Measure 𝓧) (k : ℕ) {m : ℕ} {f : (Fin (k + 1) → 𝓧) → Fin m}
    (hf : AEMeasurable f (Measure.pi fun _ : Fin (k + 1) ↦ P)) :
    cellMeasure (blockLaws P k) f = (Measure.pi fun _ : Fin (k + 1) ↦ P).map f := by
  have h : blockLaws P k = Measure.pi fun _ : Fin (k + 1) ↦ P := funext (blockLaws_apply P k)
  rw [h, cellMeasure_eq_map _ hf]

/-- The cell masses of a block of a generalized null law of a null of probability measures, on a
finite measurable partition, form a probability measure. -/
theorem isProbabilityMeasure_cellMeasure_of_mem_generalizedNullLaws
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hν : ν ∈ generalizedNullLaws S₁) (k : ℕ) {m : ℕ}
    {f : (Fin (k + 1) → 𝓧) → Fin m} (hf : Measurable f) :
    IsProbabilityMeasure (cellMeasure (ν k) f) := by
  refine ⟨?_⟩
  rw [cellMeasure_apply_univ]
  refine generalizedNullLaws_subset_of_isClosed (C := {φ | ∑ j, φ k (f ⁻¹' {j}) = 1})
    (isClosed_eq (by fun_prop) continuous_const) (fun P hP ↦ ?_) hν
  have := hS₁ P hP
  rw [mem_ofPred_eq, ← cellMeasure_apply_univ, cellMeasure_blockLaws P k hf.aemeasurable,
    measure_univ]

/-- **The divergence on one finite partition of a block is lower semicontinuous on the generalized
null laws** of a null of measures of mass at most one, for a finite measure `R` on the block. -/
theorem lowerSemicontinuousOn_klIntegral_cellMeasure_generalizedNullLaws
    (hS₁ : ∀ P ∈ S₁, P univ ≤ 1) {k : ℕ} (R : Measure (Fin (k + 1) → 𝓧)) [IsFiniteMeasure R]
    {m : ℕ} (f : (Fin (k + 1) → 𝓧) → Fin m) :
    LowerSemicontinuousOn (fun ν : (k : ℕ) → Set (Fin (k + 1) → 𝓧) → ℝ≥0∞ ↦
      klIntegral (R.map f) (cellMeasure (ν k) f)) (generalizedNullLaws S₁) :=
  (lowerSemicontinuousOn_klIntegral_cellMeasure R f).comp (continuous_apply k).continuousOn
    fun _ hν _ ↦ apply_ne_top_of_mem_generalizedNullLaws hS₁ hν _ _

/-! ### The divergence is superadditive in the number of observations -/

/-- **The divergence on a product partition is additive**: from `Q₁ ^ (j + 1 + k + 1)` to a
generalized null law, on the product of two finite partitions of the first `j + 1` and of the last
`k + 1` observations, it is the sum of the divergences on the two partitions. -/
private lemma klIntegral_finPartitionProd (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hν : ν ∈ generalizedNullLaws S₁) (j k : ℕ)
    {m₁ m₂ : ℕ} {f₁ : (Fin (j + 1) → 𝓧) → Fin m₁} {f₂ : (Fin (k + 1) → 𝓧) → Fin m₂}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    klIntegral ((Measure.pi fun _ : Fin (j + 1 + (k + 1)) ↦ Q₁).map (finPartitionProd f₁ f₂))
        (cellMeasure (ν (j + 1 + k)) (finPartitionProd (a := j + 1) (b := k + 1) f₁ f₂)) =
      klIntegral ((Measure.pi fun _ : Fin (j + 1) ↦ Q₁).map f₁) (cellMeasure (ν j) f₁) +
        klIntegral ((Measure.pi fun _ : Fin (k + 1) ↦ Q₁).map f₂) (cellMeasure (ν k) f₂) := by
  have := isProbabilityMeasure_cellMeasure_of_mem_generalizedNullLaws hS₁ hν j hf₁
  have := isProbabilityMeasure_cellMeasure_of_mem_generalizedNullLaws hS₁ hν k hf₂
  have hQmap : (Measure.pi fun _ : Fin (j + 1 + (k + 1)) ↦ Q₁).map (finPartitionProd f₁ f₂) =
      (((Measure.pi fun _ : Fin (j + 1) ↦ Q₁).map f₁).prod
        ((Measure.pi fun _ : Fin (k + 1) ↦ Q₁).map f₂)).map finProdFinEquiv := by
    rw [← cellMeasure_eq_map _ (measurable_finPartitionProd hf₁ hf₂).aemeasurable,
      cellMeasure_finPartitionProd fun a b ↦ measure_piFinAppend_image_prod Q₁ _ _,
      cellMeasure_eq_map _ hf₁.aemeasurable, cellMeasure_eq_map _ hf₂.aemeasurable]
  rw [hQmap, cellMeasure_finPartitionProd fun a b ↦
    apply_piFinAppend_image_prod_of_mem_generalizedNullLaws (fun P hP ↦ (hS₁ P hP).measure_univ.le)
      hν j k _ _]
  simp only [klIntegral_eq_klDiv (measure_univ.trans measure_univ.symm)]
  rw [klDiv_map_measurableEmbedding _ _ ⟨finProdFinEquiv.injective, measurable_of_countable _,
    fun _ _ ↦ .of_discrete⟩, klDiv_prod_two, EReal.coe_ennreal_add]

/-- **The divergence to a generalized null law is superadditive** in the number of observations
[DS26, Theorem 4.16, last sentence]: for a probability measure `Q₁`, a null of probability
measures and a generalized null law `ν`,
`H(Q₁ ^ (j + 1) | ν j) + H(Q₁ ^ (k + 1) | ν k) ≤ H(Q₁ ^ (j + 1 + k + 1) | ν (j + 1 + k))`. -/
theorem partitionDivergence_add_le_of_mem_generalizedNullLaws (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hν : ν ∈ generalizedNullLaws S₁) (j k : ℕ) :
    partitionDivergence (Measure.pi fun _ : Fin (j + 1) ↦ Q₁) (ν j) +
        partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) ≤
      partitionDivergence (Measure.pi fun _ : Fin (j + 1 + k + 1) ↦ Q₁) (ν (j + 1 + k)) := by
  refine EReal.add_le_of_forall_lt fun a ha b hb ↦ ?_
  rw [partitionDivergence_def] at ha hb
  simp only [lt_iSup_iff] at ha hb
  obtain ⟨m₁, f₁, hf₁, ha⟩ := ha
  obtain ⟨m₂, f₂, hf₂, hb⟩ := hb
  calc a + b ≤ _ := add_le_add ha.le hb.le
    _ = _ := (klIntegral_finPartitionProd Q₁ hS₁ hν j k hf₁ hf₂).symm
    -- `Fin (j + 1 + k + 1)` is `Fin (j + 1 + (k + 1))` by definition of the addition
    _ ≤ _ := klIntegral_le_partitionDivergence _ (measurable_finPartitionProd hf₁ hf₂)

/-- **The divergence rate to a generalized null law is a limit** [DS26, Theorem 4.16, last
sentence]: for a probability measure `Q₁`, a null of probability measures and a generalized null law
`ν`, `H(Q₁ ^ (k + 1) | ν k) / (k + 1)` tends to its supremum over `k`. -/ theorem
tendsto_partitionDivergence_div_of_mem_generalizedNullLaws (Q₁ : Measure 𝓧)
    [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    (hν : ν ∈ generalizedNullLaws S₁) :
    Tendsto (fun k : ℕ ↦ partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) /
        ((k + 1 : ℕ) : EReal)) atTop
      (𝓝 (⨆ k : ℕ, partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k) /
        ((k + 1 : ℕ) : EReal))) := by
  -- the divergences indexed by the number of observations, with `0` for no observation
  let u : ℕ → EReal := fun n ↦ match n with
    | 0 => 0
    | k + 1 => partitionDivergence (Measure.pi fun _ : Fin (k + 1) ↦ Q₁) (ν k)
  have hu : ∀ n ≠ 0, u n ≠ ⊥ := by
    rintro (_ | k) hn
    · exact absurd rfl hn
    · refine ne_bot_of_le_ne_bot EReal.zero_ne_bot (partitionDivergence_nonneg _ ?_)
      rw [apply_univ_of_mem_generalizedNullLaws hS₁ hν k, measure_univ]
  have hsup : ∀ m n, u m + u n ≤ u (m + n) := by
    rintro (_ | j) (_ | k)
    · simp [u]
    · simp [u]
    · simp [u]
    -- `u (j + 1 + (k + 1))` is the divergence to the block of index `j + 1 + k`, by definition
    · exact partitionDivergence_add_le_of_mem_generalizedNullLaws Q₁ hS₁ hν j k
  exact (EReal.tendsto_div_iSup_of_superadditive hu hsup).comp (tendsto_add_atTop_nat 1)

end ProbabilityTheory
