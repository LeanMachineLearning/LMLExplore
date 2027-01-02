/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.PointwiseClosure
public import LMLExplore.InformationTheory.DivergenceRate.Basic
public import Statlib.Divergence.KullbackLeibler.CondKL
import LMLExplore.InformationTheory.DivergenceRate.Countable
import LMLExplore.InformationTheory.KullbackLeibler.CondKL
import LMLExplore.Probability.Kernel.Basic

/-!
# The pointwise closure of a set of kernels

A null of Markov laws on a countable alphabet `A` is given by a set `K` of transition kernels. Its
rate against a stationary ergodic law `Q` is an infimum of the relative entropy rates `klRate Q κ`,
not over `K` but over the kernels `κ` whose matrix is a limit of matrices of members of `K`, entry
by entry [EVR26, Note 62, Theorem 9]. Mass can escape along the limit: the rows of such a matrix
have sums at most `1`, and not always `1`.

This file defines this closure, for kernels between any measurable spaces, and proves that the
infimum over the closure is attained: the closure is compact for the convergence of the entries,
and the rate is lower semicontinuous.

## Main definitions

* `ProbabilityTheory.Kernel.pointwiseClosure K`: the kernels `κ` such that the matrix
  `(a, b) ↦ κ a {b}` is in the closure of the matrices of the members of `K`.

## Main statements

* `ProbabilityTheory.Kernel.pointwiseClosure_pointwiseClosure`: the pointwise closure is idempotent.
* `ProbabilityTheory.Kernel.mem_pointwiseClosure_iff_exists_seq`: on countable spaces, the members
  of the closure are the limits, entry by entry, of the sequences of members of `K`.
* `ProbabilityTheory.Kernel.image_pointwiseClosure`,
  `ProbabilityTheory.Kernel.isCompact_image_pointwiseClosure`: for a countable source and spaces
  with measurable singletons, the matrices of the members of the closure form the closure of the
  matrices of the members of `K`, a compact set.
* `ProbabilityTheory.Kernel.measure_univ_le_of_mem_pointwiseClosure`: on a countable target with
  measurable singletons, a bound on the masses of the rows of the members of `K` holds for the
  members of the closure.
* `ProbabilityTheory.exists_mem_pointwiseClosure_klRate_eq_iInf`: for a finite measure `Q` on the
  sequences of letters of a countable alphabet with measurable singletons, and a nonempty set `K` of
  kernels with rows of bounded mass, the infimum of `klRate Q` over the closure of `K` is attained.
* `ProbabilityTheory.isLeast_condKL_image_pointwiseClosure`: between finite spaces with measurable
  singletons, for a finite measure `μ`, a finite kernel `η` and a nonempty set `K` of kernels with
  rows of bounded mass, the infimum of `condKL η κ μ` over `κ ∈ K` is its minimum over the closure.

## Implementation notes

A kernel is a family of measures indexed by its source, and the closure is the one of
`ProbabilityTheory.instancePointwiseClosure`, whose API gives the one of this file.

Adapted from `EValuesResearch/Results/DependentNulls/CountableBasic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the closure is a set of functions
`A → A → ℝ≥0∞`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 7.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

namespace Kernel

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {K K' : Set (Kernel α β)}
  {κ : Kernel α β}

/-- The **pointwise closure** of a set `K` of kernels: the kernels `κ` whose matrix
`(a, b) ↦ κ a {b}` is in the closure, for the product topology of `α → β → ℝ≥0∞`, of the matrices of
the members of `K`. On countable spaces it is the set of the limits, entry by entry, of sequences of
members of `K` (`mem_pointwiseClosure_iff_exists_seq`). -/
def pointwiseClosure (K : Set (Kernel α β)) : Set (Kernel α β) :=
  {κ | ⇑κ ∈ instancePointwiseClosure (DFunLike.coe '' K)}

/-- A kernel is in the pointwise closure of `K` exactly when its family of measures is in the
pointwise closure of those of the members of `K`. -/
lemma mem_pointwiseClosure_iff_coe_mem :
    κ ∈ pointwiseClosure K ↔ ⇑κ ∈ instancePointwiseClosure (DFunLike.coe '' K) :=
  Iff.rfl

/-- A kernel is in the pointwise closure of `K` exactly when its matrix is in the closure of the
matrices of the members of `K`. -/
lemma mem_pointwiseClosure_iff : κ ∈ pointwiseClosure K ↔
    (fun a b ↦ κ a {b}) ∈ closure ((fun (η : Kernel α β) a b ↦ η a {b}) '' K) := by
  rw [mem_pointwiseClosure_iff_coe_mem, mem_instancePointwiseClosure_iff, image_image]

/-- A set of kernels is contained in its pointwise closure. -/
lemma subset_pointwiseClosure : K ⊆ pointwiseClosure K :=
  fun _ hκ ↦ subset_instancePointwiseClosure (mem_image_of_mem _ hκ)

/-- The pointwise closure of sets of kernels is monotone. -/
@[gcongr]
lemma pointwiseClosure_mono (h : K ⊆ K') : pointwiseClosure K ⊆ pointwiseClosure K' :=
  fun _ hκ ↦ instancePointwiseClosure_mono (image_mono h) hκ

/-- The pointwise closure of the empty set of kernels is empty. -/
@[simp]
lemma pointwiseClosure_empty : pointwiseClosure (∅ : Set (Kernel α β)) = ∅ := by
  ext κ
  simp [mem_pointwiseClosure_iff]

/-- The pointwise closure of a set of kernels is closed for the pointwise closure. -/
@[simp]
lemma pointwiseClosure_pointwiseClosure :
    pointwiseClosure (pointwiseClosure K) = pointwiseClosure K := by
  refine Subset.antisymm (fun κ hκ ↦ mem_pointwiseClosure_iff_coe_mem.2 ?_) subset_pointwiseClosure
  rw [← instancePointwiseClosure_instancePointwiseClosure]
  exact instancePointwiseClosure_mono
    (image_subset_iff.2 fun _ h ↦ mem_pointwiseClosure_iff_coe_mem.1 h)
    (mem_pointwiseClosure_iff_coe_mem.1 hκ)

/-- On a countable target, the pointwise closure of a set of kernels with a kernel added is the
pointwise closure of the set with that kernel added. -/
@[simp]
lemma pointwiseClosure_insert [Countable β] (κ : Kernel α β) (K : Set (Kernel α β)) :
    pointwiseClosure (insert κ K) = insert κ (pointwiseClosure K) := by
  ext η
  simp [mem_pointwiseClosure_iff_coe_mem, image_insert_eq]

/-- On countable spaces, the pointwise closure of `K` is the set of the kernels whose entries are
the limits of those of a sequence of members of `K`. -/
theorem mem_pointwiseClosure_iff_exists_seq [Countable α] [Countable β] :
    κ ∈ pointwiseClosure K ↔ ∃ κs : ℕ → Kernel α β, (∀ n, κs n ∈ K) ∧
      ∀ a b, Tendsto (fun n ↦ κs n a {b}) atTop (𝓝 (κ a {b})) := by
  rw [mem_pointwiseClosure_iff_coe_mem, mem_instancePointwiseClosure_iff_exists_seq]
  constructor
  · rintro ⟨ν, hν, hlim⟩
    choose κs hκs hκν using hν
    exact ⟨κs, hκs, by simpa only [hκν] using hlim⟩
  · rintro ⟨κs, hκs, hlim⟩
    exact ⟨fun n ↦ κs n, fun n ↦ mem_image_of_mem _ (hκs n), hlim⟩

/-- On a countable target, if the entries of the kernels `κs n` tend to those of `κ`, the pointwise
closure of the sequence `κs` is the sequence with `κ` added. -/
theorem pointwiseClosure_range_of_tendsto [Countable β] {κs : ℕ → Kernel α β}
    (h : ∀ a b, Tendsto (fun n ↦ κs n a {b}) atTop (𝓝 (κ a {b}))) :
    pointwiseClosure (range κs) = insert κ (range κs) := by
  ext η
  rw [mem_pointwiseClosure_iff_coe_mem, ← range_comp, Function.comp_def,
    instancePointwiseClosure_range_of_tendsto h]
  simp [DFunLike.coe_fn_eq]

/-- On a countable target with measurable singletons, if the rows `a` of the members of `K` have
mass at most `c`, so have the rows `a` of the members of the pointwise closure. -/
theorem measure_univ_le_of_mem_pointwiseClosure [Countable β] [MeasurableSingletonClass β]
    {c : ℝ≥0∞} {a : α} (hK : ∀ η ∈ K, η a univ ≤ c) (hκ : κ ∈ pointwiseClosure K) :
    κ a univ ≤ c :=
  measure_univ_le_of_mem_instancePointwiseClosure (forall_mem_image.2 hK) hκ

/-- On a countable target with measurable singletons, if the rows of the members of `K` have mass at
most a finite `c`, the members of the pointwise closure are finite kernels. -/
theorem isFiniteKernel_of_mem_pointwiseClosure [Countable β] [MeasurableSingletonClass β]
    {c : ℝ≥0∞} (hK : ∀ η ∈ K, ∀ a, η a univ ≤ c) (hc : c ≠ ∞) (hκ : κ ∈ pointwiseClosure K) :
    IsFiniteKernel κ :=
  ⟨c, hc.lt_top, fun a ↦ measure_univ_le_of_mem_pointwiseClosure (fun η hη ↦ hK η hη a) hκ⟩

/-- On a countable target with measurable singletons, the members of the pointwise closure of a set
of Markov kernels are finite kernels. -/
theorem isFiniteKernel_of_mem_pointwiseClosure_of_isMarkovKernel [Countable β]
    [MeasurableSingletonClass β] (hK : ∀ η ∈ K, IsMarkovKernel η) (hκ : κ ∈ pointwiseClosure K) :
    IsFiniteKernel κ :=
  isFiniteKernel_of_mem_pointwiseClosure
    (fun η hη _ ↦ have := hK η hη; prob_le_one) ENNReal.one_ne_top hκ

section Compact

variable [Countable α] [MeasurableSingletonClass α] [MeasurableSingletonClass β]

/-- For a countable source and spaces with measurable singletons, every matrix in the closure of the
matrices of the members of `K` is the matrix of a kernel, a member of the pointwise closure. -/
theorem image_pointwiseClosure :
    (fun (κ : Kernel α β) a b ↦ κ a {b}) '' pointwiseClosure K =
      closure ((fun (κ : Kernel α β) a b ↦ κ a {b}) '' K) := by
  refine Subset.antisymm (image_subset_iff.2 fun κ hκ ↦ mem_pointwiseClosure_iff.1 hκ)
    fun r hr ↦ ?_
  rw [← image_image (fun (ν : α → Measure β) a b ↦ ν a {b}) DFunLike.coe K,
    ← image_instancePointwiseClosure] at hr
  obtain ⟨ν, hν, rfl⟩ := hr
  have h : ⇑(ofFunOfCountable ν) = ν := funext (ofFunOfCountable_apply ν)
  exact ⟨ofFunOfCountable ν, mem_pointwiseClosure_iff_coe_mem.2 (by rwa [h]), by simp only [h]⟩

/-- **Compactness of the pointwise closure**: for a countable source and spaces with measurable
singletons, the matrices of the members of the pointwise closure form a compact set, for the product
topology of `α → β → ℝ≥0∞`. -/
theorem isCompact_image_pointwiseClosure :
    IsCompact ((fun (κ : Kernel α β) a b ↦ κ a {b}) '' pointwiseClosure K) := by
  rw [image_pointwiseClosure]
  exact isClosed_closure.isCompact

end Compact

end Kernel

/-- **The infimum of the relative entropy rate over the pointwise closure is attained**
[EVR26, Note 62, Theorem 9]. Let `Q` be a finite measure on the sequences of letters of a countable
alphabet with measurable singletons, stationary or not, and let `K` be a nonempty set of kernels
whose rows have mass at most a finite constant `c`. Then some kernel of the pointwise closure of `K`
has the smallest `klRate Q` over this closure. -/
theorem exists_mem_pointwiseClosure_klRate_eq_iInf {A : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] {Q : Measure (ℕ → A)} [IsFiniteMeasure Q] {K : Set (Kernel A A)}
    (hK : K.Nonempty) {c : ℝ≥0∞} (hc : c ≠ ∞) (hKc : ∀ η ∈ K, ∀ x, η x univ ≤ c) :
    ∃ κ ∈ Kernel.pointwiseClosure K, klRate Q κ = ⨅ η ∈ Kernel.pointwiseClosure K, klRate Q η := by
  -- the topology of the convergence of the entries
  let _ : TopologicalSpace (Kernel A A) := .induced (fun κ x y ↦ κ x {y}) inferInstance
  have hind : Topology.IsInducing fun (κ : Kernel A A) x y ↦ κ x {y} := ⟨rfl⟩
  have hlsc : LowerSemicontinuousOn (klRate Q) (Kernel.pointwiseClosure K) := by
    refine fun κ _ ↦ lowerSemicontinuousWithinAt_iff_le_liminf.2 ?_
    refine klRate_le_liminf_of_tendsto_measure_singleton hc ?_ fun x y ↦ ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη x
      exact Kernel.measure_univ_le_of_mem_pointwiseClosure (fun η hη ↦ hKc η hη x) hη
    · exact ((continuous_apply_apply x y).comp hind.continuous).continuousWithinAt.tendsto
  obtain ⟨κ, hκ, hmin⟩ := hlsc.exists_isMinOn (hK.mono Kernel.subset_pointwiseClosure)
    (hind.isCompact_iff.2 Kernel.isCompact_image_pointwiseClosure)
  exact ⟨κ, hκ, le_antisymm (le_iInf₂ fun η hη ↦ isMinOn_iff.1 hmin η hη) (iInf₂_le κ hκ)⟩

/-- **The infimum of the conditional relative entropy over a set of kernels is its minimum over the
pointwise closure.** Let `μ` be a finite measure, `η` a finite kernel between finite spaces with
measurable singletons, and `K` a nonempty set of kernels whose rows have mass at most a finite
constant `c`. Then `⨅ κ ∈ K, condKL η κ μ` is the smallest value of `condKL η κ μ` for `κ` in the
pointwise closure of `K`, and it is attained there. -/
theorem isLeast_condKL_image_pointwiseClosure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Finite α] [Finite β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {μ : Measure α} [IsFiniteMeasure μ] {η : Kernel α β}
    [IsFiniteKernel η] {K : Set (Kernel α β)} (hK : K.Nonempty) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hKc : ∀ κ ∈ K, ∀ x, κ x univ ≤ c) :
    IsLeast ((fun κ ↦ condKL η κ μ) '' Kernel.pointwiseClosure K) (⨅ κ ∈ K, condKL η κ μ) := by
  have hfin (κ : Kernel α β) (hκ : κ ∈ Kernel.pointwiseClosure K) : IsFiniteKernel κ :=
    Kernel.isFiniteKernel_of_mem_pointwiseClosure hKc hc hκ
  have hKfin (κs : ℕ → Kernel α β) (hκs : ∀ n, κs n ∈ K) (n : ℕ) : IsFiniteKernel (κs n) :=
    hfin _ (Kernel.subset_pointwiseClosure (hκs n))
  constructor
  · -- a minimizing sequence has a subsequence whose matrices converge
    obtain ⟨κs, hκs, hlim⟩ : ∃ κs : ℕ → Kernel α β, (∀ n, κs n ∈ K) ∧
        Tendsto (fun n ↦ condKL η (κs n) μ) atTop (𝓝 (⨅ κ ∈ K, condKL η κ μ)) := by
      obtain ⟨u, -, hu, huK⟩ := exists_seq_tendsto_sInf (hK.image fun κ ↦ condKL η κ μ)
        (OrderBot.bddBelow _)
      choose κs hκs h using huK
      rw [sInf_image] at hu
      exact ⟨κs, hκs, by simpa only [h] using hu⟩
    obtain ⟨_, ⟨κ, hκ, rfl⟩, φ, hφ, hκφ⟩ := Kernel.isCompact_image_pointwiseClosure.tendsto_subseq
      fun n ↦ mem_image_of_mem _ (Kernel.subset_pointwiseClosure (hκs n))
    have := hfin κ hκ
    have := hKfin κs hκs
    refine ⟨κ, hκ, tendsto_nhds_unique (tendsto_condKL_of_tendsto_measure_singleton
      (ηs := fun n ↦ κs (φ n)) fun a b ↦ ?_) (hlim.comp hφ.tendsto_atTop)⟩
    exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hκφ a) b
  · rintro _ ⟨κ, hκ, rfl⟩
    have := hfin κ hκ
    obtain ⟨κs, hκs, hlim⟩ := Kernel.mem_pointwiseClosure_iff_exists_seq.1 hκ
    have := hKfin κs hκs
    exact ge_of_tendsto' (tendsto_condKL_of_tendsto_measure_singleton hlim)
      fun n ↦ iInf₂_le (κs n) (hκs n)

end ProbabilityTheory
