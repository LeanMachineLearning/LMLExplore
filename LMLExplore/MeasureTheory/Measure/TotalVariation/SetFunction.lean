/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.SetAlgebra

/-!
# The total-variation distance between sets of set functions

For two set functions `μ` and `ν` on a measurable space `α`, with values in `[0, ∞]`, the
supremum `⨆ s, ν s - μ s` over the measurable sets `s` measures how much more mass `ν` gives to
some event than `μ`. For two finitely additive measures of mass one, it is the total-variation
distance `⨆ s, |ν s - μ s|`, since `ν sᶜ - μ sᶜ = μ s - ν s`. The distance from a set `A` of set
functions to a set `B` is the infimum of this quantity over `μ ∈ A` and `ν ∈ B`.

The sets of interest are closures of sets of probability measures for the convergence on every
set: their members are finitely additive but in general not countably additive, which is why the
distance is defined on set functions rather than on measures. For a set `F` of set functions, the
closure of the convex hull of `F` is compact, as a closed subset of a product of copies of
`[0, ∞]`. A closed convex condition on a finite sum of values that holds for the members of `F`
holds for the members of this closure, and so does additivity on two sets; and on finitely many
sets where the members of `F` are bounded, the real values of the members of this closure fill the
closed convex hull of the real values of the members of `F`. For a set of measures, the members of
this closure are finitely additive measures, that is, additive contents on the measurable sets.

## Main definitions

* `MeasureTheory.tvDistSets A B`: the infimum over `μ ∈ A` and `ν ∈ B` of `⨆ s, ν s - μ s`, over
  the measurable sets `s`.

## Main statements

* `MeasureTheory.tvDistSets_singleton_singleton`: for one set function on each side, the distance
  is `⨆ s, ν s - μ s`.
* `MeasureTheory.le_tvDistSets_iff`, `MeasureTheory.tvDistSets_le`: the distance is at least `c`
  exactly when it is for every pair of members, and at most the distance of every pair.
* `MeasureTheory.tvDistSets_empty_left`, `MeasureTheory.tvDistSets_empty_right`: the distance from
  or to the empty set is `∞`.
* `MeasureTheory.tvDistSets_anti`: the distance is antitone in both sets.
* `MeasureTheory.sum_apply_mem_of_mem_closure_convexHull`: a closed convex condition on a finite
  sum of values passes from the set functions of `F` to the closure of their convex hull.
* `MeasureTheory.sum_apply_le_of_mem_closure_convexHull`,
  `MeasureTheory.le_sum_apply_of_mem_closure_convexHull`,
  `MeasureTheory.apply_le_of_mem_closure_convexHull`,
  `MeasureTheory.le_apply_of_mem_closure_convexHull`: bounds on values and on finite sums of
  values pass from the set functions of `F` to the closure of their convex hull.
* `MeasureTheory.apply_union_of_mem_closure_convexHull`: additivity on two sets passes from the set
  functions of `F` to the closure of their convex hull.
* `MeasureTheory.Measure.image_coe_convexHull`: the set functions of the measures of the convex
  hull of `S` are the members of the convex hull of the set functions of the members of `S`.
* `MeasureTheory.exists_addContent_coe_eq_of_mem_closure_convexHull`: the members of the closure of
  the convex hull of a set of measures are additive contents on the measurable sets.
* `MeasureTheory.closure_convexHull_subset_image_closure_convexHull`: for set functions bounded on
  finitely many sets, the closed convex hull of their real values on these sets consists of real
  values of members of the closure of their convex hull.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {A A' B B' : Set (Set α → ℝ≥0∞)} {μ ν : Set α → ℝ≥0∞}
  {c : ℝ≥0∞}

/-- The total-variation distance from the set functions of `A` to those of `B`: the infimum over
`μ ∈ A` and `ν ∈ B` of `⨆ s, ν s - μ s`, over the measurable sets `s`. -/
noncomputable def tvDistSets (A B : Set (Set α → ℝ≥0∞)) : ℝ≥0∞ :=
  ⨅ μ ∈ A, ⨅ ν ∈ B, ⨆ (s : Set α) (_ : MeasurableSet s), (ν s - μ s)

/-- The definition of the total-variation distance between sets of set functions. -/
theorem tvDistSets_def (A B : Set (Set α → ℝ≥0∞)) :
    tvDistSets A B = ⨅ μ ∈ A, ⨅ ν ∈ B, ⨆ (s : Set α) (_ : MeasurableSet s), (ν s - μ s) :=
  (rfl)

/-- The distance between two single set functions is `⨆ s, ν s - μ s`, over the measurable sets
`s`. -/
@[simp]
theorem tvDistSets_singleton_singleton (μ ν : Set α → ℝ≥0∞) :
    tvDistSets {μ} {ν} = ⨆ (s : Set α) (_ : MeasurableSet s), (ν s - μ s) := by
  simp [tvDistSets_def]

/-- The distance between two sets is at least `c` exactly when the distance between every member
of the first and every member of the second is. -/
theorem le_tvDistSets_iff : c ≤ tvDistSets A B ↔ ∀ μ ∈ A, ∀ ν ∈ B, c ≤ tvDistSets {μ} {ν} := by
  simp only [tvDistSets_def, le_iInf_iff, iInf_singleton]

/-- The distance between two sets is at most the distance between a member of the first and a
member of the second. -/
theorem tvDistSets_le (hμ : μ ∈ A) (hν : ν ∈ B) : tvDistSets A B ≤ tvDistSets {μ} {ν} :=
  le_tvDistSets_iff.1 le_rfl μ hμ ν hν

/-- The distance from the empty set is `∞`. -/
@[simp]
theorem tvDistSets_empty_left (B : Set (Set α → ℝ≥0∞)) : tvDistSets ∅ B = ∞ := by
  simp [tvDistSets_def]

/-- The distance to the empty set is `∞`. -/
@[simp]
theorem tvDistSets_empty_right (A : Set (Set α → ℝ≥0∞)) : tvDistSets A ∅ = ∞ := by
  simp [tvDistSets_def]

/-- The distance is antitone in both sets. -/
theorem tvDistSets_anti (hA : A ⊆ A') (hB : B ⊆ B') : tvDistSets A' B' ≤ tvDistSets A B :=
  le_tvDistSets_iff.2 fun _ hμ _ hν ↦ tvDistSets_le (hA hμ) (hB hν)

/-! ### Closures of convex hulls of set functions -/

section ConvexHull

omit [MeasurableSpace α]

variable {F : Set (Set α → ℝ≥0∞)}

/-- **Closed convex conditions on finite sums pass to the closed convex hull**: if the set functions
`f ∈ F` have `∑ i ∈ t, f (A i)` in a closed convex set `s`, then so do the members of the closure
of the convex hull of `F`. -/
theorem sum_apply_mem_of_mem_closure_convexHull {ι : Type*} (t : Finset ι) (A : ι → Set α)
    {s : Set ℝ≥0∞} (hs : Convex ℝ≥0∞ s) (hsc : IsClosed s) (h : ∀ f ∈ F, ∑ i ∈ t, f (A i) ∈ s)
    (hμ : μ ∈ closure (convexHull ℝ≥0∞ F)) : ∑ i ∈ t, μ (A i) ∈ s := by
  -- the map `f ↦ ∑ i ∈ t, f (A i)` is `ℝ≥0∞`-linear
  have hC : Convex ℝ≥0∞ {f : Set α → ℝ≥0∞ | ∑ i ∈ t, f (A i) ∈ s} := by
    convert hs.linear_preimage
      (∑ i ∈ t, LinearMap.proj (R := ℝ≥0∞) (φ := fun _ : Set α ↦ ℝ≥0∞) (A i))
    simp
  exact closure_minimal (hC.convexHull_subset_iff.2 h)
    (hsc.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply (A i))) hμ

/-- **Upper bounds on finite sums pass to the closed convex hull**: if the set functions `f ∈ F`
have `∑ i ∈ t, f (A i) ≤ c`, then so do the members of the closure of the convex hull of `F`. -/
theorem sum_apply_le_of_mem_closure_convexHull {ι : Type*} (t : Finset ι) (A : ι → Set α)
    (h : ∀ f ∈ F, ∑ i ∈ t, f (A i) ≤ c) (hμ : μ ∈ closure (convexHull ℝ≥0∞ F)) :
    ∑ i ∈ t, μ (A i) ≤ c :=
  sum_apply_mem_of_mem_closure_convexHull t A (convex_Iic c) isClosed_Iic h hμ

/-- **Lower bounds on finite sums pass to the closed convex hull**: if the set functions `f ∈ F`
have `c ≤ ∑ i ∈ t, f (A i)`, then so do the members of the closure of the convex hull of `F`. -/
theorem le_sum_apply_of_mem_closure_convexHull {ι : Type*} (t : Finset ι) (A : ι → Set α)
    (h : ∀ f ∈ F, c ≤ ∑ i ∈ t, f (A i)) (hμ : μ ∈ closure (convexHull ℝ≥0∞ F)) :
    c ≤ ∑ i ∈ t, μ (A i) :=
  sum_apply_mem_of_mem_closure_convexHull t A (convex_Ici c) isClosed_Ici h hμ

/-- **Upper bounds pass to the closed convex hull**: if the set functions `f ∈ F` have `f s ≤ c`,
then so do the members of the closure of the convex hull of `F`. -/
theorem apply_le_of_mem_closure_convexHull (s : Set α) (h : ∀ f ∈ F, f s ≤ c)
    (hμ : μ ∈ closure (convexHull ℝ≥0∞ F)) : μ s ≤ c := by
  simpa using sum_apply_le_of_mem_closure_convexHull (Finset.univ : Finset Unit) (fun _ ↦ s)
    (by simpa using h) hμ

/-- **Lower bounds pass to the closed convex hull**: if the set functions `f ∈ F` have `c ≤ f s`,
then so do the members of the closure of the convex hull of `F`. -/
theorem le_apply_of_mem_closure_convexHull (s : Set α) (h : ∀ f ∈ F, c ≤ f s)
    (hμ : μ ∈ closure (convexHull ℝ≥0∞ F)) : c ≤ μ s := by
  simpa using le_sum_apply_of_mem_closure_convexHull (Finset.univ : Finset Unit) (fun _ ↦ s)
    (by simpa using h) hμ

/-- **Additivity passes to the closed convex hull**: if the set functions `f ∈ F` have
`f (s ∪ t) = f s + f t`, then so do the members of the closure of the convex hull of `F`. -/
theorem apply_union_of_mem_closure_convexHull {s t : Set α} (h : ∀ f ∈ F, f (s ∪ t) = f s + f t)
    (hμ : μ ∈ closure (convexHull ℝ≥0∞ F)) : μ (s ∪ t) = μ s + μ t := by
  -- the condition is the equalizer of two `ℝ≥0∞`-linear maps
  let π := LinearMap.proj (R := ℝ≥0∞) (φ := fun _ : Set α ↦ ℝ≥0∞)
  have hC : Convex ℝ≥0∞ {f : Set α → ℝ≥0∞ | f (s ∪ t) = f s + f t} :=
    (LinearMap.eqLocus (π (s ∪ t)) (π s + π t)).convex
  exact closure_minimal (hC.convexHull_subset_iff.2 h)
    (isClosed_eq (continuous_apply _) ((continuous_apply _).add (continuous_apply _))) hμ

/-- The set functions of the members of the convex hull of a set `S` of measures are the members of
the convex hull of the set functions of the members of `S`. -/
theorem Measure.image_coe_convexHull {mα : MeasurableSpace α} (S : Set (Measure α)) :
    (⇑) '' convexHull ℝ≥0∞ S = convexHull ℝ≥0∞ ((⇑) '' S : Set (Set α → ℝ≥0∞)) :=
  IsLinearMap.image_convexHull ⟨FunLike.coe_add, FunLike.coe_smul⟩ S

/-- **The members of the closed convex hull of a set of measures are finitely additive measures**:
every member of the closure of the convex hull of a set `S` of measures, among the set functions,
is an additive content on the measurable sets. -/
theorem exists_addContent_coe_eq_of_mem_closure_convexHull {mα : MeasurableSpace α}
    {S : Set (Measure α)} (hμ : μ ∈ closure (convexHull ℝ≥0∞ ((⇑) '' S))) :
    ∃ m : AddContent ℝ≥0∞ {s : Set α | MeasurableSet s}, ⇑m = μ :=
  ⟨isSetRing_measurableSet.addContent_of_union μ
    (nonpos_iff_eq_zero.1 (apply_le_of_mem_closure_convexHull ∅
      (forall_mem_image.2 fun P _ ↦ P.empty.le) hμ))
    (fun _ ht hst ↦ apply_union_of_mem_closure_convexHull
      (forall_mem_image.2 fun _ _ ↦ measure_union hst ht) hμ), rfl⟩

/-- **Real values on finitely many sets.** For a set `F` of set functions bounded by a finite `c` on
sets `A i`, the closed convex hull of the real values `i ↦ (f (A i)).toReal`, `f ∈ F`, consists of
the real values `i ↦ (μ (A i)).toReal` of members `μ` of the closure of the convex hull of `F`. -/
theorem closure_convexHull_subset_image_closure_convexHull {ι : Type*} {A : ι → Set α}
    (hc : c ≠ ∞) (hF : ∀ f ∈ F, ∀ i, f (A i) ≤ c) :
    closure (convexHull ℝ ((fun f i ↦ (f (A i)).toReal) '' F)) ⊆
      (fun μ i ↦ (μ (A i)).toReal) '' closure (convexHull ℝ≥0∞ F) := by
  set L : (Set α → ℝ≥0∞) → ι → ℝ := fun μ i ↦ (μ (A i)).toReal
  set H := convexHull ℝ≥0∞ F
  have hfin {ν : Set α → ℝ≥0∞} (hν : ν ∈ closure H) (i : ι) : ν (A i) ≠ ∞ :=
    ne_top_of_le_ne_top hc (apply_le_of_mem_closure_convexHull _ (fun f hf ↦ hF f hf i) hν)
  have hcl : IsClosed (L '' closure H) :=
    (isClosed_closure.isCompact.image_of_continuousOn (continuousOn_pi.2 fun i ↦
      ENNReal.continuousOn_toReal.comp (continuous_apply (A i)).continuousOn
        fun _ hμ ↦ hfin hμ i)).isClosed
  refine closure_minimal ((convexHull_min ?_ ?_).trans (image_mono subset_closure)) hcl
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, subset_convexHull ℝ≥0∞ _ hf, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • f + ENNReal.ofReal b • g, convex_convexHull ℝ≥0∞ _ hf hg zero_le
      zero_le (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]), funext fun i ↦ ?_⟩
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (subset_closure hf) i))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin (subset_closure hg) i))]
    simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end ConvexHull

end MeasureTheory
