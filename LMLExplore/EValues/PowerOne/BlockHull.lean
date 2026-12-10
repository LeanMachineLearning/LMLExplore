/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import LMLExplore.EValues.Null.Basic

/-!
# The closed convex hull of the laws of a block of observations

For a set `S` of measures on `𝓧` and a number `n` of observations, the laws `P ^ n` of `n`
independent observations of law `P ∈ S` are set functions on `Fin n → 𝓧`. Their **block hull**
`ProbabilityTheory.blockHull S n` is the closure of their convex hull among the set functions
`Set (Fin n → 𝓧) → ℝ≥0∞`, for the product topology, that is, for the convergence on every set
[Ram26, Section 3.1]. It is compact, as a closed subset of a product of copies of `[0, ∞]`. Its
members vanish on `∅` and are additive on the measurable sets: they are finitely additive measures
on the measurable sets, in general not countably additive. For a set of probability measures, they
have mass one.

Every closed convex set of set functions that contains the laws `P ^ n`, `P ∈ S`, contains the block
hull. In particular the members of the block hull obey every bound
`∑ i ∈ t, P ^ n (A i) ≤ c` (or `≥ c`) that the laws `P ^ n` obey, for finitely many sets `A i`. On
finitely many sets, the real values of the members of the block hull fill the closed convex hull
of the real values of the laws `P ^ n`.

The block hulls of the null and of the alternatives are the two sides of the fixed-block minimax
identity of `EValues/PowerOne/FixedBlock.lean`.

## Main definitions

* `ProbabilityTheory.blockHull S n`: the closure of the convex hull of the laws `P ^ n`, `P ∈ S`,
  among the set functions on `Fin n → 𝓧`.

## Main statements

* `ProbabilityTheory.blockHull_subset_of_isClosed`: a closed convex set that contains the laws
  `P ^ n`, `P ∈ S`, contains the block hull.
* `ProbabilityTheory.isCompact_blockHull`: the block hull is compact.
* `ProbabilityTheory.sum_apply_mem_of_mem_blockHull`: a finite sum of values lies in a closed
  convex set of `ℝ≥0∞` for every member of the block hull when it does for the laws `P ^ n`.
* `ProbabilityTheory.sum_apply_le_of_mem_blockHull`,
  `ProbabilityTheory.le_sum_apply_of_mem_blockHull`, `ProbabilityTheory.apply_le_of_mem_blockHull`,
  `ProbabilityTheory.le_apply_of_mem_blockHull`: bounds on values and on finite sums of values pass
  from the laws `P ^ n` to the block hull.
* `ProbabilityTheory.apply_empty_of_mem_blockHull`,
  `ProbabilityTheory.apply_union_of_mem_blockHull`: the members of the block hull vanish on `∅` and
  are additive on the measurable sets.
* `ProbabilityTheory.apply_le_one_of_mem_blockHull`,
  `ProbabilityTheory.apply_ne_top_of_mem_blockHull`,
  `ProbabilityTheory.apply_univ_of_mem_blockHull`: for a set of measures of mass at most one, the
  members of the block hull have values at most one, hence finite, and for a set of probability
  measures, they have mass one.
* `ProbabilityTheory.closure_convexHull_subset_image_blockHull`: for a set of measures of mass at
  most one, on finitely many sets, the closed convex hull of the real values of the laws `P ^ n`
  consists of real values of members of the block hull.

## Implementation notes

The definition is adapted from `Ram2026/Defs.lean` (commit `b6ae991`) in the paper project
`RemyDegenne/Ramdas2026Complete`, where the hull is taken among the functionals on the bounded
measurable functions; here it is taken among the set functions.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S T : Set (Measure 𝓧)} {n : ℕ}
  {μ : Set (Fin n → 𝓧) → ℝ≥0∞}

/-- The **block hull** of a set `S` of measures for blocks of `n` observations: the closure of the
convex hull of the laws `P ^ n`, `P ∈ S`, among the set functions on `Fin n → 𝓧`, for the
convergence on every set. -/
noncomputable def blockHull (S : Set (Measure 𝓧)) (n : ℕ) : Set (Set (Fin n → 𝓧) → ℝ≥0∞) :=
  closure (convexHull ℝ≥0∞ ((fun P ↦ ⇑(Measure.pi fun _ : Fin n ↦ P)) '' S))

/-- The definition of the block hull, as the closure of a convex hull. -/
theorem blockHull_def (S : Set (Measure 𝓧)) (n : ℕ) :
    blockHull S n = closure (convexHull ℝ≥0∞ ((fun P ↦ ⇑(Measure.pi fun _ : Fin n ↦ P)) '' S)) :=
  (rfl)

/-- The law of a block of observations of a member of `S` is in the block hull of `S`. -/
theorem coe_pi_mem_blockHull {P : Measure 𝓧} (hP : P ∈ S) (n : ℕ) :
    ⇑(Measure.pi fun _ : Fin n ↦ P) ∈ blockHull S n :=
  subset_closure (subset_convexHull ℝ≥0∞ _ (mem_image_of_mem _ hP))

/-- **Closed convex conditions pass to the block hull**: a closed convex set of set functions that
contains the laws `P ^ n`, `P ∈ S`, contains the block hull of `S`. -/
theorem blockHull_subset_of_isClosed {C : Set (Set (Fin n → 𝓧) → ℝ≥0∞)} (hCc : Convex ℝ≥0∞ C)
    (hC : IsClosed C) (h : ∀ P ∈ S, ⇑(Measure.pi fun _ : Fin n ↦ P) ∈ C) : blockHull S n ⊆ C :=
  closure_minimal (convexHull_min (image_subset_iff.2 h) hCc) hC

/-- The block hull is closed. -/
theorem isClosed_blockHull (S : Set (Measure 𝓧)) (n : ℕ) : IsClosed (blockHull S n) :=
  isClosed_closure

/-- The block hull is compact. -/
theorem isCompact_blockHull (S : Set (Measure 𝓧)) (n : ℕ) : IsCompact (blockHull S n) :=
  (isClosed_blockHull S n).isCompact

/-- The block hull is monotone in the set of measures. -/
theorem blockHull_mono (h : S ⊆ T) (n : ℕ) : blockHull S n ⊆ blockHull T n :=
  closure_mono (convexHull_mono (image_mono h))

/-- The block hull of the empty set is empty. -/
@[simp]
theorem blockHull_empty (n : ℕ) : blockHull (∅ : Set (Measure 𝓧)) n = ∅ := by
  simp [blockHull_def]

/-- The block hull is nonempty exactly when the set of measures is. -/
@[simp]
theorem blockHull_nonempty_iff : (blockHull S n).Nonempty ↔ S.Nonempty := by
  simp [blockHull_def]

/-- **Closed convex conditions on finite sums pass to the block hull**: if the laws `P ^ n`,
`P ∈ S`, have `∑ i ∈ t, P ^ n (A i)` in a closed convex set `s`, then so do the members of the
block hull. -/
theorem sum_apply_mem_of_mem_blockHull {ι : Type*} (t : Finset ι) (A : ι → Set (Fin n → 𝓧))
    {s : Set ℝ≥0∞} (hs : Convex ℝ≥0∞ s) (hsc : IsClosed s)
    (h : ∀ P ∈ S, ∑ i ∈ t, Measure.pi (fun _ : Fin n ↦ P) (A i) ∈ s)
    (hμ : μ ∈ blockHull S n) : ∑ i ∈ t, μ (A i) ∈ s := by
  refine blockHull_subset_of_isClosed (C := {f | ∑ i ∈ t, f (A i) ∈ s}) ?_
    (hsc.preimage (continuous_finsetSum _ fun i _ ↦ continuous_apply (A i))) h hμ
  -- the map `f ↦ ∑ i ∈ t, f (A i)` is `ℝ≥0∞`-linear
  convert hs.linear_preimage
    (∑ i ∈ t, LinearMap.proj (R := ℝ≥0∞) (φ := fun _ : Set (Fin n → 𝓧) ↦ ℝ≥0∞) (A i))
  simp

/-- **Upper bounds on finite sums pass to the block hull**: if the laws `P ^ n`, `P ∈ S`, have
`∑ i ∈ t, P ^ n (A i) ≤ c`, then so do the members of the block hull. -/
theorem sum_apply_le_of_mem_blockHull {ι : Type*} (t : Finset ι) (A : ι → Set (Fin n → 𝓧))
    {c : ℝ≥0∞} (h : ∀ P ∈ S, ∑ i ∈ t, Measure.pi (fun _ : Fin n ↦ P) (A i) ≤ c)
    (hμ : μ ∈ blockHull S n) : ∑ i ∈ t, μ (A i) ≤ c :=
  sum_apply_mem_of_mem_blockHull t A (convex_Iic c) isClosed_Iic h hμ

/-- **Lower bounds on finite sums pass to the block hull**: if the laws `P ^ n`, `P ∈ S`, have
`c ≤ ∑ i ∈ t, P ^ n (A i)`, then so do the members of the block hull. -/
theorem le_sum_apply_of_mem_blockHull {ι : Type*} (t : Finset ι) (A : ι → Set (Fin n → 𝓧))
    {c : ℝ≥0∞} (h : ∀ P ∈ S, c ≤ ∑ i ∈ t, Measure.pi (fun _ : Fin n ↦ P) (A i))
    (hμ : μ ∈ blockHull S n) : c ≤ ∑ i ∈ t, μ (A i) :=
  sum_apply_mem_of_mem_blockHull t A (convex_Ici c) isClosed_Ici h hμ

/-- **Upper bounds pass to the block hull**: if the laws `P ^ n`, `P ∈ S`, have `P ^ n s ≤ c`, then
so do the members of the block hull. -/
theorem apply_le_of_mem_blockHull (s : Set (Fin n → 𝓧)) {c : ℝ≥0∞}
    (h : ∀ P ∈ S, Measure.pi (fun _ : Fin n ↦ P) s ≤ c) (hμ : μ ∈ blockHull S n) : μ s ≤ c := by
  simpa using sum_apply_le_of_mem_blockHull (Finset.univ : Finset Unit) (fun _ ↦ s)
    (by simpa using h) hμ

/-- **Lower bounds pass to the block hull**: if the laws `P ^ n`, `P ∈ S`, have `c ≤ P ^ n s`, then
so do the members of the block hull. -/
theorem le_apply_of_mem_blockHull (s : Set (Fin n → 𝓧)) {c : ℝ≥0∞}
    (h : ∀ P ∈ S, c ≤ Measure.pi (fun _ : Fin n ↦ P) s) (hμ : μ ∈ blockHull S n) : c ≤ μ s := by
  simpa using le_sum_apply_of_mem_blockHull (Finset.univ : Finset Unit) (fun _ ↦ s)
    (by simpa using h) hμ

/-- The members of the block hull vanish on the empty set. -/
theorem apply_empty_of_mem_blockHull (hμ : μ ∈ blockHull S n) : μ ∅ = 0 :=
  nonpos_iff_eq_zero.1 (apply_le_of_mem_blockHull ∅ (fun _ _ ↦ measure_empty.le) hμ)

/-- The members of the block hull are additive on the measurable sets:
`μ (s ∪ t) = μ s + μ t` for disjoint `s` and `t`, with `t` measurable. -/
theorem apply_union_of_mem_blockHull (hμ : μ ∈ blockHull S n) {s t : Set (Fin n → 𝓧)}
    (ht : MeasurableSet t) (hst : Disjoint s t) : μ (s ∪ t) = μ s + μ t := by
  refine blockHull_subset_of_isClosed (C := {f | f (s ∪ t) = f s + f t}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun _ _ ↦ measure_union hst ht) hμ
  -- the condition is the equalizer of two `ℝ≥0∞`-linear maps
  let π := LinearMap.proj (R := ℝ≥0∞) (φ := fun _ : Set (Fin n → 𝓧) ↦ ℝ≥0∞)
  exact (LinearMap.eqLocus (π (s ∪ t)) (π s + π t)).convex

/-- For a set of measures of mass at most one, the members of the block hull have values at most
one. -/
theorem apply_le_one_of_mem_blockHull (hS : ∀ P ∈ S, P univ ≤ 1) (hμ : μ ∈ blockHull S n)
    (s : Set (Fin n → 𝓧)) : μ s ≤ 1 :=
  apply_le_of_mem_blockHull s (fun _ hP ↦ (measure_mono (subset_univ s)).trans
    (measure_univ_le_one_of_mem_sampleNull hS n _ (pi_mem_sampleNull hP))) hμ

/-- For a set of measures of mass at most one, the members of the block hull have finite values. -/
theorem apply_ne_top_of_mem_blockHull (hS : ∀ P ∈ S, P univ ≤ 1) (hμ : μ ∈ blockHull S n)
    (s : Set (Fin n → 𝓧)) : μ s ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (apply_le_one_of_mem_blockHull hS hμ s)

/-- For a set of probability measures, the members of the block hull have mass one. -/
theorem apply_univ_of_mem_blockHull (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hμ : μ ∈ blockHull S n) : μ univ = 1 :=
  le_antisymm (apply_le_one_of_mem_blockHull (fun P hP ↦ (hS P hP).measure_univ.le) hμ univ)
    (le_apply_of_mem_blockHull univ (fun P hP ↦ by have := hS P hP; simp) hμ)

/-- **Real values on finitely many sets.** For a set `S` of measures of mass at most one and sets
`A i`, the closed convex hull of the real values `i ↦ (P ^ n (A i)).toReal`, `P ∈ S`, consists of
the real values `i ↦ (μ (A i)).toReal` of members `μ` of the block hull of `S`. -/
theorem closure_convexHull_subset_image_blockHull (hS : ∀ P ∈ S, P univ ≤ 1)
    {ι : Type*} (A : ι → Set (Fin n → 𝓧)) :
    closure (convexHull ℝ ((fun P i ↦ (Measure.pi (fun _ : Fin n ↦ P) (A i)).toReal) '' S)) ⊆
      (fun μ i ↦ (μ (A i)).toReal) '' blockHull S n := by
  set L : (Set (Fin n → 𝓧) → ℝ≥0∞) → ι → ℝ := fun μ i ↦ (μ (A i)).toReal
  set H := convexHull ℝ≥0∞ ((fun P ↦ ⇑(Measure.pi fun _ : Fin n ↦ P)) '' S)
  have hH : H ⊆ blockHull S n := subset_closure
  have hcl : IsClosed (L '' blockHull S n) :=
    ((isCompact_blockHull S n).image_of_continuousOn (continuousOn_pi.2 fun i ↦
      ENNReal.continuousOn_toReal.comp (continuous_apply (A i)).continuousOn
        fun μ hμ ↦ apply_ne_top_of_mem_blockHull hS hμ _)).isClosed
  refine closure_minimal ((convexHull_min ?_ ?_).trans (image_mono hH)) hcl
  · rintro _ ⟨P, hP, rfl⟩
    exact ⟨_, subset_convexHull ℝ≥0∞ _ (mem_image_of_mem _ hP), rfl⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • f + ENNReal.ofReal b • g, convex_convexHull ℝ≥0∞ _ hf hg zero_le
      zero_le (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]), funext fun i ↦ ?_⟩
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (apply_ne_top_of_mem_blockHull hS (hH hf) _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (apply_ne_top_of_mem_blockHull hS (hH hg) _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

end ProbabilityTheory
