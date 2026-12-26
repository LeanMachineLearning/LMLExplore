/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Marginals
import LMLExplore.InformationTheory.KullbackLeibler.ChainRule
import LMLExplore.InformationTheory.KullbackLeibler.DataProcessing
import LMLExplore.MeasureTheory.Constructions.Cylinders
import LMLExplore.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing
import Statlib.Divergence.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The relative entropy of a coordinate given others

Let `μ` be a law on a product `∀ i, 𝓧 i` and let `ν i` be laws on the factors. For a set `s` of
coordinates and a coordinate `i`, `InformationTheory.condKLEval μ ν s i` is the relative entropy of
the coordinate `i` with respect to `ν i` given the coordinates in `s`: the relative entropy of the
joint law of the coordinates in `s` and of the coordinate `i` with respect to the product of the
marginal of `μ` on `s` and of `ν i`. It is defined without a conditional law, on arbitrary
measurable spaces.

It is the increment of the relative entropies of the marginals with respect to the product of the
`ν i` (`LMLExplore/InformationTheory/KullbackLeibler/Marginals.lean`) when the coordinate `i` is
added to `s`, and it is nondecreasing in `s`. This gives bounds, in both directions, between the
relative entropy of several coordinates and the sum of those of each coordinate given others.

## Main definitions

* `InformationTheory.condKLEval`: the relative entropy of a coordinate given others.

## Main statements

* `InformationTheory.condKLEval_mono`: `condKLEval μ ν s i` is nondecreasing in `s`.
* `InformationTheory.condKLEval_empty`: given no coordinate, it is the relative entropy of the law
  of the coordinate `i`, for a probability measure `μ`.
* `InformationTheory.klDiv_map_domRestrict_insert`: `condKLEval μ ν s i` is the increment from `s`
  to `insert i s`.
* `InformationTheory.klDiv_map_domRestrict_prodMk_insert`: the same chain rule for the joint law of
  the coordinates in `s` and in `insert i t`, with respect to the product of the marginal of `μ` on
  `s` and of the `ν j`, `j ∈ insert i t`.
* `InformationTheory.klDiv_map_domRestrict_prodMk_le_sum_condKLEval`: for a finite set `t`, the
  relative entropy of this joint law is at most the sum over `i ∈ t` of the relative entropies of
  `i` given the coordinates in `s` and in `t \ {i}`;
  `InformationTheory.klDiv_map_prodMk_comp_le_sum_condKLEval` is the form for an injective finite
  family of coordinates.
* `InformationTheory.klDiv_map_domRestrict_le_add_sum_condKLEval`: the increment from `s` to
  `s ∪ t`, for a finite set `t` disjoint from `s`, is at most the sum over `i ∈ t` of the relative
  entropies of `i` given all the other coordinates of `s ∪ t`.
* `InformationTheory.sum_condKLEval_lt_le_klDiv`: if the coordinates are given one after the other,
  or one group after the other, the relative entropies of each coordinate given those of the
  previous groups sum to at most the relative entropy of `μ`.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/SingleLetterRate/MainStep/Blocks.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where they are for blocks of equal shapes and
finite relative entropies, as differences of real numbers. That file formalizes a part of the proof
of [EVR26, Note 58, Proposition 3].

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Section 4.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InformationTheory

variable {ι : Type*} {𝓧 : ι → Type*} [∀ i, MeasurableSpace (𝓧 i)]
  (μ : Measure (∀ i, 𝓧 i)) (ν : ∀ i, Measure (𝓧 i)) {s t : Set ι}

/-- The relative entropy of the coordinate `i` given the coordinates in `s`, for a law `μ` on a
product, with respect to the law `ν i`: the relative entropy of the joint law of the coordinates in
`s` and of the coordinate `i` with respect to the product of the marginal of `μ` on `s` and of
`ν i`. -/
noncomputable def condKLEval (s : Set ι) (i : ι) : ℝ≥0∞ :=
  klDiv (μ.map fun x ↦ (s.domRestrict x, x i)) ((μ.map s.domRestrict).prod (ν i))

/-- `condKLEval μ ν s i` is the relative entropy of the joint law under `μ` of the coordinates in
`s` and of the coordinate `i` with respect to the product of the marginal of `μ` on `s` and of
`ν i`. -/
lemma condKLEval_def (s : Set ι) (i : ι) :
    condKLEval μ ν s i =
      klDiv (μ.map fun x ↦ (s.domRestrict x, x i)) ((μ.map s.domRestrict).prod (ν i)) :=
  (rfl)

/-- The relative entropy of a coordinate given others is nondecreasing in the set of the
coordinates that are given, for a finite measure `μ` and a finite measure `ν i`. -/
@[gcongr]
lemma condKLEval_mono [IsFiniteMeasure μ] {i : ι} [IsFiniteMeasure (ν i)] (hst : s ⊆ t) :
    condKLEval μ ν s i ≤ condKLEval μ ν t i :=
  klDiv_map_prodMk_le_of_comap_le μ (ν i) s.measurable_restrict t.measurable_restrict
    (by simpa only [comap_domRestrict_eq_cylinderEvents] using cylinderEvents_mono hst)
    (measurable_pi_apply i)

/-- For a probability measure `μ`, the relative entropy of the coordinate `i` given no coordinate is
the relative entropy of its law with respect to `ν i`. -/
@[simp]
lemma condKLEval_empty [IsProbabilityMeasure μ] (i : ι) [IsFiniteMeasure (ν i)] :
    condKLEval μ ν ∅ i = klDiv (μ.map fun x ↦ x i) (ν i) := by
  have x := μ.nonempty_of_neZero.some
  set x₀ := (∅ : Set ι).domRestrict x
  have h : (fun x : ∀ i, 𝓧 i ↦ ((∅ : Set ι).domRestrict x, x i)) = Prod.mk x₀ ∘ fun x ↦ x i :=
    funext fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
  rw [condKLEval_def, (μ.map _).eq_dirac_of_subsingleton x₀, Measure.dirac_prod, h,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  -- `Prod.mk x₀` and the identity generate the same σ-algebra
  have hc : MeasurableSpace.comap (Prod.mk x₀) inferInstance =
      MeasurableSpace.comap (id : 𝓧 i → 𝓧 i) inferInstance :=
    (MeasurableSpace.comap_prodMk (fun _ ↦ x₀) id).trans (by simp)
  simpa only [Measure.map_id] using
    klDiv_map_eq_klDiv_map_of_comap_eq _ (ν i) measurable_prodMk_left measurable_id hc

section Product

variable [∀ i, IsProbabilityMeasure (ν i)]

/-- The joint law of the coordinates in `s` and of no other coordinate has the relative entropy `0`
with respect to the product of the marginal of `μ` on `s` and of the empty product. -/
private lemma klDiv_map_domRestrict_prodMk_empty [IsFiniteMeasure μ] :
    klDiv (μ.map fun x ↦ (s.domRestrict x, (∅ : Set ι).domRestrict x))
      ((μ.map s.domRestrict).prod (Measure.infinitePi fun j : (∅ : Set ι) ↦ ν j)) = 0 := by
  have x := (Measure.infinitePi ν).nonempty_of_neZero.some
  set x₀ := (∅ : Set ι).domRestrict x
  have h : (fun x : ∀ i, 𝓧 i ↦ (s.domRestrict x, (∅ : Set ι).domRestrict x)) =
      (fun y ↦ (y, x₀)) ∘ s.domRestrict :=
    funext fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
  rw [(Measure.infinitePi _).eq_dirac_of_subsingleton x₀, Measure.prod_dirac, h,
    ← Measure.map_map (by fun_prop) (by fun_prop), klDiv_self]

/-- **Chain rule for one more coordinate, given others.** For a finite measure `μ` on a product,
probability measures `ν i`, any set `s` of coordinates and `i ∉ t`, the relative entropy of the
joint law of the coordinates in `s` and of those in `insert i t` with respect to the product of the
marginal of `μ` on `s` and of the `ν j`, `j ∈ insert i t`, is the sum of the same quantity for `t`
and of the relative entropy of the coordinate `i` given the coordinates in `s ∪ t`. -/
lemma klDiv_map_domRestrict_prodMk_insert [IsFiniteMeasure μ] (s : Set ι) {i : ι} (hi : i ∉ t) :
    klDiv (μ.map fun x ↦ (s.domRestrict x, (insert i t).domRestrict x))
        ((μ.map s.domRestrict).prod (Measure.infinitePi fun j : ↥(insert i t) ↦ ν j)) =
      klDiv (μ.map fun x ↦ (s.domRestrict x, t.domRestrict x))
          ((μ.map s.domRestrict).prod (Measure.infinitePi fun j : t ↦ ν j)) +
        condKLEval μ ν (s ∪ t) i := by
  -- split off the coordinate `i` of the joint law `ρ` with the chain rule for two factors
  set ρ := μ.map fun x ↦ ((s.domRestrict x, t.domRestrict x), x i)
  have hρ : ρ.fst = μ.map fun x ↦ (s.domRestrict x, t.domRestrict x) :=
    Measure.fst_map_prodMk (by fun_prop) (by fun_prop)
  -- Step 1: the restriction to `insert i t` generates the same σ-algebra as the restriction to `t`
  -- with the coordinate `i`, so the left-hand side is the relative entropy of `ρ`
  have hc : MeasurableSpace.comap (insert i t).domRestrict inferInstance =
      MeasurableSpace.comap (fun x : ∀ j, 𝓧 j ↦ (t.domRestrict x, x i)) inferInstance := by
    refine Eq.trans ?_ (MeasurableSpace.comap_prodMk _ _).symm
    simp_rw [comap_domRestrict_eq_cylinderEvents, ← union_singleton, cylinderEvents_union,
      cylinderEvents_singleton]
  have h1 : klDiv (μ.map fun x ↦ (s.domRestrict x, (insert i t).domRestrict x))
        ((μ.map s.domRestrict).prod (Measure.infinitePi fun j : ↥(insert i t) ↦ ν j)) =
      klDiv ρ (((μ.map s.domRestrict).prod (Measure.infinitePi fun j : t ↦ ν j)).prod (ν i)) := by
    have h := klDiv_map_eq_klDiv_map_of_comap_eq (μ.map fun x ↦ (s.domRestrict x, x))
      ((μ.map s.domRestrict).prod (Measure.infinitePi ν))
      (f := Prod.map id (insert i t).domRestrict)
      (g := Prod.map id fun x ↦ (t.domRestrict x, x i)) (by fun_prop) (by fun_prop)
      ((MeasurableSpace.comap_prodMap _ _).trans
        ((congrArg _ hc).trans (MeasurableSpace.comap_prodMap _ _).symm))
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop)] at h
    rw [Measure.map_id, Measure.infinitePi_map_restrict',
      Measure.infinitePi_map_domRestrict_prodMk_eval ν hi] at h
    rw [← klDiv_map_measurableEquiv ρ _ MeasurableEquiv.prodAssoc, Measure.prodAssoc_prod,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact h
  -- Step 2: the restrictions to `s` and to `t` generate together the same σ-algebra as that to
  -- `s ∪ t`
  have h2 : klDiv ρ (ρ.fst.prod (ν i)) = condKLEval μ ν (s ∪ t) i := by
    have h : MeasurableSpace.comap (fun x : ∀ j, 𝓧 j ↦ (s.domRestrict x, t.domRestrict x))
        inferInstance = MeasurableSpace.comap (s ∪ t).domRestrict inferInstance := by
      refine (MeasurableSpace.comap_prodMk _ _).trans ?_
      simp_rw [comap_domRestrict_eq_cylinderEvents, cylinderEvents_union]
    rw [hρ, condKLEval_def]
    exact le_antisymm
      (klDiv_map_prodMk_le_of_comap_le μ (ν i) (by fun_prop) (by fun_prop) h.le (by fun_prop))
      (klDiv_map_prodMk_le_of_comap_le μ (ν i) (by fun_prop) (by fun_prop) h.ge (by fun_prop))
  rw [h1, klDiv_prod_eq_klDiv_fst_add, h2, hρ]

/-- **Chain rule for one more coordinate.** For a finite measure `μ` on a product, probability
measures `ν i` and `i ∉ s`, the relative entropy of the marginal of `μ` on `insert i s` with respect
to the product of the `ν j` is the sum of that of the marginal on `s` and of the relative entropy of
the coordinate `i` given the coordinates in `s`. -/
lemma klDiv_map_domRestrict_insert [IsFiniteMeasure μ] {i : ι} (hi : i ∉ s) :
    klDiv (μ.map (insert i s).domRestrict) (Measure.infinitePi fun j : ↥(insert i s) ↦ ν j) =
      klDiv (μ.map s.domRestrict) (Measure.infinitePi fun j : s ↦ ν j) +
        condKLEval μ ν s i := by
  have hs : Disjoint s {i} := by simpa using hi
  have h := klDiv_map_domRestrict_prodMk_insert μ ν s (notMem_empty i)
  rw [klDiv_map_domRestrict_prodMk_empty, zero_add, union_empty, insert_empty_eq] at h
  rw [← union_singleton, klDiv_map_domRestrict_union μ ν hs, h]

/-- For a finite measure `μ` on a product, probability measures `ν i`, a set `s` and a finite set
`t` of coordinates, the relative entropy of the joint law of the coordinates in `s` and of those in
`t` with respect to the product of the marginal of `μ` on `s` and of the `ν i`, `i ∈ t`, is at most
the sum of the relative entropies of each coordinate `i ∈ t` given the coordinates in `s` and the
other coordinates in `t`. -/
theorem klDiv_map_domRestrict_prodMk_le_sum_condKLEval [IsFiniteMeasure μ] (s : Set ι)
    (t : Finset ι) :
    klDiv (μ.map fun x ↦ (s.domRestrict x, (t : Set ι).domRestrict x))
        ((μ.map s.domRestrict).prod (Measure.infinitePi fun i : (t : Set ι) ↦ ν i)) ≤
      ∑ i ∈ t, condKLEval μ ν (s ∪ (t \ {i})) i := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.coe_empty, klDiv_map_domRestrict_prodMk_empty, Finset.sum_empty]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.coe_insert,
      klDiv_map_domRestrict_prodMk_insert μ ν s (by simpa using hi), add_comm]
    gcongr with j hj
    · simp [hi]
    · refine ih.trans ?_
      gcongr
      exact subset_insert _ _

/-- For a finite measure `μ` on a product, probability measures `ν i`, a set `s` of coordinates and
a finite set `t` disjoint from `s`, the relative entropy of the marginal of `μ` on `s ∪ t` with
respect to the product of the `ν i` is at most the sum of that of the marginal on `s` and of the
relative entropies of each coordinate `i ∈ t` given all the other coordinates of `s ∪ t`. -/
theorem klDiv_map_domRestrict_le_add_sum_condKLEval [IsFiniteMeasure μ] {s : Set ι}
    {t : Finset ι} (hst : Disjoint s t) :
    klDiv (μ.map (s ∪ t).domRestrict) (Measure.infinitePi fun i : ↥(s ∪ t) ↦ ν i) ≤
      klDiv (μ.map s.domRestrict) (Measure.infinitePi fun i : s ↦ ν i) +
        ∑ i ∈ t, condKLEval μ ν (s ∪ (t \ {i})) i := by
  rw [klDiv_map_domRestrict_union μ ν hst]
  gcongr
  exact klDiv_map_domRestrict_prodMk_le_sum_condKLEval μ ν s t

/-- For a finite measure `μ` on a product, probability measures `ν i` and `i ∉ s`, the relative
entropy of the coordinate `i` given the coordinates in `s` is at most the relative entropy of `μ`
with respect to the product of the `ν i`. -/
lemma condKLEval_le_klDiv [IsFiniteMeasure μ] {i : ι} (hi : i ∉ s) :
    condKLEval μ ν s i ≤ klDiv μ (Measure.infinitePi ν) := by
  refine le_trans ?_ (klDiv_map_le μ (Measure.infinitePi ν) (measurable_restrict (insert i s)))
  rw [Measure.infinitePi_map_restrict', klDiv_map_domRestrict_insert μ ν hi]
  exact le_add_self

/-- **Finitely many coordinates given others.** Let `μ` be a finite measure on a product, `ν i`
probability measures, `s` a set of coordinates and `t` an injective finite family of coordinates.
The relative entropy of the joint law of the coordinates in `s` and of the coordinates `t k` with
respect to the product of the marginal of `μ` on `s` and of the `ν (t k)` is at most the sum of the
relative entropies of each `t k` given the coordinates in `s` and all the other `t l`. -/
theorem klDiv_map_prodMk_comp_le_sum_condKLEval [IsFiniteMeasure μ] {κ : Type*} [Fintype κ]
    (s : Set ι) {t : κ → ι} (ht : t.Injective) :
    klDiv (μ.map fun x ↦ (s.domRestrict x, fun k ↦ x (t k)))
        ((μ.map s.domRestrict).prod (Measure.pi fun k ↦ ν (t k))) ≤
      ∑ k, condKLEval μ ν (s ∪ (range t \ {t k})) (t k) := by
  have hr : ((Finset.univ.map ⟨t, ht⟩ : Finset ι) : Set ι) = range t := by simp
  -- compare with the restriction to the range of `t`
  have h := klDiv_map_domRestrict_prodMk_le_sum_condKLEval μ ν s (Finset.univ.map ⟨t, ht⟩)
  rw [hr, Finset.sum_map] at h
  refine le_trans ?_ h
  -- read the family `x ∘ t` from the restriction of `x` to the range of `t`
  let φ (y : ∀ i : range t, 𝓧 i) (k : κ) : 𝓧 (t k) := y ⟨t k, mem_range_self k⟩
  have hφ : Measurable φ := by fun_prop
  have hφν : (Measure.infinitePi fun i : range t ↦ ν i).map φ = Measure.pi fun k ↦ ν (t k) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun i : range t ↦ ν i)
      (f := fun k ↦ ⟨t k, mem_range_self k⟩) fun _ _ h ↦ ht (congrArg Subtype.val h)
  have := klDiv_map_le (μ.map fun x ↦ (s.domRestrict x, (range t).domRestrict x))
    ((μ.map s.domRestrict).prod (Measure.infinitePi fun i : range t ↦ ν i))
    (measurable_id.prodMap hφ)
  rwa [Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ measurable_id hφ,
    Measure.map_id, hφν] at this

/-- **Relative entropies of the coordinates given the previous ones.** Let `μ` be a finite measure
on a finite product, `ν i` probability measures, and `g` a map from the coordinates to a linear
order. The relative entropies of each coordinate `i` given the coordinates `j` with `g j < g i` sum
to at most the relative entropy of `μ` with respect to the product of the `ν i`. -/
theorem sum_condKLEval_lt_le_klDiv [IsFiniteMeasure μ] [Fintype ι] {γ : Type*} [LinearOrder γ]
    (g : ι → γ) :
    ∑ i, condKLEval μ ν {j | g j < g i} i ≤ klDiv μ (Measure.pi ν) := by
  classical
  suffices h : ∀ u : Finset ι, ∑ i ∈ u, condKLEval μ ν {j | j ∈ u ∧ g j < g i} i ≤
      klDiv (μ.map (u : Set ι).domRestrict) (Measure.infinitePi fun i : (u : Set ι) ↦ ν i) by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ((h Finset.univ).trans ?_)
    · simp
    · rw [← Measure.infinitePi_map_restrict', ← Measure.infinitePi_eq_pi]
      exact klDiv_map_le _ _ (measurable_restrict _)
  intro u
  induction u using Finset.induction_on_max_value g with
  | empty => simp
  | insert a u ha hmax ih =>
    rw [Finset.sum_insert ha, Finset.coe_insert,
      klDiv_map_domRestrict_insert μ ν (by simpa using ha), add_comm]
    refine add_le_add ((Finset.sum_le_sum fun i hi ↦ ?_).trans ih) ?_
    · refine condKLEval_mono μ ν fun j ⟨hj, hji⟩ ↦ ⟨?_, hji⟩
      exact Finset.mem_of_mem_insert_of_ne hj fun h ↦ (hmax i hi).not_gt (h ▸ hji)
    · refine condKLEval_mono μ ν fun j ⟨hj, hja⟩ ↦ ?_
      exact Finset.mem_of_mem_insert_of_ne hj fun h ↦ hja.ne (congrArg g h)

end Product

end InformationTheory
