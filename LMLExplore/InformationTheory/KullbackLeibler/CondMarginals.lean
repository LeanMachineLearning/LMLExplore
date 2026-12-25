/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.KullbackLeibler.Marginals
import LMLExplore.InformationTheory.KullbackLeibler.DataProcessing
import LMLExplore.MeasureTheory.Constructions.Cylinders
import LMLExplore.Probability.ProductMeasure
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
* `InformationTheory.klDiv_map_domRestrict_le_add_sum_condKLEval`: the increment from `s` to
  `s ∪ t`, for a finite set `t`, is at most the sum over `i ∈ t` of the relative entropies of `i`
  given all the other coordinates of `s ∪ t`.
* `InformationTheory.klDiv_map_prodMk_comp_le_sum_condKLEval`: the same bound for the joint law of
  the coordinates in `s` and of a finite family of other coordinates.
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

/-- **Chain rule for one more coordinate.** For a finite measure `μ` on a product, probability
measures `ν i` and `i ∉ s`, the relative entropy of the marginal of `μ` on `insert i s` with respect
to the product of the `ν j` is the sum of that of the marginal on `s` and of the relative entropy of
the coordinate `i` given the coordinates in `s`. -/
lemma klDiv_map_domRestrict_insert [IsFiniteMeasure μ] {i : ι} (hi : i ∉ s) :
    klDiv (μ.map (insert i s).domRestrict) (Measure.infinitePi fun j : ↥(insert i s) ↦ ν j) =
      klDiv (μ.map s.domRestrict) (Measure.infinitePi fun j : s ↦ ν j) +
        condKLEval μ ν s i := by
  have hs : Disjoint s {i} := by simpa using hi
  rw [← union_singleton, klDiv_map_domRestrict_union μ ν hs, condKLEval_def]
  congr 1
  -- the restriction to `{i}` and the coordinate `i` generate the same σ-algebra
  have hc : MeasurableSpace.comap (fun p : (∀ j : s, 𝓧 j) × (∀ j, 𝓧 j) ↦ ({i} : Set ι).domRestrict
      p.2) inferInstance = MeasurableSpace.comap (fun p ↦ p.2 i) inferInstance := by
    have h := congrArg (MeasurableSpace.comap (Prod.snd : (∀ j : s, 𝓧 j) × (∀ j, 𝓧 j) → _))
      ((comap_domRestrict_eq_cylinderEvents {i}).trans (cylinderEvents_singleton (X := 𝓧) i))
    simpa only [MeasurableSpace.comap_comp, Function.comp_def] using h
  have h := klDiv_map_eq_klDiv_map_of_comap_eq (μ.map fun x ↦ (s.domRestrict x, x))
    ((μ.map s.domRestrict).prod (Measure.infinitePi ν))
    (f := Prod.map id ({i} : Set ι).domRestrict) (g := Prod.map id fun x ↦ x i)
    (by fun_prop) (by fun_prop) ((MeasurableSpace.comap_prodMk _ _).trans <|
      (congrArg _ hc).trans (MeasurableSpace.comap_prodMk _ _).symm)
  rwa [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    Measure.infinitePi_map_restrict', Measure.infinitePi_map_eval] at h

/-- For a finite measure `μ` on a product, probability measures `ν i`, a set `s` of coordinates and
a finite set `t` disjoint from `s`, the relative entropy of the marginal of `μ` on `s ∪ t` with
respect to the product of the `ν i` is at most the sum of that of the marginal on `s` and of the
relative entropies of each coordinate `i ∈ t` given all the other coordinates of `s ∪ t`. -/
theorem klDiv_map_domRestrict_le_add_sum_condKLEval [IsFiniteMeasure μ] {s : Set ι}
    {t : Finset ι} (hst : Disjoint s t) :
    klDiv (μ.map (s ∪ t).domRestrict) (Measure.infinitePi fun i : ↥(s ∪ t) ↦ ν i) ≤
      klDiv (μ.map s.domRestrict) (Measure.infinitePi fun i : s ↦ ν i) +
        ∑ i ∈ t, condKLEval μ ν (s ∪ (t \ {i})) i := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.coe_empty, union_empty, Finset.sum_empty, add_zero]
  | insert i t hi ih =>
    rw [Finset.coe_insert, disjoint_insert_right] at hst
    have hi' : i ∉ s ∪ t := by simp [hst.1, hi]
    rw [Finset.sum_insert hi, Finset.coe_insert, union_insert,
      klDiv_map_domRestrict_insert μ ν hi', add_comm (condKLEval _ _ _ _), ← add_assoc]
    gcongr with j hj
    · refine (ih hst.2).trans ?_
      gcongr
      exact subset_insert _ _
    · simp [hi]

/-- For a finite measure `μ` on a product, probability measures `ν i` and `i ∉ s`, the relative
entropy of the coordinate `i` given the coordinates in `s` is at most the relative entropy of `μ`
with respect to the product of the `ν i`. -/
lemma condKLEval_le_klDiv [IsFiniteMeasure μ] {i : ι} (hi : i ∉ s) :
    condKLEval μ ν s i ≤ klDiv μ (Measure.infinitePi ν) := by
  refine le_trans ?_ (klDiv_map_le μ (Measure.infinitePi ν) (measurable_restrict (insert i s)))
  rw [Measure.infinitePi_map_restrict', klDiv_map_domRestrict_insert μ ν hi]
  exact le_add_self

/-- **Finitely many coordinates given others.** Let `μ` be a finite measure on a product, `ν i`
probability measures, and `t` an injective finite family of coordinates that are not in `s`. If the
marginal of `μ` on `s` has a finite relative entropy with respect to the product of the `ν i`, the
relative entropy of the joint law of the coordinates in `s` and of the coordinates `t k` with
respect to the product of the marginal of `μ` on `s` and of the `ν (t k)` is at most the sum of the
relative entropies of each `t k` given the coordinates in `s` and all the other `t l`. -/
theorem klDiv_map_prodMk_comp_le_sum_condKLEval [IsFiniteMeasure μ] {κ : Type*} [Fintype κ]
    {t : κ → ι} (ht : t.Injective) (hts : ∀ k, t k ∉ s)
    (hs : klDiv (μ.map s.domRestrict) (Measure.infinitePi fun i : s ↦ ν i) ≠ ∞) :
    klDiv (μ.map fun x ↦ (s.domRestrict x, fun k ↦ x (t k)))
        ((μ.map s.domRestrict).prod (Measure.pi fun k ↦ ν (t k))) ≤
      ∑ k, condKLEval μ ν (s ∪ (range t \ {t k})) (t k) := by
  have hr : ((Finset.univ.map ⟨t, ht⟩ : Finset ι) : Set ι) = range t := by simp
  have hd : Disjoint s (range t) := by simpa [disjoint_right] using hts
  -- compare with the restriction to the range of `t`, and cancel the relative entropy on `s`
  have h := klDiv_map_domRestrict_le_add_sum_condKLEval μ ν (hr ▸ hd)
  rw [hr, klDiv_map_domRestrict_union μ ν hd, Finset.sum_map] at h
  have h' := (ENNReal.add_le_add_iff_left hs).1 h
  refine le_trans ?_ h'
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
