/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure
public import Statlib.Divergence.MutualInformation.Basic
import LMLExplore.Data.Finset.Pi
import LMLExplore.InformationTheory.KullbackLeibler.ChainRule
import LMLExplore.InformationTheory.KullbackLeibler.DataProcessing
import LMLExplore.MeasureTheory.Constructions.Cylinders
import LMLExplore.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.MapSequence
import Statlib.Divergence.FDiv.TrimApprox
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# The relative entropies of the marginals of a law with respect to a product law

Let `μ` be a law on a product `∀ i, 𝓧 i` and let `ν i` be probability measures. For a set `s` of
coordinates, write `F s` for the relative entropy of the marginal of `μ` on the coordinates in `s`
with respect to the product of the `ν i`, `i ∈ s`, that is
`klDiv (μ.map s.domRestrict) (Measure.infinitePi fun i : s ↦ ν i)`.
This file shows that `F` is nondecreasing and supermodular, and splits it along two disjoint sets of
coordinates and along the single coordinates. The index type, the sets of coordinates and the
measurable spaces `𝓧 i` are arbitrary, and the identities and inequalities hold in `ℝ≥0∞`, with no
hypothesis that a relative entropy is finite. For finitely many coordinates `Measure.infinitePi` is
`Measure.pi` (`MeasureTheory.Measure.infinitePi_eq_pi`).

## Main statements

* `InformationTheory.monotone_klDiv_map_domRestrict`: the relative entropy between the marginals of
  two finite measures on a product is nondecreasing in the set of coordinates;
  `InformationTheory.monotone_klDiv_map_restrict` is the form for finite sets.
* `InformationTheory.klDiv_eq_iSup_klDiv_map_restrict`: the relative entropy between two finite
  measures on a product is the supremum of those between their finite marginals.
* `InformationTheory.klDiv_map_domRestrict_union`: the chain rule for `F (s ∪ t)`, for disjoint `s`
  and `t`.
* `InformationTheory.klDiv_map_domRestrict_union_eq_add_mutualInfo`: for disjoint `s` and `t`,
  `F (s ∪ t)` is the sum of `F s`, of `F t` and of the mutual information of the two marginals.
* `InformationTheory.klDiv_map_domRestrict_add_le`: supermodularity,
  `F s + F t ≤ F (s ∪ t) + F (s ∩ t)`, the counterpart of the submodularity of the entropy [Han78];
  `InformationTheory.klDiv_map_restrict_add_le` is the form for finite sets, with `Measure.pi`.
* `InformationTheory.klDiv_infinitePi_eq_tsum_klDiv_map_eval_add`: the compensation identity, the
  relative entropy of `μ` with respect to the product of the `ν i` is the sum of the relative
  entropies of the coordinates and of the relative entropy of `μ` with respect to the product of its
  marginals.
* `InformationTheory.klDiv_infinitePi`: the relative entropy between two products of probability
  measures is the sum of the relative entropies between the factors.

## Implementation notes

The proofs use no conditional law. For disjoint `s` and `t`, the chain rule of Statlib
(`InformationTheory.klDiv_compProd_eq_klDiv_fst_add`) splits `F (s ∪ t)` into `F s` and the relative
entropy of the joint law of the two marginals with respect to the product of the marginal of `μ` on
`s` and of the `ν i`, `i ∈ t`. The latter increases with `s`, by data processing along the
restriction to a smaller set, which is the supermodularity. The compensation identity holds for
finite sets by induction, and in general because the relative entropy is the supremum of those of
the finite marginals. For an uncountable index type, this reduces to countably many coordinates: the
density of `μ` with respect to `μ + ν` only depends on countably many of them.

The statements are adapted from `Marginals.lean`, `CondProduct.lean` and `InfinitePi.lean` in
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/` in `RemyDegenne/evalues_research`
at commit `6db2ef6`. There, the monotonicity and the supermodularity are for a finite index type,
equal spaces `𝓧 i` and finite relative entropies, as real numbers, and are proved with conditional
densities; `klDiv_infinitePi` is for a countable index type and is deduced from the Rényi
divergences.

## References

* [Han78] T. S. Han, *Nonnegative entropy measures of multivariate symmetric correlations*,
  Inform. and Control 36 (1978), 133–156.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InformationTheory

variable {ι : Type*} {𝓧 : ι → Type*} [∀ i, MeasurableSpace (𝓧 i)]

/-! ### Marginals of two measures -/

/-- The relative entropy between the marginals of two finite measures on a product is nondecreasing
in the set of coordinates. For the product `Measure.infinitePi ν` of probability measures, the
marginal on `s` is `Measure.infinitePi fun i : s ↦ ν i`
(`MeasureTheory.Measure.infinitePi_map_restrict'`). -/
theorem monotone_klDiv_map_domRestrict (μ ν : Measure (∀ i, 𝓧 i)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Monotone fun s : Set ι ↦ klDiv (μ.map s.domRestrict) (ν.map s.domRestrict) := fun s t hst ↦
  klDiv_map_le_klDiv_map_of_comap_le μ ν s.measurable_restrict t.measurable_restrict (by
    simpa only [comap_domRestrict_eq_cylinderEvents] using cylinderEvents_mono hst)

/-- `monotone_klDiv_map_domRestrict` for the finite sets of coordinates. For the product
`Measure.infinitePi ν` of probability measures, the marginal on `s` is
`Measure.pi fun i : s ↦ ν i` (`MeasureTheory.Measure.infinitePi_map_restrict`). -/
theorem monotone_klDiv_map_restrict (μ ν : Measure (∀ i, 𝓧 i)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Monotone fun s : Finset ι ↦ klDiv (μ.map s.restrict) (ν.map s.restrict) := fun _ _ hst ↦ by
  simpa only [Finset.restrict_eq_domRestrict] using
    monotone_klDiv_map_domRestrict μ ν (Finset.coe_subset.2 hst)

/-- **The relative entropy is the supremum of those of the finite marginals**, for two finite
measures on a product with any index type. -/
theorem klDiv_eq_iSup_klDiv_map_restrict (μ ν : Measure (∀ i, 𝓧 i)) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    klDiv μ ν = ⨆ s : Finset ι, klDiv (μ.map s.restrict) (ν.map s.restrict) := by
  refine le_antisymm ?_ (iSup_le fun s ↦ klDiv_map_le _ _ s.measurable_restrict)
  -- the density of `μ` with respect to `μ + ν` only depends on a countable set `t` of coordinates
  have hf := μ.measurable_rnDeriv (μ + ν)
  obtain ⟨t, ht, hft⟩ := hf.exists_countable_measurable_cylinderEvents
  have := ht.to_subtype
  calc klDiv μ ν
  _ = klDiv (μ.map (μ.rnDeriv (μ + ν))) (ν.map (μ.rnDeriv (μ + ν))) := by
    simp_rw [klDiv_eq_fDiv, fDiv_map_eq_fDiv_trim hf, fDiv_trim_comap_rnDeriv_add]
  _ ≤ klDiv (μ.map t.domRestrict) (ν.map t.domRestrict) :=
    klDiv_map_le_klDiv_map_of_comap_le μ ν hf t.measurable_restrict
      (hft.comap_le.trans_eq (comap_domRestrict_eq_cylinderEvents t).symm)
  _ ≤ ⨆ s : Finset ι, klDiv (μ.map s.restrict) (ν.map s.restrict) := by
    -- take an increasing sequence of finite subsets of `t` that exhausts `t`
    obtain ⟨s, hs_mono, hs⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop (Finset t)
    rw [klDiv_eq_iSup_map (g := fun n ↦ (s n).restrict) (fun n ↦ (s n).measurable_restrict)
      (fun _ _ h ↦ Filtration.piFinset.mono (hs_mono h))
      (Filtration.iSup_piFinset_eq_pi fun i ↦ ((Filter.tendsto_atTop.1 hs {i}).exists).imp
        fun _ h ↦ Finset.singleton_subset_iff.1 h)]
    refine iSup_le fun n ↦ le_iSup_of_le ((s n).map (.subtype _)) ?_
    simp_rw [Measure.map_map (s n).measurable_restrict t.measurable_restrict]
    refine klDiv_map_le_klDiv_map_of_comap_le μ ν (by fun_prop) (by fun_prop) ?_
    -- `φ` reads the coordinates in `s n` from those in the image of `s n` in `ι`
    let φ (y : ∀ i : (s n).map (.subtype _), 𝓧 i) (i : s n) : 𝓧 i :=
      y ⟨i, Finset.mem_map_of_mem (.subtype _) i.property⟩
    have hφ : Measurable φ := by fun_prop
    -- both sides map `x` to `fun i ↦ x i`, by definition of the restrictions
    have h : (s n).restrict ∘ t.domRestrict = φ ∘ ((s n).map (.subtype _)).restrict := rfl
    rw [h]
    exact (hφ.comp (comap_measurable _)).comap_le

/-! ### Marginals of a law with respect to a product law -/

section Product

variable (μ : Measure (∀ i, 𝓧 i)) (ν : ∀ i, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (ν i)]
  {s t : Set ι}

/-- For a finite measure `μ` on a product and probability measures `ν i`, the relative entropy of
the marginal of `μ` on the set of coordinates `{i}` with respect to the product of the `ν j`,
`j ∈ {i}`, is the relative entropy of the law of the coordinate `i` with respect to `ν i`. -/
lemma klDiv_map_domRestrict_singleton [IsFiniteMeasure μ] (i : ι) :
    klDiv (μ.map ({i} : Set ι).domRestrict)
        (Measure.infinitePi fun j : ({i} : Set ι) ↦ ν j) =
      klDiv (μ.map fun x ↦ x i) (ν i) := by
  rw [← Measure.infinitePi_map_restrict', ← Measure.infinitePi_map_eval ν i]
  exact klDiv_map_eq_klDiv_map_of_comap_eq _ _ (measurable_restrict _) (measurable_pi_apply i)
    (by rw [comap_domRestrict_eq_cylinderEvents, cylinderEvents_singleton])

/-- For disjoint `s` and `t`, the marginal on `s ∪ t` can be replaced by the joint law of the
marginals on `s` and on `t`. -/
private lemma klDiv_map_domRestrict_union_eq_klDiv_map_prodMk [IsFiniteMeasure μ]
    (hst : Disjoint s t) :
    klDiv (μ.map (s ∪ t).domRestrict) (Measure.infinitePi fun i : ↥(s ∪ t) ↦ ν i) =
      klDiv (μ.map fun x ↦ (s.domRestrict x, t.domRestrict x))
        ((Measure.infinitePi fun i : s ↦ ν i).prod (Measure.infinitePi fun i : t ↦ ν i)) := by
  rw [← Measure.infinitePi_map_domRestrict_prod ν hst, ← Measure.infinitePi_map_restrict']
  refine klDiv_map_eq_klDiv_map_of_comap_eq _ _ (measurable_restrict _) (by fun_prop) ?_
  refine Eq.trans ?_ (MeasurableSpace.comap_prodMk _ _).symm
  simp_rw [comap_domRestrict_eq_cylinderEvents, cylinderEvents_union]

/-- **Chain rule for the marginals.** For a finite measure `μ` on a product, probability measures
`ν i` and disjoint sets `s` and `t` of coordinates, the relative entropy of the marginal of `μ` on
`s ∪ t` with respect to the product of the `ν i` is the sum of that of the marginal on `s` and of
the relative entropy of the joint law of the marginals on `s` and `t` with respect to the product of
the marginal of `μ` on `s` and of the `ν i`, `i ∈ t`. -/
theorem klDiv_map_domRestrict_union [IsFiniteMeasure μ] (hst : Disjoint s t) :
    klDiv (μ.map (s ∪ t).domRestrict) (Measure.infinitePi fun i : ↥(s ∪ t) ↦ ν i) =
      klDiv (μ.map s.domRestrict) (Measure.infinitePi fun i : s ↦ ν i) +
        klDiv (μ.map fun x ↦ (s.domRestrict x, t.domRestrict x))
          ((μ.map s.domRestrict).prod (Measure.infinitePi fun i : t ↦ ν i)) := by
  rw [klDiv_map_domRestrict_union_eq_klDiv_map_prodMk μ ν hst, klDiv_prod_eq_klDiv_fst_add,
    Measure.fst_map_prodMk (by fun_prop) (by fun_prop)]

/-- For a probability measure `μ` on a product, probability measures `ν i` and disjoint sets `s` and
`t` of coordinates, the relative entropy of the marginal of `μ` on `s ∪ t` with respect to the
product of the `ν i` is the sum of those of the marginals on `s` and on `t`, and of the mutual
information of these two marginals. -/
theorem klDiv_map_domRestrict_union_eq_add_mutualInfo [IsProbabilityMeasure μ]
    (hst : Disjoint s t) :
    klDiv (μ.map (s ∪ t).domRestrict) (Measure.infinitePi fun i : ↥(s ∪ t) ↦ ν i) =
      klDiv (μ.map s.domRestrict) (Measure.infinitePi fun i : s ↦ ν i) +
        klDiv (μ.map t.domRestrict) (Measure.infinitePi fun i : t ↦ ν i) +
        mutualInfo (μ.map fun x ↦ (s.domRestrict x, t.domRestrict x)) := by
  rw [klDiv_map_domRestrict_union_eq_klDiv_map_prodMk μ ν hst,
    klDiv_prod_eq_klDiv_fst_add_klDiv_snd_add_mutualInfo,
    Measure.fst_map_prodMk (by fun_prop) (by fun_prop),
    Measure.snd_map_prodMk (by fun_prop) (by fun_prop)]

/-- **Supermodularity of the relative entropies of the marginals.** For a finite measure `μ` on a
product and probability measures `ν i`, the relative entropy `F s` of the marginal of `μ` on the
coordinates in `s` with respect to the product of the `ν i`, `i ∈ s`, satisfies
`F s + F t ≤ F (s ∪ t) + F (s ∩ t)` for all sets `s` and `t` of coordinates, also when some of these
relative entropies are infinite. The entropy satisfies the reverse inequality [Han78]. -/
theorem klDiv_map_domRestrict_add_le [IsFiniteMeasure μ] (s t : Set ι) :
    klDiv (μ.map s.domRestrict) (Measure.infinitePi fun i : s ↦ ν i) +
        klDiv (μ.map t.domRestrict) (Measure.infinitePi fun i : t ↦ ν i) ≤
      klDiv (μ.map (s ∪ t).domRestrict) (Measure.infinitePi fun i : ↥(s ∪ t) ↦ ν i) +
        klDiv (μ.map (s ∩ t).domRestrict) (Measure.infinitePi fun i : ↥(s ∩ t) ↦ ν i) := by
  -- add the coordinates in `s \ t` to those in `s ∩ t`, and to those in `t`
  have h1 := klDiv_map_domRestrict_union μ ν (s := s ∩ t) (t := s \ t)
    (disjoint_sdiff_right.mono_left inter_subset_right)
  have h2 := klDiv_map_domRestrict_union μ ν (s := t) (t := s \ t) disjoint_sdiff_right
  rw [inter_union_sdiff] at h1
  rw [union_sdiff_self, union_comm] at h2
  -- the increment is larger in the second case, by data processing for the restriction to `s ∩ t`
  have h3 : klDiv (μ.map fun x ↦ ((s ∩ t).domRestrict x, (s \ t).domRestrict x))
        ((μ.map (s ∩ t).domRestrict).prod (Measure.infinitePi fun i : ↥(s \ t) ↦ ν i)) ≤
      klDiv (μ.map fun x ↦ (t.domRestrict x, (s \ t).domRestrict x))
        ((μ.map t.domRestrict).prod (Measure.infinitePi fun i : ↥(s \ t) ↦ ν i)) := by
    have hr := measurable_restrict₂ (X := 𝓧) (inter_subset_right : s ∩ t ⊆ t)
    have h := klDiv_map_le (μ.map fun x ↦ (t.domRestrict x, (s \ t).domRestrict x))
      ((μ.map t.domRestrict).prod (Measure.infinitePi fun i : ↥(s \ t) ↦ ν i))
      (hr.prodMap measurable_id)
    rwa [Measure.map_map (hr.prodMap measurable_id) (by fun_prop), ← Measure.map_prod_map _ _ hr
      measurable_id, Measure.map_map hr t.measurable_restrict, Measure.map_id] at h
  rw [h1, h2]
  exact (add_le_add_left (add_le_add_right h3 _) _).trans_eq (by ring)

/-- **Supermodularity for finite sets of coordinates.** For a finite measure `μ` on a product and
probability measures `ν i`, the relative entropy `F s` of the marginal of `μ` on the coordinates in
the finite set `s` with respect to the product measure of the `ν i`, `i ∈ s`, satisfies
`F s + F t ≤ F (s ∪ t) + F (s ∩ t)`, infinite values included. -/
theorem klDiv_map_restrict_add_le [DecidableEq ι] [IsFiniteMeasure μ] (s t : Finset ι) :
    klDiv (μ.map s.restrict) (Measure.pi fun i : s ↦ ν i) +
        klDiv (μ.map t.restrict) (Measure.pi fun i : t ↦ ν i) ≤
      klDiv (μ.map (s ∪ t).restrict) (Measure.pi fun i : ↥(s ∪ t) ↦ ν i) +
        klDiv (μ.map (s ∩ t).restrict) (Measure.pi fun i : ↥(s ∩ t) ↦ ν i) := by
  have h := klDiv_map_domRestrict_add_le μ ν s t
  rw [← Finset.coe_union, ← Finset.coe_inter] at h
  -- write the products as marginals of `Measure.infinitePi ν`
  simpa only [← Measure.infinitePi_map_restrict ν, ← Measure.infinitePi_map_restrict' ν,
    Finset.restrict_eq_domRestrict] using h

/-- The compensation identity `klDiv_infinitePi_eq_tsum_klDiv_map_eval_add` for the marginals on a
finite set of coordinates. -/
private lemma klDiv_map_domRestrict_eq_sum_klDiv_map_eval_add [IsProbabilityMeasure μ]
    (s : Finset ι) :
    klDiv (μ.map (s : Set ι).domRestrict) (Measure.infinitePi fun i : (s : Set ι) ↦ ν i) =
      ∑ i ∈ s, klDiv (μ.map fun x ↦ x i) (ν i) + klDiv (μ.map (s : Set ι).domRestrict)
        (Measure.infinitePi fun i : (s : Set ι) ↦ μ.map fun x ↦ x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    -- there is only one probability measure on a product without factors
    have x := μ.nonempty_of_neZero.some
    have : Subsingleton (∀ i : ((∅ : Finset ι) : Set ι), 𝓧 i) :=
      ⟨fun _ _ ↦ funext fun i ↦ by simpa using i.property⟩
    rw [Finset.sum_empty, zero_add,
      (Measure.infinitePi _).eq_dirac_of_subsingleton (Set.domRestrict _ x),
      (Measure.infinitePi _).eq_dirac_of_subsingleton (Set.domRestrict _ x)]
  | insert i s hi ih =>
    have hd : Disjoint (s : Set ι) {i} := by simpa using hi
    -- split off the coordinate `i` on both sides; its law cancels in the last term
    rw [Finset.coe_insert, ← union_singleton, Finset.sum_insert hi]
    rw [klDiv_map_domRestrict_union_eq_add_mutualInfo μ ν hd, ih,
      klDiv_map_domRestrict_union_eq_add_mutualInfo μ (fun i ↦ μ.map fun x ↦ x i) hd]
    rw [klDiv_map_domRestrict_singleton,
      klDiv_map_domRestrict_singleton μ fun i ↦ μ.map fun x ↦ x i, klDiv_self]
    ring

/-- **Compensation identity** for a law on a product and a product law. The relative entropy of a
probability measure `μ` on a product, with any index type, with respect to the product of the
probability measures `ν i` is the sum of the relative entropies of the laws of its coordinates with
respect to the `ν i`, and of the relative entropy of `μ` with respect to the product of these laws.
Infinite values are included. -/
theorem klDiv_infinitePi_eq_tsum_klDiv_map_eval_add [IsProbabilityMeasure μ] :
    klDiv μ (Measure.infinitePi ν) = ∑' i, klDiv (μ.map fun x ↦ x i) (ν i) +
      klDiv μ (Measure.infinitePi fun i ↦ μ.map fun x ↦ x i) := by
  set ρ := Measure.infinitePi fun i ↦ μ.map fun x ↦ x i
  have h (s : Finset ι) : klDiv (μ.map s.restrict) ((Measure.infinitePi ν).map s.restrict) =
      ∑ i ∈ s, klDiv (μ.map fun x ↦ x i) (ν i) + klDiv (μ.map s.restrict) (ρ.map s.restrict) := by
    have h := klDiv_map_domRestrict_eq_sum_klDiv_map_eval_add μ ν s
    rwa [← Measure.infinitePi_map_restrict',
      ← Measure.infinitePi_map_restrict' (fun i ↦ μ.map fun x ↦ x i),
      ← Finset.restrict_eq_domRestrict] at h
  rw [klDiv_eq_iSup_klDiv_map_restrict μ, klDiv_eq_iSup_klDiv_map_restrict μ, tsum_eq_iSup_sum,
    ENNReal.iSup_add_iSup_of_monotone (fun s t hst ↦ Finset.sum_le_sum_of_subset hst)
      (monotone_klDiv_map_restrict μ ρ)]
  simp_rw [h]

/-- **Relative entropy between two products.** For probability measures `μ i` and `ν i`, `i` in any
index type, the relative entropy of the product of the `μ i` with respect to the product of the
`ν i` is the sum of the relative entropies of the factors, infinite values included. -/
theorem klDiv_infinitePi (μ ν : ∀ i, Measure (𝓧 i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.infinitePi μ) (Measure.infinitePi ν) = ∑' i, klDiv (μ i) (ν i) := by
  simp [klDiv_infinitePi_eq_tsum_klDiv_map_eval_add (Measure.infinitePi μ) ν,
    Measure.infinitePi_map_eval]

end Product

end InformationTheory
