/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.UniformOn
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.Distributions.Uniform.Finite
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.UniformSampling

/-!
# Samples on the graph of a random function

Let `Q` be a probability measure on `𝓧` and `D : 𝓧 → S × K` a measurable map with values in a
product of two finite types, whose law under `Q` is uniform. For a function `f : S → K`, let
`Q.condGraph D f` be the law `Q` conditioned on the event that `D` is on the graph of `f`. This file
compares the samples of `Q.condGraph D f`, indexed by a finite type `ι`, with those of `Q`, for a
random function `f` whose values at any distinct points `s i`, `i ∈ ι`, are independent and uniform
on `K`. With `ι = Fin t`, this is a `t`-wise independent family of functions, with uniform values.
An example is the uniform law on a finite set `F` of functions for which the restriction to any `t`
distinct points is a bijection from `F` to the functions on these points
(`Set.BijOn.map_uniformOn`).

* The mixture over `f` of the laws of the samples of `Q.condGraph D f` is close to the law of a
  sample of `Q`: the supremum over the events of the difference between the probabilities is at most
  `(card ι).choose 2 / card S`, the bound for the probability that two of the first coordinates of
  `card ι` uniform points are equal.
* The points `D (x i)` of a sample of `Q` are all on the graph of one of the functions of a set `F`
  with probability at most `card F / card K ^ card ι`, whereas for a sample of `Q.condGraph D f`,
  `f ∈ F`, they are almost surely.

## Main definitions

* `MeasureTheory.Measure.condGraph`: the measure `Q` conditioned on the event that `D` is on the
  graph of `f`.

## Main statements

`Q` is a probability measure, `S` and `K` are finite, and the law of `D : 𝓧 → S × K` under `Q` is
uniform. In the last four statements, the values at any distinct points indexed by `ι` of a random
function of law `μ` are independent and uniform. In the last three, `μ` is a probability measure.

* `MeasureTheory.MeasurePreserving.measure_pi_exists_forall_mem_graphOn_le`: the points of a sample
  of `Q` are on the graph of one function of `F` with probability at most
  `card F / card K ^ card ι`.
* `MeasureTheory.MeasurePreserving.restrict_bind_pi_condGraph`: the mixture over `μ` of the laws of
  the samples of `Q.condGraph D f` agrees with the law of a sample of `Q` on the samples whose
  points have distinct first coordinates.
* `MeasureTheory.MeasurePreserving.tvDist_bind_pi_condGraph_le`: Mathlib's total variation distance
  between these two laws, twice the supremum over events, is at most
  `2 * ((card ι).choose 2 / card S)`.
* `MeasureTheory.MeasurePreserving.integral_abs_measureReal_pi_condGraph_sub_le`: for a set `A` of
  samples, the mean over `μ` of the differences between the probabilities of `A` for a sample of
  `Q.condGraph D f` and for a sample of `Q` is at most `(card ι).choose 2 / card S`, plus a sum that
  is `0` if `A` is independent of the points `D (x i)`.
* `MeasureTheory.MeasurePreserving.exists_mem_sum_abs_measureReal_pi_condGraph_sub_le`: for finitely
  many sets of samples and a set `F` that contains `μ`-almost every function, some `f ∈ F` satisfies
  the sum over these sets of the inequalities of the previous statement, without the mean over `μ`.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/ExplicitEProcesses/BlocksLemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the functions are the polynomials of
degree less than `j` over a finite field, and the samples have size `j`.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal

variable {𝓧 S K ι : Type*} {m𝓧 : MeasurableSpace 𝓧}

namespace MeasureTheory.Measure

/-- The measure `Q` conditioned on the event that the point `D x` of `S × K` is on the graph of the
function `f : S → K`. -/
noncomputable def condGraph (Q : Measure 𝓧) (D : 𝓧 → S × K) (f : S → K) : Measure 𝓧 :=
  Q[|D ⁻¹' Set.univ.graphOn f]

/-- `Q.condGraph D f` is `Q` conditioned on the preimage by `D` of the graph of `f`. -/
lemma condGraph_def (Q : Measure 𝓧) (D : 𝓧 → S × K) (f : S → K) :
    Q.condGraph D f = Q[|D ⁻¹' Set.univ.graphOn f] := (rfl)

/-- For a finite measure `Q`, the law of a sample of `Q.condGraph D f` is the law of a sample of `Q`
conditioned on the event that all the points `D (x i)` are on the graph of `f`. -/
lemma pi_condGraph [Fintype ι] (Q : Measure 𝓧) [IsFiniteMeasure Q] (D : 𝓧 → S × K) (f : S → K) :
    Measure.pi (fun _ : ι ↦ Q.condGraph D f) =
      (Measure.pi fun _ : ι ↦ Q)[|{x | ∀ i, D (x i) ∈ Set.univ.graphOn f}] := by
  simp only [condGraph_def]
  rw [Measure.pi_cond fun _ ↦ measure_ne_top _ _]
  congr 1
  ext x
  simp

/-- For a finite measure `Q` and a measurable map `D` with values in a product `S × K` with `S`
countable, all the points `D (x i)` of a sample of `Q.condGraph D f` are almost surely on the graph
of `f`. -/
lemma ae_pi_condGraph_forall_mem_graphOn [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Fintype ι] {Q : Measure 𝓧} [IsFiniteMeasure Q] {D : 𝓧 → S × K} (hD : Measurable D)
    (f : S → K) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι ↦ Q.condGraph D f), ∀ i, D (x i) ∈ Set.univ.graphOn f := by
  rw [Measure.pi_condGraph]
  refine ae_cond_mem ?_
  simp only [Set.ofPred_forall]
  exact .iInter fun i ↦ (hD.comp (measurable_pi_apply i)) (Set.countable_univ.image _).measurableSet

end MeasureTheory.Measure

/-- If the values at the points `s i` of a random function of law `μ` are independent and uniform on
the finite type `K`, they are equal to given values `t i` with probability
`(1 / card K) ^ card ι`. -/
lemma ProbabilityTheory.measure_forall_apply_eq_of_map_eq_uniformOn [Finite K] [MeasurableSpace K]
    [MeasurableSingletonClass K] [Fintype ι] {μ : Measure (S → K)} {s : ι → S}
    (hμ : μ.map (fun f i ↦ f (s i)) = uniformOn Set.univ) (t : ι → K) :
    μ {f | ∀ i, f (s i) = t i} = (Nat.card K : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
  have hset : {f : S → K | ∀ i, f (s i) = t i} = (fun f i ↦ f (s i)) ⁻¹' {t} := by
    ext f
    simp [funext_iff]
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton t), hμ,
    uniformOn_apply_eq_ncard_div Set.finite_univ, Set.univ_inter, Set.ncard_singleton,
    Set.ncard_univ, Nat.card_fun]
  simp [ENNReal.inv_pow]

namespace MeasureTheory.MeasurePreserving

variable {Q : Measure 𝓧} {D : 𝓧 → S × K}

section Finite

variable [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Finite K] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- If the law of `D` under `Q` is uniform on `S × K`, then its law under `Q.condGraph D f` is the
uniform law on the graph of `f`. -/
lemma map_condGraph (hD : MeasurePreserving D Q (uniformOn Set.univ)) (f : S → K) :
    (Q.condGraph D f).map D = uniformOn (Set.univ.graphOn f) := by
  have hm : MeasurableSet (Set.univ.graphOn f) := (Set.toFinite _).measurableSet
  rw [Measure.condGraph_def, ← cond_map hD.aemeasurable hm, hD.map_eq, uniformOn,
    cond_cond_eq_cond_inter' .univ hm (measure_ne_top _ _), Set.univ_inter, uniformOn]

variable [IsProbabilityMeasure Q]

/-- A uniform point of `S × K` is on the graph of a function `f : S → K` with probability
`1 / card K`. -/
lemma measure_preimage_graphOn (hD : MeasurePreserving D Q (uniformOn Set.univ)) (f : S → K) :
    Q (D ⁻¹' Set.univ.graphOn f) = (Nat.card K : ℝ≥0∞)⁻¹ := by
  have hne : Nonempty S := ⟨(D (nonempty_of_isProbabilityMeasure Q).some).1⟩
  rw [hD.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet,
    uniformOn_apply_eq_ncard_div Set.finite_univ, Set.univ_inter, Set.ncard_graphOn]
  simp only [Set.ncard_univ, Nat.card_prod, Nat.cast_mul]
  simpa using ENNReal.mul_div_mul_left 1 (Nat.card K : ℝ≥0∞) (c := Nat.card S)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne') (by simp)

/-- The measures `Q.condGraph D f` are probability measures, if `Q` is a probability measure under
which the law of `D` is uniform on `S × K`. -/
lemma isProbabilityMeasure_condGraph (hD : MeasurePreserving D Q (uniformOn Set.univ))
    (f : S → K) : IsProbabilityMeasure (Q.condGraph D f) := by
  rw [Measure.condGraph_def]
  exact cond_isProbabilityMeasure (by simp [hD.measure_preimage_graphOn f])

/-- The measures `Q.condGraph D f` have densities at most `card K` with respect to `Q`, if the law
of `D` under `Q` is uniform on `S × K`. -/
lemma condGraph_le (hD : MeasurePreserving D Q (uniformOn Set.univ)) (f : S → K) :
    Q.condGraph D f ≤ (Nat.card K : ℝ≥0) • Q := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.condGraph_def, cond_apply' hA, hD.measure_preimage_graphOn f, inv_inv,
    Measure.coe_nnreal_smul_apply, ENNReal.coe_natCast]
  gcongr
  exact Set.inter_subset_right

variable [Fintype ι]

/-- The points `D (x i)` of a sample of `Q` are all on the graph of a function `f : S → K` with
probability `(1 / card K) ^ card ι`, if the law of `D` under `Q` is uniform on `S × K`. -/
lemma measure_pi_forall_mem_graphOn (hD : MeasurePreserving D Q (uniformOn Set.univ))
    (f : S → K) :
    Measure.pi (fun _ : ι ↦ Q) {x | ∀ i, D (x i) ∈ Set.univ.graphOn f} =
      (Nat.card K : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
  have hset : {x : ι → 𝓧 | ∀ i, D (x i) ∈ Set.univ.graphOn f} =
      Set.univ.pi fun _ ↦ D ⁻¹' Set.univ.graphOn f := by
    ext x
    simp
  rw [hset, Measure.pi_pi, Finset.prod_congr rfl fun _ _ ↦ hD.measure_preimage_graphOn f,
    Finset.prod_const, Finset.card_univ]

/-- **A large sample is seldom on the graph of one of the functions of a set `F`.** The
probability that all the points `D (x i)` of a sample of `Q` are on the graph of one of the
functions of `F` is at most `card F / card K ^ card ι`, if the law of `D` under `Q` is uniform on
`S × K`. -/
theorem measure_pi_exists_forall_mem_graphOn_le
    (hD : MeasurePreserving D Q (uniformOn Set.univ)) (F : Set (S → K)) :
    Measure.pi (fun _ : ι ↦ Q) {x | ∃ f ∈ F, ∀ i, D (x i) ∈ Set.univ.graphOn f} ≤
      F.ncard * (Nat.card K : ℝ≥0∞)⁻¹ ^ Fintype.card ι := by
  have hF := F.toFinite
  have hset : {x : ι → 𝓧 | ∃ f ∈ F, ∀ i, D (x i) ∈ Set.univ.graphOn f} =
      ⋃ f ∈ hF.toFinset, {x | ∀ i, D (x i) ∈ Set.univ.graphOn f} := by
    ext x
    simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun f _ ↦ hD.measure_pi_forall_mem_graphOn f, Finset.sum_const,
    nsmul_eq_mul, Set.ncard_eq_toFinset_card F hF]

/-- The first coordinates of the points `D (x i)` of a sample of `Q` are not distinct with
probability at most `(card ι).choose 2 / card S`, if the law of `D` under `Q` is uniform on
`S × K`. -/
lemma measureReal_pi_not_injective_fst_le (hD : MeasurePreserving D Q (uniformOn Set.univ)) :
    (Measure.pi fun _ : ι ↦ Q).real {x | ¬ Injective fun i ↦ (D (x i)).1} ≤
      (Fintype.card ι).choose 2 / Nat.card S := by
  have := Fintype.ofFinite S
  have hK : Nonempty K := ⟨(D (nonempty_of_isProbabilityMeasure Q).some).2⟩
  have hfst : MeasurePreserving Prod.fst (uniformOn (Set.univ : Set (S × K)))
      (uniformOn Set.univ) := by
    refine ⟨measurable_fst, ?_⟩
    rw [← Set.univ_prod_univ, uniformOn_prod, Measure.map_fst_prod, measure_univ, one_smul]
  have h := measurePreserving_pi (fun _ : ι ↦ Q) (fun _ : ι ↦ uniformOn (Set.univ : Set S))
    fun _ ↦ hfst.comp hD
  rw [← uniformOn_pi, Set.pi_univ] at h
  have hm : MeasurableSet {s : ι → S | ¬ Injective s} := (Set.toFinite _).measurableSet
  have h2 := h.measureReal_preimage hm.nullMeasurableSet
  rw [Set.preimage_ofPred_eq] at h2
  rw [Nat.card_eq_fintype_card]
  exact h2.trans_le TauCeti.Probability.uniformOn_real_not_injective_le

/-! ### Mixtures over a random function -/

omit [IsProbabilityMeasure Q] [Fintype ι] in
/-- The set of the samples `x` for which the first coordinates of the points `D (x i)` are distinct
is measurable, if the law of `D` under `Q` is uniform on `S × K`. -/
private lemma measurableSet_injective_fst [Finite ι]
    (hD : MeasurePreserving D Q (uniformOn Set.univ)) :
    MeasurableSet {x : ι → 𝓧 | Injective fun i ↦ (D (x i)).1} := by
  have hDm := hD.measurable
  have hY : Measurable fun (x : ι → 𝓧) i ↦ D (x i) := by fun_prop
  exact hY (Set.toFinite {y : ι → S × K | Injective fun i ↦ (y i).1}).measurableSet

variable {μ : Measure (S → K)}

/-- The mixture over a probability measure on the functions `S → K` of the laws of the samples of
`Q.condGraph D f` is a probability measure, if the law of `D` under the probability measure `Q` is
uniform on `S × K`. -/
lemma isProbabilityMeasure_bind_pi_condGraph [IsProbabilityMeasure μ]
    (hD : MeasurePreserving D Q (uniformOn Set.univ)) :
    IsProbabilityMeasure (μ.bind fun f ↦ Measure.pi fun _ : ι ↦ Q.condGraph D f) := by
  have hprob (f : S → K) := hD.isProbabilityMeasure_condGraph f
  exact isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (ae_of_all _ inferInstance)

/-- **The mixture agrees with the uniform law on the tuples with distinct first coordinates.** Let
the law of `D` under `Q` be uniform on `S × K`, and let `μ` be a measure on the functions `S → K`
for which the values at any distinct points `s i` are independent and uniform. The mixture over `μ`
of the laws of the samples of `Q.condGraph D f` and the law of a sample of `Q` have the same
restriction to the set of the samples `x` for which the first coordinates of the points `D (x i)`
are distinct. -/
theorem restrict_bind_pi_condGraph (hD : MeasurePreserving D Q (uniformOn Set.univ))
    (hμ : ∀ s : ι → S, Injective s → μ.map (fun f i ↦ f (s i)) = uniformOn Set.univ) :
    (μ.bind fun f ↦ Measure.pi fun _ : ι ↦ Q.condGraph D f).restrict
        {x | Injective fun i ↦ (D (x i)).1} =
      (Measure.pi fun _ : ι ↦ Q).restrict {x | Injective fun i ↦ (D (x i)).1} := by
  set P := Measure.pi fun _ : ι ↦ Q
  set q : ℝ≥0∞ := (Nat.card K : ℝ≥0∞)⁻¹ ^ Fintype.card ι with hq
  have hK : Nonempty K := ⟨(D (nonempty_of_isProbabilityMeasure Q).some).2⟩
  have hq0 : q ≠ 0 := by simp [q]
  have hqt : q ≠ ∞ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  have hDm := hD.measurable
  have hY : Measurable fun (x : ι → 𝓧) i ↦ D (x i) := by fun_prop
  ext A hA
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  set B := A ∩ {x : ι → 𝓧 | Injective fun i ↦ (D (x i)).1}
  have hB : MeasurableSet B := hA.inter hD.measurableSet_injective_fst
  -- the pairs of a function and of a tuple of `B` with its points on the graph
  set E : Set ((S → K) × (ι → 𝓧)) :=
    Prod.snd ⁻¹' B ∩ {p | ∀ i, D (p.2 i) ∈ Set.univ.graphOn p.1}
  have hE : MeasurableSet E :=
    (measurable_snd hB).inter <| (measurable_fst.prodMk (hY.comp measurable_snd)) (Set.toFinite
      {p : (S → K) × (ι → S × K) | ∀ i, p.2 i ∈ Set.univ.graphOn p.1}).measurableSet
  -- its measure under `μ.prod P`, computed in the two orders
  have h1 : (μ.prod P) E = q * (μ.bind fun f ↦ Measure.pi fun _ : ι ↦ Q.condGraph D f) B := by
    rw [Measure.prod_apply hE, Measure.bind_apply hB (measurable_of_countable _).aemeasurable,
      ← lintegral_const_mul _ (measurable_of_countable _)]
    refine lintegral_congr fun f ↦ ?_
    rw [Measure.pi_condGraph, cond_apply' hB, hD.measure_pi_forall_mem_graphOn f, ← mul_assoc,
      ENNReal.mul_inv_cancel hq0 hqt, one_mul, Set.inter_comm]
    refine congr_arg _ (Set.ext fun x ↦ ?_)
    simp [E]
  have h2 : (μ.prod P) E = q * P B := by
    rw [Measure.prod_apply_symm hE, ← lintegral_indicator_const hB]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, hq,
        ← measure_forall_apply_eq_of_map_eq_uniformOn (hμ _ hx.2) fun i ↦ (D (x i)).2]
      congr 1
      ext f
      simp [E, hx]
    · have hE0 : (fun f : S → K ↦ (f, x)) ⁻¹' E = ∅ := by
        ext f
        simp [E, hx]
      rw [Set.indicator_of_notMem hx, hE0, measure_empty]
  exact (ENNReal.mul_right_inj hq0 hqt).1 (h1.symm.trans h2)

variable [IsProbabilityMeasure μ]

/-- **A small sample hardly shows that its points are on the graph of a random function.** Let the
law of `D` under `Q` be uniform on `S × K`, and let `μ` be a probability measure on the functions
`S → K` for which the values at any distinct points `s i` are independent and uniform. The total
variation distance `tvDist` between the mixture over `μ` of the laws of the samples of
`Q.condGraph D f` and the law of a sample of `Q` is at most `2 * ((card ι).choose 2 / card S)`. The
factor `2` comes from the normalization of `tvDist`, twice the supremum over the events for
probability measures. -/
theorem tvDist_bind_pi_condGraph_le (hD : MeasurePreserving D Q (uniformOn Set.univ))
    (hμ : ∀ s : ι → S, Injective s → μ.map (fun f i ↦ f (s i)) = uniformOn Set.univ) :
    tvDist (μ.bind fun f ↦ Measure.pi fun _ : ι ↦ Q.condGraph D f) (Measure.pi fun _ : ι ↦ Q) ≤
      2 * ((Fintype.card ι).choose 2 / Nat.card S) := by
  set P := Measure.pi fun _ : ι ↦ Q
  set R := μ.bind fun f ↦ Measure.pi fun _ : ι ↦ Q.condGraph D f
  set I := {x : ι → 𝓧 | Injective fun i ↦ (D (x i)).1}
  have hRprob : IsProbabilityMeasure R := hD.isProbabilityMeasure_bind_pi_condGraph
  have hI : MeasurableSet I := hD.measurableSet_injective_fst
  have hrestr : R.restrict I = P.restrict I := hD.restrict_bind_pi_condGraph hμ
  have hcompl : R.real Iᶜ = P.real Iᶜ := by
    rw [probReal_compl_eq_one_sub hI, probReal_compl_eq_one_sub hI,
      ← measureReal_restrict_apply_self, hrestr, measureReal_restrict_apply_self]
  have hle : P.real Iᶜ ≤ (Fintype.card ι).choose 2 / Nat.card S := by
    rw [Set.compl_ofPred]
    exact hD.measureReal_pi_not_injective_fst_le
  rw [← tvDist_restrict_add_compl hI, hrestr, tvDist_self, zero_add]
  refine tvDist_le_add.trans ?_
  rw [measureReal_restrict_apply_univ, measureReal_restrict_apply_univ, hcompl]
  linarith

end Finite

section Fintype

variable [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
  [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure Q]
  {μ : Measure (S → K)} [IsProbabilityMeasure μ]

/-- **In the mean over a random function, a small sample hardly shows that its points are on the
graph.** Let the law of `D` under `Q` be uniform on `S × K`, and let `μ` be a probability measure on
the functions `S → K` for which the values at any distinct points `s i` are independent and uniform.
For a set `A` of samples, the mean over `μ` of the absolute difference between the probabilities of
`A` for a sample of `Q.condGraph D f` and for a sample of `Q` is at most
`(card ι).choose 2 / card S`, plus the sum over the values `y` of the family of the points `D (x i)`
of the absolute differences between the probability of the intersection of `A` and of the event that
the family is `y`, and the product of their probabilities. -/
theorem integral_abs_measureReal_pi_condGraph_sub_le
    (hD : MeasurePreserving D Q (uniformOn Set.univ))
    (hμ : ∀ s : ι → S, Injective s → μ.map (fun f i ↦ f (s i)) = uniformOn Set.univ)
    (A : Set (ι → 𝓧)) :
    ∫ f, |(Measure.pi fun _ : ι ↦ Q.condGraph D f).real A - (Measure.pi fun _ : ι ↦ Q).real A| ∂μ ≤
      ∑ y : ι → S × K, |(Measure.pi fun _ : ι ↦ Q).real (A ∩ (fun x i ↦ D (x i)) ⁻¹' {y}) -
        (Measure.pi fun _ : ι ↦ Q).real A *
          (Measure.pi fun _ : ι ↦ Q).real ((fun x i ↦ D (x i)) ⁻¹' {y})| +
        (Fintype.card ι).choose 2 / Nat.card S := by
  set P := Measure.pi fun _ : ι ↦ Q
  set Y : (ι → 𝓧) → ι → S × K := fun x i ↦ D (x i)
  set R := μ.bind fun f ↦ Measure.pi fun _ : ι ↦ Q.condGraph D f with hR
  have hDm := hD.measurable
  have hY : Measurable Y := by fun_prop
  have hprob (f : S → K) := hD.isProbabilityMeasure_condGraph f
  have hRprob : IsProbabilityMeasure R := hD.isProbabilityMeasure_bind_pi_condGraph
  -- the difference between the probability of `A` given the value of `Y` and that of `A`
  set h : (ι → S × K) → ℝ := fun y ↦ |P[|Y ⁻¹' {y}].real A - P.real A|
  have hh01 (x : ι → 𝓧) : h (Y x) ∈ Set.Icc 0 1 :=
    ⟨abs_nonneg _, abs_sub_le_of_nonneg_of_le measureReal_nonneg measureReal_le_one
      measureReal_nonneg measureReal_le_one⟩
  have hhY : Measurable fun x ↦ h (Y x) := (measurable_of_countable h).comp hY
  have h1 (f : S → K) : |(Measure.pi fun _ : ι ↦ Q.condGraph D f).real A - P.real A| ≤
      ∑ y, h y * (Measure.pi fun _ : ι ↦ Q.condGraph D f).real (Y ⁻¹' {y}) := by
    simp only [mul_comm (h _)]
    rw [Measure.pi_condGraph]
    refine abs_measureReal_cond_preimage_sub_le hY (B := {y | ∀ i, y i ∈ Set.univ.graphOn f})
      ?_ A _
    rw [Set.preimage_ofPred_eq, hD.measure_pi_forall_mem_graphOn f]
    simp
  calc ∫ f, |(Measure.pi fun _ : ι ↦ Q.condGraph D f).real A - P.real A| ∂μ
      ≤ ∫ f, ∑ y, h y * (Measure.pi fun _ : ι ↦ Q.condGraph D f).real (Y ⁻¹' {y}) ∂μ :=
        integral_mono .of_finite .of_finite h1
    _ = ∫ x, h (Y x) ∂R := by
        rw [LMLExplore.integral_comp_eq_sum R hY, integral_finsetSum _ fun y _ ↦ .of_finite]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [integral_const_mul, hR, Measure.bind_apply_real
          (measurable_of_countable _).aemeasurable (hY (measurableSet_singleton y))
          (ae_of_all _ fun f ↦ measure_ne_top _ _)]
    _ ≤ ∫ x, h (Y x) ∂P + (Fintype.card ι).choose 2 / Nat.card S := by
        have h2 := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc (μ := R) (ν := P) (by simp)
          hhY.aestronglyMeasurable hhY.aestronglyMeasurable (ae_of_all _ hh01) (ae_of_all _ hh01)
        have h3 := hD.tvDist_bind_pi_condGraph_le hμ
        linarith [le_abs_self (∫ x, h (Y x) ∂R - ∫ x, h (Y x) ∂P)]
    _ = _ := by
        rw [LMLExplore.integral_comp_eq_sum P hY]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_comm]
        exact measureReal_mul_abs_cond_sub (hY (measurableSet_singleton y)) (measure_ne_top _ _) A _

/-- **Some function hides that the points of a small sample are on its graph.** Let the law of `D`
under `Q` be uniform on `S × K`, let `μ` be a probability measure on the functions `S → K` for which
the values at any distinct points `s i` are independent and uniform, and let `F` be a set that
contains `μ`-almost every function. Let `A a`, `a ∈ α`, be finitely many sets of samples. For some
`f ∈ F`, the sum over `a` of the absolute differences between the probabilities of `A a` for a
sample of `Q.condGraph D f` and for a sample of `Q` is at most the sum over `a` of the error
`(card ι).choose 2 / card S` and of the absolute differences, summed over the values `y` of the
family of the points `D (x i)`, between the probability of the intersection of `A a` and of the
event that the family is `y`, and the product of their probabilities. -/
theorem exists_mem_sum_abs_measureReal_pi_condGraph_sub_le
    (hD : MeasurePreserving D Q (uniformOn Set.univ))
    (hμ : ∀ s : ι → S, Injective s → μ.map (fun f i ↦ f (s i)) = uniformOn Set.univ)
    {F : Set (S → K)} (hF : ∀ᵐ f ∂μ, f ∈ F) {α : Type*} [Fintype α] (A : α → Set (ι → 𝓧)) :
    ∃ f ∈ F, ∑ a, |(Measure.pi fun _ : ι ↦ Q.condGraph D f).real (A a) -
        (Measure.pi fun _ : ι ↦ Q).real (A a)| ≤
      ∑ a, (∑ y : ι → S × K, |(Measure.pi fun _ : ι ↦ Q).real (A a ∩ (fun x i ↦ D (x i)) ⁻¹' {y}) -
        (Measure.pi fun _ : ι ↦ Q).real (A a) *
          (Measure.pi fun _ : ι ↦ Q).real ((fun x i ↦ D (x i)) ⁻¹' {y})| +
        (Fintype.card ι).choose 2 / Nat.card S) := by
  obtain ⟨f, hf, h⟩ := exists_notMem_null_le_integral .of_finite (ae_iff.1 hF)
    (f := fun f ↦ ∑ a, |(Measure.pi fun _ : ι ↦ Q.condGraph D f).real (A a) -
      (Measure.pi fun _ : ι ↦ Q).real (A a)|)
  refine ⟨f, not_not.1 hf, h.trans ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ .of_finite]
  exact Finset.sum_le_sum fun a _ ↦ hD.integral_abs_measureReal_pi_condGraph_sub_le hμ (A a)

end Fintype

end MeasureTheory.MeasurePreserving
