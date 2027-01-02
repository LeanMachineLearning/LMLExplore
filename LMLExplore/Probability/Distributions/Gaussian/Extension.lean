/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.ProductMeasure.NeverOrthogonal
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.MeasureTheory.Measure.Haar.Disintegration
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.NullSets

/-!
# Random vectors continued by independent standard Gaussian variables

Let `ν` be a law on `ℝ ^ n`. Its Gaussian extension `ν.gaussianExtension` is the law of the
sequence of real numbers whose first `n` terms have the law `ν`, and whose next terms are
independent standard Gaussian variables, independent of the first `n` terms. The laws on `ℝ ^ n`,
for all `n`, thus become laws on one space. The Gaussian extension of the standard Gaussian law is
the law of a sequence of independent standard Gaussian variables, whatever `n`.

Two independent sequences whose laws are Gaussian extensions are almost surely never orthogonal
(`ProbabilityTheory.NeverOrthogonal`: the inner product of the first `m` terms is not zero, for
every `m ≠ 0`) as soon as this holds for the first `n` terms, continued by zeros. It holds for the
first `n` terms when they are the images of two independent standard Gaussian vectors by one linear
map, unless the first coordinate is zero on the range of this map.

## Main definitions

* `MeasureTheory.Measure.gaussianExtension ν`: the law of a vector of law `ν` continued by
  independent standard Gaussian variables.

## Main statements

* `MeasureTheory.Measure.gaussianExtension_stdGaussian`: the Gaussian extension of the standard
  Gaussian law.
* `MeasureTheory.Measure.measurePreserving_initSeg_gaussianExtension`: the law of the first `n`
  terms.
* `MeasureTheory.Measure.ae_gaussianExtension_iff`: the measurable properties that hold almost
  surely under the Gaussian extension.
* `MeasureTheory.Measure.MutuallySingular.gaussianExtension`: the Gaussian extensions of two
  mutually singular measures are mutually singular.
* `ProbabilityTheory.ae_ae_neverOrthogonal_gaussianExtension`: for an s-finite measure `ν`,
  two independent sequences whose laws are the Gaussian extensions of `ν` and `ν'` are almost surely
  never orthogonal, if two independent vectors of laws `ν` and `ν'`, continued by zeros, are almost
  surely never orthogonal.
* `ProbabilityTheory.ae_ae_neverOrthogonal_padSeq_stdGaussian`: the images of two independent
  standard Gaussian vectors by a linear map with values in `ℝ ^ n`, continued by zeros, are almost
  surely never orthogonal, if the first coordinate is not zero on the range of the map.
* `ProbabilityTheory.ae_forall_neverOrthogonal_padSeq_pi_stdGaussian`: for `n ≠ 0`, finitely many
  independent standard Gaussian vectors of `ℝ ^ n`, continued by zeros, are almost surely never
  orthogonal to each other and to themselves.

## Implementation notes

Adapted from `EValuesResearch/Results/Atlas/HiddenClasses/Defs.lean` and
`EValuesResearch/Results/Atlas/HiddenClasses/Letters.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace MeasureTheory

/-- A vector of `ℝ ^ n` continued by a sequence is a measurable function of the vector and of the
sequence. -/
lemma measurable_appendSeq_ofLp (n : ℕ) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × (ℕ → ℝ) ↦ appendSeq p.1.ofLp p.2 :=
  (measurable_appendSeq n).comp
    (((WithLp.measurable_ofLp 2 _).comp measurable_fst).prodMk measurable_snd)

namespace Measure

open ProbabilityTheory

variable {n : ℕ} {ν ν' : Measure (EuclideanSpace ℝ (Fin n))}

/-- The **Gaussian extension** of a law `ν` on `ℝ ^ n`: the law of a sequence whose first `n` terms
have the law `ν`, and whose next terms are independent standard Gaussian variables, independent of
the first `n` terms. -/
noncomputable def gaussianExtension (ν : Measure (EuclideanSpace ℝ (Fin n))) : Measure (ℕ → ℝ) :=
  (ν.prod (infinitePi fun _ : ℕ ↦ gaussianReal 0 1)).map fun p ↦ appendSeq p.1.ofLp p.2

/-- The definition of `MeasureTheory.Measure.gaussianExtension`. -/
lemma gaussianExtension_def (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    ν.gaussianExtension =
      (ν.prod (infinitePi fun _ : ℕ ↦ gaussianReal 0 1)).map fun p ↦ appendSeq p.1.ofLp p.2 :=
  (rfl)

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure ν.gaussianExtension :=
  (isProbabilityMeasure_map_iff (measurable_appendSeq_ofLp n).aemeasurable).2 inferInstance

instance [SFinite ν] : SFinite ν.gaussianExtension := by
  rw [gaussianExtension_def]
  infer_instance

/-- The Gaussian extension of the sum of two s-finite measures. -/
lemma gaussianExtension_add (ν ν' : Measure (EuclideanSpace ℝ (Fin n))) [SFinite ν] [SFinite ν'] :
    (ν + ν').gaussianExtension = ν.gaussianExtension + ν'.gaussianExtension := by
  simp only [gaussianExtension_def, add_prod, Measure.map_add _ _ (measurable_appendSeq_ofLp n)]

/-- The Gaussian extension of a multiple of a measure. -/
lemma gaussianExtension_smul (c : ℝ≥0∞) (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    (c • ν).gaussianExtension = c • ν.gaussianExtension := by
  simp only [gaussianExtension_def, prod_smul_left,
    Measure.map_smul _ (measurable_appendSeq_ofLp n).aemeasurable]

/-- The first `n` terms of a sequence whose law is the Gaussian extension of `ν` have the
law `ν`. -/
lemma measurePreserving_initSeg_gaussianExtension (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    MeasurePreserving (fun x ↦ WithLp.toLp 2 (initSeg n x)) ν.gaussianExtension ν := by
  have hm := measurable_appendSeq_ofLp n
  have hi : Measurable fun x : ℕ → ℝ ↦ WithLp.toLp 2 (initSeg n x) := by fun_prop
  refine ⟨hi, ?_⟩
  rw [gaussianExtension_def, map_map hi hm]
  simp only [Function.comp_def, initSeg_appendSeq, WithLp.toLp_ofLp]
  rw [map_fst_prod, measure_univ, one_smul]

/-- A standard Gaussian vector continued by independent standard Gaussian variables is a sequence of
independent standard Gaussian variables. -/
@[simp]
lemma gaussianExtension_stdGaussian (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).gaussianExtension =
      infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := by
  have h : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℝ))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact ((measurePreserving_appendSeq (fun _ ↦ gaussianReal 0 1) n).comp
    (h.symm.prod (.id _))).map_eq

/-- A measurable property holds almost surely under the Gaussian extension of `ν` exactly when, for
`ν`-almost every vector, it holds for this vector continued by almost every sequence of independent
standard Gaussian variables. -/
lemma ae_gaussianExtension_iff {p : (ℕ → ℝ) → Prop} (hp : MeasurableSet {x | p x}) :
    (∀ᵐ x ∂ν.gaussianExtension, p x) ↔
      ∀ᵐ v ∂ν, ∀ᵐ x ∂infinitePi fun _ : ℕ ↦ gaussianReal 0 1, p (appendSeq v.ofLp x) := by
  have hm := measurable_appendSeq_ofLp n
  rw [gaussianExtension_def, ae_map_iff hm.aemeasurable hp]
  exact ae_prod_iff_ae_ae (hp.preimage hm)

/-- The Gaussian extensions of two mutually singular measures are mutually singular. -/
lemma MutuallySingular.gaussianExtension (h : ν ⟂ₘ ν') :
    ν.gaussianExtension ⟂ₘ ν'.gaussianExtension := by
  have hs := h.measurableSet_nullSet
  have hν := measurePreserving_initSeg_gaussianExtension ν
  have hν' := measurePreserving_initSeg_gaussianExtension ν'
  refine ⟨_, hν.measurable hs, ?_, ?_⟩
  · rw [hν.measure_preimage hs.nullMeasurableSet, h.measure_nullSet]
  · rw [← Set.preimage_compl, hν'.measure_preimage hs.compl.nullMeasurableSet,
      h.measure_compl_nullSet]

end Measure

end MeasureTheory

namespace ProbabilityTheory

variable {n : ℕ}

/-- **Gaussian extensions that are never orthogonal.** Let `ν` and `ν'` be measures on `ℝ ^ n`, with
`ν` s-finite. Suppose that for `ν'`-almost every `w` and then `ν`-almost every `v`, the vectors `v`
and `w`, continued by zeros, are never orthogonal. Then, for almost every `y` and then almost every
`x` under the Gaussian extensions of `ν'` and `ν`, the sequences `x` and `y` are never
orthogonal. -/
theorem ae_ae_neverOrthogonal_gaussianExtension {ν ν' : Measure (EuclideanSpace ℝ (Fin n))}
    [SFinite ν]
    (h : ∀ᵐ w ∂ν', ∀ᵐ v ∂ν, NeverOrthogonal (padSeq 0 v.ofLp) (padSeq 0 w.ofLp)) :
    ∀ᵐ y ∂ν'.gaussianExtension, ∀ᵐ x ∂ν.gaussianExtension, NeverOrthogonal x y := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hset : MeasurableSet {y | ∀ᵐ x ∂ν.gaussianExtension, NeverOrthogonal x y} :=
    measurableSet_eq_fun
      (measurable_measure_prodMk_right measurableSet_setOf_neverOrthogonal.compl) measurable_const
  rw [Measure.ae_gaussianExtension_iff hset]
  filter_upwards [h] with w hw
  filter_upwards [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    0).quasiMeasurePreserving.ae (Measure.ae_ne _ 0)] with y hy
  rw [Measure.ae_gaussianExtension_iff (measurableSet_setOf_neverOrthogonal_left _)]
  filter_upwards [hw] with v hv
  filter_upwards [ae_forall_add_sum_range_mul_ne_zero _ hy (v.ofLp ⬝ᵥ w.ofLp)] with x hx
  exact hv.appendSeq hx

/-- Let `T` be a linear map from a finite-dimensional real inner product space `F` to `ℝ ^ n`, such
that the first coordinate of some vector of its range is not zero. For two independent standard
Gaussian vectors of `F`, the images by `T`, continued by zeros, are almost surely never
orthogonal. -/
theorem ae_ae_neverOrthogonal_padSeq_stdGaussian {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (T : F →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hT : ∃ u, padSeq 0 (T u).ofLp 0 ≠ 0) :
    ∀ᵐ w ∂stdGaussian F, ∀ᵐ v ∂stdGaussian F,
      NeverOrthogonal (padSeq 0 (T v).ofLp) (padSeq 0 (T w).ofLp) := by
  obtain ⟨u, hu⟩ := hT
  have hac := TauCeti.Probability.stdGaussian_absolutelyContinuous_volume (E := F)
  have hadd (v w : F) (l : ℕ) :
      padSeq 0 (T (v + w)).ofLp l = padSeq 0 (T v).ofLp l + padSeq 0 (T w).ofLp l := by
    obtain hl | hl := lt_or_ge l n <;> simp [padSeq_of_lt, padSeq_of_le, hl]
  have hsmul (c : ℝ) (v : F) (l : ℕ) : padSeq 0 (T (c • v)).ofLp l = c * padSeq 0 (T v).ofLp l := by
    obtain hl | hl := lt_or_ge l n <;> simp [padSeq_of_lt, padSeq_of_le, hl]
  -- the inner product of the first `m` terms, as a bilinear form on `F`
  let B (m : ℕ) : F →ₗ[ℝ] F →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun w v ↦ ∑ l ∈ Finset.range m, padSeq 0 (T v).ofLp l * padSeq 0 (T w).ofLp l)
    (fun w w' v ↦ by simp only [hadd, mul_add, Finset.sum_add_distrib])
    (fun c w v ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hsmul]; ring)
    (fun w v v' ↦ by simp only [hadd, add_mul, Finset.sum_add_distrib])
    (fun c w v ↦ by simp only [hsmul, mul_assoc, Finset.mul_sum, smul_eq_mul])
  have hB (m : ℕ) (hm : m ≠ 0) : B m ≠ 0 := fun h ↦
    neverOrthogonal_iff.1 (neverOrthogonal_self_iff.2 hu) m hm (by simpa [B] using congr($h u u))
  simp only [neverOrthogonal_iff, ae_all_iff]
  intro m hm
  exact hac.ae_le ((LinearMap.ae_ae_apply_ne (hB m hm) 0 volume volume).mono
    fun w hw ↦ hac.ae_le hw)

/-- For `n ≠ 0`, finitely many independent standard Gaussian vectors of `ℝ ^ n`, continued by zeros,
are almost surely never orthogonal to each other and to themselves. -/
theorem ae_forall_neverOrthogonal_padSeq_pi_stdGaussian {ι : Type*} [Fintype ι] (hn : n ≠ 0) :
    ∀ᵐ b ∂Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin n)),
      ∀ i j, NeverOrthogonal (padSeq 0 (b i).ofLp) (padSeq 0 (b j).ofLp) := by
  let μ (_ : ι) : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian _
  have h := ae_ae_neverOrthogonal_padSeq_stdGaussian (n := n) LinearMap.id
    ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by
      simp [padSeq_of_lt _ _ (Nat.pos_of_ne_zero hn)]⟩
  refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · refine (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (p := fun v ↦ NeverOrthogonal (padSeq 0 v.ofLp) (padSeq 0 v.ofLp)) ?_
    filter_upwards [h] with w hw
    obtain ⟨v, hv⟩ := hw.exists
    exact neverOrthogonal_self_iff.2 hv.symm.apply_zero_ne_zero
  · refine (TauCeti.measurePreserving_eval_pair μ hij).quasiMeasurePreserving.ae
      (p := fun q ↦ NeverOrthogonal (padSeq 0 q.1.ofLp) (padSeq 0 q.2.ofLp)) ?_
    have hm : Measurable fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (padSeq 0 q.1.ofLp, padSeq 0 q.2.ofLp) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_setOf_neverOrthogonal.preimage hm)).2 ?_
    exact h.mono fun w hw ↦ hw.mono fun v hv ↦ hv.symm

end ProbabilityTheory
