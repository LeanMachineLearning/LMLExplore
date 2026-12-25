/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Probability.ProductMeasure
import LMLExplore.MeasureTheory.Measure.Decomposition.RadonNikodym
import LMLExplore.MeasureTheory.Measure.SetwiseConvergence
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import LMLExplore.Probability.Moments.Covariance
import LMLExplore.Probability.Moments.Variance
import LMLExplore.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Products of probability measures with one factor replaced: density and setwise convergence

Let `μ i`, for `i` in any type `ι`, be probability measures, and let `Function.update μ j ν` be the
family in which the law `μ j` is replaced by another probability measure `ν`. By
`MeasureTheory.Measure.infinitePi_update`, its product `infinitePi (Function.update μ j ν)` is the
law of a point drawn from `infinitePi μ` whose coordinate `j` is drawn again from `ν`. This file
gives its density and two limits, for the setwise convergence (the convergence of the probability of
every measurable set, as in `LMLExplore/MeasureTheory/Measure/SetwiseConvergence.lean`).

* If the factor `j` is fixed and its law converges setwise, along any filter, then so does the
  product.
* If the factor `j` is replaced by a law `ν j ≤ C • μ j`, with one finite constant `C`, then the
  product converges setwise to `infinitePi μ` as `j` leaves every finite set, that is along the
  cofinite filter; for `ι = ℕ` this is the filter `atTop` (`Nat.cofinite_eq_atTop`). The laws `ν j`
  need not be close to the `μ j`: it is the influence of the coordinate `j` on a given event that
  vanishes.

The relative entropy between two products that differ by one factor is computed in
`LMLExplore/InformationTheory/KullbackLeibler/Pi.lean`.

## Main statements

* `MeasureTheory.Measure.infinitePi_update_withDensity`: if the factor `μ j` is replaced by a law of
  density `f` with respect to `μ j`, the product has density `x ↦ f (x j)` with respect to
  `infinitePi μ`.
* `MeasureTheory.tendsto_measure_infinitePi_update_of_tendsto_measure`: setwise convergence of one
  factor gives setwise convergence of the product.
* `MeasureTheory.tendsto_measure_infinitePi_update_cofinite`: the product of the `μ i` with the
  factor `j` replaced by `ν j` converges setwise to the product of the `μ i` along the cofinite
  filter, if `ν j ≤ C • μ j` for all but finitely many `j`.

## Implementation notes

The statements are adapted from
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Update.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the convergence of the factor is along a
countably generated filter, and the bound `ν j ≤ C • μ j` is assumed for every `j`.

For the second limit, the densities `x ↦ f j (x j)` of the products are bounded and independent
under `infinitePi μ`, hence asymptotically uncorrelated with the indicator of every event
(`ProbabilityTheory.tendsto_covariance_cofinite_zero_of_pairwise`, from Bessel's inequality).
-/

public section

open Filter ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Density of a product with one factor replaced.** If the factor `μ j` of a product of
probability measures is replaced by the probability measure of density `f` with respect to `μ j`,
then the new product has density `x ↦ f (x j)` with respect to the product of the `μ i`. -/
theorem Measure.infinitePi_update_withDensity (j : ι) {f : X j → ℝ≥0∞} (hf : AEMeasurable f (μ j))
    [IsProbabilityMeasure ((μ j).withDensity f)] :
    infinitePi (Function.update μ j ((μ j).withDensity f)) =
      (infinitePi μ).withDensity fun x ↦ f (x j) := by
  have hmk := withDensity_congr_ae hf.ae_eq_mk
  have : IsProbabilityMeasure ((μ j).withDensity (hf.mk f)) := by rwa [← hmk]
  -- the density of the pair `(x, y)` is that of the point `x` with the coordinate `j` set to `y`
  have h : (fun p : ((i : ι) → X i) × X j ↦ hf.mk f p.2) =
      (hf.mk f ∘ Function.eval j) ∘ fun p ↦ Function.update p.1 j p.2 := by
    ext p
    simp
  calc infinitePi (Function.update μ j ((μ j).withDensity f))
  _ = (((infinitePi μ).prod (μ j)).withDensity fun p ↦ hf.mk f p.2).map
        fun p ↦ Function.update p.1 j p.2 := by
    rw [hmk, infinitePi_update, prod_withDensity_right hf.measurable_mk]
  _ = (infinitePi μ).withDensity (hf.mk f ∘ Function.eval j) := by
    rw [h, map_withDensity_comp measurable_update'
      (hf.measurable_mk.comp (measurable_pi_apply j)), ← infinitePi_update, Function.update_eq_self]
  _ = (infinitePi μ).withDensity fun x ↦ f (x j) :=
    withDensity_congr_ae ((measurePreserving_eval_infinitePi μ
      j).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk).symm

/-- **Setwise convergence of one factor gives setwise convergence of the product.** If probability
measures `νs k` converge setwise to `ν` along any filter, the products of the probability measures
`μ i` with the factor `j` replaced by `νs k` converge setwise to the product with the factor `j`
replaced by `ν`. -/
theorem tendsto_measure_infinitePi_update_of_tendsto_measure {κ : Type*} {l : Filter κ} (j : ι)
    {νs : κ → Measure (X j)} {ν : Measure (X j)} [∀ k, IsProbabilityMeasure (νs k)]
    (hν : ∀ s, MeasurableSet s → Tendsto (fun k ↦ νs k s) l (𝓝 (ν s)))
    {s : Set ((i : ι) → X i)} (hs : MeasurableSet s) :
    Tendsto (fun k ↦ Measure.infinitePi (Function.update μ j (νs k)) s) l
      (𝓝 (Measure.infinitePi (Function.update μ j ν) s)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have : IsProbabilityMeasure ν := ⟨tendsto_nhds_unique (hν _ .univ) (by simp)⟩
  have hs' := measurable_update' (a := j) hs
  simp_rw [Measure.infinitePi_update, Measure.map_apply measurable_update' hs,
    Measure.prod_apply_symm hs']
  exact tendsto_lintegral_of_tendsto_measure hν (measurable_measure_prodMk_right hs')
    ENNReal.one_ne_top (.of_forall fun k ↦ .of_forall fun x ↦ prob_le_one)

/-- For `ν ≪ μ j`, the probability of an event under the product with the factor `j` replaced by
`ν`, as a real integral of the density. -/
private lemma setIntegral_toReal_rnDeriv_infinitePi {j : ι} {ν : Measure (X j)}
    [IsProbabilityMeasure ν] (hν : ν ≪ μ j) {s : Set ((i : ι) → X i)} (hs : MeasurableSet s) :
    ∫ x in s, (ν.rnDeriv (μ j) (x j)).toReal ∂Measure.infinitePi μ =
      (Measure.infinitePi (Function.update μ j ν)).real s := by
  have hdens := Measure.withDensity_rnDeriv_eq ν (μ j) hν
  have : IsProbabilityMeasure ((μ j).withDensity (ν.rnDeriv (μ j))) := by rwa [hdens]
  have h := Measure.infinitePi_update_withDensity μ j
    (Measure.measurable_rnDeriv ν (μ j)).aemeasurable
  rw [hdens] at h
  rw [h, measureReal_def, withDensity_apply _ hs]
  exact integral_toReal ((Measure.measurable_rnDeriv _ _).comp (measurable_pi_apply j)).aemeasurable
    (ae_restrict_of_ae ((measurePreserving_eval_infinitePi μ j).quasiMeasurePreserving.ae
      (Measure.rnDeriv_lt_top ν (μ j))))

/-- `tendsto_measure_infinitePi_update_cofinite` when every `ν i` is at most `C • μ i`. -/
private lemma tendsto_measure_infinitePi_update_cofinite_of_forall_le {ν : (i : ι) → Measure (X i)}
    [∀ i, IsProbabilityMeasure (ν i)] {C : ℝ≥0∞} (hC : C ≠ ∞) (hν : ∀ i, ν i ≤ C • μ i)
    {s : Set ((i : ι) → X i)} (hs : MeasurableSet s) :
    Tendsto (fun i ↦ Measure.infinitePi (Function.update μ i (ν i)) s) cofinite
      (𝓝 (Measure.infinitePi μ s)) := by
  set P := Measure.infinitePi μ
  have hac (i : ι) : ν i ≪ μ i :=
    (Measure.absolutelyContinuous_of_le (hν i)).trans Measure.smul_absolutelyContinuous
  -- the densities of the products with respect to `P` are bounded and independent
  let f (i : ι) (x : X i) : ℝ := ((ν i).rnDeriv (μ i) x).toReal
  have hf (i : ι) : Measurable (f i) := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  let g (i : ι) (x : (i : ι) → X i) : ℝ := f i (x i)
  have hg (i : ι) : Measurable (g i) := (hf i).comp (measurable_pi_apply i)
  have hgC (i : ι) : ∀ᵐ x ∂P, |g i x| ≤ C.toReal := by
    have h : ∀ᵐ x ∂μ i, (ν i).rnDeriv (μ i) x ≤ C :=
      Measure.rnDeriv_le_of_le_withDensity (f := fun _ ↦ C) (by simpa using hν i)
    filter_upwards [(measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae h] with x hx
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hC hx
  have hgL2 (i : ι) : MemLp (g i) 2 P := .of_bound (hg i).aestronglyMeasurable _ (hgC i)
  have hcov : Pairwise fun i j ↦ cov[g i, g j; P] = 0 := fun i j hij ↦
    ((iIndepFun_infinitePi (P := μ) hf).indepFun hij).covariance_eq_zero (hgL2 i) (hgL2 j)
  have h0 := (tendsto_covariance_cofinite_zero_of_pairwise hgL2 hcov
    (.of_forall fun i ↦ variance_le_sq_of_abs_le (hg i).aemeasurable (hgC i))
    (memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℝ) (.inr (measure_ne_top P s)))).add_const
      (P.real s)
  -- the covariance of the indicator of `s` with `g i` is the difference of the two probabilities
  rw [← ENNReal.tendsto_toReal_iff (fun i ↦ measure_ne_top _ _) (measure_ne_top P s)]
  rw [zero_add] at h0
  refine h0.congr fun i ↦ ?_
  have hmean := setIntegral_toReal_rnDeriv_infinitePi μ (hac i) .univ
  rw [setIntegral_univ, probReal_univ] at hmean
  have h := covariance_indicator_one_left hs ((hgL2 i).integrable one_le_two)
  rw [hmean, setIntegral_toReal_rnDeriv_infinitePi μ (hac i) hs, mul_one] at h
  exact (congrArg (· + P.real s) h).trans (sub_add_cancel _ _)

/-- **Replacing one factor far away is asymptotically harmless.** Let `μ i` and `ν i` be probability
measures with `ν i ≤ C • μ i` for all but finitely many `i`, with one finite constant `C`. The
product of the `μ i` with the factor `i` replaced by `ν i` converges setwise to the product of the
`μ i`, along the cofinite filter. -/
theorem tendsto_measure_infinitePi_update_cofinite {ν : (i : ι) → Measure (X i)}
    [∀ i, IsProbabilityMeasure (ν i)] {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hν : ∀ᶠ i in cofinite, ν i ≤ C • μ i) {s : Set ((i : ι) → X i)} (hs : MeasurableSet s) :
    Tendsto (fun i ↦ Measure.infinitePi (Function.update μ i (ν i)) s) cofinite
      (𝓝 (Measure.infinitePi μ s)) := by
  classical
  -- replace the finitely many `ν i` that are not dominated by `μ i`
  let ν' (i : ι) : Measure (X i) := if ν i ≤ C • μ i then ν i else μ i
  have hprob (i : ι) : IsProbabilityMeasure (ν' i) := by
    simp only [ν']
    split_ifs <;> infer_instance
  have hν' (i : ι) : ν' i ≤ max C 1 • μ i := by
    simp only [ν']
    split_ifs with h
    · exact h.trans (by gcongr; exact le_max_left C 1)
    · calc μ i = (1 : ℝ≥0∞) • μ i := (one_smul _ _).symm
      _ ≤ max C 1 • μ i := by gcongr; exact le_max_right C 1
  refine (tendsto_measure_infinitePi_update_cofinite_of_forall_le μ (by simp [hC]) hν' hs).congr'
    (hν.mono fun i hi ↦ ?_)
  simp only [ν', hi, ite_true]

end MeasureTheory
