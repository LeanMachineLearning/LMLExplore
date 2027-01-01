/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Numeraire.AnytimeOptimality
import LMLExplore.Data.EReal.Inv
import LMLExplore.EValues.BipolarRate.EProcess
import LMLExplore.EValues.BipolarRate.Numeraire.TwoObservations
import LMLExplore.EValues.KLInf.ConvexHull
import LMLExplore.EValues.KLInf.Finite
import LMLExplore.EValues.TestSupermartingale.Rate

/-!
# When a test supermartingale attains the bipolar rate

Let `S` be a set of probability measures on `𝓧` (the null) and `Q` a probability measure (the
alternative). The observations are i.i.d. The expected logarithm of a test supermartingale grows at
most at the rate `klInf Q (convexHull 𝒫)`, for the set `𝒫 = dominatingLaws Q S` of the null laws
that dominate `Q`, and this rate is attained if the null is finite or if `𝓧` has finitely many
measurable sets (`LMLExplore/EValues/TestSupermartingale/Rate.lean`). So, in these two cases, a test
supermartingale attains the bipolar rate, the property
`ProbabilityTheory.HasTestSupermartingaleAtRate Q S`, exactly when `bipolarRate Q S` is the smallest
relative entropy to the convex hull of `𝒫`. This file compares this property with those of
`LMLExplore/EValues/BipolarRate/Numeraire/AnytimeOptimality.lean` [EVR26, e-values atlas]:

* it implies that the prices `anytimePrice Q S T` are bounded over the horizons `T`, when the
  bipolar rate is finite;
* if every null law dominates `Q` and if the bipolar rate is finite, it holds if and only if the
  numeraires are products;
* if moreover the null is compact in total variation, as every closed null on a finite alphabet, and
  `klInf Q S` is finite, it holds if and only if the numeraire of one observation is the likelihood
  ratio of `Q` to a null law.

## Main statements

* `ProbabilityTheory.HasTestSupermartingaleAtRate.bipolarRate_le_klInf_convexHull`: on every
  measurable space and for every null of probability measures, if a test supermartingale attains the
  bipolar rate, then this rate is at most the smallest relative entropy to the convex hull of the
  null laws that dominate `Q`.

If the null is finite or if `𝓧` has finitely many measurable sets:

* `ProbabilityTheory.hasTestSupermartingaleAtRate_iff_bipolarRate_eq_klInf_convexHull`: a test
  supermartingale attains the bipolar rate if and only if the two are equal.
* `ProbabilityTheory.HasTestSupermartingaleAtRate.exists_forall_anytimePrice_le`: if a test
  supermartingale attains a finite bipolar rate, then the prices are bounded.
* `ProbabilityTheory.numeraireEqProd_iff_hasTestSupermartingaleAtRate`: if every null law dominates
  `Q` and the bipolar rate is finite, the numeraires are products if and only if a test
  supermartingale attains the rate.
* `MeasureTheory.IsTVCompact.numeraireEqRnDeriv_iff_hasTestSupermartingaleAtRate`: for a null that
  is compact in total variation and whose laws dominate `Q`, with `klInf Q S` finite, the numeraire
  of one observation is a likelihood ratio to a null law if and only if a test supermartingale
  attains the rate.

On a finite alphabet with measurable singletons:

* `ProbabilityTheory.numeraireEqRnDeriv_iff_hasTestSupermartingaleAtRate_of_finite`: this
  equivalence for a nonempty closed null whose laws dominate `Q`, for instance of laws of full
  support.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/Atlas/SupermartingaleRate.lean` in
`RemyDegenne/evalues_research` at commit `d64e10e`, where the alphabet is finite and `klInf Q S` is
finite. The characterizations by the convex hull and by the products are not stated there.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes, e-values atlas
  and the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written
  and refereed by AI agents.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {S : Set (Measure 𝓧)}

/-- **The bipolar rate is attained by a test supermartingale only if it is at most the relative
entropy to the convex hull**, on every measurable space: for a probability measure `Q` and a null
`S` of probability measures, if some test supermartingale attains the bipolar rate, then this rate
is at most the smallest relative entropy from `Q` to the convex hull of the null laws that dominate
`Q`. -/
theorem HasTestSupermartingaleAtRate.bipolarRate_le_klInf_convexHull [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (h : HasTestSupermartingaleAtRate Q S) :
    bipolarRate Q S ≤ klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) := by
  obtain ⟨M, hM, hlim⟩ := hasTestSupermartingaleAtRate_iff.1 h
  rw [← hlim, lowerRate_eq_liminf]
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [EReal.div_natCast_le_iff (Nat.pos_of_ne_zero hn)]
  exact hM.eintegral_log_le_mul_klInf_convexHull hS hn

/-- **When a test supermartingale attains the bipolar rate** [EVR26, e-values atlas]. For a
probability measure `Q` and a null `S` of probability measures, if `S` is finite or if `𝓧` has
finitely many measurable sets, some test supermartingale attains the bipolar rate if and only if
this rate is the smallest relative entropy from `Q` to the convex hull of the null laws that
dominate `Q`. -/
theorem hasTestSupermartingaleAtRate_iff_bipolarRate_eq_klInf_convexHull [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hfin : S.Finite ∨ {s : Set 𝓧 | MeasurableSet s}.Finite) :
    HasTestSupermartingaleAtRate Q S ↔
      bipolarRate Q S = klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) := by
  obtain ⟨M, hM, -, hlim, -⟩ :=
    exists_isTestSupermartingale_tendsto_log_div_klInf_convexHull (Q := Q) hS hfin
  have hrate : lowerRate M Q = klInf Q (convexHull ℝ≥0∞ (dominatingLaws Q S)) :=
    (lowerRate_eq_liminf M Q).trans hlim.liminf_eq
  exact ⟨fun h ↦ (h.bipolarRate_le_klInf_convexHull hS).antisymm
    (hrate ▸ hM.isEProcess.lowerRate_le_bipolarRate Q hS),
    fun h ↦ hasTestSupermartingaleAtRate_iff.2 ⟨M, hM, hrate.trans h.symm⟩⟩

/-- **If a test supermartingale attains the bipolar rate, the prices are bounded** [EVR26, e-values
atlas]. Let `Q` be a probability measure and `S` a null of probability measures, finite or on a
space with finitely many measurable sets, with a finite bipolar rate. If some test supermartingale
attains this rate, then the prices `anytimePrice Q S T` are at most a real number that does not
depend on the horizon `T`. -/
theorem HasTestSupermartingaleAtRate.exists_forall_anytimePrice_le [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hfin : S.Finite ∨ {s : Set 𝓧 | MeasurableSet s}.Finite) (hd : bipolarRate Q S ≠ ⊤)
    (h : HasTestSupermartingaleAtRate Q S) : ∃ C : ℝ, ∀ T, anytimePrice Q S T ≤ C := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hne : S.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hd (by rw [h, bipolarRate_empty])
  -- some test supermartingale has expected logarithms at least `(t - C) d`
  obtain ⟨M, hM, -, -, C, hC⟩ :=
    exists_isTestSupermartingale_tendsto_log_div_klInf_convexHull (Q := Q) hS hfin
  rw [← (hasTestSupermartingaleAtRate_iff_bipolarRate_eq_klInf_convexHull hS hfin).1 h] at hC
  lift bipolarRate Q S to ℝ using
    ⟨hd, ne_bot_of_le_ne_bot EReal.zero_ne_bot (bipolarRate_nonneg Q hS1)⟩ with d hd'
  refine ⟨C * d, fun T ↦ hM.isEProcess.anytimePrice_le fun t _ ↦ ?_⟩
  rw [hM.isEProcess.numeraireLoss_eq hS
    (maxLogGrowth_ne_top_of_bipolarRate_ne_top hS1 (hd' ▸ EReal.coe_ne_top d) t)]
  have ht : maxLogGrowth Q S t ≤ ((t * d : ℝ) : EReal) := by
    obtain rfl | ht := eq_or_ne t 0
    · simp [maxLogGrowth_zero Q hne]
    · simpa [hd'] using maxLogGrowth_le_mul_bipolarRate Q S ht
  calc _ ≤ ((t * d : ℝ) : EReal) - ((t - C : ℝ) : EReal) * d := EReal.sub_le_sub ht (hC t)
    _ = ((C * d : ℝ) : EReal) := by norm_cast; ring

/-- **Products of numeraires and test supermartingales** [EVR26, e-values atlas]. Let `Q` be a
probability measure and `S` a null of probability measures that all dominate `Q`, finite or on a
space with finitely many measurable sets, with a finite bipolar rate. The numeraires are products if
and only if some test supermartingale attains the bipolar rate. -/
theorem numeraireEqProd_iff_hasTestSupermartingaleAtRate [IsProbabilityMeasure Q]
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : ∀ P ∈ S, Q ≪ P)
    (hfin : S.Finite ∨ {s : Set 𝓧 | MeasurableSet s}.Finite) (hd : bipolarRate Q S ≠ ⊤) :
    NumeraireEqProd Q S ↔ HasTestSupermartingaleAtRate Q S := by
  have hS1 : ∀ P ∈ S, P univ ≤ 1 := fun P hP ↦ (hS P hP).measure_univ.le
  have hE : maxEPower Q S = klInf Q (convexHull ℝ≥0∞ S) := by
    obtain hfin | hfin := hfin
    · exact maxEPower_eq_klInf_convexHull_of_finite hfin hS1
    · exact maxEPower_eq_klInf_convexHull_of_finite_measurableSet hS1 hfin
  rw [numeraireEqProd_iff_maxLogGrowth_one_eq_bipolarRate hS1 hd, maxLogGrowth_one, hE,
    hasTestSupermartingaleAtRate_iff_bipolarRate_eq_klInf_convexHull hS hfin,
    dominatingLaws_eq_self_iff.2 hQS, eq_comm]

/-- **Likelihood ratios to null laws and test supermartingales** [EVR26, e-values atlas]. Let `Q` be
a probability measure and `S` a null of probability measures that all dominate `Q`, compact in total
variation, with `klInf Q S` finite. If `S` is finite or if `𝓧` has finitely many measurable sets,
the numeraire of one observation is the likelihood ratio of `Q` to a null law if and only if some
test supermartingale attains the bipolar rate. -/
theorem _root_.MeasureTheory.IsTVCompact.numeraireEqRnDeriv_iff_hasTestSupermartingaleAtRate
    [IsProbabilityMeasure Q] (hSc : IsTVCompact S)
    (hS : ∀ P ∈ S, IsProbabilityMeasure P) (hQS : ∀ P ∈ S, Q ≪ P)
    (hfin : S.Finite ∨ {s : Set 𝓧 | MeasurableSet s}.Finite) (hd : klInf Q S ≠ ⊤) :
    NumeraireEqRnDeriv Q S ↔ HasTestSupermartingaleAtRate Q S := by
  have hne : S.Nonempty := ne_empty_iff_nonempty.1 fun h ↦ hd (by rw [h, klInf_empty])
  refine ((hSc.numeraireEqRnDeriv_tfae hS hne hQS).out 5 4).trans ?_
  exact numeraireEqProd_iff_hasTestSupermartingaleAtRate hS hQS hfin
    (ne_top_of_le_ne_top hd (bipolarRate_le_klInf Q fun P hP ↦ have := hS P hP; inferInstance))

/-- **Likelihood ratios to null laws and test supermartingales, on a finite alphabet** [EVR26,
e-values atlas]. On a finite space with measurable singletons, let `Q` be a probability measure and
`S` a nonempty null of probability measures that all dominate `Q`, for instance of laws of full
support, and that contains the pointwise limits of its members. The numeraire of one observation is
the likelihood ratio of `Q` to a null law if and only if some test supermartingale attains the
bipolar rate. -/
theorem numeraireEqRnDeriv_iff_hasTestSupermartingaleAtRate_of_finite [Finite 𝓧]
    [MeasurableSingletonClass 𝓧] [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, IsProbabilityMeasure P)
    (hcl : pointwiseClosure S ⊆ S) (hne : S.Nonempty) (hQS : ∀ P ∈ S, Q ≪ P) :
    NumeraireEqRnDeriv Q S ↔ HasTestSupermartingaleAtRate Q S := by
  have hSc : IsTVCompact S := hcl.antisymm subset_pointwiseClosure ▸
    isTVCompact_pointwiseClosure ENNReal.one_ne_top fun R hR ↦ (hS R (hcl hR)).measure_univ
  obtain ⟨P, hP⟩ := hne
  exact hSc.numeraireEqRnDeriv_iff_hasTestSupermartingaleAtRate hS hQS (.inr (toFinite _))
    (klInf_ne_top_of_finite hP (hQS P hP))

end ProbabilityTheory
