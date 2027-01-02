/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.Gaussian.OfCovariance
import LMLExplore.LinearAlgebra.Matrix.DotProduct
import LMLExplore.MeasureTheory.Integral.Bochner.Basic
import LMLExplore.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import LMLExplore.Probability.Distributions.Gaussian.Maximum
import LMLExplore.Probability.Distributions.Gaussian.Supremum
import LMLExplore.Topology.Semicontinuity.Lindelof
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The mean of the supremum of the Gaussian process with the covariances of a family of functions

Let `f i`, for `i` in any index type `ι`, be real functions on a space with a measure `Q`, and let
`Z` be the centered Gaussian process with `cov(Z i, Z j) = cov_Q(f i, f j)`. For every finite set
`F` of indices, `E[max_{i ∈ F} Z i]` is the mean of the largest coordinate under the law
`gaussianOfCov Q` of the restriction of `f` to `F`. This file defines the mean of the supremum of
`Z` as `meanSupGaussianOfCov Q f = ⨆ F, E[max_{i ∈ F} Z i]`, over the finite sets of indices, with
values in `[-∞, ∞]`. It is nonnegative, and it depends only on the covariances.

If `Z` has a realization by continuous linear functionals `L i` of a Gaussian vector of a separable
Banach space, and if `i ↦ L i x` is bounded above for every `x`, then the value is the expectation
of the supremum `⨆ i, L i`, even for an uncountable `ι`. This includes the finite families, and the
families of linear combinations of finitely many functions, such as the families of functions on a
finite alphabet.

## Main definitions

* `ProbabilityTheory.meanSupGaussianOfCov Q f`: the mean of the supremum, in `EReal`.

## Main statements

* `ProbabilityTheory.meanSupGaussianOfCov_eq_zero_iff`: for square integrable functions under a
  probability measure, the value is `0` if and only if every difference `f i - f j` is almost surely
  constant.
* `ProbabilityTheory.meanSupGaussianOfCov_eq_integral_iSup_strongDual`: the value is
  `∫ x, ⨆ i, L i x ∂μ` for a Gaussian measure `μ` on a separable Banach space and continuous linear
  functionals `L i` with means `0` and the covariances of the functions, bounded above at every
  point; `ProbabilityTheory.hasGaussianLaw_iSup_strongDual_iff_meanSupGaussianOfCov_eq_zero`: under
  the same hypotheses, the supremum `⨆ i, L i` has a Gaussian law if and only if the value is `0`.
* `ProbabilityTheory.meanSupGaussianOfCov_of_finite`,
  `ProbabilityTheory.hasGaussianLaw_iSup_eval_gaussianOfCov_iff`: these statements for finitely many
  square integrable functions under a finite measure, with the law `gaussianOfCov Q f`.
* `ProbabilityTheory.meanSupGaussianOfCov_eq_integral_iSup_dotProduct`,
  `ProbabilityTheory.hasGaussianLaw_iSup_dotProduct_iff_meanSupGaussianOfCov_eq_zero`: these
  statements for a family of functions on a finite space with measurable singletons and a finite
  measure, if the scalar products `f i ⬝ᵥ z` are bounded above for every vector `z`. The supremum is
  that of `f i ⬝ᵥ G`, with `G` the Gaussian vector of the indicators of the points.
* `ProbabilityTheory.meanSupGaussianOfCov_eq_sqrt_variance_div`: under a probability measure, if
  every function of the family differs by an almost sure constant from one of two square integrable
  functions `f i` and `f j`, the value is `√Var(f i - f j) / √(2 π)`.

## Implementation notes

The supremum of uncountably many random variables need not be measurable, and the Bochner integral
of a function that is not integrable is `0`. The supremum over the finite sets of indices needs no
version of the process and no integrability, and the value `⊤` stands for an infinite mean. This is
the constant of [EVR26, Note 60, Proposition 3]. `Set.gaussianWidth` of Tau Ceti is the mean of the
supremum of the scalar products of a standard Gaussian vector with the elements of a set, as a real
number.

If a function is not square integrable, the law `gaussianOfCov` of a finite family that contains it
may be the point mass at `0`, so the statements assume square integrability where they need it.

This file is adapted from `EValuesResearch/Results/SecondOrderRate/Finite.lean` and
`EValuesResearch/Results/SecondOrderRate/AlphabetGaussian.lean` in `RemyDegenne/evalues_research` at
commit `5f516c4`, where the families are finite or are compact sets of vectors.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60, *The second-order term of the rate: numeraires, stopping times, least
  favorable laws*.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix

namespace ProbabilityTheory

variable {𝓧 ι κ : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q : Measure 𝓧} {f : ι → 𝓧 → ℝ}

/-- The **mean of the supremum of a centered Gaussian process** `Z` with the covariances
`cov(Z i, Z j) = cov_Q(f i, f j)` of a family of real functions, over any index type: the supremum
over the finite sets `F` of indices of `E[max_{i ∈ F} Z i]`, in `[-∞, ∞]`. -/
noncomputable def meanSupGaussianOfCov (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) : EReal :=
  ⨆ F : Finset ι, ((∫ z, ⨆ i, z i ∂gaussianOfCov Q fun i : F ↦ f i : ℝ) : EReal)

lemma meanSupGaussianOfCov_def (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) :
    meanSupGaussianOfCov Q f =
      ⨆ F : Finset ι, ((∫ z, ⨆ i, z i ∂gaussianOfCov Q fun i : F ↦ f i : ℝ) : EReal) := (rfl)

/-- The mean of the supremum is nonnegative, for every family of functions, also if it is empty. -/
lemma meanSupGaussianOfCov_nonneg (Q : Measure 𝓧) (f : ι → 𝓧 → ℝ) :
    0 ≤ meanSupGaussianOfCov Q f := by
  refine le_iSup_of_le ∅ ?_
  simp

/-- The mean of the supremum depends only on the covariances of the functions, which may live on
different spaces. -/
lemma meanSupGaussianOfCov_congr {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {Q' : Measure 𝓨}
    {g : ι → 𝓨 → ℝ} (h : ∀ i j, cov[f i, f j; Q] = cov[g i, g j; Q']) :
    meanSupGaussianOfCov Q f = meanSupGaussianOfCov Q' g := by
  simp only [meanSupGaussianOfCov_def]
  exact iSup_congr fun F ↦ by rw [gaussianOfCov_congr fun i j : F ↦ h i j]

/-- The mean of the supremum does not change if the functions are replaced by functions that are
almost everywhere equal to them. -/
lemma meanSupGaussianOfCov_congr_ae {g : ι → 𝓧 → ℝ} (h : ∀ i, f i =ᵐ[Q] g i) :
    meanSupGaussianOfCov Q f = meanSupGaussianOfCov Q g :=
  meanSupGaussianOfCov_congr fun i j ↦ TauCeti.covariance_congr_ae (h i) (h j)

/-- For a centered Gaussian vector `Z` with finitely many coordinates, on any probability space, and
with the covariances of the functions `f i` under `Q`, the mean of the largest coordinate of `Z` is
that under `gaussianOfCov Q f`. -/
lemma HasGaussianLaw.integral_iSup_gaussianOfCov [Finite ι] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ι → ℝ} (hZ : HasGaussianLaw Z P) (h0 : ∀ i, P[fun ω ↦ Z ω i] = 0)
    (hcov : ∀ i j, cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = cov[f i, f j; Q]) :
    ∫ z, ⨆ i, z i ∂gaussianOfCov Q f = ∫ ω, ⨆ i, Z ω i ∂P :=
  ((hZ.hasLaw_gaussianOfCov h0 hcov).integral_comp
    (Measurable.iSup fun i ↦ measurable_pi_apply i).aestronglyMeasurable).symm

section StrongDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] {mE : MeasurableSpace E} [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {L : ι → StrongDual ℝ E} (hL : ∀ x, BddAbove (range fun i ↦ L i x)) (h0 : ∀ i, μ[L i] = 0)
  (hcov : ∀ i j, cov[L i, L j; μ] = cov[f i, f j; Q])
include hL h0 hcov

/-- **The mean of the supremum of linear functionals of a Gaussian vector.** Let `μ` be a Gaussian
measure on a separable Banach space and let `L i` be continuous linear functionals with means `0`
and with the covariances of the functions `f i` under `Q`, over any index type, such that
`i ↦ L i x` is bounded above for every `x`. Then `meanSupGaussianOfCov Q f` is the expectation of
`⨆ i, L i x`. -/
theorem meanSupGaussianOfCov_eq_integral_iSup_strongDual :
    meanSupGaussianOfCov Q f = ((∫ x, ⨆ i, L i x ∂μ : ℝ) : EReal) := by
  have hμ : Integrable id μ := IsGaussian.integrable_id
  have hF (F : Finset ι) :
      ∫ z, ⨆ i, z i ∂gaussianOfCov Q (fun i : F ↦ f i) = ∫ x, ⨆ i : F, L i x ∂μ :=
    HasGaussianLaw.integral_iSup_gaussianOfCov (Z := fun x (i : F) ↦ L i x)
      (IsGaussian.hasGaussianLaw_id.map_fun (ContinuousLinearMap.pi fun i : F ↦ L i))
      (fun i ↦ h0 i) fun i j ↦ hcov i j
  have hint (F : Finset ι) : Integrable (fun x ↦ ⨆ i : F, L i x) μ :=
    .iSup fun i ↦ (L i).integrable_comp hμ
  rw [meanSupGaussianOfCov_def]
  simp only [hF]
  refine le_antisymm (iSup_le fun F ↦ EReal.coe_le_coe_iff.2 ?_) ?_
  · rcases F.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
      · simp
      · simpa [h0] using hμ.integral_le_integral_iSup_strongDual hL i
    · have : Nonempty F := ⟨i, hi⟩
      exact integral_mono (hint F) (hμ.iSup_strongDual hL) fun x ↦
        ciSup_le fun i ↦ le_ciSup (hL x) i.val
  · rcases isEmpty_or_nonempty ι with hι | hι
    · exact le_iSup_of_le ∅ (by simp)
    obtain ⟨F, hmono, hne, hlim⟩ := LowerSemicontinuous.exists_monotone_finset_tendsto_ciSup
      (fun i ↦ (L i).continuous.lowerSemicontinuous) hL
    refine le_of_tendsto' (EReal.tendsto_coe.2 (integral_tendsto_of_tendsto_of_monotone
      (fun n ↦ hint (F n)) (hμ.iSup_strongDual hL) (ae_of_all _ fun x n m hnm ↦ ?_)
      (ae_of_all _ hlim))) fun n ↦ le_iSup (fun F : Finset ι ↦
        ((∫ x, ⨆ i : F, L i x ∂μ : ℝ) : EReal)) (F n)
    have := (hne n).to_subtype
    exact ciSup_le fun i ↦ Finite.le_ciSup (fun i : F m ↦ L i x) ⟨i, hmono hnm i.property⟩

/-- **When the supremum of linear functionals of a Gaussian vector is Gaussian.** Let `μ` be a
Gaussian measure on a separable Banach space and let `L i` be continuous linear functionals with
means `0` and with the covariances of the functions `f i` under `Q`, over any index type, such that
`i ↦ L i x` is bounded above for every `x`. Then `⨆ i, L i x` has a Gaussian law if and only if
`meanSupGaussianOfCov Q f = 0`. -/
theorem hasGaussianLaw_iSup_strongDual_iff_meanSupGaussianOfCov_eq_zero :
    HasGaussianLaw (fun x ↦ ⨆ i, L i x) μ ↔ meanSupGaussianOfCov Q f = 0 := by
  rw [meanSupGaussianOfCov_eq_integral_iSup_strongDual hL h0 hcov, EReal.coe_eq_zero,
    IsGaussian.hasGaussianLaw_iSup_strongDual_iff hL h0]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · exact (IsGaussian.integrable_id.integral_iSup_strongDual_eq_iff hL h0).symm

end StrongDual

/-- **When the mean of the supremum is zero.** For square integrable functions `f i` under a
probability measure `Q`, over any index type, `meanSupGaussianOfCov Q f = 0` if and only if every
difference `f i - f j` is almost surely constant. -/
theorem meanSupGaussianOfCov_eq_zero_iff [IsProbabilityMeasure Q] (hf : ∀ i, MemLp (f i) 2 Q) :
    meanSupGaussianOfCov Q f = 0 ↔ ∀ i j, ∃ c, ∀ᵐ x ∂Q, f i x - f j x = c := by
  have key (F : Finset ι) : ∫ z, ⨆ i, z i ∂gaussianOfCov Q (fun i : F ↦ f i) ≤ 0 ↔
      ∀ i j : F, ∃ c, ∀ᵐ x ∂Q, f i x - f j x = c := by
    rcases isEmpty_or_nonempty F with hF | hF
    · simp
    rw [← not_lt, lt_integral_iSup_iff_not_ae_eq
      (fun i ↦ (memLp_two_eval_gaussianOfCov Q (fun i : F ↦ f i) i).integrable one_le_two)
      (integral_eval_gaussianOfCov Q _), not_not]
    simp only [ae_all_iff, eval_ae_eq_eval_gaussianOfCov_iff fun i : F ↦ hf i]
  rw [← (meanSupGaussianOfCov_nonneg Q f).ge_iff_eq', meanSupGaussianOfCov_def, iSup_le_iff]
  simp only [EReal.coe_nonpos, key]
  classical
  exact ⟨fun h i j ↦ h {i, j} ⟨i, by simp⟩ ⟨j, by simp⟩, fun h F i j ↦ h i j⟩

/-- Under a probability measure, if every function of the family `f` differs by an almost sure
constant from a function of the family `g` of square integrable functions, then the mean of the
supremum for `f` is at most the mean of the supremum for `g`. -/
theorem meanSupGaussianOfCov_le_of_forall_exists [IsProbabilityMeasure Q] {g : κ → 𝓧 → ℝ}
    (hg : ∀ k, MemLp (g k) 2 Q) (h : ∀ i, ∃ k c, ∀ᵐ x ∂Q, f i x - g k x = c) :
    meanSupGaussianOfCov Q f ≤ meanSupGaussianOfCov Q g := by
  classical
  choose σ c hσ using h
  refine iSup_le fun F ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simpa using meanSupGaussianOfCov_nonneg Q g
  refine le_iSup_of_le (F.image σ) (EReal.coe_le_coe_iff.2 ?_)
  have := hF.to_subtype
  let τ (i : F) : F.image σ := ⟨σ i, Finset.mem_image_of_mem σ i.property⟩
  have hcov (i j : ι) : cov[g (σ i), g (σ j); Q] = cov[f i, f j; Q] := by
    have hf (i : ι) : f i =ᵐ[Q] fun x ↦ g (σ i) x + c i :=
      (hσ i).mono fun x hx ↦ (sub_eq_iff_eq_add'.1 hx)
    have hgi (i : ι) := (hg (σ i)).integrable one_le_two
    rw [TauCeti.covariance_congr_ae (hf i) (hf j), covariance_add_const_left (hgi i),
      covariance_add_const_right (hgi j)]
  have hG := hasGaussianLaw_id_gaussianOfCov Q fun k : F.image σ ↦ g k
  have hint := fun k ↦ (hG.eval k).integrable
  have hZ : HasGaussianLaw (fun (w : F.image σ → ℝ) i ↦ w (τ i))
      (gaussianOfCov Q fun k : F.image σ ↦ g k) :=
    hG.map_fun (ContinuousLinearMap.pi fun i ↦ .proj (τ i))
  rw [hZ.integral_iSup_gaussianOfCov (fun i ↦ integral_eval_gaussianOfCov Q _ (τ i)) fun i j ↦
    (covariance_eval_gaussianOfCov (fun k : F.image σ ↦ hg k) (τ i) (τ j)).trans (hcov i j)]
  exact integral_mono (.iSup fun i ↦ hint (τ i)) (.iSup hint) fun w ↦
    ciSup_le fun i ↦ Finite.le_ciSup w (τ i)

section DotProduct

variable [Fintype κ] {g : κ → 𝓧 → ℝ} {a : ι → κ → ℝ}

/-- **The mean of the supremum for linear combinations of finitely many functions.** Let `g k` be
finitely many square integrable functions under a finite measure `Q`, and let `a i` be vectors, over
any index type, such that `i ↦ a i ⬝ᵥ z` is bounded above for every `z`. For the functions
`∑ k, a i k * g k`, the mean of the supremum is the expectation of `⨆ i, a i ⬝ᵥ Z`, with `Z` of law
`gaussianOfCov Q g`. -/
theorem meanSupGaussianOfCov_dotProduct [IsFiniteMeasure Q] (hg : ∀ k, MemLp (g k) 2 Q)
    (ha : ∀ z, BddAbove (range fun i ↦ a i ⬝ᵥ z)) :
    meanSupGaussianOfCov Q (fun i x ↦ a i ⬝ᵥ fun k ↦ g k x) =
      ((∫ z, ⨆ i, a i ⬝ᵥ z ∂gaussianOfCov Q g : ℝ) : EReal) :=
  meanSupGaussianOfCov_eq_integral_iSup_strongDual
    (L := fun i ↦ (dotProductBilin ℝ ℝ (a i)).toContinuousLinearMap) ha
    (fun i ↦ integral_dotProduct_gaussianOfCov Q g (a i))
    fun i j ↦ covariance_dotProduct_gaussianOfCov hg (a i) (a j)

/-- Let `g k` be finitely many square integrable functions under a finite measure `Q`, and let `a i`
be vectors, over any index type, such that `i ↦ a i ⬝ᵥ z` is bounded above for every `z`. With `Z`
of law `gaussianOfCov Q g`, the supremum `⨆ i, a i ⬝ᵥ Z` has a Gaussian law if and only if the mean
of the supremum for the functions `∑ k, a i k * g k` is `0`. -/
theorem hasGaussianLaw_iSup_dotProduct_gaussianOfCov_iff [IsFiniteMeasure Q]
    (hg : ∀ k, MemLp (g k) 2 Q) (ha : ∀ z, BddAbove (range fun i ↦ a i ⬝ᵥ z)) :
    HasGaussianLaw (fun z ↦ ⨆ i, a i ⬝ᵥ z) (gaussianOfCov Q g) ↔
      meanSupGaussianOfCov Q (fun i x ↦ a i ⬝ᵥ fun k ↦ g k x) = 0 :=
  hasGaussianLaw_iSup_strongDual_iff_meanSupGaussianOfCov_eq_zero
    (L := fun i ↦ (dotProductBilin ℝ ℝ (a i)).toContinuousLinearMap) ha
    (fun i ↦ integral_dotProduct_gaussianOfCov Q g (a i))
    fun i j ↦ covariance_dotProduct_gaussianOfCov hg (a i) (a j)

end DotProduct

section Finite

variable [Finite ι]

/-- For finitely many square integrable functions under a finite measure, the mean of the supremum
is the mean of the largest coordinate under `gaussianOfCov Q f`. -/
theorem meanSupGaussianOfCov_of_finite [IsFiniteMeasure Q] (hf : ∀ i, MemLp (f i) 2 Q) :
    meanSupGaussianOfCov Q f = ((∫ z, ⨆ i, z i ∂gaussianOfCov Q f : ℝ) : EReal) := by
  classical
  have := Fintype.ofFinite ι
  simpa only [single_one_dotProduct] using
    meanSupGaussianOfCov_dotProduct hf (a := fun i ↦ Pi.single i 1)
      fun z ↦ (finite_range _).bddAbove

/-- For finitely many square integrable functions under a finite measure, the largest coordinate has
a Gaussian law under `gaussianOfCov Q f` if and only if the mean of the supremum is `0`. -/
theorem hasGaussianLaw_iSup_eval_gaussianOfCov_iff [IsFiniteMeasure Q]
    (hf : ∀ i, MemLp (f i) 2 Q) :
    HasGaussianLaw (fun z ↦ ⨆ i, z i) (gaussianOfCov Q f) ↔ meanSupGaussianOfCov Q f = 0 := by
  classical
  have := Fintype.ofFinite ι
  simpa only [single_one_dotProduct] using
    hasGaussianLaw_iSup_dotProduct_gaussianOfCov_iff hf (a := fun i ↦ Pi.single i 1)
      fun z ↦ (finite_range _).bddAbove

end Finite

section Alphabet

variable [Fintype 𝓧] [MeasurableSingletonClass 𝓧] [IsFiniteMeasure Q]
  (hf : ∀ z, BddAbove (range fun i ↦ f i ⬝ᵥ z))
include hf

/-- **The mean of the supremum for functions on a finite alphabet.** On a finite space with
measurable singletons and a finite measure `Q`, let `G` be the centered Gaussian vector with the
covariances of the indicators of the points. For functions `f i`, over any index type, such that
`i ↦ f i ⬝ᵥ z` is bounded above for every vector `z`, the mean of the supremum is the expectation of
`⨆ i, f i ⬝ᵥ G`. -/
theorem meanSupGaussianOfCov_eq_integral_iSup_dotProduct :
    meanSupGaussianOfCov Q f = ((∫ z, ⨆ i, f i ⬝ᵥ z
      ∂gaussianOfCov Q fun x : 𝓧 ↦ ({x} : Set 𝓧).indicator 1 : ℝ) : EReal) := by
  rw [← meanSupGaussianOfCov_dotProduct (fun _ ↦ .of_discrete) hf]
  simp only [LMLExplore.dotProduct_indicator_singleton]

/-- On a finite space with measurable singletons and a finite measure `Q`, let `G` be the centered
Gaussian vector with the covariances of the indicators of the points. For functions `f i`, over any
index type, such that `i ↦ f i ⬝ᵥ z` is bounded above for every vector `z`, the supremum
`⨆ i, f i ⬝ᵥ G` has a Gaussian law if and only if the mean of the supremum is `0`. -/
theorem hasGaussianLaw_iSup_dotProduct_iff_meanSupGaussianOfCov_eq_zero :
    HasGaussianLaw (fun z ↦ ⨆ i, f i ⬝ᵥ z)
      (gaussianOfCov Q fun x : 𝓧 ↦ ({x} : Set 𝓧).indicator 1) ↔ meanSupGaussianOfCov Q f = 0 := by
  rw [hasGaussianLaw_iSup_dotProduct_gaussianOfCov_iff (fun _ ↦ .of_discrete) hf]
  simp only [LMLExplore.dotProduct_indicator_singleton]

end Alphabet

/-- **The mean of the supremum for two functions.** Under a probability measure `Q`, suppose that
every function of the family differs by an almost sure constant from one of the two square
integrable functions `f i` and `f j`. Then the mean of the supremum is `s / √(2 π)`, with `s²` the
variance of `f i - f j`. -/
theorem meanSupGaussianOfCov_eq_sqrt_variance_div [IsProbabilityMeasure Q] {i j : ι}
    (hi : MemLp (f i) 2 Q) (hj : MemLp (f j) 2 Q)
    (h : ∀ k, (∃ c, ∀ᵐ x ∂Q, f k x - f i x = c) ∨ ∃ c, ∀ᵐ x ∂Q, f k x - f j x = c) :
    meanSupGaussianOfCov Q f = ((√Var[f i - f j; Q] / √(2 * Real.pi) : ℝ) : EReal) := by
  have hg : ∀ k, MemLp (![f i, f j] k) 2 Q := Fin.forall_fin_two.2 ⟨hi, hj⟩
  have hmem {g g' : 𝓧 → ℝ} (hg' : MemLp g' 2 Q) : (∃ c, ∀ᵐ x ∂Q, g x - g' x = c) → MemLp g 2 Q :=
    fun ⟨c, hc⟩ ↦ (hg'.add (memLp_const c)).ae_eq
      (hc.mono fun x hx ↦ (sub_eq_iff_eq_add'.1 hx).symm)
  have hf (k : ι) : MemLp (f k) 2 Q := (h k).elim (hmem hi) (hmem hj)
  have h1 : meanSupGaussianOfCov Q f = meanSupGaussianOfCov Q ![f i, f j] := by
    refine le_antisymm (meanSupGaussianOfCov_le_of_forall_exists hg fun k ↦ ?_)
      (meanSupGaussianOfCov_le_of_forall_exists hf
        (Fin.forall_fin_two.2 ⟨⟨i, 0, by simp⟩, j, 0, by simp⟩))
    exact (h k).elim (fun h ↦ ⟨0, h⟩) fun h ↦ ⟨1, h⟩
  have hmax (z : Fin 2 → ℝ) : ⨆ k, z k = max (z 0) (z 1) := by
    rw [← Finset.sup'_univ_eq_ciSup]
    simp [Fin.univ_succ]
  have hG := hasGaussianLaw_id_gaussianOfCov Q ![f i, f j]
  rw [h1, meanSupGaussianOfCov_of_finite hg]
  simp only [hmax]
  rw [(hG.prodMk 0 1).integral_max (integral_eval_gaussianOfCov Q _ 0)
    (integral_eval_gaussianOfCov Q _ 1), zero_add]
  congr 4
  exact variance_eval_sub_eval_gaussianOfCov hg 0 1

end ProbabilityTheory
