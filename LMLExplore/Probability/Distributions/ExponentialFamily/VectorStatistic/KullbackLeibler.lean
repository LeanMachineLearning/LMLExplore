/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Mean
public import Mathlib.Analysis.Calculus.Gradient.Basic
import LMLExplore.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Statistics.ExponentialFamily.LogPartition

/-!
# Relative entropy to the members of an exponential family with a vector statistic

Let `ρ_η` be the members of the exponential family of a measure `ρ` and a statistic `T` with values
in a finite-dimensional real inner product space, and let `η₀` be in the interior of
`TauCeti.naturalParameterSpace ρ T`.

Among the probability measures `R` under which `T` has the same mean as under `ρ_η₀`, the member
`ρ_η₀` has the smallest relative entropy with respect to every member `ρ_η`. When the mean of `T`
under `R` is only close to its mean under `ρ_η₀`, this holds up to an error `ε`:
`(1 - ε) KL(ρ_η₀, ρ_η) ≤ KL(R, ρ_η) + ε` for all the members `ρ_η` at once, however far `η` is from
`η₀`. So the map `R ↦ KL(R, ρ_η)` is lower semicontinuous at `ρ_η₀` for the topology of the mean of
the statistic, uniformly in `η`. No minimality of the family is assumed: some function `⟪u, T⟫`,
`u ≠ 0`, may be almost everywhere constant, and several `η` may then give the same member.

The variational formula of the relative entropy gives
`KL(R, ρ_η) ≥ KL(ρ_η₀, ρ_η) - ⟪η - η₀, ∫ T dR - ∫ T dρ_η₀⟫`. The last term is not bounded in `η`,
but `KL(ρ_η₀, ρ_η)`, a convex function of `η`, grows at least linearly in `‖η - η₀‖` in the
directions `u` in which `⟪u, T⟫` is not almost everywhere constant. In the other directions, the
last term vanishes.

Between two members with natural parameters in this interior, the sum of the relative entropies in
the two orders is `⟪m(η') - m(η), η' - η⟫`, with `m` the mean map. So the relative entropy is at
most quadratic in `‖η' - η‖` on the compact subsets of the interior.

The relative entropy between two members is the Bregman divergence of the log-partition function,
which is analytic on the interior, so it is a continuous function of the natural parameter of the
first one.

## Main statements

In the namespace `MeasureTheory.Measure`:

* `ofReal_inner_sub_logPartition_le_klDiv`: the variational lower bound on `KL(R, ρ_η)`, for a
  statistic with values in any real Hilbert space.
* `klDiv_exponentialFamilyMeasure_le_klDiv_of_integral_eq`: `ρ_η₀` minimizes the relative entropy to
  a member among the laws with its mean of the statistic.
* `klDiv_exponentialFamilyMeasure_eq_zero_iff`: `KL(ρ_η, ρ_η') = 0` if and only if `⟪η' - η, T⟫` is
  almost everywhere constant.
* `toReal_klDiv_exponentialFamilyMeasure_add_toReal_klDiv_exponentialFamilyMeasure`: the symmetrized
  relative entropy between two members, through the mean map.
* `hasGradientAt_toReal_klDiv_vecNatParam`: in a minimal family, the gradient in the first mean of
  the relative entropy to a fixed member.
* `exists_forall_toReal_klDiv_exponentialFamilyMeasure_le_mul_sq`: the quadratic bound on the
  relative entropy between two members, on a compact set of natural parameters.
* `continuousOn_klDiv_exponentialFamilyMeasure_left`: for `η'` in
  `TauCeti.naturalParameterSpace ρ T`, the map `η ↦ KL(ρ_η, ρ_η')` is continuous on the interior of
  this set.
* `exists_forall_norm_sub_le_mul_one_add_klDiv`: the linear growth of `KL(ρ_η₀, ρ_η)`.
* `exists_forall_mul_klDiv_exponentialFamilyMeasure_le`: the semicontinuity, uniform in the member.

## Implementation notes

The minimality at a fixed mean generalizes a statement on Gaussian laws adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/GaussianMoments.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. The continuity in the first natural parameter is
adapted from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyPlugIn.lean`, in the same
repository at the same commit.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 71.
* [GLHBdJ24] P. Grünwald, T. Lardy, Y. Hao, S. K. Bar-Lev and M. de Jong, *Optimal e-values for
  exponential families: the simple case*, arXiv:2404.19465v2.
-/

public section

open ProbabilityTheory InformationTheory Real Set TauCeti

open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory.Measure

variable {𝓧 E : Type*} {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ R : Measure 𝓧} {T : 𝓧 → E} {η η' η₀ m u : E} {c : ℝ}

/-! ### Directions in which the statistic is constant -/

/-- If `⟪u, T⟫` is `ρ`-almost everywhere constant, the members of natural parameters `η + u` and `η`
are equal. -/
lemma exponentialFamilyMeasure_add_of_ae_eq_const (hu : (fun x ↦ ⟪u, T x⟫) =ᵐ[ρ] fun _ ↦ c)
    (η : E) :
    exponentialFamilyMeasure ρ T (η + u) = exponentialFamilyMeasure ρ T η := by
  have h : (fun x ↦ ⟪η + u, T x⟫) =ᵐ[ρ] fun x ↦ ⟪η, T x⟫ + c := by
    filter_upwards [hu] with x hx
    rw [inner_add_left, hx]
  rw [exponentialFamilyMeasure_def, exponentialFamilyMeasure_def, tilted_congr h]
  simp [Measure.tilted, exp_add, integral_mul_const, mul_div_mul_right _ _ (exp_pos c).ne']

/-- If `⟪u, T⟫` is `ρ`-almost everywhere constant, `exp ⟪η + u, T⟫` is integrable if and only if
`exp ⟪η, T⟫` is. -/
lemma add_mem_naturalParameterSpace_iff_of_ae_eq_const
    (hu : (fun x ↦ ⟪u, T x⟫) =ᵐ[ρ] fun _ ↦ c) :
    η + u ∈ naturalParameterSpace ρ T ↔ η ∈ naturalParameterSpace ρ T := by
  have h : (fun x ↦ exp ⟪η + u, T x⟫) =ᵐ[ρ] fun x ↦ exp ⟪η, T x⟫ * exp c := by
    filter_upwards [hu] with x hx
    rw [inner_add_left, hx, exp_add]
  rw [mem_naturalParameterSpace, mem_naturalParameterSpace, integrable_congr h,
    integrable_mul_const_iff (exp_pos c).ne'.isUnit]

/-- The relative entropy between two members `ρ_η` and `ρ_η'` of an exponential family is zero if
and only if `⟪η' - η, T⟫` is `ρ`-almost everywhere constant. -/
theorem klDiv_exponentialFamilyMeasure_eq_zero_iff (hη : η ∈ naturalParameterSpace ρ T)
    (hη' : η' ∈ naturalParameterSpace ρ T) :
    klDiv (exponentialFamilyMeasure ρ T η) (exponentialFamilyMeasure ρ T η') = 0 ↔
      ∃ c, (fun x ↦ ⟪η' - η, T x⟫) =ᵐ[ρ] fun _ ↦ c := by
  rw [klDiv_eq_zero_iff]
  refine ⟨fun h ↦ ⟨logPartition ρ T η' - logPartition ρ T η, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h_llr := llr_exponentialFamilyMeasure (η := η) hη'
    rw [← h] at h_llr
    have h_self := llr_self (exponentialFamilyMeasure ρ T η)
    filter_upwards [(absolutelyContinuous_exponentialFamilyMeasure hη).ae_le h_llr,
      (absolutelyContinuous_exponentialFamilyMeasure hη).ae_le h_self] with x h₁ h₂
    rw [h₂, Pi.zero_apply, ← neg_sub η' η, inner_neg_left] at h₁
    linarith
  · have h := exponentialFamilyMeasure_add_of_ae_eq_const hc η
    rw [add_sub_cancel] at h
    exact h.symm

/-! ### The variational lower bound -/

/-- **The variational lower bound on the relative entropy to a member.** For a statistic with values
in a real Hilbert space, a probability measure `R` that integrates it, and `η` and `η'` with
integrable exponential moments, `⟪η' - η, ∫ T dR⟫ - (ψ(η') - ψ(η)) ≤ KL(R, ρ_η)`. -/
theorem ofReal_inner_sub_logPartition_le_klDiv [CompleteSpace E] [IsProbabilityMeasure R]
    (hT : Integrable T R) (hη : η ∈ naturalParameterSpace ρ T)
    (hη' : η' ∈ naturalParameterSpace ρ T) :
    ENNReal.ofReal (⟪η' - η, ∫ x, T x ∂R⟫ -
      (logPartition ρ T η' - logPartition ρ T η)) ≤ klDiv R (exponentialFamilyMeasure ρ T η) := by
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · simp [klDiv_zero_right]
  have := isProbabilityMeasure_exponentialFamilyMeasure hη
  have hmem : η + (η' - η) ∈ naturalParameterSpace ρ T := by rwa [add_sub_cancel]
  have h := ofReal_integral_sub_log_integral_exp_le_klDiv
    (ν := exponentialFamilyMeasure ρ T η) (hT.const_inner (η' - η)) (mem_naturalParameterSpace.1
      (by rwa [naturalParameterSpace_exponentialFamilyMeasure hη, mem_preimage]))
  rwa [integral_inner hT, ← logPartition_def, logPartition_exponentialFamilyMeasure hη hmem,
    add_sub_cancel] at h

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-! ### The symmetrized relative entropy and a quadratic bound -/

/-- The sum of the relative entropies, in the two orders, between the two members of the family with
natural parameters `η` and `η'` in the interior of `naturalParameterSpace ρ T`, is
`⟪m(η') - m(η), η' - η⟫`, with `m` the mean map. -/
lemma toReal_klDiv_exponentialFamilyMeasure_add_toReal_klDiv_exponentialFamilyMeasure
    (hη : η ∈ interior (naturalParameterSpace ρ T))
    (hη' : η' ∈ interior (naturalParameterSpace ρ T)) :
    (klDiv (exponentialFamilyMeasure ρ T η) (exponentialFamilyMeasure ρ T η')).toReal +
        (klDiv (exponentialFamilyMeasure ρ T η') (exponentialFamilyMeasure ρ T η)).toReal =
      ⟪ρ.vecMeanMap T η' - ρ.vecMeanMap T η, η' - η⟫ := by
  rw [toReal_klDiv_exponentialFamilyMeasure hη (interior_subset hη'),
    toReal_klDiv_exponentialFamilyMeasure hη' (interior_subset hη), ← vecMeanMap_def,
    ← vecMeanMap_def]
  rw [← neg_sub η' η, inner_neg_right, inner_sub_left]
  ring

/-- **A quadratic bound on the relative entropy.** On a compact subset of the interior of
`naturalParameterSpace ρ T`, the relative entropy between two members of the family is at most a
constant times the square of the distance between their natural parameters. -/
lemma exists_forall_toReal_klDiv_exponentialFamilyMeasure_le_mul_sq {K : Set E} (hK : IsCompact K)
    (hKρ : K ⊆ interior (naturalParameterSpace ρ T)) :
    ∃ L : ℝ≥0, ∀ η ∈ K, ∀ η' ∈ K,
      (klDiv (exponentialFamilyMeasure ρ T η) (exponentialFamilyMeasure ρ T η')).toReal ≤
        L * ‖η' - η‖ ^ 2 := by
  -- the mean map is Lipschitz on `K`
  obtain ⟨L, hL⟩ := hK.exists_lipschitzOnWith_of_contDiffAt (𝕂 := ℝ) fun η hη ↦
    (analyticAt_vecMeanMap (hKρ hη)).contDiffAt
  refine ⟨L, fun η hη η' hη' ↦ ?_⟩
  calc (klDiv (exponentialFamilyMeasure ρ T η) (exponentialFamilyMeasure ρ T η')).toReal
  _ ≤ ⟪ρ.vecMeanMap T η' - ρ.vecMeanMap T η, η' - η⟫ := by
    rw [← toReal_klDiv_exponentialFamilyMeasure_add_toReal_klDiv_exponentialFamilyMeasure
      (hKρ hη) (hKρ hη')]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  _ ≤ ‖ρ.vecMeanMap T η' - ρ.vecMeanMap T η‖ * ‖η' - η‖ := real_inner_le_norm _ _
  _ ≤ L * ‖η' - η‖ * ‖η' - η‖ := by
    gcongr
    exact hL.norm_sub_le hη' hη
  _ = L * ‖η' - η‖ ^ 2 := by ring

/-! ### Continuity in the first natural parameter -/

/-- **The relative entropy is continuous in its first argument along the family**: in finite
dimension, for `η'` in `naturalParameterSpace ρ T`, the relative entropy `KL(ρ_η, ρ_η')` between two
members of the family is a continuous function of `η` in the interior of this set. -/
theorem continuousOn_klDiv_exponentialFamilyMeasure_left (hη' : η' ∈ naturalParameterSpace ρ T) :
    ContinuousOn (fun η ↦ klDiv (exponentialFamilyMeasure ρ T η) (exponentialFamilyMeasure ρ T η'))
      (interior (naturalParameterSpace ρ T)) := by
  refine ContinuousOn.congr (fun η hη ↦ ContinuousAt.continuousWithinAt ?_)
    fun η hη ↦ klDiv_exponentialFamilyMeasure hη hη'
  have hψ := analyticOnNhd_logPartition η hη
  simp only [bregDiv]
  exact ENNReal.continuous_ofReal.continuousAt.comp
    ((continuousAt_const.sub hψ.continuousAt).sub
      (hψ.fderiv.continuousAt.clm_apply (continuousAt_const.sub continuousAt_id)))

/-! ### The relative entropy as a function of the mean -/

/-- **The gradient of the relative entropy in the mean.** In a minimal family with natural
parameter `m ↦ η(m)`, the relative entropy `KL(ρ_η(m), ρ_η')` has gradient `η(m) - η'` at each mean
`m` of the family [GLHBdJ24, (3.1)]. -/
theorem hasGradientAt_toReal_klDiv_vecNatParam (hT : IsMinimalExponentialFamily ρ T)
    (hm : m ∈ ρ.vecExpFamilyMeans T) (hη' : η' ∈ naturalParameterSpace ρ T) :
    HasGradientAt (fun x ↦
        (klDiv (exponentialFamilyMeasure ρ T (ρ.vecNatParam T x))
          (exponentialFamilyMeasure ρ T η')).toReal)
      (ρ.vecNatParam T m - η') m := by
  have h_nat := hasFDerivAt_vecNatParam hT hm
  have h_psi := (hasFDerivAt_logPartition
    (vecNatParam_mem_interior_naturalParameterSpace hm)).comp m h_nat
  rw [← vecMeanMap_def, vecMeanMap_vecNatParam hm] at h_psi
  have h := (h_psi.const_sub (logPartition ρ T η')).sub
    (HasFDerivAt.inner ℝ (hasFDerivAt_id m) (h_nat.const_sub η'))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [(isOpen_vecExpFamilyMeans hT).mem_nhds hm] with x hx
    rw [toReal_klDiv_exponentialFamilyMeasure
        (vecNatParam_mem_interior_naturalParameterSpace hx) hη',
      ← vecMeanMap_def, vecMeanMap_vecNatParam hx]
    simp
  · ext v
    simp [real_inner_comm v, inner_sub_right]

/-! ### The minimality at a fixed mean -/

/-- The relative entropy between two members through the mean of the statistic, a finite value. -/
private lemma klDiv_exponentialFamilyMeasure_eq_ofReal_inner
    (hη : η ∈ interior (naturalParameterSpace ρ T))
    (hη' : η' ∈ naturalParameterSpace ρ T) :
    klDiv (exponentialFamilyMeasure ρ T η) (exponentialFamilyMeasure ρ T η') =
      ENNReal.ofReal (logPartition ρ T η' - logPartition ρ T η -
        ⟪∫ x, T x ∂(exponentialFamilyMeasure ρ T η), η' - η⟫) := by
  rw [← toReal_klDiv_exponentialFamilyMeasure hη hη', ENNReal.ofReal_toReal]
  simp [klDiv_exponentialFamilyMeasure hη hη']

/-- **The member of a given mean minimizes the relative entropy to a member.** For `η'` in the
interior of the natural parameters and a probability measure `R` under which the statistic is
integrable with the mean that it has under `ρ_η'`, the relative entropy from `R` to a member `ρ_η`
is at least that from `ρ_η'` to `ρ_η` [EVR26, Note 71]. -/
theorem klDiv_exponentialFamilyMeasure_le_klDiv_of_integral_eq [IsProbabilityMeasure R]
    (hT : Integrable T R)
    (hη' : η' ∈ interior (naturalParameterSpace ρ T)) (hη : η ∈ naturalParameterSpace ρ T)
    (h : ∫ x, T x ∂R = ∫ x, T x ∂(exponentialFamilyMeasure ρ T η')) :
    klDiv (exponentialFamilyMeasure ρ T η') (exponentialFamilyMeasure ρ T η) ≤
      klDiv R (exponentialFamilyMeasure ρ T η) := by
  rw [klDiv_exponentialFamilyMeasure_eq_ofReal_inner hη' hη]
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    (ofReal_inner_sub_logPartition_le_klDiv hT hη (interior_subset hη'))
  rw [h, real_inner_comm, ← neg_sub η' η, inner_neg_left]
  ring

/-! ### Semicontinuity, uniform in the member -/

/-- On the segment from `η₀` to `η`, the relative entropy from `ρ_η₀` is below its chord:
`KL(ρ_η₀, ρ_(η₀ + t (η - η₀))) ≤ t KL(ρ_η₀, ρ_η)` for `t ∈ [0, 1]`. -/
private lemma toReal_klDiv_exponentialFamilyMeasure_add_smul_le {t : ℝ} (ht : t ∈ Icc 0 1)
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ρ T)) (hη : η ∈ naturalParameterSpace ρ T) :
    (klDiv (exponentialFamilyMeasure ρ T η₀)
        (exponentialFamilyMeasure ρ T (η₀ + t • (η - η₀)))).toReal ≤
      t * (klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η)).toReal := by
  have h_eq : (1 - t) • η₀ + t • η = η₀ + t • (η - η₀) := by module
  have h_mem := convex_naturalParameterSpace ρ T (interior_subset hη₀) hη (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)
  have h := (convexOn_logPartition ρ T).2 (interior_subset hη₀) hη (sub_nonneg.2 ht.2) ht.1
    (sub_add_cancel 1 t)
  rw [h_eq] at h_mem h
  rw [toReal_klDiv_exponentialFamilyMeasure hη₀ hη, toReal_klDiv_exponentialFamilyMeasure hη₀ h_mem,
    add_sub_cancel_left, inner_smul_right]
  simp only [smul_eq_mul] at h
  linarith

/-- **The relative entropy from a member grows at least linearly in the natural parameter.** Let
`η₀` be in the interior of the natural parameters and `V` a subspace in which no `u ≠ 0` has an
almost everywhere constant `⟪u, T⟫`. There is a constant `C` with
`‖η - η₀‖ ≤ C (1 + KL(ρ_η₀, ρ_η))` for every natural parameter `η ∈ η₀ + V`. -/
lemma exists_forall_norm_sub_le_mul_one_add_klDiv {V : Submodule ℝ E}
    (hV : ∀ u ∈ V, u ≠ 0 → ∀ c, ¬ (fun x ↦ ⟪u, T x⟫) =ᵐ[ρ] fun _ ↦ c)
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ρ T)) :
    ∃ C > 0, ∀ η ∈ naturalParameterSpace ρ T, η - η₀ ∈ V →
      ‖η - η₀‖ ≤ C * (1 +
        (klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η)).toReal) := by
  -- a sphere around `η₀` in the interior of the natural parameters
  obtain ⟨s, hs0, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hη₀)
  replace hs := Metric.sphere_subset_closedBall.trans hs
  -- on the points of this sphere in `η₀ + V`, the relative entropy is at least some `c > 0`
  obtain ⟨c, hc, hcK⟩ : ∃ c, 0 < c ∧ ∀ η ∈ Metric.sphere η₀ s ∩ (· - η₀) ⁻¹' V,
      c ≤ (klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η)).toReal := by
    refine ((isCompact_sphere η₀ s).inter_right
      (V.isClosed_of_finiteDimensional.preimage (by fun_prop))).exists_forall_le' ?_ ?_
    · refine ContinuousOn.congr ?_ fun η hη ↦
        toReal_klDiv_exponentialFamilyMeasure hη₀ (interior_subset (hs hη.1))
      exact ((analyticOnNhd_logPartition.continuousOn.mono (inter_subset_left.trans hs)).sub
        continuousOn_const).sub (by fun_prop)
    · intro η ⟨hη, hηV⟩
      have hη' := interior_subset (hs hη)
      refine ENNReal.toReal_pos (fun h0 ↦ ?_) (by simp [klDiv_exponentialFamilyMeasure hη₀ hη'])
      obtain ⟨c, hc⟩ := (klDiv_exponentialFamilyMeasure_eq_zero_iff (interior_subset hη₀) hη').1 h0
      exact hV _ hηV (sub_ne_zero.2 (Metric.ne_of_mem_sphere hη hs0.ne')) c hc
  refine ⟨s + s / c, by positivity, fun η hη hηV ↦ ?_⟩
  have hK : 0 ≤ (klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η)).toReal :=
    ENNReal.toReal_nonneg
  have hchord (t : ℝ) (ht : t ∈ Icc 0 1) :=
    toReal_klDiv_exponentialFamilyMeasure_add_smul_le ht hη₀ hη
  set K := (klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η)).toReal
  suffices h : ‖η - η₀‖ ≤ s + s / c * K by
    calc ‖η - η₀‖
    _ ≤ s + s / c * K + (s * K + s / c) := h.trans (le_add_of_nonneg_right (by positivity))
    _ = (s + s / c) * (1 + K) := by ring
  rcases le_total ‖η - η₀‖ s with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  -- beyond the sphere, compare with the point of the sphere on the segment from `η₀` to `η`
  have hn : 0 < ‖η - η₀‖ := hs0.trans_le h
  have ht0 : 0 ≤ s / ‖η - η₀‖ := by positivity
  have h_sphere := hcK (η₀ + (s / ‖η - η₀‖) • (η - η₀)) ⟨by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0,
      div_mul_cancel₀ _ hn.ne'], by
    rw [mem_preimage, add_sub_cancel_left]
    exact V.smul_mem _ hηV⟩
  have h_le := h_sphere.trans (hchord _ ⟨ht0, (div_le_one hn).2 h⟩)
  rw [div_mul_eq_mul_div, le_div_iff₀ hn] at h_le
  refine le_add_of_nonneg_of_le hs0.le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

/-- A mean of the statistic within `ε / C` of its mean under `ρ_η₀` changes the relative entropy to
the member `ρ_η` by at most `ε (1 + KL(ρ_η₀, ρ_η))`, if `‖η - η₀‖ ≤ C (1 + KL(ρ_η₀, ρ_η))`. -/
private lemma mul_klDiv_exponentialFamilyMeasure_le_of_norm_sub_le [IsProbabilityMeasure R]
    (hT : Integrable T R) (hη₀ : η₀ ∈ interior (naturalParameterSpace ρ T))
    (hη : η ∈ naturalParameterSpace ρ T) {C ε : ℝ} (hC : 0 < C)
    (hCη : ‖η - η₀‖ ≤ C *
      (1 + (klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η)).toReal))
    (hR : ‖∫ x, T x ∂R - ∫ x, T x ∂(exponentialFamilyMeasure ρ T η₀)‖ ≤ ε / C) :
    ENNReal.ofReal (1 - ε) *
        klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η) ≤
      klDiv R (exponentialFamilyMeasure ρ T η) + ENNReal.ofReal ε := by
  have hK := toReal_klDiv_exponentialFamilyMeasure hη₀ hη
  have hK' := klDiv_exponentialFamilyMeasure_eq_ofReal_inner hη₀ hη
  rw [← hK] at hK'
  have hle := ofReal_inner_sub_logPartition_le_klDiv hT hη (interior_subset hη₀)
  set K := (klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η)).toReal
  set m := ∫ x, T x ∂(exponentialFamilyMeasure ρ T η₀)
  -- the variational lower bound is `KL(ρ_η₀, ρ_η) - ⟪η - η₀, ∫ T dR - m⟫`
  have h_eq : ⟪η₀ - η, ∫ x, T x ∂R⟫ - (logPartition ρ T η₀ - logPartition ρ T η) =
      K - ⟪η - η₀, ∫ x, T x ∂R - m⟫ := by
    rw [hK, inner_sub_right (η - η₀), ← neg_sub η η₀, inner_neg_left, real_inner_comm (η - η₀) m]
    ring
  have h_inner : ⟪η - η₀, ∫ x, T x ∂R - m⟫ ≤ ε * (1 + K) := by
    calc ⟪η - η₀, ∫ x, T x ∂R - m⟫
    _ ≤ ‖η - η₀‖ * ‖∫ x, T x ∂R - m‖ := real_inner_le_norm _ _
    _ ≤ C * (1 + K) * (ε / C) :=
      mul_le_mul hCη hR (norm_nonneg _) ((norm_nonneg _).trans hCη)
    _ = ε * (1 + K) := by field_simp
  rw [h_eq] at hle
  rw [hK', ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
  calc ENNReal.ofReal ((1 - ε) * K)
  _ ≤ ENNReal.ofReal (K - ⟪η - η₀, ∫ x, T x ∂R - m⟫ + ε) := ENNReal.ofReal_le_ofReal (by linarith)
  _ ≤ klDiv R (exponentialFamilyMeasure ρ T η) + ENNReal.ofReal ε :=
    ENNReal.ofReal_add_le.trans (by gcongr)

/-- **Semicontinuity of the relative entropy to the members of an exponential family, uniform in
the member.** For `η₀` in the interior of the natural parameters and `ε > 0`, there is `r > 0` such
that `(1 - ε) KL(ρ_η₀, ρ_η) ≤ KL(R, ρ_η) + ε` for every natural parameter `η` and every probability
measure `R` that integrates the statistic, with a mean within `r` of its mean under `ρ_η₀`. The
family need not be minimal, and `R` need not be in the family. -/
theorem exists_forall_mul_klDiv_exponentialFamilyMeasure_le
    (hη₀ : η₀ ∈ interior (naturalParameterSpace ρ T))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ η ∈ naturalParameterSpace ρ T, ∀ R : Measure 𝓧, IsProbabilityMeasure R →
      Integrable T R → ‖∫ x, T x ∂R - ∫ x, T x ∂(exponentialFamilyMeasure ρ T η₀)‖ ≤ r →
      ENNReal.ofReal (1 - ε) *
          klDiv (exponentialFamilyMeasure ρ T η₀) (exponentialFamilyMeasure ρ T η) ≤
        klDiv R (exponentialFamilyMeasure ρ T η) + ENNReal.ofReal ε := by
  -- the subspace `W` of the directions in which the statistic is almost everywhere constant
  let W : Submodule ℝ E :=
    { carrier := {u | ∃ c, (fun x ↦ ⟪u, T x⟫) =ᵐ[ρ] fun _ ↦ c}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro u v ⟨c, hc⟩ ⟨d, hd⟩
        exact ⟨c + d, by filter_upwards [hc, hd] with x h₁ h₂; rw [inner_add_left, h₁, h₂]⟩
      smul_mem' := by
        rintro t u ⟨c, hc⟩
        exact ⟨t * c, by filter_upwards [hc] with x h; rw [real_inner_smul_left, h]⟩ }
  obtain ⟨C, hC, hCη⟩ := exists_forall_norm_sub_le_mul_one_add_klDiv (V := Wᗮ)
    (fun u hu hu0 c hc ↦ hu0 (inner_self_eq_zero.1 (hu u ⟨c, hc⟩))) hη₀
  refine ⟨ε / C, by positivity, fun η hη R _ hT hR ↦ ?_⟩
  -- the component of `η - η₀` along `W` does not change the member
  obtain ⟨w, ⟨c, hc⟩, p, hp, hwp⟩ := W.exists_add_mem_mem_orthogonal (η - η₀)
  obtain rfl : η = η₀ + p + w := by rw [add_assoc, add_comm p, ← hwp, add_sub_cancel]
  rw [exponentialFamilyMeasure_add_of_ae_eq_const hc]
  have hη' := (add_mem_naturalParameterSpace_iff_of_ae_eq_const hc).1 hη
  exact mul_klDiv_exponentialFamilyMeasure_le_of_norm_sub_le hT hη₀ hη' hC
    (hCη _ hη' (by rwa [add_sub_cancel_left])) hR

end FiniteDimensional

end MeasureTheory.Measure
