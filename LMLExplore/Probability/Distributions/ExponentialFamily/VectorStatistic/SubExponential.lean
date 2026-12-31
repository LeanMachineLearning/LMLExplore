/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Mean
import LMLExplore.Analysis.Calculus.ContDiff.RCLike
import LMLExplore.Probability.Moments.MGF.Bound
import TauCeti.Statistics.ExponentialFamily.LogPartition

/-!
# The statistic of an exponential family is sub-exponential

Let `ρ` be a measure and `T` a statistic with values in a finite-dimensional real inner product
space, and let `ρ_η` be the members of their exponential family, with mean map `m`. For `η` in the
interior of `TauCeti.naturalParameterSpace ρ T`, the centered variables `⟪u, T - m(η)⟫`, `‖u‖ = 1`,
are sub-exponential under `ρ_η` (`ProbabilityTheory.HasSubexponentialMGF`): the logarithm of the
moment generating function is `ψ(η + t u) - ψ(η) - t ⟪u, m(η)⟫`, with `ψ` the log-partition
function, the error of a first-order expansion of a smooth function. The parameters of the bound are
the same for all the unit vectors `u`, for all the `η` of a compact subset of the interior, and for
finitely many families.

## Main statements

* `MeasureTheory.Measure.exists_forall_hasSubexponentialMGF_inner_sub_vecMeanMap`: for one family.
* `MeasureTheory.Measure.exists_forall_forall_hasSubexponentialMGF_inner_sub_vecMeanMap`: for
  finitely many families.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyNoise.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the bound is at one natural parameter of a
regular family.
-/

public section

open ProbabilityTheory Set Real LMLExplore TauCeti

open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

/-- **The statistic of an exponential family is sub-exponential, uniformly on compact sets.** For a
statistic `T` with values in a finite-dimensional real inner product space and a compact set `K` of
natural parameters, in the interior of `naturalParameterSpace ρ T`, there are parameters `V ≥ 0` and
`b > 0` such that for every `η ∈ K` and every unit vector `u`, the variable `⟪u, T - m(η)⟫`, with
`m(η)` the mean of `T` under `ρ_η`, is sub-exponential with the parameters `(V, b)` under `ρ_η`. -/
theorem exists_forall_hasSubexponentialMGF_inner_sub_vecMeanMap {𝓧 E : Type*}
    {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ρ : Measure 𝓧} {T : 𝓧 → E} {K : Set E} (hK : IsCompact K)
    (hKρ : K ⊆ interior (naturalParameterSpace ρ T)) :
    ∃ V ≥ 0, ∃ b > 0, ∀ η ∈ K, ∀ u, ‖u‖ = 1 →
      HasSubexponentialMGF (fun x ↦ ⟪u, T x - ρ.vecMeanMap T η⟫) V b
        (exponentialFamilyMeasure ρ T η) := by
  rcases eq_zero_or_neZero ρ with rfl | hρ
  · refine ⟨0, le_rfl, 1, one_pos, fun η _ u _ ↦ ?_⟩
    -- integrability and the bound of the moment generating function under the measure `0`
    rw [exponentialFamilyMeasure_zero_measure]
    exact ⟨fun t _ ↦ integrable_zero_measure, fun t _ ↦ by simp⟩
  -- the log-partition function has a first-order expansion near `K`, with a quadratic error
  obtain ⟨δ, hδ, hδρ⟩ := hK.exists_cthickening_subset_open isOpen_interior hKρ
  obtain ⟨C, -, hC⟩ := hK.cthickening.exists_lipschitzOnWith_and_forall_norm_sub_sub_fderiv_le
    fun η hη ↦ (analyticOnNhd_logPartition η (hδρ hη)).contDiffAt
  refine ⟨2 * C, by positivity, δ⁻¹, by positivity, fun η hη u hu ↦ ?_⟩
  have hηρ : η ∈ naturalParameterSpace ρ T := interior_subset (hKρ hη)
  have := isProbabilityMeasure_exponentialFamilyMeasure hηρ
  have hbound : HasMGFBound (fun x ↦ ⟪u, T x⟫) (fun t ↦ C * t ^ 2 + t * ⟪u, ρ.vecMeanMap T η⟫)
      {t | δ⁻¹ * |t| ≤ 1} (exponentialFamilyMeasure ρ T η) := by
    have hmem {t : ℝ} (ht : δ⁻¹ * |t| ≤ 1) : η + t • u ∈ Metric.cthickening δ K := by
      refine Metric.mem_cthickening_of_dist_le _ η _ _ hη ?_
      simpa [norm_smul, hu, inv_mul_le_one₀ hδ] using ht
    have hint {t : ℝ} (ht : δ⁻¹ * |t| ≤ 1) :
        Integrable (fun x ↦ exp (t * ⟪u, T x⟫)) (exponentialFamilyMeasure ρ T η) := by
      refine integrable_of_mem_integrableExpSet ?_
      rw [integrableExpSet_inner_exponentialFamilyMeasure hηρ, mem_preimage]
      exact interior_subset (hδρ (hmem ht))
    refine ⟨fun t ht ↦ hint ht, fun t ht ↦ ?_⟩
    rw [← exp_cgf (hint ht), exp_le_exp,
      cgf_inner_exponentialFamilyMeasure hηρ (interior_subset (hδρ (hmem ht)))]
    have h := (le_abs_self _).trans
      (hC η (Metric.self_subset_cthickening K hη) (η + t • u) (hmem ht))
    rw [(hasFDerivAt_logPartition (hKρ hη)).fderiv, ← vecMeanMap_def] at h
    simp only [add_sub_cancel_left, norm_smul, hu, mul_one, norm_eq_abs, sq_abs,
      innerSL_apply_apply, inner_smul_right, real_inner_comm] at h
    linarith
  rw [← hasMGFBound_iff_hasSubexponentialMGF]
  convert hbound.add_const (-⟪u, ρ.vecMeanMap T η⟫) using 2 with x t
  · rw [inner_sub_right, sub_eq_add_neg]
  · ring

/-- **The statistics of finitely many exponential families are sub-exponential, uniformly on compact
sets.** For each `i` in a finite type, let the statistic `T i` have values in a finite-dimensional
real inner product space, and let `K i` be a compact set of natural parameters in the interior of
`naturalParameterSpace (ρ i) (T i)`. There are parameters `V ≥ 0` and `b > 0` such that for every
`i`, every `η ∈ K i` and every unit vector `u`, the variable `⟪u, T i - m(η)⟫`, with `m(η)` the mean
of `T i` under the member `η` of the family `i`, is sub-exponential with the parameters `(V, b)`
under this member. -/
theorem exists_forall_forall_hasSubexponentialMGF_inner_sub_vecMeanMap {ι 𝓧 : Type*} [Finite ι]
    {m𝓧 : MeasurableSpace 𝓧} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] {ρ : ι → Measure 𝓧}
    {T : (i : ι) → 𝓧 → E i} {K : (i : ι) → Set (E i)} (hK : ∀ i, IsCompact (K i))
    (hKρ : ∀ i, K i ⊆ interior (naturalParameterSpace (ρ i) (T i))) :
    ∃ V ≥ 0, ∃ b > 0, ∀ i, ∀ η ∈ K i, ∀ u, ‖u‖ = 1 →
      HasSubexponentialMGF (fun x ↦ ⟪u, T i x - (ρ i).vecMeanMap (T i) η⟫) V b
        (exponentialFamilyMeasure (ρ i) (T i) η) := by
  choose V hV b hb h using fun i ↦
    exists_forall_hasSubexponentialMGF_inner_sub_vecMeanMap (hK i) (hKρ i)
  obtain ⟨V', hV'⟩ := Finite.exists_le V
  obtain ⟨b', hb'⟩ := Finite.exists_le b
  exact ⟨max V' 0, le_max_right _ _, max b' 1, by positivity, fun i η hη u hu ↦
    (h i η hη u hu).mono ((hV' i).trans (le_max_left _ _)) ((hb' i).trans (le_max_left _ _))⟩

end MeasureTheory.Measure
