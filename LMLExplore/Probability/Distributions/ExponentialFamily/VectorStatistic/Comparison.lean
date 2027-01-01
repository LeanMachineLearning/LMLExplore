/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.Mean
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import LMLExplore.Analysis.InnerProductSpace.Positive
import LMLExplore.Probability.Distributions.ExponentialFamily.VectorStatistic.KullbackLeibler
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Statistics.ExponentialFamily.Moments
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Comparison of two exponential families with the same statistic

Let `ρ` and `ν` be two measures on a measurable space `𝓧` and `T : 𝓧 → E` a statistic with values
in a finite-dimensional real inner product space, such that the exponential families of `ρ` and
`ν` with statistic `T` are minimal. For a mean `m` of both families, let `η_ρ(m)` and `η_ν(m)` be
its natural parameters and `P_m`, `Q_m` the members of the two families in which `T` has mean `m`.

This file compares the two families at equal means, when the means of the family of `ν` form a
convex set, included in that of the means of the family of `ρ`. The following statements are
successively weaker. Together with the characterization of the e-variables `dQ_m/dP_m` for the
family of `ρ` (`LMLExplore.EValues.Numeraire.SimpleEVariable`), which closes the loop, they are the
equivalent conditions of [GLHBdJ24, Theorem 1].

1. At each mean of the family of `ν`, the covariance of `T` under `Q_m` is at most that under `P_m`
   in the Loewner order.
2. `⟪η_ρ(m) - η_ρ(m'), m - m'⟫ ≤ ⟪η_ν(m) - η_ν(m'), m - m'⟫` for all means `m`, `m'`.
3. `KL(P_m, P_m') ≤ KL(Q_m, Q_m')` for all means `m`, `m'`.
4. `∫ exp ⟪η, T⟫ dQ_m ≤ ∫ exp ⟪η, T⟫ dP_m` for every mean `m` and every `η`, as values in `[0, ∞]`.

## Main statements

* `MeasureTheory.Measure.inner_vecNatParam_sub_le_of_variance_le`: 1 implies 2.
* `MeasureTheory.Measure.klDiv_vecNatParam_le_of_inner_vecNatParam_sub_le`: 2 implies 3.
* `MeasureTheory.Measure.lintegral_ofReal_exp_inner_le_of_klDiv_le`: 3 implies 4, when the set
  `TauCeti.naturalParameterSpace ν T` is open or contains `η_ν(m) + η` as soon as
  `TauCeti.naturalParameterSpace ρ T` contains `η_ρ(m) + η`.

## Implementation notes

The covariance matrix is compared through its quadratic form `u ↦ Var[⟪u, T⟫]`.

[GLHBdJ24, Theorem 1] assumes that `TauCeti.naturalParameterSpace ν T` contains `η_ν(m) + η`
whenever `TauCeti.naturalParameterSpace ρ T` contains `η_ρ(m) + η`. When
`TauCeti.naturalParameterSpace ν T` is open, this follows from the comparison of the relative
entropies. Indeed, along the segment from `0` to `η`, statement 4 holds as long as the segment stays
in the domain, with a bound that depends only on `ρ`; by Fatou's lemma, the segment cannot leave an
open domain.

## References

* [GLHBdJ24] P. Grünwald, T. Lardy, Y. Hao, S. K. Bar-Lev and M. de Jong, *Optimal e-values for
  exponential families: the simple case*, arXiv:2404.19465v2.
-/

public section

open ProbabilityTheory InformationTheory Set Filter Real TauCeti
open scoped ENNReal Topology RealInnerProductSpace

namespace MeasureTheory.Measure

variable {𝓧 E : Type*} {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ρ ν : Measure 𝓧} {T : 𝓧 → E} {η η' m m' u : E}

/-! ### From the covariances to the natural parameters -/

/-- If the covariance of the statistic under a member of the family of `ν` is at most that under a
member of the family of `ρ`, the inverses of the derivatives of the mean maps compare in the
reverse order, as quadratic forms. -/
private lemma inner_inverse_fderiv_vecMeanMap_le
    (hν : IsMinimalExponentialFamily ν T) (hη : η ∈ interior (naturalParameterSpace ρ T))
    (hη' : η' ∈ interior (naturalParameterSpace ν T))
    (h : ∀ u, Var[fun x ↦ ⟪u, T x⟫; exponentialFamilyMeasure ν T η'] ≤
      Var[fun x ↦ ⟪u, T x⟫; exponentialFamilyMeasure ρ T η]) (u : E) :
    ⟪(fderiv ℝ (ρ.vecMeanMap T) η).inverse u, u⟫ ≤
      ⟪(fderiv ℝ (ν.vecMeanMap T) η').inverse u, u⟫ := by
  have h_symm {κ : Measure 𝓧} {θ : E} (hθ : θ ∈ interior (naturalParameterSpace κ T)) :
      (fderiv ℝ (κ.vecMeanMap T) θ).IsSymmetric := fun x y ↦ by
    rw [ContinuousLinearMap.coe_coe, ← real_inner_comm x, inner_fderiv_vecMeanMap hθ,
      inner_fderiv_vecMeanMap hθ, covariance_comm]
  have h_pos : (fderiv ℝ (ν.vecMeanMap T) η').IsPositive :=
    (ContinuousLinearMap.isPositive_iff _).2 ⟨h_symm hη', fun x ↦ by
      rw [inner_fderiv_vecMeanMap_self hη']
      exact variance_nonneg _ _⟩
  have h_le : (1 : ℝ) • fderiv ℝ (ν.vecMeanMap T) η' ≤ fderiv ℝ (ρ.vecMeanMap T) η := by
    rw [one_smul, ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
    refine ⟨(h_symm hη).sub (h_symm hη'), fun x ↦ ?_⟩
    rw [_root_.sub_apply, inner_sub_left, inner_fderiv_vecMeanMap_self hη,
      inner_fderiv_vecMeanMap_self hη']
    exact sub_nonneg.2 (h x)
  have h_unit := ContinuousLinearMap.isInvertible_iff_isUnit.1
    (isInvertible_fderiv_vecMeanMap hν hη')
  simpa [ContinuousLinearMap.ringInverse_eq_inverse, real_inner_comm u] using
    h_pos.mul_inner_ringInverse_le_of_smul_le h_unit one_pos h_le u

/-- **From the covariances to the natural parameters.** Let the families of `ρ` and `ν` with the
statistic `T` be minimal, with the means of the second forming a convex set, included in that of
the means of the first. If, at every mean of the family of `ν`, the variance of each `⟪u, T⟫`
under the member of the family of `ν` is at most that under the member of the family of `ρ`, then
`⟪η_ρ(m) - η_ρ(m'), m - m'⟫ ≤ ⟪η_ν(m) - η_ν(m'), m - m'⟫` for all means `m`, `m'` of the family of
`ν`. It is one implication of [GLHBdJ24, Theorem 1]. -/
theorem inner_vecNatParam_sub_le_of_variance_le (hρ : IsMinimalExponentialFamily ρ T)
    (hν : IsMinimalExponentialFamily ν T) (hconv : Convex ℝ (ν.vecExpFamilyMeans T))
    (hsub : ν.vecExpFamilyMeans T ⊆ ρ.vecExpFamilyMeans T)
    (h : ∀ m ∈ ν.vecExpFamilyMeans T, ∀ u,
      Var[fun x ↦ ⟪u, T x⟫; exponentialFamilyMeasure ν T (ν.vecNatParam T m)] ≤
        Var[fun x ↦ ⟪u, T x⟫; exponentialFamilyMeasure ρ T (ρ.vecNatParam T m)])
    (hm : m ∈ ν.vecExpFamilyMeans T) (hm' : m' ∈ ν.vecExpFamilyMeans T) :
    ⟪ρ.vecNatParam T m - ρ.vecNatParam T m', m - m'⟫ ≤
      ⟪ν.vecNatParam T m - ν.vecNatParam T m', m - m'⟫ := by
  have h_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hconv.lineMap_mem hm' hm ht
  have h_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := HasDerivAt.inner ℝ
    (((hasFDerivAt_vecNatParam hν (h_mem t ht)).sub
      (hasFDerivAt_vecNatParam hρ (hsub (h_mem t ht)))).comp_hasDerivAt t
        AffineMap.hasDerivAt_lineMap)
    (hasDerivAt_const t (m - m'))
  have h_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht ↦ (h_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
  · have h01 := h_mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [Function.comp_apply, Pi.sub_apply, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, inner_sub_left] at h01 ⊢
    linarith
  · have ht' := interior_subset ht
    simpa [inner_sub_left] using inner_inverse_fderiv_vecMeanMap_le hν
      (vecNatParam_mem_interior_naturalParameterSpace (hsub (h_mem t ht')))
      (vecNatParam_mem_interior_naturalParameterSpace (h_mem t ht')) (h _ (h_mem t ht')) (m - m')

/-! ### From the natural parameters to the relative entropies -/

/-- **From the natural parameters to the relative entropies.** Let the families of `ρ` and `ν` with
the statistic `T` be minimal, with the means of the second forming a convex set, included in that
of the means of the first, and let `m'` be a mean of the family of `ν`. If
`⟪η_ρ(m) - η_ρ(m'), m - m'⟫ ≤ ⟪η_ν(m) - η_ν(m'), m - m'⟫` for every mean `m` of the family of `ν`,
then the relative entropy between the members of means `m` and `m'` is at most as large in the
family of `ρ` as in that of `ν`. It is one implication of [GLHBdJ24, Theorem 1]. -/
theorem klDiv_vecNatParam_le_of_inner_vecNatParam_sub_le (hρ : IsMinimalExponentialFamily ρ T)
    (hν : IsMinimalExponentialFamily ν T) (hconv : Convex ℝ (ν.vecExpFamilyMeans T))
    (hsub : ν.vecExpFamilyMeans T ⊆ ρ.vecExpFamilyMeans T) (hm' : m' ∈ ν.vecExpFamilyMeans T)
    (h : ∀ m ∈ ν.vecExpFamilyMeans T, ⟪ρ.vecNatParam T m - ρ.vecNatParam T m', m - m'⟫ ≤
      ⟪ν.vecNatParam T m - ν.vecNatParam T m', m - m'⟫)
    (hm : m ∈ ν.vecExpFamilyMeans T) :
    klDiv (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m))
        (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m')) ≤
      klDiv (exponentialFamilyMeasure ν T (ν.vecNatParam T m))
        (exponentialFamilyMeasure ν T (ν.vecNatParam T m')) := by
  have h_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := hconv.lineMap_mem hm' hm ht
  have hνm' := interior_subset (vecNatParam_mem_interior_naturalParameterSpace hm')
  have hρm' := interior_subset (vecNatParam_mem_interior_naturalParameterSpace (hsub hm'))
  have h_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    ((hasGradientAt_toReal_klDiv_vecNatParam hν (h_mem t ht) hνm').hasFDerivAt.sub
      (hasGradientAt_toReal_klDiv_vecNatParam hρ
        (hsub (h_mem t ht)) hρm').hasFDerivAt).comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have h_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht ↦ (h_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h_deriv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
  · have h01 := h_mono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
    simp only [Function.comp_apply, Pi.sub_apply, AffineMap.lineMap_apply_zero, klDiv_self,
      ENNReal.toReal_zero, sub_self, AffineMap.lineMap_apply_one, sub_nonneg] at h01
    refine (ENNReal.toReal_le_toReal ?_ ?_).1 h01
    · simp [klDiv_exponentialFamilyMeasure
        (vecNatParam_mem_interior_naturalParameterSpace (hsub hm)) hρm']
    · simp [klDiv_exponentialFamilyMeasure (vecNatParam_mem_interior_naturalParameterSpace hm) hνm']
  · have ht' := interior_subset ht
    rw [interior_Icc] at ht
    have h' := h _ (h_mem t ht')
    rw [← vsub_eq_sub _ m', AffineMap.lineMap_vsub_left, vsub_eq_sub, inner_smul_right,
      inner_smul_right] at h'
    simpa only [_root_.sub_apply, InnerProductSpace.toDual_apply_apply, sub_nonneg]
      using le_of_mul_le_mul_left h' ht.1

/-! ### From the relative entropies to the exponential moments -/

/-- The comparison of the relative entropies to the members of mean `m` implies that of the
cumulant generating functions of `T` under these members, at a point `η` of both domains, interior
to that of `ν`. -/
private lemma logPartition_sub_le_of_klDiv_le [NeZero ρ] (hν : IsMinimalExponentialFamily ν T)
    (hsub : ν.vecExpFamilyMeans T ⊆ ρ.vecExpFamilyMeans T) (hm : m ∈ ν.vecExpFamilyMeans T)
    (h : ∀ m' ∈ ν.vecExpFamilyMeans T,
      klDiv (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m'))
          (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m)) ≤
        klDiv (exponentialFamilyMeasure ν T (ν.vecNatParam T m'))
          (exponentialFamilyMeasure ν T (ν.vecNatParam T m)))
    (hηρ : ρ.vecNatParam T m + η ∈ naturalParameterSpace ρ T)
    (hην : ν.vecNatParam T m + η ∈ interior (naturalParameterSpace ν T)) :
    logPartition ν T (ν.vecNatParam T m + η) - logPartition ν T (ν.vecNatParam T m) ≤
      logPartition ρ T (ρ.vecNatParam T m + η) - logPartition ρ T (ρ.vecNatParam T m) := by
  have hm' := vecMeanMap_mem_vecExpFamilyMeans hην
  set m' := ν.vecMeanMap T (ν.vecNatParam T m + η)
  have hνm' : ν.vecNatParam T m' = ν.vecNatParam T m + η := vecNatParam_vecMeanMap hν hην
  have hρm' := vecNatParam_mem_interior_naturalParameterSpace (hsub hm')
  have hνm := interior_subset (vecNatParam_mem_interior_naturalParameterSpace hm)
  have := isProbabilityMeasure_exponentialFamilyMeasure (interior_subset hρm')
  have h1 := (ofReal_inner_sub_logPartition_le_klDiv
    ((memLp_exponentialFamilyMeasure hρm' 1).integrable le_rfl)
    (interior_subset (vecNatParam_mem_interior_naturalParameterSpace (hsub hm))) hηρ).trans
      (h m' hm')
  rw [hνm', ← vecMeanMap_def, vecMeanMap_vecNatParam (hsub hm')] at h1
  have h2 := ENNReal.toReal_mono (by simp [klDiv_exponentialFamilyMeasure hην hνm]) h1
  rw [ENNReal.toReal_ofReal', toReal_klDiv_exponentialFamilyMeasure hην hνm, ← vecMeanMap_def] at h2
  have h3 := (le_max_left _ _).trans h2
  simp only [add_sub_cancel_left, sub_add_cancel_left, inner_neg_right, real_inner_comm η] at h3
  linarith

/-- The comparison of the relative entropies to the members of mean `m` implies, for `s ∈ [0, 1]`
such that `η_ν(m) + s • η` is interior to the domain of `ν`, that the exponential moment of
`⟪s • η, T⟫` under the member of the family of `ν` is at most `exp (s L)`, where
`L = ψ_ρ(η_ρ(m) + η) - ψ_ρ(η_ρ(m))` with `ψ_ρ` the log-partition function of `ρ`. -/
private lemma lintegral_ofReal_exp_inner_smul_le_of_klDiv_le [NeZero ρ] [NeZero ν]
    (hν : IsMinimalExponentialFamily ν T) (hsub : ν.vecExpFamilyMeans T ⊆ ρ.vecExpFamilyMeans T)
    (hm : m ∈ ν.vecExpFamilyMeans T)
    (h : ∀ m' ∈ ν.vecExpFamilyMeans T,
      klDiv (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m'))
          (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m)) ≤
        klDiv (exponentialFamilyMeasure ν T (ν.vecNatParam T m'))
          (exponentialFamilyMeasure ν T (ν.vecNatParam T m)))
    (hηρ : ρ.vecNatParam T m + η ∈ naturalParameterSpace ρ T) {s : ℝ} (hs01 : s ∈ Icc (0 : ℝ) 1)
    (hs : ν.vecNatParam T m + s • η ∈ interior (naturalParameterSpace ν T)) :
    ∫⁻ x, ENNReal.ofReal (exp ⟪s • η, T x⟫) ∂(exponentialFamilyMeasure ν T (ν.vecNatParam T m)) ≤
      ENNReal.ofReal (exp (s * (logPartition ρ T (ρ.vecNatParam T m + η) -
        logPartition ρ T (ρ.vecNatParam T m)))) := by
  have hρm := interior_subset (vecNatParam_mem_interior_naturalParameterSpace (hsub hm))
  have h_eq : (1 - s) • ρ.vecNatParam T m + s • (ρ.vecNatParam T m + η) =
      ρ.vecNatParam T m + s • η := by module
  have h_mem := convex_naturalParameterSpace ρ T hρm hηρ (sub_nonneg.2 hs01.2) hs01.1
    (sub_add_cancel 1 s)
  have h_conv := (convexOn_logPartition ρ T).2 hρm hηρ (sub_nonneg.2 hs01.2) hs01.1
    (sub_add_cancel 1 s)
  rw [h_eq] at h_mem h_conv
  rw [lintegral_ofReal_exp_inner_exponentialFamilyMeasure
    (interior_subset (vecNatParam_mem_interior_naturalParameterSpace hm)) (interior_subset hs)]
  gcongr
  refine (logPartition_sub_le_of_klDiv_le hν hsub hm h h_mem hs).trans ?_
  simp only [smul_eq_mul] at h_conv
  linarith

/-- **From the relative entropies to the exponential moments.** Let the family of `ν` with the
statistic `T` be minimal, with means that are all means of the family of `ρ ≠ 0`, and let `m` be
one of them. If the relative entropy from the member of any mean `m'` to that of mean `m` is at most
as large in the family of `ρ` as in that of `ν`, then the exponential moment of `⟪η, T⟫` under the
member of mean `m` of the family of `ν` is at most that of the family of `ρ`. This holds for every
`η` when `naturalParameterSpace ν T` is open, and otherwise for those that satisfy the inclusion of
the canonical parameters. It is one implication of [GLHBdJ24, Theorem 1]. -/
theorem lintegral_ofReal_exp_inner_le_of_klDiv_le [NeZero ρ]
    (hν : IsMinimalExponentialFamily ν T) (hsub : ν.vecExpFamilyMeans T ⊆ ρ.vecExpFamilyMeans T)
    (hm : m ∈ ν.vecExpFamilyMeans T)
    (hinc : IsOpen (naturalParameterSpace ν T) ∨
      (ρ.vecNatParam T m + η ∈ naturalParameterSpace ρ T →
        ν.vecNatParam T m + η ∈ naturalParameterSpace ν T))
    (h : ∀ m' ∈ ν.vecExpFamilyMeans T,
      klDiv (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m'))
          (exponentialFamilyMeasure ρ T (ρ.vecNatParam T m)) ≤
        klDiv (exponentialFamilyMeasure ν T (ν.vecNatParam T m'))
          (exponentialFamilyMeasure ν T (ν.vecNatParam T m))) :
    ∫⁻ x, ENNReal.ofReal (exp ⟪η, T x⟫) ∂(exponentialFamilyMeasure ν T (ν.vecNatParam T m)) ≤
      ∫⁻ x, ENNReal.ofReal (exp ⟪η, T x⟫) ∂(exponentialFamilyMeasure ρ T (ρ.vecNatParam T m)) := by
  rcases eq_zero_or_neZero ν with rfl | hν0
  · simp
  have hνm := vecNatParam_mem_interior_naturalParameterSpace hm
  have hρm := interior_subset (vecNatParam_mem_interior_naturalParameterSpace (hsub hm))
  have hθ := interior_subset hνm
  have hTρ := aestronglyMeasurable_of_mem_interior_naturalParameterSpace
    (vecNatParam_mem_interior_naturalParameterSpace (hsub hm))
  have hTν := aestronglyMeasurable_of_mem_interior_naturalParameterSpace hνm
  rcases eq_or_ne
    (∫⁻ x, ENNReal.ofReal (exp ⟪η, T x⟫) ∂(exponentialFamilyMeasure ρ T (ρ.vecNatParam T m))) ∞
    with h_top | h_top
  · rw [h_top]
    exact le_top
  have hηρ := (lintegral_ofReal_exp_inner_exponentialFamilyMeasure_ne_top_iff hTρ hρm).1 h_top
  set θ := ν.vecNatParam T m
  set θ' := ρ.vecNatParam T m
  set L := logPartition ρ T (θ' + η) - logPartition ρ T θ'
  let S : Set ℝ := {s | ∫⁻ x, ENNReal.ofReal (exp ⟪s • η, T x⟫) ∂(exponentialFamilyMeasure ν T θ) ≤
    ENNReal.ofReal (exp (s * L))}
  -- Step 1: `S` contains the `s ∈ [0, 1]` such that `θ + s • η` is interior.
  have h_int {s : ℝ} (hs01 : s ∈ Icc (0 : ℝ) 1)
      (hs : θ + s • η ∈ interior (naturalParameterSpace ν T)) : s ∈ S :=
    lintegral_ofReal_exp_inner_smul_le_of_klDiv_le hν hsub hm h hηρ hs01 hs
  -- Step 2: `S` is closed, by Fatou's lemma.
  have hS : IsClosed S :=
    (lowerSemicontinuous_lintegral_ofReal_exp_inner
      (hTν.mono_ac
        (exponentialFamilyMeasure_absolutelyContinuous ν T θ))).isClosed_epigraph.preimage
      ((by fun_prop : Continuous fun s : ℝ ↦ s • η).prodMk
        (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun s : ℝ ↦ exp (s * L))))
  -- Step 3: `S` contains `1`, by continuous induction on `[0, 1]`.
  have h1 : (1 : ℝ) ∈ S := by
    refine (hS.inter isClosed_Icc).Icc_subset_of_forall_exists_gt
      (h_int (left_mem_Icc.2 zero_le_one) (by simpa using hνm)) (fun s ⟨hs, hs01⟩ y hy ↦ ?_)
      (right_mem_Icc.2 zero_le_one)
    have hsν : θ + s • η ∈ naturalParameterSpace ν T :=
      (lintegral_ofReal_exp_inner_exponentialFamilyMeasure_ne_top_iff hTν hθ).1
        (hs.trans_lt ENNReal.ofReal_lt_top).ne
    suffices h_ev : ∀ᶠ t in 𝓝[>] s, θ + t • η ∈ interior (naturalParameterSpace ν T) by
      obtain ⟨t, ht, hty, ht1⟩ := (h_ev.and (inter_mem (Ioc_mem_nhdsGT hy)
        (Ioc_mem_nhdsGT hs01.2))).exists
      exact ⟨t, h_int ⟨hs01.1.trans ht1.1.le, ht1.2⟩ ht, hty⟩
    rcases hinc with hinc | hinc
    · rw [hinc.interior_eq]
      have h_cont : Continuous fun t : ℝ ↦ θ + t • η := by fun_prop
      exact (h_cont.continuousAt.eventually_mem (hinc.mem_nhds hsν)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hs01.2] with t ht
      have := (convex_naturalParameterSpace ν T).combo_interior_self_mem_interior hνm (hinc hηρ)
        (sub_pos.2 ht.2) (hs01.1.trans ht.1.le) (sub_add_cancel 1 t)
      convert this using 1
      module
  rw [mem_ofPred_eq, one_smul, one_mul,
    ← lintegral_ofReal_exp_inner_exponentialFamilyMeasure hρm hηρ] at h1
  exact h1

end MeasureTheory.Measure
