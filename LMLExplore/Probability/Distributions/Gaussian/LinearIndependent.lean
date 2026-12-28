/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LMLExplore.Probability.Independence.LinearIndependent

/-!
# Independent Gaussian vectors are linearly independent

A Gaussian vector `X` of a finite-dimensional space is nondegenerate if no nonzero linear form of
`X` has variance zero. The law of such a vector does not charge the proper affine subspaces. By the
results of `LMLExplore.Probability.Independence.LinearIndependent`, independent nondegenerate
Gaussian vectors, with any means and covariances, are almost surely linearly independent if their
number is at most the dimension.

## Main statements

* `ProbabilityTheory.HasGaussianLaw.ae_notMem_affineSubspace`: a nondegenerate Gaussian vector is
  almost surely outside a given proper affine subspace.
* `ProbabilityTheory.iIndepFun.ae_linearIndependent_sumElim_of_hasGaussianLaw`: a fixed linearly
  independent family and independent nondegenerate Gaussian vectors are almost surely linearly
  independent, if the total number of vectors is at most the dimension.
* `ProbabilityTheory.iIndepFun.ae_linearIndependent_of_hasLaw_stdGaussian`: `k` independent
  standard Gaussian vectors of a Euclidean space of dimension at least `k` are almost surely
  linearly independent.

## Implementation notes

Adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/LinearIndependent.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the vectors are standard.
-/

public section

open MeasureTheory Module

namespace ProbabilityTheory

variable {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A real Gaussian variable of nonzero variance is almost surely different from a given number. -/
theorem HasGaussianLaw.ae_ne {X : Ω → ℝ} (hX : HasGaussianLaw X P) (hvar : Var[X; P] ≠ 0) (c : ℝ) :
    ∀ᵐ ω ∂P, X ω ≠ c := by
  have := nullSingletonClass_gaussianReal (μ := P[X]) (v := Var[X; P].toNNReal)
    (Real.toNNReal_pos.2 ((variance_nonneg X P).lt_of_ne' hvar)).ne'
  rw [← hX.map_eq_gaussianReal] at this
  exact ae_of_ae_map hX.aemeasurable (Measure.ae_ne _ c)

/-- A nondegenerate Gaussian vector of a finite-dimensional space is almost surely outside a given
proper affine subspace. Nondegenerate means that no nonzero linear form of the vector has variance
zero. -/
theorem HasGaussianLaw.ae_notMem_affineSubspace [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Ω → E} (hX : HasGaussianLaw X P)
    (hvar : ∀ L : StrongDual ℝ E, L ≠ 0 → Var[L ∘ X; P] ≠ 0) {s : AffineSubspace ℝ E}
    (hs : s ≠ ⊤) : ∀ᵐ ω ∂P, X ω ∉ s := by
  obtain rfl | ⟨p, hp⟩ := s.eq_bot_or_nonempty
  · exact ae_of_all _ fun ω ↦ AffineSubspace.notMem_bot ℝ E (X ω)
  -- a nonzero linear form `L` that is constant on `s`
  obtain ⟨L, hL0, hL⟩ := Submodule.exists_le_ker_of_lt_top s.direction
    (lt_top_iff_ne_top.2 fun h ↦ hs ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨p, hp⟩).1 h))
  filter_upwards [(hX.map L.toContinuousLinearMap).ae_ne (hvar _ (by simpa using hL0)) (L p)]
    with ω hω hωs
  have h := hL (s.vsub_mem_direction hωs hp)
  rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, sub_eq_zero] at h
  exact hω h

/-- A nondegenerate Gaussian vector of a finite-dimensional space is almost surely outside a given
proper subspace. Nondegenerate means that no nonzero linear form of the vector has variance zero. -/
theorem HasGaussianLaw.ae_notMem_submodule [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Ω → E} (hX : HasGaussianLaw X P)
    (hvar : ∀ L : StrongDual ℝ E, L ≠ 0 → Var[L ∘ X; P] ≠ 0) {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    ∀ᵐ ω ∂P, X ω ∉ W := by
  have h : W.toAffineSubspace ≠ ⊤ := fun h ↦
    hW (by simpa using congrArg AffineSubspace.direction h)
  simpa using hX.ae_notMem_affineSubspace hvar h

namespace iIndepFun

variable {ι : Type*} [Fintype ι] {X : ι → Ω → E}

/-- **Independent nondegenerate Gaussian vectors are linearly independent, with a fixed family.**
Let `e` be a finite linearly independent family of a finite-dimensional space, and `X` a finite
family of independent Gaussian vectors, of any means and covariances such that no nonzero linear
form of an `X i` has variance zero. If the total number of vectors is at most the dimension, then
the vectors of `e` and of `X` together are almost surely linearly independent. -/
theorem ae_linearIndependent_sumElim_of_hasGaussianLaw [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ : Type*} [Fintype κ] {e : κ → E} (he : LinearIndependent ℝ e) (hX : iIndepFun X P)
    (hG : ∀ i, HasGaussianLaw (X i) P)
    (hvar : ∀ i (L : StrongDual ℝ E), L ≠ 0 → Var[L ∘ X i; P] ≠ 0)
    (hcard : Fintype.card κ + Fintype.card ι ≤ finrank ℝ E) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (Sum.elim e (X · ω)) :=
  ae_linearIndependent_sumElim he hX (fun i ↦ (hG i).aemeasurable) fun i _ _ hW ↦
    (hG i).ae_notMem_submodule (hvar i)
      (Submodule.lt_top_of_finrank_lt_finrank (hW.trans_le hcard)).ne

/-- **Independent standard Gaussian vectors are linearly independent**: if `k` is at most the
dimension, then `k` independent standard Gaussian vectors are almost surely linearly independent. -/
theorem ae_linearIndependent_of_hasLaw_stdGaussian [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hX : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (stdGaussian E) P)
    (hcard : Fintype.card ι ≤ finrank ℝ E) :
    ∀ᵐ ω ∂P, LinearIndependent ℝ (X · ω) := by
  refine ae_linearIndependent hX (fun i ↦ (hlaw i).aemeasurable) fun i W _ hW ↦
    (hlaw i).hasGaussianLaw.ae_notMem_submodule (fun L hL ↦ ?_)
      (Submodule.lt_top_of_finrank_lt_finrank (hW.trans_le hcard)).ne
  rw [← variance_map (by fun_prop) (hlaw i).aemeasurable, (hlaw i).map_eq,
    variance_dual_stdGaussian]
  simpa using hL

end iIndepFun

end ProbabilityTheory
