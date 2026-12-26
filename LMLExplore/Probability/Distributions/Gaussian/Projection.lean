/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Projection
import LMLExplore.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Orthogonal projections of standard Gaussian vectors

The orthogonal projections of a standard Gaussian vector on a subspace `K` and on its orthogonal
complement `Kᗮ` are independent. This is the case of two complementary subspaces of
`TauCeti.Probability.iIndepFun_orthogonalProjectionOnto_stdGaussian`, which is about indexed
families of pairwise orthogonal subspaces.

The law of independent standard Gaussian vectors of a subspace `W`, seen as vectors of the whole
space, is the law of the projections on `W` of independent standard Gaussian vectors of the whole
space. The same holds for a random subspace, which allows to work on a fixed space.

## Main statements

* `TauCeti.Probability.indepFun_orthogonalProjectionOnto_orthogonal_stdGaussian`: the projections
  on `K` and on `Kᗮ` are independent.
* `ProbabilityTheory.map_coe_pi_stdGaussian_submodule`: the law of independent standard Gaussian
  vectors of a subspace is that of the projections of independent standard Gaussian vectors.
* `ProbabilityTheory.bind_map_coe_pi_stdGaussian_submodule`: the same for a random subspace.

## Implementation notes

The laws of the vectors of a subspace are adapted from
`EValuesResearch/ForLMLExplore/Probability/Distributions/Gaussian/RandomOrthogonal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti.Probability

/-- The orthogonal projections of a standard Gaussian vector on a subspace and on its orthogonal
complement are independent. -/
theorem indepFun_orthogonalProjectionOnto_orthogonal_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℝ E) :
    IndepFun (fun x ↦ K.orthogonalProjectionOnto x) (fun x ↦ Kᗮ.orthogonalProjectionOnto x)
      (stdGaussian E) := by
  have hG := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun
    (K.orthogonalProjectionOnto.prod Kᗮ.orthogonalProjectionOnto)
  refine HasGaussianLaw.indepFun_of_covariance_inner hG fun x y ↦ ?_
  simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [← covarianceBilin_apply_eq_cov IsGaussian.hasGaussianLaw_id.memLp_two,
    covarianceBilin_stdGaussian, innerSL_apply_apply]
  exact K.isOrtho_orthogonal_right.inner_eq x.property y.property

end TauCeti.Probability

namespace ProbabilityTheory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype ι]

/-- The law of independent standard Gaussian vectors of a subspace, as vectors of the whole space,
is the law of the projections of independent standard Gaussian vectors. -/
theorem map_coe_pi_stdGaussian_submodule (W : Submodule ℝ E) :
    (Measure.pi fun _ : ι ↦ stdGaussian W).map (fun w i ↦ (w i : E)) =
      (Measure.pi fun _ : ι ↦ stdGaussian E).map fun z i ↦ W.starProjection (z i) := by
  have h : MeasurePreserving (fun z : E ↦ W.orthogonalProjectionOnto z) (stdGaussian E)
      (stdGaussian W) := ⟨by fun_prop, W.map_orthogonalProjectionOnto_stdGaussian⟩
  rw [← (measurePreserving_pi (fun _ : ι ↦ stdGaussian E) (fun _ ↦ stdGaussian W)
    fun _ ↦ h).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, Submodule.coe_orthogonalProjectionOnto_apply]

/-- The law of independent standard Gaussian vectors of a random subspace is that of the projections
of independent standard Gaussian vectors of the whole space. -/
theorem bind_map_coe_pi_stdGaussian_submodule {α : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {V : α → Submodule ℝ E} (hV : Measurable fun a ↦ (V a).starProjection) :
    μ.bind (fun a ↦ (Measure.pi fun _ : ι ↦ stdGaussian (V a)).map
        fun (w : ι → V a) i ↦ (w i : E)) =
      (μ.prod (Measure.pi fun _ : ι ↦ stdGaussian E)).map
        fun p i ↦ (V p.1).starProjection (p.2 i) := by
  simp only [map_coe_pi_stdGaussian_submodule]
  have h : Measurable fun (p : α × (ι → E)) i ↦ (V p.1).starProjection (p.2 i) :=
    .of_eval fun i ↦ (hV.comp measurable_fst).clm_apply (by fun_prop)
  exact (Measure.map_uncurry_prod_eq_bind_map μ _
    (f := fun a (z : ι → E) i ↦ (V a).starProjection (z i)) h.aemeasurable).symm

end ProbabilityTheory
