/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.Simplex
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments
import TauCeti.Probability.Distributions.Dirichlet.Beta

/-!
# Dirichlet laws on the simplex of `ι → ℝ`

Tau Ceti's Dirichlet law `TauCeti.Probability.dirichletMeasure a` with concentration vector
`a : ι → ℝ` is a measure on `EuclideanSpace ℝ ι`. This file transports it to the plain function
space `ι → ℝ` along `WithLp.ofLp`, where it is a probability measure concentrated on
`LMLExplore.simplex ι` with the same mixed moments
`∫ ∏ i, x i ^ k i = Γ(∑ i, a i) / Γ(∑ i, a i + ∑ i, k i) * ∏ i, Γ(a i + k i) / Γ(a i)`.
Priors on the probability vectors, such as those of Cover's universal portfolio, are measures on
`ι → ℝ` concentrated on the simplex. The Dirichlet law with all concentration parameters equal to
`1` is the uniform law on the simplex.

## Main definitions

* `LMLExplore.dirichletMeasurePi a`: the Dirichlet law with concentration vector `a`, as a measure
  on `ι → ℝ`.

## Main statements

* `LMLExplore.isProbabilityMeasure_dirichletMeasurePi`: it is a probability measure for a nonempty
  index type and positive concentration parameters.
* `LMLExplore.ae_mem_simplex_dirichletMeasurePi`: it is concentrated on the simplex.
* `LMLExplore.integral_prod_pow_dirichletMeasurePi`: its mixed moments.
* `LMLExplore.dirichletMeasurePi_fin_two`: on two coordinates, it is the image of a beta law by
  `v ↦ (v, 1 - v)`.
-/

public section

open MeasureTheory TauCeti.Probability

namespace LMLExplore

variable {ι : Type*} [Fintype ι]

/-- The **Dirichlet law** with concentration vector `a`, as a measure on `ι → ℝ`: the image of Tau
Ceti's `TauCeti.Probability.dirichletMeasure a` on `EuclideanSpace ℝ ι` by `WithLp.ofLp`. It is the
zero measure if `ι` is empty or some `a i` is nonpositive. -/
noncomputable def dirichletMeasurePi (a : ι → ℝ) : Measure (ι → ℝ) :=
  (dirichletMeasure a).map WithLp.ofLp

lemma dirichletMeasurePi_def (a : ι → ℝ) :
    dirichletMeasurePi a = (dirichletMeasure a).map WithLp.ofLp := (rfl)

/-- The Dirichlet law is a probability measure for a nonempty index type and positive
concentration parameters. -/
lemma isProbabilityMeasure_dirichletMeasurePi [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    IsProbabilityMeasure (dirichletMeasurePi a) := by
  have := isProbabilityMeasure_dirichletMeasure ha
  rw [dirichletMeasurePi_def]
  exact (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_ofLp 2 _).aemeasurable).2 this

/-- The integral against the Dirichlet law on `ι → ℝ` is the integral of the composition with
`WithLp.ofLp` against the Dirichlet law on `EuclideanSpace ℝ ι`. -/
lemma integral_dirichletMeasurePi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → ℝ) (f : (ι → ℝ) → E) :
    ∫ x, f x ∂dirichletMeasurePi a = ∫ x, f (WithLp.ofLp x) ∂dirichletMeasure a := by
  rw [dirichletMeasurePi_def, ← MeasurableEquiv.coe_toLp_symm,
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding.integral_map]

/-- The Dirichlet law is concentrated on the simplex. -/
lemma ae_mem_simplex_dirichletMeasurePi (a : ι → ℝ) :
    ∀ᵐ x ∂dirichletMeasurePi a, x ∈ simplex ι := by
  rw [dirichletMeasurePi_def, ← MeasurableEquiv.coe_toLp_symm,
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding.ae_map_iff]
  filter_upwards [ae_pos_dirichletMeasure (a := a), ae_sum_eq_one_dirichletMeasure (a := a)]
    with x hx hsum
  exact mem_simplex_iff.2 ⟨fun i ↦ (hx i).le, hsum⟩

/-- **The mixed moments of the Dirichlet law**: for positive concentration parameters `a i` and
natural exponents `k i`,
`∫ ∏ i, x i ^ k i = Γ(∑ i, a i) / Γ(∑ i, a i + ∑ i, k i) * ∏ i, Γ(a i + k i) / Γ(a i)`. -/
lemma integral_prod_pow_dirichletMeasurePi {a : ι → ℝ} (ha : ∀ i, 0 < a i) (k : ι → ℕ) :
    ∫ x, ∏ i, x i ^ k i ∂dirichletMeasurePi a =
      Real.Gamma (∑ i, a i) / Real.Gamma (∑ i, a i + ∑ i, (k i : ℝ)) *
        ∏ i, Real.Gamma (a i + k i) / Real.Gamma (a i) := by
  rw [integral_dirichletMeasurePi]
  exact integral_prod_pow_dirichletMeasure ha k

/-- **The Dirichlet law on two coordinates**: for positive concentration parameters, it is the image
of the law `Beta(a 0, a 1)` by `v ↦ (v, 1 - v)`. -/
lemma dirichletMeasurePi_fin_two {a : Fin 2 → ℝ} (ha : ∀ i, 0 < a i) :
    dirichletMeasurePi a = (ProbabilityTheory.betaMeasure (a 0) (a 1)).map fun v ↦ ![v, 1 - v] := by
  rw [dirichletMeasurePi_def, dirichletMeasure_fin_two_eq_map_betaMeasure ha,
    Measure.map_map (WithLp.measurable_ofLp 2 _) (by fun_prop)]
  simp [Function.comp_def]

end LMLExplore
