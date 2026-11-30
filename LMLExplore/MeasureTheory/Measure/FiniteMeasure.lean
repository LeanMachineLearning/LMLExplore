/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.TietzeExtension

/-!
# The mass and the integrals of finite measures

The total mass `MeasureTheory.FiniteMeasure.mass` is additive and commutes with scalar
multiplication. For the topology of weak convergence, the integral of a function that is
continuous and bounded on a closed set `s` of a normal space is continuous on the set of the finite
measures carried by `s`, although the function need not be continuous outside of `s`.

## Main statements

* `MeasureTheory.FiniteMeasure.mass_add`: the mass of a sum is the sum of the masses.
* `MeasureTheory.FiniteMeasure.mass_smul`: the mass of `c • μ` is `c • μ.mass`.
* `MeasureTheory.FiniteMeasure.continuousOn_integral_of_continuousOn`: for `f` continuous and
  bounded on a closed set `s`, `μ ↦ ∫ x, f x ∂μ` is continuous on the set of the finite measures
  carried by `s`.

## Implementation notes

`continuousOn_integral_of_continuousOn` generalizes the step of
`EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research` that the mean of a law on `[0, 1]` is continuous in the law, with
the Tietze extension theorem instead of the projection onto `[0, 1]`.
-/

public section

open scoped NNReal ENNReal Topology

namespace MeasureTheory.FiniteMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mass of a sum of finite measures is the sum of their masses. -/
@[simp]
theorem mass_add (μ ν : FiniteMeasure Ω) : (μ + ν).mass = μ.mass + ν.mass := by
  rw [← ENNReal.coe_inj]
  push_cast
  simp only [ennreal_mass, toMeasure_add, add_apply]

/-- The mass of a scalar multiple of a finite measure. -/
@[simp]
theorem mass_smul {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0]
    [IsScalarTower R ℝ≥0 ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) (μ : FiniteMeasure Ω) :
    (c • μ).mass = c • μ.mass := by
  rw [← ENNReal.coe_inj, ENNReal.coe_smul, ennreal_mass, ennreal_mass, toMeasure_smul,
    smul_apply]

/-- **Continuity of integrals on the finite measures carried by a closed set.** Let `f` be a real
function that is continuous and bounded on a closed set `s` of a normal space. For the topology of
weak convergence, `μ ↦ ∫ x, f x ∂μ` is continuous on the set of the finite measures carried by
`s`. -/
theorem continuousOn_integral_of_continuousOn [TopologicalSpace Ω] [NormalSpace Ω]
    [OpensMeasurableSpace Ω] {s : Set Ω} (hs : IsClosed s) {f : Ω → ℝ} (hf : ContinuousOn f s)
    (hfs : Bornology.IsBounded (f '' s)) :
    ContinuousOn (fun μ : FiniteMeasure Ω ↦ ∫ x, f x ∂(μ : Measure Ω))
      {μ | ∀ᵐ x ∂(μ : Measure Ω), x ∈ s} := by
  -- extend the restriction of `f` to `s` to a bounded continuous function `g`
  obtain ⟨C, hC⟩ := hfs.exists_norm_le
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed
    (BoundedContinuousFunction.ofNormedAddCommGroup (s.domRestrict f) hf.domRestrict C
      fun x ↦ hC _ (Set.mem_image_of_mem f x.property)) hs
  refine (continuous_integral_boundedContinuousFunction g).continuousOn.congr
    fun μ hμ ↦ integral_congr_ae ?_
  filter_upwards [hμ] with x hx
  simpa using (DFunLike.congr_fun hg ⟨x, hx⟩).symm

end MeasureTheory.FiniteMeasure
