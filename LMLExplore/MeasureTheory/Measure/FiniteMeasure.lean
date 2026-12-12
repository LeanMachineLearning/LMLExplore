/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.TietzeExtension

/-!
# The mass and the integrals of finite measures

The total mass `MeasureTheory.FiniteMeasure.mass` is the real measure of the whole space. It is
additive and commutes with scalar multiplication. For the topology of weak convergence, the
integral of a function that is continuous and bounded on a closed set `s` of a normal space is
continuous on the set of the finite measures carried by `s`, although the function need not be
continuous outside of `s`. On a compact pseudo-metrizable space, the finite Borel measures inject
continuously into `ℕ → ℝ≥0`, so that their compact sets are metrizable.

## Main statements

* `MeasureTheory.FiniteMeasure.measureReal_univ_eq_mass`: the real measure of the whole space is
  the mass.
* `MeasureTheory.FiniteMeasure.mass_add`: the mass of a sum is the sum of the masses.
* `MeasureTheory.FiniteMeasure.mass_smul`: the mass of `c • μ` is `c • μ.mass`.
* `MeasureTheory.FiniteMeasure.continuousOn_integral_of_continuousOn`: for `f` continuous and
  bounded on a closed set `s`, `μ ↦ ∫ x, f x ∂μ` is continuous on the set of the finite measures
  carried by `s`.
* `MeasureTheory.FiniteMeasure.exists_continuous_injective_nat_nnreal`: on a compact
  pseudo-metrizable space with its Borel σ-algebra, there is a continuous injective map from the
  finite measures to `ℕ → ℝ≥0`.

## Implementation notes

`continuousOn_integral_of_continuousOn` generalizes the step of
`EValuesResearch/Results/DesignWeak.lean` (commit `cb8238f`) in the paper project
`RemyDegenne/evalues_research` that the mean of a law on `[0, 1]` is continuous in the law, with
the Tietze extension theorem instead of the projection onto `[0, 1]`.

`exists_continuous_injective_nat_nnreal` integrates against a dense sequence of the separable space
of the bounded continuous functions with values in `ℝ≥0`; a finite measure is determined by these
integrals, which are Lipschitz in the function.
-/

public section

open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

-- `high`: the simp lemma `measureReal_eq_coe_coeFn` would otherwise rewrite the left-hand side.
/-- The real measure of the whole space under a finite measure is its mass. -/
@[simp high]
theorem measureReal_univ_eq_mass (μ : FiniteMeasure Ω) :
    (μ : Measure Ω).real Set.univ = μ.mass := by
  rw [measureReal_eq_coe_coeFn, mass]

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

/-- On a compact pseudo-metrizable space with its Borel σ-algebra, there is a continuous injective
map from the finite measures, with the topology of weak convergence, to `ℕ → ℝ≥0`. In particular,
compact sets of finite measures are metrizable. -/
theorem exists_continuous_injective_nat_nnreal [TopologicalSpace Ω] [CompactSpace Ω]
    [TopologicalSpace.PseudoMetrizableSpace Ω] [BorelSpace Ω] :
    ∃ Φ : FiniteMeasure Ω → ℕ → ℝ≥0, Continuous Φ ∧ Function.Injective Φ := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Ω
  -- the bounded continuous functions are separable, as the continuous functions are
  have e := ContinuousMap.isometryEquivBoundedOfCompact Ω ℝ≥0
  have : TopologicalSpace.SeparableSpace (Ω →ᵇ ℝ≥0) :=
    e.surjective.denseRange.separableSpace e.continuous
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Ω →ᵇ ℝ≥0)
  refine ⟨fun μ n ↦ μ.testAgainstNN (u n),
    continuous_pi fun n ↦ continuous_testAgainstNN_eval (u n), fun μ ν h ↦ ?_⟩
  -- the integrals against `μ` and `ν` are continuous in the function and agree on `u`
  have heq := hu.equalizer μ.testAgainstNN_lipschitz.continuous ν.testAgainstNN_lipschitz.continuous
    (funext fun n ↦ congrFun h n)
  refine ext_of_forall_lintegral_eq fun f ↦ ?_
  rw [← testAgainstNN_coe_eq, ← testAgainstNN_coe_eq, congrFun heq f]

end MeasureTheory.FiniteMeasure
