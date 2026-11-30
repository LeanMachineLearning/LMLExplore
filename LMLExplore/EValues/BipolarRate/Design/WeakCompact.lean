/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.TestEnvelope
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Basic
import LMLExplore.Topology.Semicontinuity.Berge
import LMLExplore.Topology.Semicontinuity.ENNReal
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# The growth of the designs against instances in a weakly compact set

Finitely many sources `a : α` produce observations in a topological space `𝓧`, and
`α → ProbabilityMeasure 𝓧` carries the product of the topologies of convergence in distribution.
For a set `Λ` of instances and weights `x : α → ℝ≥0`, write
`Ψ_x(κ) = ⨅ ν ∈ Λ, ∑ a, x a * KL(κ a, ν a)` (`ProbabilityTheory.weightedKLInf`), and take as test
functions of every source bounded continuous functions `g i` whose integrals induce the topology
of convergence in distribution, for example all of them (Tau Ceti's
`MeasureTheory.ProbabilityMeasure.isInducing_integral_boundedContinuousFunction`). If `Ψ_x` is
lower semicontinuous at the instance `μ` of probability measures, then its envelope `Ψ^G_x(μ)` on
the boxes of the test functions around `μ` (`ProbabilityTheory.testEnvelope`) is `Ψ_x(μ)`.

Let now `𝓧` be pseudo-metrizable, with its Borel σ-algebra. If the instances of `Λ` are those of a
compact set `K` of `α → ProbabilityMeasure 𝓧`, then `Ψ_x` is lower semicontinuous, and `Ψ_x(μ)` is
positive when every instance of `K` differs from `μ` at a source of positive weight. If they lie in
`K` and `Ψ_x(μ)` is the same for `Λ` and for `K`, then still `Ψ^G_x(μ) = Ψ_x(μ)`
[EVR26, Note 55, Corollary 9]. So if `Ψ_w(μ)` is the same for `Λ` and for `K` at every probability
vector `w`, then the growth of the designs proportional to `x`
(`ProbabilityTheory.designGrowth`) is `D(x) = Ψ_x(μ)` for every `x`, and the rate of the designs
(`ProbabilityTheory.designRate`) is `D* = ⨆ w ∈ Δ, Ψ_w(μ)`.

## Main statements

* `ProbabilityTheory.testEnvelope_eq_weightedKLInf_of_lowerSemicontinuousAt`:
  `Ψ^G_x(μ) = Ψ_x(μ)` where `Ψ_x` is lower semicontinuous at `μ`.
* `ProbabilityTheory.lowerSemicontinuous_weightedKLInf_of_isCompact`: `Ψ_x` is lower
  semicontinuous for a weakly compact set of instances.
* `ProbabilityTheory.weightedKLInf_pos_of_isCompact`: `0 < Ψ_x(μ)` for a weakly compact set of
  instances that all differ from `μ` at a source of positive weight.
* `ProbabilityTheory.testEnvelope_eq_weightedKLInf_of_isCompact`: `Ψ^G_x(μ) = Ψ_x(μ)` for a set
  of instances in a weakly compact set with the same `Ψ_x(μ)`.
* `ProbabilityTheory.designGrowth_eq_weightedKLInf_of_isCompact`: `D(x) = Ψ_x(μ)` for a set of
  instances in a weakly compact set with the same `Ψ_w(μ)` at every probability vector `w`.
* `ProbabilityTheory.designRate_eq_iSup_weightedKLInf_of_isCompact`: `D* = ⨆ w ∈ Δ, Ψ_w(μ)` for a
  set of instances in a weakly compact set with the same `Ψ_w(μ)` at every probability vector `w`
  with rational coordinates.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/DesignWeak.lean` (commit
`cb8238f`) in the paper project `RemyDegenne/evalues_research`, rewritten on the API of
LMLExplore. The lower semicontinuity of `Ψ_x` for a weakly compact set is that of the infimum over
a compact set of a jointly lower semicontinuous function, the weighted relative entropy (Tau Ceti's
`TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure`). The growth and the rate of the designs
use all the bounded continuous functions as test functions, so they need no separability.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 55 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 55, *Classes that are not dominated: attaining the rate and `D*`
  with one procedure*, Corollary 9.
-/

public section

open MeasureTheory InformationTheory Filter TopologicalSpace Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [MeasurableSpace 𝓧]

/-- An instance of probability measures is one of `α → ProbabilityMeasure 𝓧`. -/
private lemma exists_eq_coe_probabilityMeasure (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] :
    ∃ μ' : α → ProbabilityMeasure 𝓧, (fun a ↦ (μ' a : Measure 𝓧)) = μ :=
  ⟨fun a ↦ ⟨μ a, inferInstance⟩, rfl⟩

/-- The instances of `Λ` are instances of probability measures when they lie in a set `K` of
`α → ProbabilityMeasure 𝓧`. -/
private lemma isProbabilityMeasure_of_subset_image {Λ : Set (α → Measure 𝓧)}
    {K : Set (α → ProbabilityMeasure 𝓧)} (hΛK : Λ ⊆ (fun ν a ↦ (ν a : Measure 𝓧)) '' K) :
    ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a) := fun ν hν a ↦ by
  obtain ⟨ν', -, rfl⟩ := hΛK hν
  infer_instance

variable [Fintype α] [TopologicalSpace 𝓧]

/-- **`Ψ^G_x = Ψ_x` where `Ψ_x` is lower semicontinuous.** Take as test functions of every source
bounded continuous functions `g i` whose integrals induce the topology of convergence in
distribution. If `Ψ_x` is lower semicontinuous at the instance `μ` of probability measures, for
the product of these topologies, then its envelope `Ψ^G_x(μ)` is `Ψ_x(μ)`. -/
theorem testEnvelope_eq_weightedKLInf_of_lowerSemicontinuousAt [OpensMeasurableSpace 𝓧]
    {ι : Type*} {g : ι → 𝓧 →ᵇ ℝ}
    (hg : IsInducing fun (P : ProbabilityMeasure 𝓧) i ↦ ∫ y, g i y ∂(P : Measure 𝓧))
    {μ : α → ProbabilityMeasure 𝓧} {Λ : Set (α → Measure 𝓧)} {x : α → ℝ≥0}
    (h : LowerSemicontinuousAt (fun κ : α → ProbabilityMeasure 𝓧 ↦
      weightedKLInf (fun a ↦ (κ a : Measure 𝓧)) Λ x) μ) :
    testEnvelope (fun _ ↦ Set.range fun i ↦ (g i : 𝓧 → ℝ)) (fun a ↦ (μ a : Measure 𝓧)) Λ x =
      weightedKLInf (fun a ↦ (μ a : Measure 𝓧)) Λ x := by
  classical
  refine le_antisymm (testEnvelope_le_weightedKLInf _ _ Λ x)
    (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
  -- Step 1: there are finitely many pairs `(a, i)` and `ε > 0` such that `c < Ψ_x(κ)` when the
  -- integrals of `g i` under `κ a` are within `ε` of those under `μ a`, for these pairs
  have hΦ : IsInducing fun (κ : α → ProbabilityMeasure 𝓧) (p : α × ι) ↦
      ∫ y, g p.2 y ∂(κ p.1 : Measure 𝓧) :=
    Homeomorph.piCurry.symm.isInducing.comp (.piMap fun _ ↦ hg)
  have hev := h c hc
  rw [hΦ.nhds_eq_comap, nhds_pi] at hev
  obtain ⟨⟨I, r⟩, ⟨hI, hr⟩, hIr⟩ :=
    ((hasBasis_pi fun p : α × ι ↦ Metric.nhds_basis_closedBall).comap _).eventually_iff.1 hev
  obtain ⟨ε, hε, hεr⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((eventually_all_finite hI).2 fun p hp ↦ Ioc_mem_nhdsGT (hr p hp))).exists
  -- Step 2: the box of these `g i`, centred at the integrals under `μ`, of radius `ε`, is around
  -- `μ` and `c < Ψ_x` on it
  set F : α → Finset (𝓧 → ℝ) := fun _ ↦ hI.toFinset.image fun p ↦ (g p.2 : 𝓧 → ℝ)
  have hV : IsTestBoxAround F (fun a f ↦ ∫ y, f y ∂(μ a : Measure 𝓧)) ε
      (fun a ↦ (μ a : Measure 𝓧)) := by
    refine ⟨inferInstance, fun a f hf ↦ ?_, fun a f _ ↦ by simpa using hε⟩
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
    exact (g p.2).integrable _
  refine le_trans (le_iInf₂ fun κ hκ ↦ ?_) (iInf_weightedKLInf_le_testEnvelope (fun a ↦ ?_) hV)
  · rw [mem_testBox] at hκ
    have := fun a ↦ (hκ a).1
    obtain ⟨κ, rfl⟩ := exists_eq_coe_probabilityMeasure κ
    refine (hIr (x := κ) ?_).le
    simp only [Set.mem_preimage, Set.mem_pi, Metric.mem_closedBall, Real.dist_eq]
    intro p hp
    exact ((hκ p.1).2 _ (Finset.mem_image_of_mem _ (hI.mem_toFinset.2 hp))).2.trans (hεr p hp).2
  · intro f hf
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
    exact Set.mem_range_self p.2

variable [PseudoMetrizableSpace 𝓧] [BorelSpace 𝓧] {μ : α → Measure 𝓧}
  [∀ a, IsProbabilityMeasure (μ a)] {Λ : Set (α → Measure 𝓧)} {K : Set (α → ProbabilityMeasure 𝓧)}

/-- The weighted relative entropy is jointly lower semicontinuous in the two instances. -/
private lemma lowerSemicontinuous_sum_mul_klDiv (x : α → ℝ≥0) :
    LowerSemicontinuous fun p : (α → ProbabilityMeasure 𝓧) × (α → ProbabilityMeasure 𝓧) ↦
      ∑ a, (x a : ℝ≥0∞) * klDiv (p.1 a : Measure 𝓧) (p.2 a : Measure 𝓧) :=
  lowerSemicontinuous_sum fun a _ ↦ LowerSemicontinuous.ennreal_const_mul
    (TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (by fun_prop : Continuous fun p : (α → ProbabilityMeasure 𝓧) × (α → ProbabilityMeasure 𝓧) ↦
        (p.1 a, p.2 a))) ENNReal.coe_ne_top

/-- **The weighted relative entropy to a weakly compact set is lower semicontinuous.** On a
pseudo-metrizable space with its Borel σ-algebra, for a set `K` of instances that is compact for
the product of the topologies of convergence in distribution,
`κ ↦ ⨅ ν ∈ K, ∑ a, x a * KL(κ a, ν a)` is lower semicontinuous. -/
theorem lowerSemicontinuous_weightedKLInf_of_isCompact (hK : IsCompact K) (x : α → ℝ≥0) :
    LowerSemicontinuous fun κ : α → ProbabilityMeasure 𝓧 ↦
      weightedKLInf (fun a ↦ (κ a : Measure 𝓧)) ((fun ν a ↦ (ν a : Measure 𝓧)) '' K) x := by
  simp only [weightedKLInf_def, iInf_image]
  exact fun κ ↦ UpperHemicontinuousAt.const.lowerSemicontinuousAt_biInf hK
    fun ν _ ↦ lowerSemicontinuous_sum_mul_klDiv x (κ, ν)

/-- **The weighted relative entropy to a weakly compact set is positive off the set.** On a
pseudo-metrizable space with its Borel σ-algebra, let `K` be a set of instances that is compact for
the product of the topologies of convergence in distribution. If every instance of `K` differs from
the instance `μ` of probability measures at a source of positive weight, then
`0 < ⨅ ν ∈ K, ∑ a, x a * KL(μ a, ν a)`. -/
theorem weightedKLInf_pos_of_isCompact (hK : IsCompact K) {x : α → ℝ≥0}
    (h : ∀ ν ∈ K, ∃ a, x a ≠ 0 ∧ μ a ≠ ν a) :
    0 < weightedKLInf μ ((fun ν a ↦ (ν a : Measure 𝓧)) '' K) x := by
  obtain ⟨μ, rfl⟩ := exists_eq_coe_probabilityMeasure μ
  rw [weightedKLInf_def, iInf_image]
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the infimum over the compact set is attained
  obtain ⟨ν, hν, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hK
    (((lowerSemicontinuous_sum_mul_klDiv x).comp
      (Continuous.prodMk_right μ)).lowerSemicontinuousOn K)
  refine lt_of_lt_of_le ?_ (le_iInf₂ fun ν' hν' ↦ isMinOn_iff.1 hmin ν' hν')
  obtain ⟨a, hxa, hμν⟩ := h ν hν
  have hpos : 0 < (x a : ℝ≥0∞) * klDiv (μ a : Measure 𝓧) (ν a : Measure 𝓧) :=
    pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.coe_ne_zero.2 hxa) (klDiv_eq_zero_iff.not.2 hμν))
  exact hpos.trans_le (Finset.single_le_sum
    (f := fun a ↦ (x a : ℝ≥0∞) * klDiv (μ a : Measure 𝓧) (ν a : Measure 𝓧))
    (fun _ _ ↦ zero_le) (Finset.mem_univ a))

/-- **`Ψ^G_x = Ψ_x` for instances in a weakly compact set** [EVR26, Note 55, Corollary 9]. On a
pseudo-metrizable space with its Borel σ-algebra, take as test functions of every source bounded
continuous functions `g i` whose integrals induce the topology of convergence in distribution. Let
the instances of `Λ` lie in a compact set `K` of `α → ProbabilityMeasure 𝓧`, and at the instance
`μ` of probability measures let `Ψ_x(μ)` be the same for `K` and for `Λ`. Then the envelope
`Ψ^G_x(μ)` is `Ψ_x(μ)`. -/
theorem testEnvelope_eq_weightedKLInf_of_isCompact {ι : Type*} {g : ι → 𝓧 →ᵇ ℝ}
    (hg : IsInducing fun (P : ProbabilityMeasure 𝓧) i ↦ ∫ y, g i y ∂(P : Measure 𝓧))
    (hK : IsCompact K) (hΛK : Λ ⊆ (fun ν a ↦ (ν a : Measure 𝓧)) '' K) {x : α → ℝ≥0}
    (hx : weightedKLInf μ ((fun ν a ↦ (ν a : Measure 𝓧)) '' K) x = weightedKLInf μ Λ x) :
    testEnvelope (fun _ ↦ Set.range fun i ↦ (g i : 𝓧 → ℝ)) μ Λ x = weightedKLInf μ Λ x := by
  obtain ⟨μ, rfl⟩ := exists_eq_coe_probabilityMeasure μ
  refine le_antisymm (testEnvelope_le_weightedKLInf _ _ Λ x) ?_
  rw [← hx, ← testEnvelope_eq_weightedKLInf_of_lowerSemicontinuousAt hg
    (lowerSemicontinuous_weightedKLInf_of_isCompact hK x μ)]
  exact testEnvelope_anti hΛK

/-- **The growth of the designs against instances in a weakly compact set** [EVR26, Note 55,
Corollary 9]. On a pseudo-metrizable space with its Borel σ-algebra, let the instances of `Λ` lie
in a compact set `K` of `α → ProbabilityMeasure 𝓧`, and at the instance `μ` of probability
measures let `Ψ_w(μ)` be the same for `K` and for `Λ` at every probability vector `w`. Then the
growth of the designs proportional to `x` is `Ψ_x(μ)` for every `x`. -/
theorem designGrowth_eq_weightedKLInf_of_isCompact (hK : IsCompact K)
    (hΛK : Λ ⊆ (fun ν a ↦ (ν a : Measure 𝓧)) '' K)
    (hw : ∀ w ∈ LMLExplore.simplex α,
      weightedKLInf μ ((fun ν a ↦ (ν a : Measure 𝓧)) '' K) (fun a ↦ (w a).toNNReal) =
        weightedKLInf μ Λ (fun a ↦ (w a).toNNReal))
    (x : α → ℝ≥0) : designGrowth μ Λ x = weightedKLInf μ Λ x := by
  have hΛ := isProbabilityMeasure_of_subset_image hΛK
  have hg := ProbabilityMeasure.isInducing_integral_boundedContinuousFunction (X := 𝓧)
  refine designGrowth_eq_weightedKLInf_of_testEnvelope_eq hΛ
    (fun _ ↦ Set.forall_mem_range.2 fun f : 𝓧 →ᵇ ℝ ↦ f.continuous.measurable)
    (fun ν hν a ↦ Set.forall_mem_range.2 fun f : 𝓧 →ᵇ ℝ ↦ have := hΛ ν hν a; f.integrable _) ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · -- `Ψ_0` does not depend on the instance
    obtain ⟨μ, rfl⟩ := exists_eq_coe_probabilityMeasure μ
    refine testEnvelope_eq_weightedKLInf_of_lowerSemicontinuousAt hg ?_
    simpa [weightedKLInf_def] using lowerSemicontinuousAt_const
  · -- a nonzero `x` is a multiple of a probability vector, and `Ψ` is homogeneous
    refine testEnvelope_eq_weightedKLInf_of_isCompact hg hK hΛK ?_
    obtain ⟨w, hw_mem, t, ht, rfl⟩ := LMLExplore.exists_mem_simplex_eq_smul_toNNReal hx0
    rw [weightedKLInf_smul ht, weightedKLInf_smul ht, hw w hw_mem]

/-- **The rate of the designs against instances in a weakly compact set** [EVR26, Note 55,
Corollary 9]. On a pseudo-metrizable space with its Borel σ-algebra, let the instances of `Λ` lie
in a compact set `K` of `α → ProbabilityMeasure 𝓧`, and at the instance `μ` of probability
measures let `Ψ_w(μ)` be the same for `K` and for `Λ` at every probability vector `w` with
rational coordinates. Then `D* = ⨆ w ∈ Δ, Ψ_w(μ)`. -/
theorem designRate_eq_iSup_weightedKLInf_of_isCompact (hK : IsCompact K)
    (hΛK : Λ ⊆ (fun ν a ↦ (ν a : Measure 𝓧)) '' K)
    (hw : ∀ w ∈ LMLExplore.simplex α, (∀ a, w a ∈ Set.range ((↑) : ℚ → ℝ)) →
      weightedKLInf μ ((fun ν a ↦ (ν a : Measure 𝓧)) '' K) (fun a ↦ (w a).toNNReal) =
        weightedKLInf μ Λ (fun a ↦ (w a).toNNReal)) :
    designRate μ Λ = ((⨆ w ∈ LMLExplore.simplex α,
      weightedKLInf μ Λ (fun a ↦ (w a).toNNReal) : ℝ≥0∞) : EReal) := by
  have hΛ := isProbabilityMeasure_of_subset_image hΛK
  exact designRate_eq_iSup_weightedKLInf_of_testEnvelope_eq hΛ
    (fun _ ↦ Set.forall_mem_range.2 fun f : 𝓧 →ᵇ ℝ ↦ f.continuous.measurable)
    (fun ν hν a ↦ Set.forall_mem_range.2 fun f : 𝓧 →ᵇ ℝ ↦ have := hΛ ν hν a; f.integrable _)
    fun w hw_mem hwq ↦ testEnvelope_eq_weightedKLInf_of_isCompact
      ProbabilityMeasure.isInducing_integral_boundedContinuousFunction hK hΛK (hw w hw_mem hwq)

end ProbabilityTheory
