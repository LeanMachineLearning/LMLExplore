/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Numeraire
public import LMLExplore.EValues.Null.Invariant
public import LMLExplore.EValues.Null.Involution
import LMLExplore.Basic.ENNReal.Inv

/-!
# The numeraire of invariant nulls

Let a group `G` act measurably on `Ω`, let `ν` be a reference measure on `Ω` invariant under `G`,
and let the alternative `Q = ν.withDensity q` have density `q` with respect to `ν`. This file
computes the numeraire and the reverse information projection of the laws invariant under `G`
[LRR25, §5.4]: with `qbar = orbitAverage η q` the average of `q` over the orbits, for the Haar
probability measure `η` of a compact group, the numeraire is `q / qbar` and the reverse information
projection has density `qbar` on `{q ≠ 0}` with respect to `ν`. For a compact group, the measure
`ν.withDensity qbar` is the average of the images `g_* Q` over the group, so that the reverse
information projection is the part of this average absolutely continuous with respect to `Q`.

For a group of two elements whose element of order two acts by a measurable involution `T`, such
as the reflection `z ↦ -z` of the real line, `qbar = (q + q ∘ T) / 2`. Besides the laws invariant
under `T`, the file treats a pair `{P, P.map T}` of laws exchanged by `T` under an alternative
invariant under `T` [LRR25, §5.1]: the numeraire is `q / pbar`, with `pbar = (p + p ∘ T) / 2` and
`p` the density of `P`.

All of them are instances of the criterion for ratios of densities,
`ProbabilityTheory.isNumeraire_div_of_withDensity_mem_effectiveSet`: the measure
`ν.withDensity qbar`, respectively `ν.withDensity pbar`, is a member of the effective null, and
`q / qbar`, respectively `q / pbar`, is an e-variable.

## Main statements

* `ProbabilityTheory.isNumeraire_invariantMeasures_div_orbitAverage`,
  `ProbabilityTheory.ripr_withDensity_invariantMeasures`: the numeraire and the reverse
  information projection of the laws invariant under a group [LRR25, §5.4].
* `ProbabilityTheory.isNumeraire_invariantLaws_div`,
  `ProbabilityTheory.ripr_withDensity_invariantLaws`: the same for the laws invariant under an
  involution [LRR25, §5.4].
* `ProbabilityTheory.isNumeraire_pair_map_div`, `ProbabilityTheory.ripr_withDensity_pair_map`: the
  numeraire and the reverse information projection of a pair of laws exchanged by an involution,
  under an alternative invariant under it [LRR25, §5.1].

## Implementation notes

As in `LMLExplore.EValues.Null.Invariant`, `η` is any right-invariant probability measure on `G`,
such as the Haar probability measure of a compact group or the uniform measure on a finite group,
and no topology on `G` is used. The reference measure `ν` of the group statements is s-finite, as
in `ProbabilityTheory.withDensity_orbitAverage_mem_invariantMeasures`, which needs it for a general
`η`. The laws invariant under an involution `T` are those of the action of `ℤˣ` in which `-1` acts
by `T`, not faithful when `T = id`, but they are treated directly, as in
`LMLExplore.EValues.Null.Involution`: building that action from `T` costs more than the direct
proofs, and the orbit average `(q + q ∘ T) / 2` is a finite sum, so that the statements for an
involution need no s-finiteness of `ν`.

The file is adapted from `Larsson2025Numeraire/ForLMLExplore/EValues/Numeraire/Involution.lean` in
`RemyDegenne/Larsson2025Numeraire` at commit `98e5f2c17dfcde007e5117c635f041ae1c762c94`, which
treats the two cases of an involution; the statements for a group action are new.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, §5.1 and §5.4.
-/

public section

open MeasureTheory Set TauCeti.MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ν : Measure Ω} {q : Ω → ℝ≥0∞}

/-! ### The laws invariant under a group -/

section Group

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MulAction G Ω]
  [MeasurableSMul₂ G Ω] {η : Measure G} [IsProbabilityMeasure η] [η.IsMulRightInvariant]
  [SFinite ν] [SMulInvariantMeasure G Ω ν]

/-- **The numeraire of the laws invariant under a group** [LRR25, §5.4]. Let a group `G` act
measurably on `Ω`, let `η` be a right-invariant probability measure on `G`, such as the Haar
probability measure of a compact group, let `ν` be an s-finite measure invariant under `G`, and let
`Q = ν.withDensity q` be a probability measure with a measurable density `q`. The numeraire of the
laws invariant under `G` is `q / qbar`, with `qbar = orbitAverage η q` the average of `q` over the
orbits. -/
theorem isNumeraire_invariantMeasures_div_orbitAverage [IsProbabilityMeasure (ν.withDensity q)]
    (hq : Measurable q) :
    IsNumeraire (fun ω ↦ q ω / orbitAverage η q ω) (invariantMeasuresOfMeasureUnivEq G Ω 1)
      (ν.withDensity q) :=
  isNumeraire_div_of_withDensity_mem_effectiveSet
    (fun _ hP ↦ (mem_invariantMeasuresOfMeasureUnivEq_iff.1 hP).2.le) hq.aemeasurable
    (subset_effectiveSet (withDensity_orbitAverage_mem_invariantMeasures hq))
    (ae_withDensity_orbitAverage_ne_zero hq) (isEVar_invariantMeasures_div_orbitAverage hq)

/-- **The reverse information projection on the laws invariant under a group** [LRR25, §5.4].
Under the hypotheses of `isNumeraire_invariantMeasures_div_orbitAverage`, the reverse information
projection of `Q = ν.withDensity q` on the laws invariant under `G` has density
`qbar = orbitAverage η q` on `{q ≠ 0}`, and `0` elsewhere, with respect to `ν`. -/
theorem ripr_withDensity_invariantMeasures [IsProbabilityMeasure (ν.withDensity q)]
    (hq : Measurable q) :
    ripr (ν.withDensity q) (invariantMeasuresOfMeasureUnivEq G Ω 1) =
      ν.withDensity (q.support.indicator (orbitAverage η q)) :=
  ripr_withDensity_eq_withDensity_indicator
    (fun _ hP ↦ (mem_invariantMeasuresOfMeasureUnivEq_iff.1 hP).2.le) hq.aemeasurable
    (subset_effectiveSet (withDensity_orbitAverage_mem_invariantMeasures hq))
    (ae_withDensity_orbitAverage_ne_zero hq) (isEVar_invariantMeasures_div_orbitAverage hq)

end Group

/-! ### The laws invariant under an involution -/

section Involution

variable {T : Ω → Ω}

/-- Under the measure of density `q`, the symmetrization `(q + q ∘ T) / 2` is almost surely
positive. -/
private lemma ae_withDensity_add_comp_div_two_ne_zero (hq : Measurable q) :
    ∀ᵐ ω ∂ν.withDensity q, (q ω + q (T ω)) / 2 ≠ 0 :=
  (ae_withDensity_iff hq).2 (ae_of_all _ fun ω hω ↦ by simp [hω])

/-- **The numeraire of the laws invariant under an involution** [LRR25, §5.4]. Let `T` be an
involution of `Ω` that preserves a measure `ν`, and let `Q = ν.withDensity q` be a probability
measure with a measurable density `q`. The numeraire of the laws invariant under `T` is
`q / ((q + q ∘ T) / 2)`. -/
theorem isNumeraire_invariantLaws_div [IsProbabilityMeasure (ν.withDensity q)]
    (hT : MeasurePreserving T ν ν) (hTT : Function.Involutive T) (hq : Measurable q) :
    IsNumeraire (fun ω ↦ q ω / ((q ω + q (T ω)) / 2)) (invariantLaws T) (ν.withDensity q) :=
  isNumeraire_div_of_withDensity_mem_effectiveSet
    (fun _ hP ↦ (isProbabilityMeasure_of_mem_invariantLaws hP).measure_univ.le) hq.aemeasurable
    (subset_effectiveSet (withDensity_add_comp_div_two_mem_invariantLaws hT hTT hq))
    (ae_withDensity_add_comp_div_two_ne_zero hq)
    (isEVar_invariantLaws_div_add_comp hT.measurable hTT hq)

/-- **The reverse information projection on the laws invariant under an involution**
[LRR25, §5.4]. Under the hypotheses of `isNumeraire_invariantLaws_div`, the reverse information
projection of `Q = ν.withDensity q` on the laws invariant under `T` has density
`(q + q ∘ T) / 2` on `{q ≠ 0}`, and `0` elsewhere, with respect to `ν`: it is the part of the
symmetrization `(Q + Q.map T) / 2` of `Q` absolutely continuous with respect to `Q`. -/
theorem ripr_withDensity_invariantLaws [IsProbabilityMeasure (ν.withDensity q)]
    (hT : MeasurePreserving T ν ν) (hTT : Function.Involutive T) (hq : Measurable q) :
    ripr (ν.withDensity q) (invariantLaws T) =
      ν.withDensity (q.support.indicator fun ω ↦ (q ω + q (T ω)) / 2) :=
  ripr_withDensity_eq_withDensity_indicator
    (fun _ hP ↦ (isProbabilityMeasure_of_mem_invariantLaws hP).measure_univ.le) hq.aemeasurable
    (subset_effectiveSet (withDensity_add_comp_div_two_mem_invariantLaws hT hTT hq))
    (ae_withDensity_add_comp_div_two_ne_zero hq)
    (isEVar_invariantLaws_div_add_comp hT.measurable hTT hq)

/-! ### A pair of laws exchanged by an involution -/

variable {p : Ω → ℝ≥0∞}

/-- The two members of a pair `{P, P.map T}` have the mass of `P`. -/
private lemma measure_univ_le_one_of_mem_pair_map {P : Measure Ω} (hT : Measurable T)
    (hP : P univ ≤ 1) : ∀ P' ∈ ({P, P.map T} : Set (Measure Ω)), P' univ ≤ 1 := by
  rintro _ (rfl | rfl)
  exacts [hP, (Measure.map_apply hT MeasurableSet.univ).trans_le hP]

/-- For an involution `T` that preserves `ν`, the measure of density `(p + p ∘ T) / 2` with
respect to `ν` belongs to the effective null of the pair
`{ν.withDensity p, (ν.withDensity p).map T}`: it is the midpoint of the pair. -/
theorem withDensity_add_comp_div_two_mem_effectiveSet_pair_map (hT : MeasurePreserving T ν ν)
    (hTT : Function.Involutive T) (hp : Measurable p) :
    ν.withDensity (fun ω ↦ (p ω + p (T ω)) / 2) ∈
      effectiveSet {ν.withDensity p, (ν.withDensity p).map T} := by
  rw [hT.withDensity_add_comp_div_two hTT hp, smul_add]
  exact convex_effectiveSet (subset_effectiveSet (by simp)) (subset_effectiveSet (by simp))
    zero_le zero_le ENNReal.inv_two_add_inv_two

/-- Let `T` be an involution that preserves `ν`, and let `Q = ν.withDensity q` be a probability
measure invariant under `T`. Then `q / ((p + p ∘ T) / 2)` is an e-variable for the pair
`{ν.withDensity p, (ν.withDensity p).map T}`. -/
theorem isEVar_pair_map_div [IsProbabilityMeasure (ν.withDensity q)]
    (hT : MeasurePreserving T ν ν) (hTT : Function.Involutive T) (hp : Measurable p)
    (hq : Measurable q) (hQT : (ν.withDensity q).map T = ν.withDensity q) :
    IsEVar (fun ω ↦ q ω / ((p ω + p (T ω)) / 2))
      {ν.withDensity p, (ν.withDensity p).map T} := by
  set r : Ω → ℝ≥0∞ := fun ω ↦ (p ω + p (T ω)) / 2 with hr_def
  have hpT : Measurable fun ω ↦ p (T ω) := hp.comp hT.measurable
  have hr : Measurable r := (hp.add hpT).div_const 2
  have hpr : Measurable fun ω ↦ p ω / r ω := hp.div hr
  have hrT (ω : Ω) : r (T ω) = r ω := by simp only [hr_def, hTT ω, add_comm]
  -- the integral of `q / r` against the measure of density `h` is that of `h / r` against `Q`
  have h_int {h : Ω → ℝ≥0∞} (hh : Measurable h) :
      ∫⁻ ω, q ω / r ω ∂ν.withDensity h = ∫⁻ ω, h ω / r ω ∂ν.withDensity q := by
    have hqr : Measurable fun ω ↦ q ω / r ω := hq.div hr
    have hhr : Measurable fun ω ↦ h ω / r ω := hh.div hr
    rw [lintegral_withDensity_eq_lintegral_mul _ hh hqr,
      lintegral_withDensity_eq_lintegral_mul _ hq hhr]
    congr 1 with ω
    simp only [Pi.mul_apply, div_eq_mul_inv]
    ring
  -- under the invariant `Q`, `p / r` and `(p ∘ T) / r` have the same integral
  have h_swap : ∫⁻ ω, p (T ω) / r ω ∂ν.withDensity q = ∫⁻ ω, p ω / r ω ∂ν.withDensity q := by
    conv_rhs => rw [← hQT, lintegral_map hpr hT.measurable]
    simp_rw [hrT]
  -- and the sum of these integrals is at most `2`
  have h_le : ∫⁻ ω, p ω / r ω ∂ν.withDensity q ≤ 1 := by
    have h2 : 2 * ∫⁻ ω, p ω / r ω ∂ν.withDensity q ≤ 2 * 1 := calc
      _ = ∫⁻ ω, (p ω + p (T ω)) / r ω ∂ν.withDensity q := by
        simp_rw [← ENNReal.div_add_div_same]
        rw [lintegral_add_left hpr, h_swap, two_mul]
      _ ≤ ∫⁻ _, 2 ∂ν.withDensity q := lintegral_mono fun ω ↦ ENNReal.div_div_le _ _
      _ = 2 * 1 := by simp
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2
  refine ⟨hq.div hr, fun P hP ↦ ?_⟩
  rcases hP with rfl | rfl
  · rwa [h_int hp]
  · rwa [hT.map_withDensity_of_involutive hTT hp, h_int hpT, h_swap]

/-- **The numeraire of a pair of laws exchanged by an involution** [LRR25, §5.1]. Let `T` be an
involution of `Ω` that preserves a measure `ν`, let `P = ν.withDensity p` be a measure of mass at
most one with a measurable density `p`, and let `Q = ν.withDensity q` be a probability measure
invariant under `T`, with a measurable density `q`, under which `p + p ∘ T` is almost surely
positive. The numeraire of the pair `{P, P.map T}` under `Q` is `q / ((p + p ∘ T) / 2)`. -/
theorem isNumeraire_pair_map_div [IsProbabilityMeasure (ν.withDensity q)]
    (hT : MeasurePreserving T ν ν) (hTT : Function.Involutive T) (hp : Measurable p)
    (hP : ν.withDensity p univ ≤ 1) (hq : Measurable q)
    (hQT : (ν.withDensity q).map T = ν.withDensity q)
    (hpQ : ∀ᵐ ω ∂ν.withDensity q, p ω + p (T ω) ≠ 0) :
    IsNumeraire (fun ω ↦ q ω / ((p ω + p (T ω)) / 2))
      {ν.withDensity p, (ν.withDensity p).map T} (ν.withDensity q) :=
  isNumeraire_div_of_withDensity_mem_effectiveSet
    (measure_univ_le_one_of_mem_pair_map hT.measurable hP) hq.aemeasurable
    (withDensity_add_comp_div_two_mem_effectiveSet_pair_map hT hTT hp)
    (hpQ.mono fun ω hω ↦ by simp [hω]) (isEVar_pair_map_div hT hTT hp hq hQT)

/-- **The reverse information projection on a pair of laws exchanged by an involution**
[LRR25, §5.1]. Under the hypotheses of `isNumeraire_pair_map_div`, the reverse information
projection of `Q = ν.withDensity q` on the pair `{P, P.map T}` has density `(p + p ∘ T) / 2` on
`{q ≠ 0}`, and `0` elsewhere, with respect to `ν`. -/
theorem ripr_withDensity_pair_map [IsProbabilityMeasure (ν.withDensity q)]
    (hT : MeasurePreserving T ν ν) (hTT : Function.Involutive T) (hp : Measurable p)
    (hP : ν.withDensity p univ ≤ 1) (hq : Measurable q)
    (hQT : (ν.withDensity q).map T = ν.withDensity q)
    (hpQ : ∀ᵐ ω ∂ν.withDensity q, p ω + p (T ω) ≠ 0) :
    ripr (ν.withDensity q) {ν.withDensity p, (ν.withDensity p).map T} =
      ν.withDensity (q.support.indicator fun ω ↦ (p ω + p (T ω)) / 2) :=
  ripr_withDensity_eq_withDensity_indicator
    (measure_univ_le_one_of_mem_pair_map hT.measurable hP) hq.aemeasurable
    (withDensity_add_comp_div_two_mem_effectiveSet_pair_map hT hTT hp)
    (hpQ.mono fun ω hω ↦ by simp [hω]) (isEVar_pair_map_div hT hTT hp hq hQT)

end Involution

end ProbabilityTheory
