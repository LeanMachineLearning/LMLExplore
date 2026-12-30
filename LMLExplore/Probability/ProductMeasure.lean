/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.MeasurableSpace.Constructions
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.UniformOn
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
public import TauCeti.Probability.Ergodic.BernoulliShift
import LMLExplore.Algebra.BigOperators.Group.Finset.Piecewise
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.MeasureTheory.Measure.Singletons
import LMLExplore.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Indicator
import LMLExplore.Probability.Independence.Integration
import LMLExplore.Probability.Process.Stopping
import LeanMachineLearning.ForMathlib.Probability.Independence.Basic
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivTrim
import Statlib.ForMathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Map
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Infinite products of probability measures: coordinatewise properties, first and next terms

Under the infinite product `Measure.infinitePi` of copies of a probability measure `μ`, the first
`n` coordinates have the product law `Measure.pi`, and they are independent of the next `m`
coordinates. The shift of an i.i.d. sequence is again i.i.d. with the same law, and the first `t`
terms are independent of the terms after them. Independent variables read at distinct indices, in a
sequence or in a table, are independent. Under a countable product, almost surely every coordinate
has a property that almost every point of its factor has. With the filtration
`Filtration.piLE` of the first coordinates, whose time `n` has seen the coordinates `0, …, n`, the
coordinate `n + 1` is independent of time `n`. The likelihood ratio of two products on the first `n`
coordinates, time `n` of `Filtration.piLT`, is the product of the `n` likelihood ratios of the
factors. For independent fair bits, the probabilities that a bit is `1` are computed, also when
conditioned on one of the bits.

If `Q + ∑ i, b i • P i = ∑ i, c i • P i` for a probability measure `Q` and probability measures
`P i`, two functions of the first `N` observations with equal integrals under the i.i.d. law of
every convex combination of the `P i` have equal integrals under the i.i.d. law of `Q`. This is
the polarization step of [EVR26, Note 03, Theorem 1], adapted from
`EValuesResearch/Results/TestMartingaleConverse.lean` (commit `6f05c5f`) in the paper project
`RemyDegenne/evalues_research`.

## Main statements

* `MeasureTheory.measurePreserving_initSeg`: the first `n` terms `initSeg n` of a sequence of
  independent observations have the product law of their laws;
  `MeasureTheory.lintegral_comp_initSeg_infinitePi` is the form for the integrals of functions of
  the first `n` terms of an i.i.d. sequence.
* `MeasureTheory.exists_measurableSet_pi_eq_infinitePi_of_piLT`: an event of time `n` of
  `Filtration.piLT` has the probability of one measurable event of `n` terms, for all sequences of
  independent observations.
* `MeasureTheory.infinitePi_le_sum_add_prod_inv_mul_infinitePi_of_piLT`: if the sets of small
  `ν i`-measure have a small `μ i`-measure, at one scale for each `i < n`, the events of time `n` of
  a small probability for independent terms of laws `ν i` have a small probability for independent
  terms of laws `μ i`, with explicit constants.
* `MeasureTheory.exists_measurable_lintegral_pi_eq_prod_infinitePi`: given the sequence, an event
  of an independent point, of a given law, and of time `n` of `Filtration.piLT` has for probability
  one function of the first `n` terms, whose integral is the probability of the event, for all
  sequences of independent observations.
* `MeasureTheory.measurePreserving_arrowProdEquivProdArrow_infinitePi`: a sequence of independent
  pairs, each with independent coordinates, is a pair of independent sequences of independent terms.
* `MeasureTheory.infinitePi_initSeg_preimage_singleton`: the mass of a cylinder of the first `n`
  terms is the product of the masses of its terms.
* `MeasureTheory.tendsto_measure_pi_of_ae_eventually_iff`: if almost surely, eventually, the
  first `n` terms of an i.i.d. sequence are in `C n` exactly when the sequence is in `A`, then the
  probability of `C n` under the product law tends to that of `A`; the special cases
  `MeasureTheory.tendsto_measure_pi_one_of_ae_eventually_mem` and
  `MeasureTheory.tendsto_measure_pi_zero_of_ae_eventually_notMem` have limits `1` and `0`.
* `ProbabilityTheory.indepSet_eval_preimage_infinitePi`: under a product of probability measures,
  events of two different coordinates are independent;
  `ProbabilityTheory.iIndepFun_comp_eval_infinitePi`: almost everywhere measurable functions of the
  coordinates are independent.
* `ProbabilityTheory.indepFun_fst_apply_of_dependsOn`,
  `ProbabilityTheory.indepFun_snd_apply_of_dependsOn`: under the product of a product of
  probability measures and of a probability measure, in this order or in the other one, a
  coordinate of the first (second) component is independent of the measurable functions of the pair
  that do not depend on this coordinate.
* `ProbabilityTheory.infinitePi_uniformOn_setOf_eq_true`,
  `ProbabilityTheory.prod_infinitePi_uniformOn_setOf_snd_eq_true`: each of a family of independent
  fair bits is `1` with probability `1 / 2`, alone or next to a coordinate of law `ν`.
* `ProbabilityTheory.infinitePi_uniformOn_cond_setOf_eq_true`: conditioned on the `k`-th bit being
  `1`, the `k`-th bit is `1` almost surely and every other bit is `1` with probability `1 / 2`.
* `MeasureTheory.Measure.ae_forall_apply_infinitePi`: if, for each `i` of a countable index type,
  `p i` holds almost everywhere under `μ i`, then almost surely under `Measure.infinitePi μ` every
  coordinate `x i` satisfies `p i`.
* `MeasureTheory.Measure.ae_forall_notMem_infinitePi`: if each `N i` is `μ i`-null, then almost
  surely under `Measure.infinitePi μ` no coordinate `x i` is in `N i`.
* `MeasureTheory.Measure.ae_of_ae_infinitePi_map`: a property of almost every point of the
  product of the images `(μ i).map (f i)` holds for the coordinatewise image of almost every point
  of the product of the `μ i`.
* `MeasureTheory.Measure.infinitePi_map_rows_of_inj`: independent variables read at distinct
  indices `g i j` are independent rows of independent variables;
  `MeasureTheory.Measure.map_infinitePi_infinitePi_table_of_inj` and
  `MeasureTheory.Measure.map_infinitePi_infinitePi_table_rows_of_inj`: independent variables with
  two indices, read at distinct entries, as one family and as rows.
* `MeasureTheory.Measure.infinitePi_fin_mem_and_forall_add_mem`: for an i.i.d. sequence, the
  first `n` terms and the next `m` terms are independent.
* `MeasureTheory.measurePreserving_shift`, `MeasureTheory.measurePreserving_shift_iterate`: the
  shift and its iterates preserve the i.i.d. law.
* `MeasureTheory.shift_iterate_appendSeq`: shifting `appendSeq x y` by the length of the tuple `x`
  gives `y`.
* `MeasureTheory.measurePreserving_appendSeq`: a tuple of independent terms of laws `μ i`, `i < n`,
  followed by an independent sequence of independent terms of laws `μ (n + i)`, is a sequence of
  independent terms of laws `μ i`.
* `MeasureTheory.shift_iterate_eqOn`: two sequences that agree on the first `t` terms have shifts
  by `s` that agree on the first `t - s` terms.
* `MeasureTheory.measurable_piLT_shift_iterate`: the first `L` terms of the sequence shifted by
  `a` are functions of the first `n ≥ a + L` terms, so that a function measurable at time `L` of
  `Filtration.piLT`, read after the shift by `a`, is measurable at time `n`.
* `MeasureTheory.measurable_piLT_appendSeq`: the first `k + n` terms of `appendSeq x y`, for a tuple
  `x` of length `k`, are functions of `x` and of the first `n` terms of `y`.
* `MeasureTheory.isStoppingTime_appendSeq_sub`: the time that a stopping time of the observations
  and of auxiliary variables takes after a given past is a stopping time of the fresh observations.
* `MeasureTheory.indepFun_initSeg_shift_iterate`: the first `t` terms are independent of the
  terms after them.
* `MeasureTheory.lintegral_mul_comp_shift_iterate`, `MeasureTheory.integral_mul_comp_shift_iterate`:
  the expectation of the product of a function of the first `t` terms and a function of the terms
  after them is the product of the expectations.
* `MeasureTheory.lintegral_prod_comp_shift_iterate_sum`,
  `MeasureTheory.infinitePi_setOf_forall_shift_iterate_sum_mem`: under an i.i.d. law, the
  expectation of a product of functions read on consecutive blocks of terms is the product of the
  expectations, and events of consecutive blocks are independent.
* `MeasureTheory.Measure.infinitePi_eq_zero_of_not_isProbabilityMeasure`: the infinite product
  is `0` as soon as one factor is not a probability measure.
* `MeasureTheory.Measure.measurable_infinitePi_const`: `R ↦ R^{⊗ℕ}` is measurable on the space of
  all measures.
* `MeasureTheory.Measure.absolutelyContinuous_trim_piLT_infinitePi`,
  `MeasureTheory.Measure.rnDeriv_trim_piLT_infinitePi`: restricted to the first `n` terms, the
  product of the laws `μ i` is absolutely continuous with respect to that of the laws `ν i` when
  `μ i ≪ ν i` for `i < n`, and its Radon–Nikodym derivative is `∏ i < n, ∂(μ i)/∂(ν i) (ω i)`.
* `MeasureTheory.Measure.setLIntegral_prod_range_le_infinitePi`: if `(μ i).withDensity (f i) ≤ ν i`
  for `i < n`, with `f i` measurable, then on the events of the first `n` terms the product of the
  laws `ν i` has a density at least `∏ i < n, f i (ω i)` with respect to that of the laws `μ i`.
* `MeasureTheory.Measure.infinitePi_ne_zero_of_measurableSet_piLT`: a product of probability
  measures whose first `n` factors charge the first `n` terms of a sequence `ω` charges every event
  of these terms that contains `ω`.
* `MeasureTheory.Measure.infinitePi_update`, `MeasureTheory.Measure.infinitePi_update_apply`,
  `MeasureTheory.Measure.lintegral_infinitePi_update`:
  a product with the factor `j` replaced by `ν` is the law of a point of the product with the
  coordinate `j` replaced by an independent draw from `ν`, and Tonelli's theorem at that
  coordinate, for the mass of a measurable set and for an integral;
  `MeasureTheory.Measure.pi_update_apply` is the form for the mass of a measurable set under a
  finite product `Measure.pi`.
* `MeasureTheory.Measure.lintegral_infinitePi_congr_of_dependsOn`: the integral of a function of
  the coordinates in a set only depends on the factors of these coordinates.
* `MeasureTheory.Measure.infinitePi_map_domRestrict_prod`: under a product of probability measures,
  the joint law of the restrictions to two disjoint sets of coordinates is the product of the
  products of the factors of these coordinates.
* `MeasureTheory.Measure.infinitePi_map_domRestrict_prodMk_eval`: the same for a set of coordinates
  and one coordinate that is not in it.
* `MeasureTheory.Measure.lintegral_infinitePi_eq_of_add_sum_eq_sum`: polarization for i.i.d. laws,
  from the convex combinations of finitely many probability measures to every probability measure
  in their linear span.
* `ProbabilityTheory.indep_piLE_comap_eval_succ`: under a product of probability measures, the
  term `n + 1` is independent of `Filtration.piLE n`.
* `ProbabilityTheory.setLIntegral_comp_eval_infinitePi`,
  `ProbabilityTheory.setIntegral_comp_eval_infinitePi`,
  `ProbabilityTheory.setEIntegral_comp_eval_infinitePi`: for an event `s` of `Filtration.piLT i`,
  `∫⁻ ω in s, f (ω i) = (Π μ) s * ∫⁻ f ∂μ i` under a product of probability measures `μ`, and its
  forms for the Bochner integral and for the extended integral of a function with values in
  `[-∞, ∞]`.
* `ProbabilityTheory.setLIntegral_comp_eval_succ_infinitePi`,
  `ProbabilityTheory.setIntegral_comp_eval_succ_infinitePi`: for an event `s` of
  `Filtration.piLE n`, `∫⁻ ω in s, f (ω (n + 1)) = (Π μ) s * ∫⁻ f ∂μ (n + 1)` under a product of
  probability measures `μ`, and its form for the Bochner integral.

## Implementation notes

`MeasureTheory.Measure.rnDeriv_trim_piLT_infinitePi` follows the proof of Statlib's
`ProbabilityTheory.rnDeriv_trim_piLE_infinitePi`, which is for two i.i.d. laws and
`Filtration.piLE`. For `Filtration.piLT` it covers time `0`, at which no term has been seen and the
derivative is the empty product `1`, and the laws of the terms may differ.

`MeasureTheory.exists_measurable_lintegral_pi_eq_prod_infinitePi` is adapted from
`EValuesResearch/Results/DelayCertificates/AverageRunLength.lean` and
`EValuesResearch/ForLMLExplore/EValues/EDetector/SeededTest.lean` in `RemyDegenne/evalues_research`
at commit `6db2ef6`, where it is a step of a proof and a statement for stopping times.

`MeasureTheory.infinitePi_le_sum_add_prod_inv_mul_infinitePi_of_piLT` replaces a lemma of
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/ExponentialTail.lean` in the same
repository, at the same commit, which is for i.i.d. terms and has constants that are not explicit.

`MeasureTheory.shift_iterate_appendSeq` is adapted from the lemma of the same name in
`Ramdas2026Complete/Ram2026/Theorem4_6.lean` in `RemyDegenne/Ramdas2026Complete` at commit
`8021b21f454e6fbeca5799b3fe91e6641be177b9`. `MeasureTheory.measurePreserving_appendSeq` is adapted
from `EValuesResearch/ForLMLExplore/Probability/ProductMeasure/Append.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, and `MeasureTheory.isStoppingTime_appendSeq_sub`
from `EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/Round.lean` in the same
repository at the same commit.
`ProbabilityTheory.setEIntegral_comp_eval_infinitePi` is adapted from a step of
`EValuesResearch/ForLMLExplore/EValues/TestSupermartingale/BetAfterVisits.lean` in
the same repository, at the same commit.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 03, *Converse of the power-one theorem for test martingales*,
  Theorem 1.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- The first `n` terms of a sequence of independent observations, the observation `k` with law
`μ k`, have the product law of `μ 0, …, μ (n - 1)`. -/
lemma measurePreserving_initSeg (μ : ℕ → Measure 𝓧) [∀ k, IsProbabilityMeasure (μ k)] (n : ℕ) :
    MeasurePreserving (initSeg n) (Measure.infinitePi μ) (Measure.pi fun i : Fin n ↦ μ i) := by
  refine ⟨measurable_initSeg n, ?_⟩
  rw [initSeg_def, ← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective

/-- **An event of time `n` of `Filtration.piLT` is an event of the first `n` terms.** For such an
event `A` there is a measurable event `B` of `n` terms whose probability under the product law of
the first `n` terms is that of `A`, for every sequence of independent terms. -/
lemma exists_measurableSet_pi_eq_infinitePi_of_piLT {n : ℕ} {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[Filtration.piLT n] A) :
    ∃ B : Set (Fin n → 𝓧), MeasurableSet B ∧
      ∀ (μ : ℕ → Measure 𝓧) [∀ k, IsProbabilityMeasure (μ k)],
        Measure.pi (fun i : Fin n ↦ μ i) B = Measure.infinitePi μ A := by
  rw [Filtration.piLT_eq_comap_initSeg] at hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  exact ⟨B, hB, fun μ _ ↦
    ((measurePreserving_initSeg μ n).measure_preimage hB.nullMeasurableSet).symm⟩

/-- **Uniform absolute continuity of the laws of the first `n` terms, at one scale.** Let the terms
be independent, of laws `μ i` or of laws `ν i`. If, for every `i < n`, the measurable sets of
`ν i`-measure at most `θ i` have `μ i`-measure at most `η i`, then an event `A` of time `n` of
`Filtration.piLT` has a probability under the first law of at most
`∑ i < n, η i + (∏ i < n, (θ i)⁻¹) p`, where `p` is its probability under the second law. This is
`MeasureTheory.Measure.pi_le_sum_add_prod_inv_mul_pi` for sequences. -/
lemma infinitePi_le_sum_add_prod_inv_mul_infinitePi_of_piLT {μ ν : ℕ → Measure 𝓧}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {n : ℕ} {θ η : ℕ → ℝ≥0∞}
    (h : ∀ i < n, ∀ s, MeasurableSet s → ν i s ≤ θ i → μ i s ≤ η i) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet[Filtration.piLT n] A) :
    Measure.infinitePi μ A ≤
      ∑ i ∈ Finset.range n, η i + (∏ i ∈ Finset.range n, (θ i)⁻¹) * Measure.infinitePi ν A := by
  obtain ⟨B, -, hB⟩ := exists_measurableSet_pi_eq_infinitePi_of_piLT hA
  rw [← hB μ, ← hB ν, ← Fin.sum_univ_eq_sum_range, ← Fin.prod_univ_eq_prod_range]
  exact Measure.pi_le_sum_add_prod_inv_mul_pi (P := fun i : Fin n ↦ μ i) (ρ := fun i ↦ ν i)
    (θ := fun i ↦ θ i) (η := fun i ↦ η i) (A := fun _ ↦ Set.univ) (fun _ ↦ .univ)
    (fun _ ↦ prob_le_one) (fun i s _ hs ↦ h i i.isLt s hs) (by simp)

/-- **An event of an independent point and of the first `n` terms.** Let `A` be an event of a point
of a measurable space `Θ`, of law `ρ`, and of time `n` of `Filtration.piLT`, for a sequence of
independent terms that is independent of the point. Given the sequence, the probability of `A` is a
measurable function `φ ≤ 1` of the first `n` terms, and the integral of `φ` under the law of the
first `n` terms is the probability of `A`, for every sequence of independent terms. The function `φ`
does not depend on the laws of the terms. -/
lemma exists_measurable_lintegral_pi_eq_prod_infinitePi {Θ : Type*} {mΘ : MeasurableSpace Θ}
    (ρ : Measure Θ) [IsZeroOrProbabilityMeasure ρ] {n : ℕ} {A : Set (Θ × (ℕ → 𝓧))}
    (hA : MeasurableSet[mΘ.prod (Filtration.piLT n)] A) :
    ∃ φ : (Fin n → 𝓧) → ℝ≥0∞, Measurable φ ∧ φ ≤ 1 ∧
      (∀ x : ℕ → 𝓧, φ (initSeg n x) = ρ ((·, x) ⁻¹' A)) ∧
      ∀ (μ : ℕ → Measure 𝓧) [∀ k, IsProbabilityMeasure (μ k)],
        ∫⁻ x, φ x ∂Measure.pi (fun i : Fin n ↦ μ i) = ρ.prod (Measure.infinitePi μ) A := by
  -- `A` is the preimage of an event `B` of the past and of the first `n` terms
  rw [Filtration.prod_piLT_eq_comap] at hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  refine ⟨fun x ↦ ρ ((·, x) ⁻¹' B), measurable_measure_prodMk_right hB, fun x ↦ prob_le_one,
    fun x ↦ rfl, fun μ _ ↦ ?_⟩
  rw [((MeasurePreserving.id ρ).prod (measurePreserving_initSeg μ n)).measure_preimage
    hB.nullMeasurableSet, Measure.prod_apply_symm hB]

open ProbabilityTheory in
/-- **Sequences of independent pairs.** If the pairs `(x i, y i)` are independent and `x i`, of law
`μ i`, is independent of `y i`, of law `ν i`, then the sequence `x` has independent terms of laws
`μ i`, the sequence `y` has independent terms of laws `ν i`, and the two sequences are
independent. -/
lemma measurePreserving_arrowProdEquivProdArrow_infinitePi {ι 𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨}
    (μ : ι → Measure 𝓧) (ν : ι → Measure 𝓨) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓨 ι)
      (Measure.infinitePi fun i ↦ (μ i).prod (ν i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) := by
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  set P := Measure.infinitePi fun i ↦ (μ i).prod (ν i) with hP
  have hfst : P.map (fun ω i ↦ (ω i).1) = Measure.infinitePi μ := by
    simp [hP, Measure.infinitePi_map_pi (f := fun _ ↦ Prod.fst) _ fun _ ↦ measurable_fst]
  have hsnd : P.map (fun ω i ↦ (ω i).2) = Measure.infinitePi ν := by
    simp [hP, Measure.infinitePi_map_pi (f := fun _ ↦ Prod.snd) _ fun _ ↦ measurable_snd]
  -- the two coordinates of each pair are independent, hence so are the two sequences
  have hind (i : ι) : IndepFun (fun ω : ι → 𝓧 × 𝓨 ↦ (ω i).1) (fun ω ↦ (ω i).2) P := by
    refine (indepFun_map_iff_comp (m := fun ω : ι → 𝓧 × 𝓨 ↦ ω i)
      (measurable_pi_apply i).aemeasurable (by fun_prop) (by fun_prop)).1 ?_
    rw [hP, Measure.infinitePi_map_eval]
    exact indepFun_prod measurable_id measurable_id
  have hpairs : iIndepFun (fun i (ω : ι → 𝓧 × 𝓨) ↦ ω i) P :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hfm (i : ι) : Measurable fun ω : ι → 𝓧 × 𝓨 ↦ (ω i).1 := by fun_prop
  have hsm (i : ι) : Measurable fun ω : ι → 𝓧 × 𝓨 ↦ (ω i).2 := by fun_prop
  rw [← hfst, ← hsnd]
  exact (hpairs.indepFun_pi_of_indepFun (fun i ↦ (hfm i).aemeasurable)
    (fun i ↦ (hsm i).aemeasurable) hind).map_prod_eq_prod_map_map
      (Measurable.of_eval hfm).aemeasurable (Measurable.of_eval hsm).aemeasurable

/-- **The mass of a cylinder.** Under a product of probability measures `μ k`, the first `n` terms
are equal to `c` with probability `∏ i, μ i {c i}`. -/
lemma infinitePi_initSeg_preimage_singleton [MeasurableSingletonClass 𝓧] (μ : ℕ → Measure 𝓧)
    [∀ k, IsProbabilityMeasure (μ k)] {n : ℕ} (c : Fin n → 𝓧) :
    Measure.infinitePi μ (initSeg n ⁻¹' {c}) = ∏ i : Fin n, μ i {c i} := by
  rw [(measurePreserving_initSeg μ n).measure_preimage
    (measurableSet_singleton c).nullMeasurableSet, Measure.pi_singleton]

/-- The integral of a function of the first `n` terms of an i.i.d. sequence is its integral under
the product law: the form of `measurePreserving_initSeg` for equal laws and an integrand written
with `fun i ↦ ω i`. -/
lemma lintegral_comp_initSeg_infinitePi (P : Measure 𝓧) [IsProbabilityMeasure P] {n : ℕ}
    {f : (Fin n → 𝓧) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω : ℕ → 𝓧, f (fun i ↦ ω i) ∂(Measure.infinitePi fun _ ↦ P) =
      ∫⁻ x, f x ∂(Measure.pi fun _ : Fin n ↦ P) := by
  simpa only [initSeg_def] using (measurePreserving_initSeg (fun _ ↦ P) n).lintegral_comp hf

open Filter Topology in
/-- If almost surely under the i.i.d. law of `P`, eventually, the first `n` terms are in `C n`
exactly when the sequence is in `A`, then the probability of `C n` under the product law tends to
that of `A`. -/
lemma tendsto_measure_pi_of_ae_eventually_iff (P : Measure 𝓧) [IsProbabilityMeasure P]
    {C : (n : ℕ) → Set (Fin n → 𝓧)} (hC : ∀ n, MeasurableSet (C n)) {A : Set (ℕ → 𝓧)}
    (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P),
      ∀ᶠ n : ℕ in atTop, initSeg n ω ∈ C n ↔ ω ∈ A) :
    Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ P) (C n)) atTop
      (𝓝 (Measure.infinitePi (fun _ : ℕ ↦ P) A)) := by
  refine (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA
    (fun n ↦ measurable_initSeg n (hC n)) h).congr fun n ↦ ?_
  exact (measurePreserving_initSeg (fun _ ↦ P) n).measure_preimage (hC n).nullMeasurableSet

open Filter Topology in
/-- If almost surely under the i.i.d. law of `P` the first `n` terms are eventually in `C n`, then
the probability of `C n` under the product law tends to `1`. -/
lemma tendsto_measure_pi_one_of_ae_eventually_mem (P : Measure 𝓧) [IsProbabilityMeasure P]
    {C : (n : ℕ) → Set (Fin n → 𝓧)} (hC : ∀ n, MeasurableSet (C n))
    (h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P), ∀ᶠ n : ℕ in atTop, initSeg n ω ∈ C n) :
    Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ P) (C n)) atTop (𝓝 1) := by
  simpa using tendsto_measure_pi_of_ae_eventually_iff P hC MeasurableSet.univ (by simpa using h)

open Filter Topology in
/-- If almost surely under the i.i.d. law of `P` the first `n` terms are eventually outside
`C n`, then the probability of `C n` under the product law tends to `0`. -/
lemma tendsto_measure_pi_zero_of_ae_eventually_notMem (P : Measure 𝓧) [IsProbabilityMeasure P]
    {C : (n : ℕ) → Set (Fin n → 𝓧)} (hC : ∀ n, MeasurableSet (C n))
    (h : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P), ∀ᶠ n : ℕ in atTop, initSeg n ω ∉ C n) :
    Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ P) (C n)) atTop (𝓝 0) := by
  simpa using tendsto_measure_pi_of_ae_eventually_iff P hC MeasurableSet.empty (by simpa using h)

open ProbabilityTheory
open TauCeti.Probability (shift shift_iterate_apply shift_iterate_eq_reindex
  measurable_shift_iterate)

/-- The sequence `appendSeq x y`, shifted by the length `k` of the tuple `x`, is `y`. -/
@[simp]
lemma shift_iterate_appendSeq {k : ℕ} (x : Fin k → 𝓧) (y : ℕ → 𝓧) :
    (shift 𝓧)^[k] (appendSeq x y) = y :=
  funext fun i ↦ by rw [shift_iterate_apply, Nat.add_comm, appendSeq_add]

/-- **A tuple followed by a sequence.** If the terms of the tuple are independent of laws `μ i`,
`i < n`, and the terms of the sequence are independent, of laws `μ (n + i)`, and independent of the
tuple, then the tuple followed by the sequence has independent terms of laws `μ i`. -/
lemma measurePreserving_appendSeq (μ : ℕ → Measure 𝓧) [∀ i, IsProbabilityMeasure (μ i)] (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → 𝓧) × (ℕ → 𝓧) ↦ appendSeq p.1 p.2)
      ((Measure.pi fun i : Fin n ↦ μ i).prod (Measure.infinitePi fun i ↦ μ (n + i)))
      (Measure.infinitePi μ) := by
  refine ⟨measurable_appendSeq n, ?_⟩
  have h : (Measure.infinitePi μ).map (fun x ↦ (initSeg n x, fun i ↦ x (n + i))) =
      (Measure.pi fun i : Fin n ↦ μ i).prod (Measure.infinitePi fun i ↦ μ (n + i)) := by
    rw [← (measurePreserving_initSeg μ n).map_eq, initSeg_def]
    -- the first `n` terms and the next ones have disjoint indices
    exact TauCeti.Probability.infinitePi_map_pair_comp μ (add_right_injective n)
      (Set.disjoint_left.2 (by rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; omega))
  rw [← h, Measure.map_map (measurable_appendSeq n) (by fun_prop)]
  simp [Function.comp_def]

/-- If two sequences agree on the first `t` terms, their shifts by `s` agree on the first `t - s`
terms. -/
lemma shift_iterate_eqOn {t : ℕ} {ω ω' : ℕ → 𝓧} (h : ∀ i < t, ω i = ω' i) (s : ℕ) :
    ∀ i < t - s, (shift 𝓧)^[s] ω i = (shift 𝓧)^[s] ω' i := fun i hi ↦ by
  simp only [shift_iterate_apply]
  exact h _ (by omega)

/-- The shift preserves the i.i.d. law. -/
lemma measurePreserving_shift (P : Measure 𝓧) [IsProbabilityMeasure P] :
    MeasurePreserving (shift 𝓧) (Measure.infinitePi fun _ : ℕ ↦ P)
      (Measure.infinitePi fun _ : ℕ ↦ P) :=
  (Measure.ergodic_shift_infinitePi_const P).toMeasurePreserving

/-- The iterates of the shift preserve the i.i.d. law. -/
lemma measurePreserving_shift_iterate (P : Measure 𝓧) [IsProbabilityMeasure P] (t : ℕ) :
    MeasurePreserving (shift 𝓧)^[t] (Measure.infinitePi fun _ : ℕ ↦ P)
      (Measure.infinitePi fun _ : ℕ ↦ P) :=
  (measurePreserving_shift P).iterate t

/-- The first `L` terms of the sequence shifted by `a` are measurable functions of the first `n`
terms, for `a + L ≤ n`: the shift by `a` is measurable from time `n` to time `L` of
`Filtration.piLT`. Hence a function of the first `L` terms, read on the shifted sequence, is a
function of the first `n` terms. -/
lemma measurable_piLT_shift_iterate {a L n : ℕ} (hn : a + L ≤ n) :
    Measurable[Filtration.piLT n, Filtration.piLT L] (shift 𝓧)^[a] := by
  refine Filtration.measurable_piLT_iff.2 fun i hi ↦ ?_
  simp only [shift_iterate_apply]
  exact Filtration.measurable_piLT_apply (by omega)

/-- The first `k + n` terms of the sequence `appendSeq x y`, for a tuple `x` of length `k`, are
measurable functions of `x` and of the first `n` terms of `y`. -/
lemma measurable_piLT_appendSeq (k n : ℕ) :
    Measurable[MeasurableSpace.pi.prod (Filtration.piLT n), Filtration.piLT (k + n)]
      fun p : (Fin k → 𝓧) × (ℕ → 𝓧) ↦ appendSeq p.1 p.2 := by
  refine Filtration.measurable_piLT_iff.2 fun i hi ↦ ?_
  by_cases hik : i < k
  · simp only [appendSeq_of_lt _ _ hik]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [appendSeq_of_le _ _ (not_lt.1 hik)]
    exact (Filtration.measurable_piLT_apply (by omega)).comp measurable_snd

section AppendSeq

variable {𝓢 : Type*} {m𝓢 : MeasurableSpace 𝓢} {𝓖 : Filtration ℕ m𝓢}
  {T : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} {k : ℕ}

/-- Let `T` be a stopping time of the observations and of auxiliary variables revealed along the
filtration `𝓖`. After the auxiliary variables `u` and the first `k` observations `x`, the number
`T (u, appendSeq x y) - k` of the fresh observations `y` until `T` is a stopping time of these fresh
observations. -/
lemma isStoppingTime_appendSeq_sub (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) (u : 𝓢)
    (x : Fin k → 𝓧) :
    IsStoppingTime Filtration.piLT fun y : ℕ → 𝓧 ↦ T (u, appendSeq x y) - (k : WithTop ℕ) :=
  hT.comp_sub_natCast (φ := fun y ↦ (u, appendSeq x y)) fun n ↦
    (𝓖.measurable_prod_prodMk_left Filtration.piLT (k + n) u).comp
      ((measurable_piLT_appendSeq k n).comp (measurable_const.prodMk measurable_id))

/-- If a stopping time is larger than `k` after the auxiliary variables `u` and the first `k`
observations `x`, for some fresh observations, it is so for all the fresh observations. -/
lemma one_le_appendSeq_sub (hT : IsStoppingTime (𝓖.prod Filtration.piLT) T) {u : 𝓢}
    {x : Fin k → 𝓧} {y₀ : ℕ → 𝓧} (h : (k : WithTop ℕ) < T (u, appendSeq x y₀)) (y : ℕ → 𝓧) :
    1 ≤ T (u, appendSeq x y) - (k : WithTop ℕ) := by
  refine ((isStoppingTime_appendSeq_sub hT u x).eq_zero_or_one_le
    Filtration.piLT_zero).resolve_left (fun h0 ↦ ?_) y
  exact h.not_ge (tsub_eq_zero_iff_le.1 (congrFun h0 y₀))

end AppendSeq

/-- Under an i.i.d. law, the first `t` terms are independent of the terms after them. -/
lemma indepFun_initSeg_shift_iterate (P : Measure 𝓧) [IsProbabilityMeasure P] (t : ℕ) :
    IndepFun (initSeg t) ((shift 𝓧)^[t]) (Measure.infinitePi fun _ : ℕ ↦ P) := by
  rw [IndepFun_iff_Indep, ← Filtration.piLT_eq_comap_initSeg, Filtration.piLT_eq_naturalLT,
    shift_iterate_eq_reindex]
  exact (Filtration.indep_naturalLT_of_forall_not_lt measurable_pi_apply
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ P) (X := fun _ x ↦ x) fun _ ↦ measurable_id)
    fun k ↦ by omega).symm

/-- Under an i.i.d. law, a function of the first `t` terms is independent of a function of the
terms after them: the expectation of their product is the product of their expectations. -/
lemma lintegral_mul_comp_shift_iterate (P : Measure 𝓧) [IsProbabilityMeasure P]
    {f g : (ℕ → 𝓧) → ℝ≥0∞} {t : ℕ} (hf : Measurable[Filtration.piLT t] f) (hg : Measurable g) :
    ∫⁻ ω, f ω * g ((shift 𝓧)^[t] ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      (∫⁻ ω, f ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) *
        ∫⁻ ω, g ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  obtain ⟨F, hF, rfl⟩ := hf.exists_eq_comp_initSeg_of_piLT
  rw [← (measurePreserving_shift_iterate P t).lintegral_comp hg]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hF.comp (measurable_initSeg t))
    (hg.comp (measurable_shift_iterate t)) ((indepFun_initSeg_shift_iterate P t).comp hF hg)

open Finset in
/-- **Products over consecutive blocks.** Let `g k`, for `k < n`, be a function of the first `m k`
terms, and read `g 0, …, g (n - 1)` on consecutive blocks of `m 0, …, m (n - 1)` terms. Under an
i.i.d. law, the expectation of their product is the product of their expectations. -/
lemma lintegral_prod_comp_shift_iterate_sum (P : Measure 𝓧) [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {g : ℕ → (ℕ → 𝓧) → ℝ≥0∞} {n : ℕ} (hg : ∀ k < n, Measurable[Filtration.piLT (m k)] (g k)) :
    ∫⁻ ω, ∏ k ∈ range n, g k ((shift 𝓧)^[∑ i ∈ range k, m i] ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      ∏ k ∈ range n, ∫⁻ ω, g k ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprod : Measurable[Filtration.piLT (∑ i ∈ range n, m i)] fun ω ↦
        ∏ k ∈ range n, g k ((shift 𝓧)^[∑ i ∈ range k, m i] ω) := by
      refine Finset.measurable_fun_prod _ fun k hk ↦
        (hg k ?_).comp (measurable_piLT_shift_iterate ?_)
      · exact (mem_range.1 hk).trans n.lt_succ_self
      · rw [← sum_range_succ]
        exact sum_le_sum_of_subset (range_subset_range.2 (mem_range.1 hk))
    simp_rw [prod_range_succ]
    rw [lintegral_mul_comp_shift_iterate P hprod
      ((hg n n.lt_succ_self).mono (Filtration.piLT.le _) le_rfl),
      ih fun k hk ↦ hg k (hk.trans n.lt_succ_self)]

open Finset in
/-- **Events of consecutive blocks are independent.** Let `A k`, for `k < n`, be an event of the
first `m k` terms, and read `A 0, …, A (n - 1)` on consecutive blocks of `m 0, …, m (n - 1)` terms.
Under an i.i.d. law, the probability that they all occur is the product of their probabilities. -/
lemma infinitePi_setOf_forall_shift_iterate_sum_mem (P : Measure 𝓧) [IsProbabilityMeasure P]
    {m : ℕ → ℕ} {A : ℕ → Set (ℕ → 𝓧)} {n : ℕ}
    (hA : ∀ k < n, MeasurableSet[Filtration.piLT (m k)] (A k)) :
    Measure.infinitePi (fun _ : ℕ ↦ P)
        {ω | ∀ k < n, (shift 𝓧)^[∑ i ∈ range k, m i] ω ∈ A k} =
      ∏ k ∈ range n, Measure.infinitePi (fun _ : ℕ ↦ P) (A k) := by
  have hA' (k : ℕ) (hk : k ∈ range n) : MeasurableSet (A k) :=
    Filtration.piLT.le _ _ (hA k (mem_range.1 hk))
  have hset : {ω | ∀ k < n, (shift 𝓧)^[∑ i ∈ range k, m i] ω ∈ A k} =
      ⋂ k ∈ range n, (shift 𝓧)^[∑ i ∈ range k, m i] ⁻¹' A k := by
    ext ω
    simp
  have hmeas : MeasurableSet {ω | ∀ k < n, (shift 𝓧)^[∑ i ∈ range k, m i] ω ∈ A k} := by
    rw [hset]
    exact Finset.measurableSet_biInter _ fun k hk ↦ measurable_shift_iterate _ (hA' k hk)
  have h := lintegral_prod_comp_shift_iterate_sum P (g := fun k ↦ (A k).indicator 1)
    fun k hk ↦ Measurable.indicator measurable_const (hA k hk)
  rw [prod_congr rfl fun k hk ↦ lintegral_indicator_one (hA' k hk)] at h
  rw [← h, ← lintegral_indicator_one hmeas, hset]
  refine lintegral_congr fun ω ↦ ?_
  have hprod := prod_indicator_const_apply (range n)
    (fun k ↦ (shift 𝓧)^[∑ i ∈ range k, m i] ⁻¹' A k) (1 : (ℕ → 𝓧) → ℝ≥0∞) ω
  rw [one_pow] at hprod
  simp_rw [← Set.indicator_comp_right, Pi.one_comp]
  exact hprod.symm

/-- Under an i.i.d. law, the expectation of the product of a real function of the first `t` terms
and a real function of the terms after them is the product of their expectations. -/
lemma integral_mul_comp_shift_iterate (P : Measure 𝓧) [IsProbabilityMeasure P]
    {f g : (ℕ → 𝓧) → ℝ} {t : ℕ} (hf : Measurable[Filtration.piLT t] f) (hg : Measurable g) :
    ∫ ω, f ω * g ((shift 𝓧)^[t] ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      (∫ ω, f ω ∂Measure.infinitePi (fun _ : ℕ ↦ P)) *
        ∫ ω, g ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
  obtain ⟨F, hF, rfl⟩ := hf.exists_eq_comp_initSeg_of_piLT
  have hmap : ∫ ω, g ((shift 𝓧)^[t] ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) =
      ∫ ω, g ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) := by
    rw [← integral_map (measurable_shift_iterate t).aemeasurable
      (by rw [(measurePreserving_shift_iterate P t).map_eq]; exact hg.aestronglyMeasurable),
      (measurePreserving_shift_iterate P t).map_eq]
  rw [← hmap]
  exact ((indepFun_initSeg_shift_iterate P t).comp hF hg).integral_fun_mul_eq_mul_integral
    (hF.comp (measurable_initSeg t)).aestronglyMeasurable
    (hg.comp (measurable_shift_iterate t)).aestronglyMeasurable

end MeasureTheory

namespace MeasureTheory.Measure

/-- The infinite product of a family of measures is `0` as soon as one of them is not a probability
measure. -/
lemma infinitePi_eq_zero_of_not_isProbabilityMeasure {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : (i : ι) → Measure (X i)} {i : ι}
    (h : ¬ IsProbabilityMeasure (μ i)) :
    Measure.infinitePi μ = 0 := by
  have h' : ¬ ∀ j, IsProbabilityMeasure (μ j) := fun h' ↦ h (h' i)
  simp [Measure.infinitePi, h']

/-- The i.i.d. law of marginal `R` is a measurable function of `R` on the space of all measures, and
not only on that of the probability measures (`TauCeti.MeasureTheory.measurable_infinitePi_const`):
it is `0` when `R` is not a probability measure. -/
lemma measurable_infinitePi_const {𝓧 : Type*} [MeasurableSpace 𝓧] :
    Measurable fun R : Measure 𝓧 ↦ Measure.infinitePi fun _ : ℕ ↦ R := by
  refine measurable_of_restrict_of_restrict_compl
    ProbabilityMeasure.measurableSet_isProbabilityMeasure
    TauCeti.MeasureTheory.measurable_infinitePi_const ?_
  convert (measurable_const : Measurable fun _ ↦ (0 : Measure (ℕ → 𝓧))) with R
  exact infinitePi_eq_zero_of_not_isProbabilityMeasure (i := 0) R.property

/-- Under a countable product of probability measures, if almost every point of each factor
satisfies a property, then almost surely every coordinate does. -/
theorem ae_forall_apply_infinitePi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {p : ∀ i, X i → Prop} (h : ∀ i, ∀ᵐ x ∂μ i, p i x) :
    ∀ᵐ x ∂Measure.infinitePi μ, ∀ i, p i (x i) :=
  ae_all_iff.2 fun i ↦ (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae (h i)

/-- Under a countable product of probability measures, if each `N i` is null for `μ i`, then
almost surely no coordinate `x i` is in `N i`. -/
theorem ae_forall_notMem_infinitePi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {N : ∀ i, Set (X i)} (h : ∀ i, μ i (N i) = 0) :
    ∀ᵐ x ∂Measure.infinitePi μ, ∀ i, x i ∉ N i :=
  ae_forall_apply_infinitePi μ fun i ↦ measure_eq_zero_iff_ae_notMem.1 (h i)

/-- If almost every point of the product of the images `(μ i).map (f i)` satisfies a property,
then so does the image `fun i ↦ f i (x i)` of almost every point of the product of the `μ i`:
the product of the images is the image of the product. -/
theorem ae_of_ae_infinitePi_map {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (Y i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, Measurable (f i)) {p : (∀ i, Y i) → Prop}
    (h : ∀ᵐ y ∂Measure.infinitePi (fun i ↦ (μ i).map (f i)), p y) :
    ∀ᵐ x ∂Measure.infinitePi μ, p fun i ↦ f i (x i) := by
  rw [← infinitePi_map_pi μ hf] at h
  exact ae_of_ae_map (Measurable.of_eval fun i ↦ (hf i).comp (measurable_pi_apply i)).aemeasurable
    h

section Reindex

variable {ι κ κ' : Type*} {X : ι → Type*} [∀ k, MeasurableSpace (X k)]

/-- **Rows of independent variables.** Independent variables read at the distinct indices `g i j`
are independent rows `i` of independent variables: the image of the product of probability measures
`μ k` by `x ↦ fun i j ↦ x (g i j)`, for an injective `g`, is the product over `i` of the products
over `j` of the `μ (g i j)`. -/
lemma infinitePi_map_rows_of_inj (μ : ∀ k, Measure (X k)) [∀ k, IsProbabilityMeasure (μ k)]
    {g : κ → κ' → ι} (hg : Function.Injective fun p : κ × κ' ↦ g p.1 p.2) :
    (infinitePi μ).map (fun x i j ↦ x (g i j)) =
      infinitePi fun i ↦ infinitePi fun j ↦ μ (g i j) := by
  have h : (fun (x : ∀ k, X k) i j ↦ x (g i j)) =
      MeasurableEquiv.piCurry (fun i j ↦ X (g i j)) ∘ fun x p ↦ x (g p.1 p.2) := by
    ext x i j
    simp [MeasurableEquiv.coe_piCurry, Sigma.curry]
  have hg' : Function.Injective fun p : (_ : κ) × κ' ↦ g p.1 p.2 :=
    hg.comp (Equiv.sigmaEquivProd κ κ').injective
  rw [h, ← map_map (MeasurableEquiv.measurable _) (by fun_prop),
    map_infinitePi_infinitePi_of_inj hg', infinitePi_map_piCurry fun i j ↦ μ (g i j)]

variable {ι' : Type*} (μ : ∀ k, ι' → Measure (X k)) [∀ k l, IsProbabilityMeasure (μ k l)]

/-- **Reading a table of independent variables at distinct entries.** The image of the product over
`k` of the products over `l` of probability measures `μ k l` by the map that reads the entries
`(g i).1, (g i).2` of a table, for an injective `g`, is the product of the laws of these entries.
The type of the entries may depend on `k`. -/
lemma map_infinitePi_infinitePi_table_of_inj {g : κ → ι × ι'} (hg : Function.Injective g) :
    (infinitePi fun k ↦ infinitePi (μ k)).map (fun x i ↦ x (g i).1 (g i).2) =
      infinitePi fun i ↦ μ (g i).1 (g i).2 := by
  rw [← infinitePi_map_piCurry μ, map_map (by fun_prop) (MeasurableEquiv.measurable _),
    MeasurableEquiv.coe_piCurry]
  exact map_infinitePi_infinitePi_of_inj (P := fun p : (_ : ι) × ι' ↦ μ p.1 p.2)
    ((Equiv.sigmaEquivProd ι ι').symm.injective.comp hg)

/-- **Rows read in a table of independent variables.** The image of the product over `k` of the
products over `l` of probability measures `μ k l` by the map that reads the entry
`(g i j).1, (g i j).2` of a table as the term `j` of the row `i`, for an injective `g`, is the
product over `i` of the products over `j` of the laws of these entries. The type of the entries may
depend on `k`. -/
lemma map_infinitePi_infinitePi_table_rows_of_inj {g : κ → κ' → ι × ι'}
    (hg : Function.Injective fun p : κ × κ' ↦ g p.1 p.2) :
    (infinitePi fun k ↦ infinitePi (μ k)).map (fun x i j ↦ x (g i j).1 (g i j).2) =
      infinitePi fun i ↦ infinitePi fun j ↦ μ (g i j).1 (g i j).2 := by
  rw [← infinitePi_map_piCurry μ, map_map (by fun_prop) (MeasurableEquiv.measurable _),
    MeasurableEquiv.coe_piCurry]
  exact infinitePi_map_rows_of_inj (fun p : (_ : ι) × ι' ↦ μ p.1 p.2)
    (g := fun i j ↦ ⟨(g i j).1, (g i j).2⟩) ((Equiv.sigmaEquivProd ι ι').symm.injective.comp hg)

end Reindex

open ProbabilityTheory Finset in
/-- **The first terms of an i.i.d. sequence and the next terms are independent.** For an i.i.d.
sequence `z` of law `μ`, the first `n` terms `(z i)_{i < n}` lie in `B` and the next `m` terms lie
in `C` with probability `μ^⊗n(B) μ(C)^m`. -/
theorem infinitePi_fin_mem_and_forall_add_mem {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (n m : ℕ) {B : Set (Fin n → X)} {C : Set X} (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) {z | initSeg n z ∈ B ∧ ∀ j < m, z (n + j) ∈ C} =
      Measure.pi (fun _ : Fin n ↦ μ) B * μ C ^ m := by
  -- The first `n` terms and the next `m` terms are independent.
  have h_ind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ id)
    (fun _ ↦ measurable_id)).indepFun_finset (range n) (Ico n (n + m))
    (Finset.disjoint_left.2 fun i hi hi' ↦ by simp at hi hi'; omega) (fun _ ↦ by fun_prop)
  simp only [id] at h_ind
  have h_fin : Measurable fun (u : {i // i ∈ range n} → X) (i : Fin n) ↦
      u ⟨i, mem_range.2 i.isLt⟩ := by fun_prop
  have h_set : {z : ℕ → X | initSeg n z ∈ B ∧ ∀ j < m, z (n + j) ∈ C} =
      (fun z (i : range n) ↦ z i) ⁻¹' ((fun u (i : Fin n) ↦ u ⟨i, mem_range.2 i.isLt⟩) ⁻¹' B) ∩
        (fun z (i : Ico n (n + m)) ↦ z i) ⁻¹' (Set.univ.pi fun _ ↦ C) := by
    ext z
    simp only [initSeg_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, true_implies, Subtype.forall, mem_Ico]
    refine and_congr Iff.rfl ⟨fun h i hi ↦ ?_, fun h j hj ↦ h _ ⟨by omega, by omega⟩⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi.1
    exact h j (by omega)
  rw [h_set, h_ind.measure_inter_preimage_eq_mul _ _ (h_fin hB) (.univ_pi fun _ ↦ hC)]
  congr 1
  · -- The first `n` terms are `n` independent samples of `μ`.
    rw [← (measurePreserving_initSeg (fun _ ↦ μ) n).map_eq,
      Measure.map_apply (measurable_initSeg n) hB, ← Set.preimage_comp, initSeg_def]
    -- Both sides are the preimage of `B` under `z ↦ (z i)_{i : Fin n}`: the composite
    -- `(fun u i ↦ u ⟨i, _⟩) ∘ (fun z i ↦ z i)` unfolds to `fun z i ↦ z ↑⟨i, _⟩`, and
    -- `↑⟨i, _⟩ = i` is `Subtype.val` applied to a constructor.
    rfl
  · have h_pi : (fun z (i : Ico n (n + m)) ↦ z i) ⁻¹' (Set.univ.pi fun _ ↦ C) =
        ((Ico n (n + m) : Finset ℕ) : Set ℕ).pi fun _ ↦ C := by
      ext z
      simp
    rw [h_pi, Measure.infinitePi_pi _ fun _ _ ↦ hC, Finset.prod_const, Nat.card_Ico,
      Nat.add_sub_cancel_left]

open scoped NNReal ENNReal in
/-- **Polarization for i.i.d. laws.** Let `Q` be a probability measure and `P i` probability
measures with `Q + ∑ i, b i • P i = ∑ i, c i • P i`. If two functions of the first `N`
observations, measurable at time `N` of `Filtration.piLT`, have equal integrals under the i.i.d.
law of every convex combination of the `P i`, finite for the first function, then they have equal
integrals under the i.i.d. law of `Q`. -/
lemma lintegral_infinitePi_eq_of_add_sum_eq_sum {𝓧 ι : Type*} {m𝓧 : MeasurableSpace 𝓧}
    [Fintype ι] {P : ι → Measure 𝓧} [∀ i, IsProbabilityMeasure (P i)] {b c : ι → ℝ≥0}
    {Q : Measure 𝓧} [IsProbabilityMeasure Q] (hQ : Q + ∑ i, b i • P i = ∑ i, c i • P i) {N : ℕ}
    {f g : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) N] f)
    (hg : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) N] g)
    (hfg : ∀ w : ι → ℝ≥0, ∑ i, w i = 1 →
      ∫⁻ ω, f ω ∂Measure.infinitePi (fun _ ↦ ∑ i, w i • P i) =
        ∫⁻ ω, g ω ∂Measure.infinitePi (fun _ ↦ ∑ i, w i • P i))
    (hf_ne : ∀ w : ι → ℝ≥0, ∑ i, w i = 1 →
      ∫⁻ ω, f ω ∂Measure.infinitePi (fun _ ↦ ∑ i, w i • P i) ≠ ∞) :
    ∫⁻ ω, f ω ∂Measure.infinitePi (fun _ ↦ Q) = ∫⁻ ω, g ω ∂Measure.infinitePi (fun _ ↦ Q) := by
  obtain ⟨f', hf', rfl⟩ := hf.exists_eq_comp_initSeg_of_piLT
  obtain ⟨g', hg', rfl⟩ := hg.exists_eq_comp_initSeg_of_piLT
  have h (μ : Measure 𝓧) [IsProbabilityMeasure μ] {H : (Fin N → 𝓧) → ℝ≥0∞}
      (hH : Measurable H) :
      ∫⁻ ω, (H ∘ initSeg N) ω ∂Measure.infinitePi (fun _ ↦ μ) =
        ∫⁻ x, H x ∂Measure.pi (fun _ : Fin N ↦ μ) :=
    (measurePreserving_initSeg (fun _ ↦ μ) N).lintegral_comp hH
  rw [h Q hf', h Q hg']
  refine lintegral_pi_eq_of_add_sum_eq_sum hQ (fun w hw ↦ ?_) fun w hw ↦ ?_
  · have := isProbabilityMeasure_sum_smul (P := P) hw
    rw [← h _ hf', ← h _ hg']
    exact hfg w hw
  · have := isProbabilityMeasure_sum_smul (P := P) hw
    rw [← h _ hf']
    exact hf_ne w hw

/-- For independent sequences whose first `n` laws satisfy `μ i ≪ ν i`, the restriction of the
product of the `μ i` to the first `n` terms, time `n` of `Filtration.piLT`, is absolutely
continuous with respect to that of the product of the `ν i`. -/
theorem absolutelyContinuous_trim_piLT_infinitePi {𝓧 : Type*} [MeasurableSpace 𝓧]
    {μ ν : ℕ → Measure 𝓧} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {n : ℕ} (hμν : ∀ i < n, μ i ≪ ν i) :
    (infinitePi μ).trim (Filtration.piLT.le n) ≪ (infinitePi ν).trim (Filtration.piLT.le n) := by
  rw [Filtration.absolutelyContinuous_trim_piLT_iff_map_initSeg,
    (measurePreserving_initSeg μ n).map_eq, (measurePreserving_initSeg ν n).map_eq]
  exact .pi fun i ↦ hμν i i.isLt

/-- The Radon–Nikodym derivative of the restrictions to the first `n` terms, time `n` of
`Filtration.piLT`, of the laws of two independent sequences, the term `i` with law `μ i` and `ν i`
respectively, is the product `ω ↦ ∏ i < n, ∂(μ i)/∂(ν i) (ω i)` of the derivatives of the laws of
these terms. No absolute continuity is assumed. -/
theorem rnDeriv_trim_piLT_infinitePi {𝓧 : Type*} [MeasurableSpace 𝓧] (μ ν : ℕ → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] (n : ℕ) :
    ((infinitePi μ).trim (Filtration.piLT.le n)).rnDeriv
        ((infinitePi ν).trim (Filtration.piLT.le n))
      =ᵐ[(infinitePi ν).trim (Filtration.piLT.le n)]
        fun ω ↦ ∏ i ∈ Finset.range n, (μ i).rnDeriv (ν i) (ω i) := by
  have hprod : Measurable[Filtration.piLT n] fun ω : ℕ → 𝓧 ↦
      ∏ i ∈ Finset.range n, (μ i).rnDeriv (ν i) (ω i) :=
    Finset.measurable_prod _ fun i hi ↦ (measurable_rnDeriv _ _).comp
      (Filtration.measurable_piLT_apply (Finset.mem_range.1 hi))
  -- the σ-algebra at time `n` is generated by `initSeg n`; the rewrite is `rw!` because the proof
  -- `piLT.le n` in the goal depends on this σ-algebra
  rw! [Filtration.piLT_eq_comap_initSeg] at hprod ⊢
  refine (rnDeriv_trim_comap_ae_eq (measurable_initSeg n)).trans (ae_eq_trim_of_measurable _
    ((measurable_rnDeriv _ _).comp (comap_measurable _)) hprod ?_)
  rw [(measurePreserving_initSeg μ n).map_eq, (measurePreserving_initSeg ν n).map_eq]
  filter_upwards [(measurePreserving_initSeg ν n).quasiMeasurePreserving.ae
    (rnDeriv_pi (μ := fun i : Fin n ↦ μ i) (ν := fun i : Fin n ↦ ν i))] with ω hω
  rw [hω, ← Fin.prod_univ_eq_prod_range fun i ↦ (μ i).rnDeriv (ν i) (ω i)]
  simp only [initSeg_apply]

/-- **Densities of independent observations.** If the measure of density `f i` with respect to
`μ i` is at most `ν i` for `i < n`, with `f i` measurable, then on the events of the first `n`
terms, time `n` of `Filtration.piLT`, the law of independent observations of laws `ν i` has a
density at least `ω ↦ ∏ i < n, f i (ω i)` with respect to that of independent observations of laws
`μ i`. -/
theorem setLIntegral_prod_range_le_infinitePi {𝓧 : Type*} [MeasurableSpace 𝓧]
    {μ ν : ℕ → Measure 𝓧} [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {f : ℕ → 𝓧 → ℝ≥0∞} {n : ℕ} (hf : ∀ i < n, Measurable (f i))
    (h : ∀ i < n, (μ i).withDensity (f i) ≤ ν i) {s : Set (ℕ → 𝓧)}
    (hs : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) n] s) :
    ∫⁻ ω in s, ∏ i ∈ Finset.range n, f i (ω i) ∂(infinitePi μ) ≤ infinitePi ν s := by
  rw [Filtration.piLT_eq_comap_initSeg] at hs
  obtain ⟨B, hB, rfl⟩ := hs
  have hprod : Measurable fun x : Fin n → 𝓧 ↦ ∏ i : Fin n, f i (x i) :=
    Finset.measurable_fun_prod _ fun i _ ↦ (hf i i.isLt).comp (measurable_pi_apply i)
  calc ∫⁻ ω in initSeg n ⁻¹' B, ∏ i ∈ Finset.range n, f i (ω i) ∂(infinitePi μ)
      = ∫⁻ ω in initSeg n ⁻¹' B, ∏ i : Fin n, f i (initSeg n ω i) ∂(infinitePi μ) := by
        simp only [Finset.prod_range, initSeg_apply]
    _ = (Measure.pi fun i : Fin n ↦ μ i).withDensity (fun x ↦ ∏ i : Fin n, f i (x i)) B := by
        rw [(measurePreserving_initSeg μ n).setLIntegral_comp_preimage hB hprod,
          withDensity_apply _ hB]
    _ ≤ (Measure.pi fun i : Fin n ↦ ν i) B :=
        withDensity_prod_le_pi (f := fun i : Fin n ↦ f i) (fun i ↦ hf i i.isLt)
          (fun i ↦ h i i.isLt) B
    _ = infinitePi ν (initSeg n ⁻¹' B) :=
        ((measurePreserving_initSeg ν n).measure_preimage hB.nullMeasurableSet).symm

/-- **A product charges the histories of the atoms of its factors.** If the first `n` factors of a
product of probability measures charge the first `n` terms of a sequence `ω`, then the product
charges every event that contains `ω` and is measurable for these terms, at time `n` of
`Filtration.piLT`. -/
theorem infinitePi_ne_zero_of_measurableSet_piLT {𝓧 : Type*} [MeasurableSpace 𝓧]
    {μ : ℕ → Measure 𝓧} [∀ k, IsProbabilityMeasure (μ k)] {n : ℕ} {ω : ℕ → 𝓧}
    (hω : ∀ k < n, μ k {ω k} ≠ 0) {A : Set (ℕ → 𝓧)} (hA : MeasurableSet[Filtration.piLT n] A)
    (hωA : ω ∈ A) : infinitePi μ A ≠ 0 := by
  -- on the first `n` terms, the Dirac mass at `ω` is absolutely continuous with respect to the
  -- product
  have hac := absolutelyContinuous_trim_piLT_infinitePi (μ := fun k ↦ dirac (ω k)) (ν := μ)
    fun k hk ↦ dirac_absolutelyContinuous_iff.2 (hω k hk)
  intro h
  have h0 := hac ((trim_measurableSet_eq _ hA).trans h)
  rw [trim_measurableSet_eq _ hA, infinitePi_dirac, dirac_apply_of_mem hωA] at h0
  exact one_ne_zero h0

section Update

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- **A product with one factor replaced.** The product of probability measures `μ i` in which the
factor `j` is replaced by `ν` is the law of a point drawn from the product of the `μ i`, in which
the coordinate `j` is replaced by an independent draw from `ν`. -/
theorem infinitePi_update [DecidableEq ι] (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) (ν : Measure (X j)) [IsProbabilityMeasure ν] :
    infinitePi (Function.update μ j ν) =
      ((infinitePi μ).prod ν).map fun p ↦ Function.update p.1 j p.2 := by
  refine (eq_infinitePi _ fun s t ht ↦ ?_).symm
  rw [map_apply measurable_update' (.pi s.countable_toSet fun i _ ↦ ht i)]
  have h_pre : (fun p : (Π i, X i) × X j ↦ Function.update p.1 j p.2) ⁻¹' (s : Set ι).pi t =
      ((s.erase j : Finset ι) : Set ι).pi t ×ˢ (if j ∈ s then t j else Set.univ) := by
    ext ⟨ω, x⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun h i hi ↦ ?_⟩
    · simpa [Function.update_of_ne hi.1] using h i hi.2
    · split_ifs with hj
      · simpa using h j hj
      · exact Set.mem_univ x
    · rcases eq_or_ne i j with rfl | hij
      · simpa [hi] using h.2
      · simpa [Function.update_of_ne hij] using h.1 i ⟨hij, hi⟩
  rw [h_pre, prod_prod, infinitePi_pi _ fun i _ ↦ ht i]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, mul_comm]
    exact (Finset.prod_apply_update_of_mem hj (fun i (m : Measure (X i)) ↦ m (t i)) μ ν).symm
  · rw [ite_eq_right hj, measure_univ, mul_one, Finset.erase_eq_of_notMem hj]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

/-- The mass of a measurable set under a product of probability measures in which the factor `j` is
`ν` is the integral, over `x` of law `ν`, of the mass under the product of the `μ i` of the points
that are in the set once their coordinate `j` is replaced by `x`. -/
theorem infinitePi_update_apply [DecidableEq ι] (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) (ν : Measure (X j)) [IsProbabilityMeasure ν]
    {s : Set (Π i, X i)} (hs : MeasurableSet s) :
    infinitePi (Function.update μ j ν) s =
      ∫⁻ x, infinitePi μ ((Function.update · j x) ⁻¹' s) ∂ν := by
  rw [infinitePi_update, map_apply measurable_update' hs, prod_apply_symm (measurable_update' hs)]
  simp only [Set.preimage_preimage]

/-- The mass of a measurable set under a finite product of probability measures in which the factor
`j` is `ν` is the integral, over `x` of law `ν`, of the mass under the product of the `μ i` of the
points that are in the set once their coordinate `j` is replaced by `x`. -/
theorem pi_update_apply [Fintype ι] [DecidableEq ι] (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) (ν : Measure (X j)) [IsProbabilityMeasure ν]
    {s : Set (Π i, X i)} (hs : MeasurableSet s) :
    Measure.pi (Function.update μ j ν) s =
      ∫⁻ x, Measure.pi μ ((Function.update · j x) ⁻¹' s) ∂ν := by
  simp only [← infinitePi_eq_pi, infinitePi_update_apply μ j ν hs]

/-- **Tonelli's theorem at one coordinate.** The integral under a product of probability measures
in which the factor `j` is `ν` is the integral, in the coordinate `j` under `ν`, of the integral
under the product of the `μ i` with the coordinate `j` replaced. -/
theorem lintegral_infinitePi_update [DecidableEq ι] (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (j : ι) (ν : Measure (X j)) [IsProbabilityMeasure ν]
    {f : (Π i, X i) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂infinitePi (Function.update μ j ν) =
      ∫⁻ x, ∫⁻ ω, f (Function.update ω j x) ∂infinitePi μ ∂ν := by
  rw [infinitePi_update, lintegral_map hf measurable_update']
  exact lintegral_prod_symm _ (hf.comp measurable_update').aemeasurable

/-- The integral of a function of the coordinates in a set `s`, of any cardinality, under a product
of probability measures only depends on the factors of these coordinates. -/
theorem lintegral_infinitePi_congr_of_dependsOn {μ μ' : (i : ι) → Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (μ' i)] {s : Set ι}
    (h : ∀ i ∈ s, μ i = μ' i) {f : (Π i, X i) → ℝ≥0∞} (hf : Measurable f)
    (hfs : DependsOn f s) :
    ∫⁻ ω, f ω ∂infinitePi μ = ∫⁻ ω, f ω ∂infinitePi μ' := by
  classical
  have (i : ι) : Nonempty (X i) := nonempty_of_isProbabilityMeasure (μ i)
  -- extend a point of `Π i : s, X i` by fixed values off `s`
  let x₀ : Π i, X i := fun i ↦ Classical.arbitrary (X i)
  let ext : (Π i : s, X i) → Π i, X i := fun y ↦
    (Equiv.piEquivPiSubtypeProd (· ∈ s) X).symm (y, fun i ↦ x₀ i)
  have hext : Measurable ext := by fun_prop
  have hfg (ω : Π i, X i) : f ω = (f ∘ ext) (s.domRestrict ω) :=
    hfs fun i hi ↦ by simp [ext, hi, Set.domRestrict]
  have hr : Measurable (s.domRestrict (π := X)) := s.measurable_restrict
  simp_rw [hfg]
  rw [← lintegral_map (hf.comp hext) hr, ← lintegral_map (hf.comp hext) hr,
    infinitePi_map_restrict', infinitePi_map_restrict']
  congr 2
  exact funext fun i ↦ h i i.property

end Update

open ProbabilityTheory in
/-- **Disjoint sets of coordinates are independent under a product of probability measures `μ i`.**
For disjoint sets `s` and `t` of coordinates, of any cardinality, the joint law of the restrictions
to `s` and to `t` is the product of two measures: the product of the `μ i` for `i ∈ s`, and that of
the `μ i` for `i ∈ t`. -/
theorem infinitePi_map_domRestrict_prod {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {s t : Set ι}
    (hst : Disjoint s t) :
    (infinitePi μ).map (fun x ↦ (s.domRestrict x, t.domRestrict x)) =
      (infinitePi fun i : s ↦ μ i).prod (infinitePi fun i : t ↦ μ i) := by
  -- `s.domRestrict` is `fun x (i : s) ↦ x i` (`Set.domRestrict_def`)
  have h : IndepFun s.domRestrict t.domRestrict (infinitePi μ) :=
    (iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun_set s t hst
      measurable_pi_apply
  rw [h.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop), infinitePi_map_restrict',
    infinitePi_map_restrict']

/-- Under a product of probability measures, the joint law of the coordinates in a set `t` and of a
coordinate `i ∉ t` is the product of the product of the factors of the coordinates in `t` and of the
factor `i`. -/
theorem infinitePi_map_domRestrict_prodMk_eval {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {t : Set ι} {i : ι} (hi : i ∉ t) :
    (infinitePi μ).map (fun x ↦ (t.domRestrict x, x i)) =
      (infinitePi fun j : t ↦ μ j).prod (μ i) := by
  have h := congrArg (Measure.map (Prod.map id fun y ↦ y ⟨i, rfl⟩))
    (infinitePi_map_domRestrict_prod μ (t := {i}) (by simpa using hi))
  rwa [map_map (by fun_prop) (by fun_prop), ← map_prod_map _ _ measurable_id (by fun_prop),
    map_id, infinitePi_map_eval] at h

end MeasureTheory.Measure

namespace ProbabilityTheory

open MeasureTheory

/-- Under a product of probability measures, events of two different coordinates are independent. -/
theorem indepSet_eval_preimage_infinitePi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i j : ι} (hij : i ≠ j) {s : Set (X i)} {t : Set (X j)} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    IndepSet (Function.eval i ⁻¹' s) (Function.eval j ⁻¹' t) (Measure.infinitePi μ) :=
  (indepSet_iff_measure_inter_eq_mul (measurable_pi_apply i hs) (measurable_pi_apply j ht) _).2
    (((iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun
      hij).measure_inter_preimage_eq_mul s t hs ht)

/-- Under a product of probability measures, almost everywhere measurable functions of the
coordinates are independent. Mathlib's `iIndepFun_infinitePi` is for measurable functions. -/
lemma iIndepFun_comp_eval_infinitePi {ι : Type*} {X E : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (E i)] {μ : (i : ι) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (i : ι) → X i → E i} (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    iIndepFun (fun i ω ↦ f i (ω i)) (Measure.infinitePi μ) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi μ).comp₀ f
    (fun i ↦ (measurable_pi_apply i).aemeasurable)
    fun i ↦ by rw [(measurePreserving_eval_infinitePi μ i).map_eq]; exact hf i

/-- Under the product of a product of probability measures and of a probability measure `ξ`, the
coordinate `i` of the first component is independent of every measurable function `f` of the pair
that depends on the first component through the coordinates in a set `s` only, for `i ∉ s`. -/
theorem indepFun_fst_apply_of_dependsOn {ι 𝓣 β : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace 𝓣] [MeasurableSpace β] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (ξ : Measure 𝓣) [IsProbabilityMeasure ξ] {s : Set ι} {i : ι}
    (hi : i ∉ s) {f : (∀ i, X i) × 𝓣 → β} (hf : Measurable f)
    (hfs : ∀ t, DependsOn (fun x ↦ f (x, t)) s) :
    IndepFun (fun p ↦ p.1 i) f ((Measure.infinitePi μ).prod ξ) := by
  classical
  -- a product of probability measures charges some point
  obtain ⟨x₀⟩ : Nonempty (∀ i, X i) := (Measure.infinitePi μ).nonempty_of_neZero
  have hind : IndepFun (fun x ↦ x i) s.domRestrict (Measure.infinitePi μ) := by
    refine ((indepFun_iff_map_prod_eq_prod_map_map (by fun_prop)
      (measurable_pi_apply i).aemeasurable).2 ?_).symm
    rw [Measure.infinitePi_map_domRestrict_prodMk_eval μ hi, Measure.infinitePi_map_eval,
      Measure.infinitePi_map_restrict']
  -- `f` is a function of the coordinates in `s` and of the second component
  let e : (∀ j : s, X j) × 𝓣 → (∀ i, X i) × 𝓣 :=
    fun p ↦ (fun j ↦ if hj : j ∈ s then p.1 ⟨j, hj⟩ else x₀ j, p.2)
  have he : Measurable e := by fun_prop
  have hfe : f = (f ∘ e) ∘ fun p ↦ (s.domRestrict p.1, p.2) :=
    funext fun p ↦ hfs p.2 fun j hj ↦ by simp [hj]
  rw [hfe]
  exact (hind.fst_prod (by fun_prop) (by fun_prop)).comp measurable_id (hf.comp he)

/-- Under the product of a probability measure `ξ` and of a product of probability measures, the
coordinate `i` of the second component is independent of every measurable function `f` of the pair
that depends on the second component through the coordinates in a set `s` only, for `i ∉ s`. -/
theorem indepFun_snd_apply_of_dependsOn {ι 𝓣 β : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace 𝓣] [MeasurableSpace β] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (ξ : Measure 𝓣) [IsProbabilityMeasure ξ] {s : Set ι} {i : ι}
    (hi : i ∉ s) {f : 𝓣 × (∀ i, X i) → β} (hf : Measurable f)
    (hfs : ∀ t, DependsOn (fun x ↦ f (t, x)) s) :
    IndepFun (fun p ↦ p.2 i) f (ξ.prod (Measure.infinitePi μ)) := by
  rw [← Measure.prod_swap, indepFun_map_iff (by fun_prop) (by fun_prop) hf.aemeasurable]
  exact indepFun_fst_apply_of_dependsOn μ ξ hi (hf.comp measurable_swap) hfs

/-! ### Independent fair bits -/

section FairBits

variable {ι : Type*}

/-- The event that the `k`-th bit of a family of bits is `1` is measurable. -/
lemma measurableSet_setOf_apply_eq_true (k : ι) : MeasurableSet {z : ι → Bool | z k = true} :=
  measurableSet_eq_fun (measurable_pi_apply k) measurable_const

/-- The event that the `k`-th bit of the second coordinate is `1` is measurable. -/
lemma measurableSet_setOf_snd_eq_true {𝓨 : Type*} [MeasurableSpace 𝓨] (k : ι) :
    MeasurableSet {x : 𝓨 × (ι → Bool) | x.2 k = true} :=
  measurable_snd (measurableSet_setOf_apply_eq_true k)

/-- Among independent fair bits, each bit is `1` with probability `1 / 2`. -/
lemma infinitePi_uniformOn_setOf_eq_true (k : ι) :
    Measure.infinitePi (fun _ : ι ↦ uniformOn (Set.univ : Set Bool)) {z | z k = true} = 2⁻¹ := by
  refine ((measurePreserving_eval_infinitePi (fun _ : ι ↦ uniformOn (Set.univ : Set Bool))
    k).measure_preimage (measurableSet_singleton true).nullMeasurableSet).trans ?_
  rw [uniformOn_univ]
  simp

/-- Under the product of a probability measure and of independent fair bits, each bit is `1` with
probability `1 / 2`. -/
lemma prod_infinitePi_uniformOn_setOf_snd_eq_true {𝓨 : Type*} [MeasurableSpace 𝓨] (ν : Measure 𝓨)
    [IsProbabilityMeasure ν] (k : ι) :
    ν.prod (Measure.infinitePi fun _ : ι ↦ uniformOn (Set.univ : Set Bool)) {x | x.2 k = true} =
      2⁻¹ :=
  (measurePreserving_snd.measure_preimage
    (measurableSet_setOf_apply_eq_true k).nullMeasurableSet).trans
    (infinitePi_uniformOn_setOf_eq_true k)

/-- For independent fair bits conditioned on the `k`-th bit being `1`, the `k`-th bit is `1` almost
surely, and every other bit is `1` with probability `1 / 2`. -/
lemma infinitePi_uniformOn_cond_setOf_eq_true [DecidableEq ι] (j k : ι) :
    (Measure.infinitePi (fun _ : ι ↦ uniformOn (Set.univ : Set Bool)))[|{z | z k = true}]
      {z | z j = true} = if j = k then 1 else 2⁻¹ := by
  rw [cond_apply (measurableSet_setOf_apply_eq_true k)]
  split_ifs with hjk
  · rw [hjk, Set.inter_self, infinitePi_uniformOn_setOf_eq_true]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · have h := (indepSet_eval_preimage_infinitePi (fun _ : ι ↦ uniformOn (Set.univ : Set Bool))
      (Ne.symm hjk) (measurableSet_singleton true)
      (measurableSet_singleton true)).measure_inter_eq_mul
    -- the two events are the preimages of `{true}` by the coordinates `k` and `j`
    change Measure.infinitePi _ ({z : ι → Bool | z k = true} ∩ {z : ι → Bool | z j = true}) =
      Measure.infinitePi _ {z : ι → Bool | z k = true} *
        Measure.infinitePi _ {z : ι → Bool | z j = true} at h
    rw [h, infinitePi_uniformOn_setOf_eq_true, infinitePi_uniformOn_setOf_eq_true, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

end FairBits

/-! ### The next term of a sequence -/

section StrictPast

variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Under a product of probability measures `μ`, for an event `s` determined by the coordinates
`j < i` and an almost everywhere measurable `f`, `∫⁻ ω in s, f (ω i) = (Π μ) s * ∫⁻ f ∂μ i`. -/
lemma setLIntegral_comp_eval_infinitePi (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {i : ι} {f : X i → ℝ≥0∞} (hf : AEMeasurable f (μ i))
    {s : Set (Π i, X i)} (hs : MeasurableSet[Filtration.piLT (X := X) i] s) :
    ∫⁻ ω in s, f (ω i) ∂(Measure.infinitePi μ) =
      (Measure.infinitePi μ) s * ∫⁻ x, f x ∂μ i := by
  have hmap := (measurePreserving_eval_infinitePi μ i).map_eq
  rw [Filtration.piLT_eq_naturalLT] at hs
  rw [(Filtration.indep_naturalLT_infinitePi μ i).symm.setLIntegral_eq_mul (Filtration.le _ i)
    (measurable_pi_apply _).aemeasurable hs (hmap ▸ hf), ← hmap,
    lintegral_map' (hmap ▸ hf) (measurable_pi_apply _).aemeasurable]

/-- Under a product of probability measures `μ`, for an event `s` determined by the coordinates
`j < i` and an almost everywhere strongly measurable `f`,
`∫ ω in s, f (ω i) = (Π μ).real s • ∫ f ∂μ i`. -/
lemma setIntegral_comp_eval_infinitePi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {i : ι} {f : X i → E}
    (hf : AEStronglyMeasurable f (μ i)) {s : Set (Π i, X i)}
    (hs : MeasurableSet[Filtration.piLT (X := X) i] s) :
    ∫ ω in s, f (ω i) ∂(Measure.infinitePi μ) =
      (Measure.infinitePi μ).real s • ∫ x, f x ∂μ i := by
  have hmap := (measurePreserving_eval_infinitePi μ i).map_eq
  rw [Filtration.piLT_eq_naturalLT] at hs
  rw [(Filtration.indep_naturalLT_infinitePi μ i).symm.setIntegral_eq_smul (Filtration.le _ i)
    (measurable_pi_apply _).aemeasurable hs (hmap ▸ hf), integral_comp_eval_infinitePi hf]

/-- Under a product of probability measures `μ`, for an event `s` determined by the coordinates
`j < i` and an almost everywhere measurable `f` with values in `[-∞, ∞]`,
`∫ᵉ ω in s, f (ω i) = (Π μ) s * ∫ᵉ f ∂μ i`. -/
lemma setEIntegral_comp_eval_infinitePi (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] {i : ι} {f : X i → EReal} (hf : AEMeasurable f (μ i))
    {s : Set (Π i, X i)} (hs : MeasurableSet[Filtration.piLT (X := X) i] s) :
    ∫ᵉ ω in s, f (ω i) ∂(Measure.infinitePi μ) =
      ((Measure.infinitePi μ) s : EReal) * ∫ᵉ x, f x ∂μ i := by
  rw [eintegral, setLIntegral_comp_eval_infinitePi μ (f := fun x ↦ (f x).toENNReal)
      hf.ereal_toENNReal hs,
    setLIntegral_comp_eval_infinitePi μ (f := fun x ↦ (-f x).toENNReal)
      (measurable_neg.comp_aemeasurable hf).ereal_toENNReal hs, eintegral]
  simp only [EReal.coe_ennreal_mul]
  exact (EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_ennreal_nonneg _) (by simp)).symm

end StrictPast

variable {X : ℕ → Type*} [mX : ∀ n, MeasurableSpace (X n)]

/-- Under a product of probability measures, the term `n + 1` of a sequence is independent of its
first `n + 1` terms, that is, of time `n` of `Filtration.piLE`. -/
lemma indep_piLE_comap_eval_succ (μ : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    Indep (Filtration.piLE (X := X) n) ((mX (n + 1)).comap fun ω : Π n, X n ↦ ω (n + 1))
      (Measure.infinitePi μ) := by
  rw [← Filtration.piLT_add_one, Filtration.piLT_eq_naturalLT]
  exact (Filtration.indep_naturalLT_infinitePi μ (n + 1)).symm

/-- Under a product of probability measures `μ`, for an event `s` determined by the first `n + 1`
terms of a sequence and an almost everywhere measurable `f`,
`∫⁻ ω in s, f (ω (n + 1)) = (Π μ) s * ∫⁻ f ∂μ (n + 1)`. -/
lemma setLIntegral_comp_eval_succ_infinitePi (μ : (n : ℕ) → Measure (X n))
    [∀ n, IsProbabilityMeasure (μ n)] {n : ℕ} {f : X (n + 1) → ℝ≥0∞}
    (hf : AEMeasurable f (μ (n + 1)))
    {s : Set (Π n, X n)} (hs : MeasurableSet[Filtration.piLE (X := X) n] s) :
    ∫⁻ ω in s, f (ω (n + 1)) ∂(Measure.infinitePi μ) =
      (Measure.infinitePi μ) s * ∫⁻ x, f x ∂μ (n + 1) :=
  setLIntegral_comp_eval_infinitePi μ hf (by rwa [Filtration.piLT_add_one])

/-- Under a product of probability measures `μ`, for an event `s` determined by the first `n + 1`
terms of a sequence and an almost everywhere strongly measurable `f`,
`∫ ω in s, f (ω (n + 1)) = (Π μ).real s • ∫ f ∂μ (n + 1)`. -/
lemma setIntegral_comp_eval_succ_infinitePi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : (n : ℕ) → Measure (X n)) [∀ n, IsProbabilityMeasure (μ n)] {n : ℕ} {f : X (n + 1) → E}
    (hf : AEStronglyMeasurable f (μ (n + 1)))
    {s : Set (Π n, X n)} (hs : MeasurableSet[Filtration.piLE (X := X) n] s) :
    ∫ ω in s, f (ω (n + 1)) ∂(Measure.infinitePi μ) =
      (Measure.infinitePi μ).real s • ∫ x, f x ∂μ (n + 1) :=
  setIntegral_comp_eval_infinitePi μ hf (by rwa [Filtration.piLT_add_one])

end ProbabilityTheory
