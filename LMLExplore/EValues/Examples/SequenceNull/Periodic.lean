/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.LevelStoppingTime
public import LMLExplore.EValues.SequenceNull.LogGrowth
public import LMLExplore.Probability.Process.Filtration
public import LMLExplore.Probability.ProductMeasure.Periodic
public import Mathlib.Analysis.Asymptotics.LinearGrowth
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.EValues.TestBet
import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
import LMLExplore.InformationTheory.KullbackLeibler.Mixture
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.MeasureTheory.Measure.Portmanteau
import LMLExplore.MeasureTheory.Measure.Real
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Weakly compact nulls of stationary laws whose evidence is logarithmic, or has no rate

Let `Q` be the law of a sequence of independent letters of law `μ`, a probability measure on a
measurable space `𝓧`, and let `x₀ : 𝓧`. The null `periodicNull μ x₀ w L` contains the law of the
constant sequence `x₀` and, for every `i : ℕ`, the mixture that gives weight `w i` to the law
`μ.periodicLaw (L i)` of the sequence that repeats a block of `L i` independent letters, and weight
`1 - w i` to the constant sequence.

* All these laws are stationary. For weights that are at most `1` and tend to `0` they are
  probability measures and they converge to the law of the constant sequence, so the null is weakly
  compact.
* If `μ` gives a probability in `(0, 1)` to a measurable set `s`, and if the blocks are not empty,
  each of them is at infinite relative entropy from `Q` on the first `n` letters for `n` large:
  under the member `i`, almost surely the letter `L i` is in `s` when the letter `0` is.
* The first `n ≤ L i` letters under the member `i` have a law that is at least `w i` times the law
  of `n` independent letters. So the e-variables of the first `n` letters for the null have expected
  logarithms of at most `log (1 / w i)` under `Q`, and a level-`α` sequential test stops after at
  most `n` letters with probability at most `α / w i` under `Q`.
* Conversely, for `n > L i`, the event that the letter `0` is in `s` and the letter `L i` is not has
  probability zero under the member `i` and under the law of the constant sequence, and a positive
  probability under `Q`. A finite set of members can be excluded in this way at once, with an event
  that has a small probability under the other members if their weights are small.

With blocks of `i + 1` letters and weights `1 / (i + 1)`, the largest e-power for `n ≠ 0` letters is
at most `log n`, and level-`α` tests with `α < 1` need at least `1 / (2 * α)` observations on
average under `Q`. Compare with a null of laws of independent observations of the same law, on a
pseudo-metrizable space with its Borel σ-algebra. If the set of the laws of one observation is
weakly compact, then the largest e-power for `n` observations, divided by `n`, tends to the smallest
relative entropy from `μ` to this set
(`ProbabilityTheory.tendsto_maxLogGrowth_div_bipolarRate`,
`ProbabilityTheory.bipolarRate_eq_klInf_of_isCompact`), so the growth is at least linear when this
relative entropy is positive. Here the members are stationary and at infinite relative entropy, and
the growth is at most logarithmic.

With blocks of `2 ^ (i ^ 3 + i)` letters and weights `exp (-2 ^ (i ^ 3))`, the largest e-power for
`n` letters, divided by `n`, has the lower limit `0` and the upper limit `∞`. It is at most
`2 ^ (-i)` for `n = 2 ^ (i ^ 3 + i)`, and for one more letter the members `0, …, i` can be excluded
together. So a weakly compact null of stationary laws may have no rate of growth.

## Main definitions

* `ProbabilityTheory.periodicNull μ x₀ w L`: the null of the law of the constant sequence `x₀` and
  of the mixtures of this law and of the laws of repeated blocks of `L i` letters, with weights
  `w i`.

## Main statements

For a probability measure `μ`:

* `ProbabilityTheory.measurePreserving_shift_of_mem_periodicNull`: the members of the null are
  invariant by the shift.
* `ProbabilityTheory.isCompact_setOfPred_mem_periodicNull`: if the weights are at most `1` and tend
  to `0`, the null is weakly compact.
* `ProbabilityTheory.eventually_klDiv_map_initSeg_eq_top_of_mem_periodicNull`: if `μ` gives a
  probability in `(0, 1)` to a measurable set and `L i ≠ 0` for every `i`, every member of the null
  is at infinite relative entropy from independent letters, for the first `n` letters and `n` large.
* `ProbabilityTheory.seqLogGrowth_piLT_periodicNull_le`: for `w i ≤ 1` and `n ≤ L i`, the
  largest e-power for the first `n` letters is at most `log (1 / w i)`.
* `ProbabilityTheory.linearGrowthInf_seqLogGrowth_piLT_periodicNull_le`: if `L i → ∞`, the lower
  limit of the largest e-power for `n` letters, divided by `n`, is at most the lower limit of
  `log (1 / w i) / L i`.
* `ProbabilityTheory.IsLevelStoppingTime.mul_measure_le_le_of_periodicNull`: for `n ≤ L i`, a
  level-`α` sequential test stops after at most `n` independent letters with a probability `p` such
  that `w i * p ≤ α`.
* `ProbabilityTheory.IsLevelStoppingTime.inv_two_mul_le_lintegral_of_periodicNull`: for blocks of
  `i + 1` letters with weights `1 / (i + 1)`, a level-`α` sequential test with `α < 1` has an
  expected number of observations of at least `1 / (2 * α)` for independent letters.
* `ProbabilityTheory.exists_isCompact_measurePreserving_shift_seqLogGrowth_le_log`: the example
  with at most logarithmic evidence, for a probability measure `μ` that gives a probability in
  `(0, 1)` to a measurable set [EVR26, Note 62, Proposition 8 (1)].
* `ProbabilityTheory.mul_pow_mul_sub_log_two_le_seqLogGrowth_piLT_periodicNull`: let the members
  `k ∈ I` of the null, for a nonempty finite set `I`, have nonempty blocks of less than `n` letters,
  and the other members have weights at most `exp (-y)`. Then the largest e-power for the first `n`
  letters is at least `μ s * μ sᶜ ^ #I * y - log 2`, for every measurable set `s`.
* `ProbabilityTheory.exists_isCompact_measurePreserving_shift_linearGrowth_seqLogGrowth`: the
  example without a rate of growth, for the same measures `μ`
  [EVR26, Note 62, Proposition 8 (3)].

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DependentNulls/PeriodicNulls.lean` and
`EValuesResearch/Results/DependentNulls/Ergodic.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, stated there for fair bits and for blocks of at least two letters. With the block of one
letter, the expected number of observations is at least `1 / (2 * α)` for `α < 1`; the bound of the
source is `1 / (2 * α) - α`, for every `α`. In the example without a rate, the source has blocks of
`2 ^ (i ^ 2)` letters and weights `exp (-2 ^ (i ^ 2))`, and a lower limit at most `1`. The longer
blocks used here are enough for all the measures `μ`, and the weights, larger than `exp (-L i)`,
give the lower limit `0`.

Weak compactness is stated, as in the rest of the library, for the set of the elements of
`ProbabilityMeasure (ℕ → 𝓧)` that are in the null, which is a set of measures.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62.
-/

public section

open Filter InformationTheory LinearGrowth MeasureTheory Set TauCeti.Probability
open scoped ENNReal Finset Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {μ : Measure 𝓧} {x₀ : 𝓧} {w : ℕ → ℝ≥0∞} {L : ℕ → ℕ}
  {P : Measure (ℕ → 𝓧)} {i n : ℕ}

/-! ### The null -/

/-- The null of the law of the constant sequence `x₀, x₀, …` and, for every `i`, of the mixture that
gives weight `w i` to the law of the sequence that repeats a block of `L i` independent letters of
law `μ`, and weight `1 - w i` to the constant sequence. -/
noncomputable def periodicNull (μ : Measure 𝓧) (x₀ : 𝓧) (w : ℕ → ℝ≥0∞) (L : ℕ → ℕ) :
    Set (Measure (ℕ → 𝓧)) :=
  insert (Measure.dirac fun _ ↦ x₀)
    (Set.range fun i ↦ (1 - w i) • Measure.dirac (fun _ ↦ x₀) + w i • μ.periodicLaw (L i))

/-- The members of the null are the law of the constant sequence and the mixtures. -/
lemma mem_periodicNull_iff : P ∈ periodicNull μ x₀ w L ↔ P = Measure.dirac (fun _ ↦ x₀) ∨
    ∃ i, (1 - w i) • Measure.dirac (fun _ ↦ x₀) + w i • μ.periodicLaw (L i) = P :=
  Iff.rfl

variable (μ x₀ w L) in
/-- The law of the constant sequence is in the null. -/
lemma dirac_mem_periodicNull : Measure.dirac (fun _ ↦ x₀) ∈ periodicNull μ x₀ w L :=
  mem_periodicNull_iff.2 (.inl rfl)

variable (μ x₀ w L i) in
/-- The mixture `i` is in the null. -/
lemma mixture_mem_periodicNull :
    (1 - w i) • Measure.dirac (fun _ ↦ x₀) + w i • μ.periodicLaw (L i) ∈ periodicNull μ x₀ w L :=
  mem_periodicNull_iff.2 (.inr ⟨i, rfl⟩)

/-- If the blocks are nonempty, then for every member `P` of the null and every measurable set `s`
there is a time `j ≠ 0` such that, `P`-almost surely, the letter `j` is in `s` if the letter `0`
is. -/
lemma exists_measure_inter_eq_zero_of_mem_periodicNull {s : Set 𝓧} (hs : MeasurableSet s)
    (hL : ∀ i, L i ≠ 0) (hP : P ∈ periodicNull μ x₀ w L) :
    ∃ j ≠ 0, P (Function.eval 0 ⁻¹' s ∩ Function.eval j ⁻¹' sᶜ) = 0 := by
  have hδ (j : ℕ) : Measure.dirac (fun _ : ℕ ↦ x₀)
      (Function.eval 0 ⁻¹' s ∩ Function.eval j ⁻¹' sᶜ) = 0 := by
    rw [Measure.dirac_apply' _
      ((measurable_pi_apply 0 hs).inter (measurable_pi_apply j hs.compl))]
    simp
  obtain rfl | ⟨i, rfl⟩ := mem_periodicNull_iff.1 hP
  · exact ⟨1, one_ne_zero, hδ 1⟩
  · refine ⟨L i, hL i, ?_⟩
    have h : μ.periodicLaw (L i) (Function.eval 0 ⁻¹' s ∩ Function.eval (L i) ⁻¹' sᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [μ.ae_periodicLaw_add_mem_iff (L i) hs 0] with ω hω
      simp_all
    rw [add_apply, smul_apply, smul_apply, hδ, h]
    simp

variable [IsProbabilityMeasure μ]

/-- If the weights are at most `1`, the members of the null are probability measures. -/
lemma isProbabilityMeasure_of_mem_periodicNull (hw : ∀ i, w i ≤ 1) :
    ∀ P ∈ periodicNull μ x₀ w L, IsProbabilityMeasure P := by
  intro P hP
  obtain rfl | ⟨i, rfl⟩ := mem_periodicNull_iff.1 hP
  · infer_instance
  · exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (tsub_add_cancel_of_le (hw i)) _ _

/-- The members of the null are stationary: they are invariant by the shift of the sequences. -/
lemma measurePreserving_shift_of_mem_periodicNull (hP : P ∈ periodicNull μ x₀ w L) :
    MeasurePreserving (shift 𝓧) P P := by
  have h : MeasurePreserving (shift 𝓧) (Measure.dirac fun _ ↦ x₀) (Measure.dirac fun _ ↦ x₀) := by
    refine ⟨measurable_shift, ?_⟩
    rw [Measure.map_dirac' measurable_shift]
    congr 1
  obtain rfl | ⟨i, rfl⟩ := mem_periodicNull_iff.1 hP
  · exact h
  · exact (h.smul_measure _).add_measure ((μ.measurePreserving_shift_periodicLaw _).smul_measure _)

/-- If the weights are at most `1` and tend to `0`, the null is weakly compact. -/
theorem isCompact_setOfPred_mem_periodicNull [TopologicalSpace 𝓧] [OpensMeasurableSpace (ℕ → 𝓧)]
    (hw : ∀ i, w i ≤ 1) (hw0 : Tendsto w atTop (𝓝 0)) :
    IsCompact {P : ProbabilityMeasure (ℕ → 𝓧) | (P : Measure (ℕ → 𝓧)) ∈ periodicNull μ x₀ w L} := by
  let δ : ProbabilityMeasure (ℕ → 𝓧) := ⟨Measure.dirac fun _ ↦ x₀, inferInstance⟩
  let R (i : ℕ) : ProbabilityMeasure (ℕ → 𝓧) :=
    ⟨_, isProbabilityMeasure_of_mem_periodicNull hw _ (mixture_mem_periodicNull μ x₀ w L i)⟩
  have hR : Tendsto R atTop (𝓝 δ) := by
    have hc : Tendsto (fun i ↦ 1 - w i) atTop (𝓝 1) := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds hw0 (.inl ENNReal.one_ne_top)
    exact tendsto_of_eventually_smul_le hc (.of_forall fun i ↦ Measure.le_add_right le_rfl)
  have h : {P : ProbabilityMeasure (ℕ → 𝓧) | (P : Measure (ℕ → 𝓧)) ∈ periodicNull μ x₀ w L} =
      insert δ (Set.range R) := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_range, mem_periodicNull_iff,
      ← ProbabilityMeasure.toMeasure_injective.eq_iff]
    simp [δ, R]
  rw [h]
  exact hR.isCompact_insert_range

/-- **Every member of the null is far from independent letters.** Let `μ` give a probability in
`(0, 1)` to a measurable set `s`, and let the blocks be nonempty. Then for every member `P` of the
null, the relative entropy from the law of `n` independent letters of law `μ` to the law of the
first `n` letters under `P` is infinite for all large `n`. -/
theorem eventually_klDiv_map_initSeg_eq_top_of_mem_periodicNull {s : Set 𝓧} (hs : MeasurableSet s)
    (hμs : μ s ≠ 0) (hμs' : μ sᶜ ≠ 0) (hL : ∀ i, L i ≠ 0) (hP : P ∈ periodicNull μ x₀ w L) :
    ∀ᶠ n in atTop, klDiv ((Measure.infinitePi fun _ ↦ μ).map (initSeg n)) (P.map (initSeg n)) =
      ∞ := by
  obtain ⟨j, hj, hPj⟩ := exists_measure_inter_eq_zero_of_mem_periodicNull hs hL hP
  filter_upwards [eventually_gt_atTop j] with n hn
  refine klDiv_of_not_ac fun hac ↦ mul_ne_zero hμs hμs' ?_
  have hsj : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) n]
      (Function.eval 0 ⁻¹' s ∩ Function.eval j ⁻¹' sᶜ) :=
    (Filtration.measurable_piLT_apply hn.pos hs).inter
      (Filtration.measurable_piLT_apply hn hs.compl)
  have h := Filtration.absolutelyContinuous_trim_piLT_iff_map_initSeg.2 hac
    (by rwa [trim_measurableSet_eq _ hsj])
  rw [trim_measurableSet_eq _ hsj, (indepSet_eval_preimage_infinitePi (fun _ : ℕ ↦ μ) hj.symm hs
    hs.compl).measure_inter_eq_mul] at h
  have heval (k : ℕ) {t : Set 𝓧} (ht : MeasurableSet t) :
      Measure.infinitePi (fun _ : ℕ ↦ μ) (Function.eval k ⁻¹' t) = μ t :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).measure_preimage ht.nullMeasurableSet
  rwa [heval 0 hs, heval j hs.compl] at h

/-! ### The evidence against the null -/

variable (μ x₀ w L) in
/-- For `n ≤ L i`, the law of the first `n` letters under the member `i` of the null is at least
`w i` times the law of `n` independent letters. -/
lemma smul_map_initSeg_infinitePi_le (hn : n ≤ L i) :
    w i • (Measure.infinitePi fun _ ↦ μ).map (initSeg n) ≤
      ((1 - w i) • Measure.dirac (fun _ ↦ x₀) + w i • μ.periodicLaw (L i)).map (initSeg n) := by
  rw [Measure.map_add _ _ (measurable_initSeg n), Measure.map_smul _ (by fun_prop),
    Measure.map_smul _ (by fun_prop), μ.map_initSeg_periodicLaw hn,
    (measurePreserving_initSeg (fun _ ↦ μ) n).map_eq]
  exact Measure.le_add_left le_rfl

/-- **The largest e-power for the first `n` letters.** If the weight `w i` is at most `1` and the
blocks of the member `i` of the null have at least `n` letters, every e-variable of `n` letters for
the null has an expected logarithm of at most `log (1 / w i)` under the law of `n` independent
letters. -/
theorem seqLogGrowth_piLT_periodicNull_le (hw : w i ≤ 1) (hn : n ≤ L i) :
    seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (Measure.infinitePi fun _ ↦ μ)
      (periodicNull μ x₀ w L) n ≤ ENNReal.log (w i)⁻¹ := by
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul (tsub_add_cancel_of_le hw)
    (Measure.dirac fun _ ↦ x₀) (μ.periodicLaw (L i))
  rw [seqLogGrowth_piLT]
  refine (maxEPower_anti (Set.singleton_subset_iff.2
    (map_mem_mapNull (mixture_mem_periodicNull μ x₀ w L i)))).trans ?_
  rw [maxEPower_singleton_eq_klDiv]
  exact coe_klDiv_le_log_inv_of_smul_le (smul_map_initSeg_infinitePi_le μ x₀ w L hn)

/-- **The lower rate of growth.** If the weights are at most `1` and the lengths of the blocks tend
to infinity, the lower limit of the largest e-power for the first `n` letters under the law of
independent letters, divided by `n`, is at most the lower limit of `log (1 / w i) / L i`. -/
theorem linearGrowthInf_seqLogGrowth_piLT_periodicNull_le (hw : ∀ i, w i ≤ 1)
    (hL : Tendsto L atTop atTop) :
    linearGrowthInf (seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (Measure.infinitePi fun _ ↦ μ) (periodicNull μ x₀ w L)) ≤
      liminf (fun i ↦ ENNReal.log (w i)⁻¹ / L i) atTop :=
  (liminf_le_liminf_of_le hL).trans (liminf_le_liminf (.of_forall fun i ↦
    EReal.monotone_div_right_of_nonneg (Nat.cast_nonneg' _)
      (seqLogGrowth_piLT_periodicNull_le (hw i) le_rfl)))

variable {τ : (ℕ → 𝓧) → WithTop ℕ} {α : ℝ≥0∞}

/-- **Tests stop late.** If the blocks of the member `i` of the null have at least `n` letters, a
level-`α` sequential test for the null stops after at most `n` independent letters with a
probability `p` such that `w i * p ≤ α`. -/
theorem IsLevelStoppingTime.mul_measure_le_le_of_periodicNull
    (hτ : IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (periodicNull μ x₀ w L) α)
    (hn : n ≤ L i) : w i * Measure.infinitePi (fun _ ↦ μ) {ω | τ ω ≤ n} ≤ α := by
  obtain ⟨D, hD, hτD⟩ : ∃ D, MeasurableSet D ∧ initSeg n ⁻¹' D = {ω | τ ω ≤ n} := by
    have h := hτ.isStoppingTime.measurableSet_le_natCast n
    rwa [Filtration.piLT_eq_comap_initSeg] at h
  have h := smul_map_initSeg_infinitePi_le μ x₀ w L hn D
  rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_initSeg n) hD,
    Measure.map_apply (measurable_initSeg n) hD, hτD] at h
  refine h.trans ((measure_mono fun ω hω ↦ ?_).trans
    (hτ.measure_lt_top_le _ (mixture_mem_periodicNull μ x₀ w L i)))
  exact lt_of_le_of_lt hω (WithTop.coe_lt_top n)

/-- **Tests need of the order of `1 / α` observations.** Let the member `i` of the null repeat a
block of `i + 1` letters with weight `1 / (i + 1)`. Then every level-`α` sequential test for the
null, with `α < 1`, has an expected number of observations of at least `1 / (2 * α)` when the
letters are independent. -/
theorem IsLevelStoppingTime.inv_two_mul_le_lintegral_of_periodicNull (hα : α < 1)
    (hτ : IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (periodicNull μ x₀ (fun i ↦ (i + 1 : ℝ≥0∞)⁻¹) (· + 1)) α) :
    (2 * α)⁻¹ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi fun _ ↦ μ := by
  have h (t : ℕ) : Measure.infinitePi (fun _ ↦ μ) {ω | τ ω ≤ t} ≤ t * α + 0 := by
    rw [add_zero]
    rcases t with _ | t
    · -- the test does not stop before the first observation
      have h1 (ω : ℕ → 𝓧) : 1 ≤ τ ω :=
        hτ.one_le Filtration.piLT_zero (dirac_mem_periodicNull μ x₀ _ _) (by simpa using hα) ω
      exact (measure_mono_null (fun ω hω ↦ absurd ((h1 ω).trans hω) (by simp))
        measure_empty).trans_le zero_le
    · have h1 := hτ.mul_measure_le_le_of_periodicNull (i := t) le_rfl
      rw [← ENNReal.inv_mul_le_iff (by simp) (by finiteness)]
      simpa using h1
  simpa using sq_measure_univ_div_le_lintegral_toENNReal_add_tsum
    hτ.isStoppingTime.measurable'.aemeasurable h

/-- **A weakly compact null of stationary laws against which the evidence is at most logarithmic**
[EVR26, Note 62, Proposition 8 (1)]. Let `μ` be a probability measure that gives a probability in
`(0, 1)` to a measurable set `s`, for instance the law of a fair bit, and let `Q` be the law of a
sequence of independent letters of law `μ`. There is a nonempty null `N` of probability measures on
the sequences, weakly compact, such that

* every member of `N` is invariant by the shift, and at infinite relative entropy from `Q` on the
  first `n` letters for all large `n`;
* for every `n ≠ 0`, the largest e-power for the first `n` letters under `Q` is at most `log n`;
* every level-`α` sequential test for `N`, with `α < 1`, has an expected number of observations
  under `Q` of at least `1 / (2 * α)`. -/
theorem exists_isCompact_measurePreserving_shift_seqLogGrowth_le_log [TopologicalSpace 𝓧]
    [OpensMeasurableSpace (ℕ → 𝓧)] (μ : Measure 𝓧) [IsProbabilityMeasure μ] {s : Set 𝓧}
    (hs : MeasurableSet s) (hμs : μ s ≠ 0) (hμs' : μ sᶜ ≠ 0) :
    ∃ N : Set (Measure (ℕ → 𝓧)), N.Nonempty ∧ (∀ P ∈ N, IsProbabilityMeasure P) ∧
      IsCompact {P : ProbabilityMeasure (ℕ → 𝓧) | (P : Measure (ℕ → 𝓧)) ∈ N} ∧
      (∀ P ∈ N, MeasurePreserving (shift 𝓧) P P ∧ ∀ᶠ n in atTop,
        klDiv ((Measure.infinitePi fun _ ↦ μ).map (initSeg n)) (P.map (initSeg n)) = ∞) ∧
      (∀ n ≠ 0, seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (Measure.infinitePi fun _ ↦ μ)
        N n ≤ ENNReal.log n) ∧
      ∀ α < 1, ∀ τ : (ℕ → 𝓧) → WithTop ℕ,
        IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) N α →
          (2 * α)⁻¹ ≤ ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi fun _ ↦ μ := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  have hw (i : ℕ) : (i + 1 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (by simp)
  have hw0 : Tendsto (fun i : ℕ ↦ (i + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  refine ⟨periodicNull μ x₀ (fun i ↦ (i + 1 : ℝ≥0∞)⁻¹) (· + 1),
    ⟨_, dirac_mem_periodicNull μ x₀ _ _⟩, isProbabilityMeasure_of_mem_periodicNull hw,
    isCompact_setOfPred_mem_periodicNull hw hw0,
    fun P hP ↦ ⟨measurePreserving_shift_of_mem_periodicNull hP,
      eventually_klDiv_map_initSeg_eq_top_of_mem_periodicNull hs hμs hμs' (by simp) hP⟩,
    fun n hn ↦ ?_, fun α hα τ hτ ↦ hτ.inv_two_mul_le_lintegral_of_periodicNull hα⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simpa using seqLogGrowth_piLT_periodicNull_le (μ := μ) (x₀ := x₀) (L := (· + 1))
    (w := fun i ↦ (i + 1 : ℝ≥0∞)⁻¹) (hw i) le_rfl

/-! ### Evidence after the end of the blocks -/

/-- For independent letters of law `μ`, the probability that the letter `0` is in `s` and that no
letter `L k`, `k ∈ I`, is in `s`, is at least `μ s * μ sᶜ ^ #I`, if the times `L k` are not `0`. -/
private lemma mul_pow_le_measureReal_infinitePi {s : Set 𝓧} (hs : MeasurableSet s) {I : Finset ℕ}
    (hL : ∀ k ∈ I, L k ≠ 0) :
    μ.real s * μ.real sᶜ ^ #I ≤ (Measure.infinitePi fun _ : ℕ ↦ μ).real
      (Function.eval 0 ⁻¹' s ∩ ⋂ k ∈ I, Function.eval (L k) ⁻¹' sᶜ) := by
  have h0 : 0 ∉ I.image L := by simpa using hL
  have hpi : Function.eval 0 ⁻¹' s ∩ ⋂ k ∈ I, Function.eval (L k) ⁻¹' sᶜ =
      (↑(insert 0 (I.image L)) : Set ℕ).pi fun t ↦ if t = 0 then s else sᶜ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.eval, Set.mem_iInter, Set.mem_pi,
      Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp, ite_true, Finset.mem_coe,
      Finset.forall_mem_image]
    exact and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ by rw [ite_eq_right (hL k hk)]
  have hprod : ∏ t ∈ I.image L, μ (if t = 0 then s else sᶜ) = μ sᶜ ^ #(I.image L) :=
    Finset.prod_eq_pow_card fun t ht ↦ by rw [ite_eq_right (ne_of_mem_of_not_mem ht h0)]
  have hm (t : ℕ) : MeasurableSet (if t = 0 then s else sᶜ) := by
    split_ifs
    exacts [hs, hs.compl]
  rw [hpi, measureReal_def (Measure.infinitePi _), Measure.infinitePi_pi _ fun t _ ↦ hm t,
    Finset.prod_insert h0, ite_eq_left rfl, hprod, ENNReal.toReal_mul, ENNReal.toReal_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one measureReal_nonneg measureReal_le_one
    Finset.card_image_le) measureReal_nonneg

/-- **Evidence after the end of some blocks.** Let `I` be a nonempty finite set of indices, let the
blocks of the members `k ∈ I` of the null be nonempty and of less than `n` letters, and let the
weights of the other members be at most `exp (-y)`. For every measurable set `s`, the largest
e-power for the first `n` letters under the law of independent letters is at least
`μ s * μ sᶜ ^ #I * y - log 2`. -/
theorem mul_pow_mul_sub_log_two_le_seqLogGrowth_piLT_periodicNull (hw : ∀ i, w i ≤ 1) {s : Set 𝓧}
    (hs : MeasurableSet s) {I : Finset ℕ} (hI : I.Nonempty) (hL : ∀ k ∈ I, L k ≠ 0)
    (hLn : ∀ k ∈ I, L k < n) {y : ℝ} (hwy : ∀ k ∉ I, w k ≤ ENNReal.ofReal (Real.exp (-y))) :
    ((μ.real s * μ.real sᶜ ^ #I * y - Real.log 2 : ℝ) : EReal) ≤
      seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (Measure.infinitePi fun _ ↦ μ)
        (periodicNull μ x₀ w L) n := by
  have hN1 : ∀ P ∈ periodicNull μ x₀ w L, P univ ≤ 1 := fun P hP ↦
    have := isProbabilityMeasure_of_mem_periodicNull hw P hP
    prob_le_one
  have hc : 0 ≤ μ.real s * μ.real sᶜ ^ #I := by positivity
  rcases le_or_gt y 0 with hy | hy
  · refine le_trans ?_ (seqLogGrowth_nonneg _ _ hN1 n)
    have := mul_nonpos_of_nonneg_of_nonpos hc hy
    exact_mod_cast (by linarith [Real.log_pos one_lt_two] :
      μ.real s * μ.real sᶜ ^ #I * y - Real.log 2 ≤ 0)
  -- the event that the letter `0` is in `s` and that no letter `L k`, `k ∈ I`, is in `s`
  set B : Set (ℕ → 𝓧) := Function.eval 0 ⁻¹' s ∩ ⋂ k ∈ I, Function.eval (L k) ⁻¹' sᶜ
  obtain ⟨k₀, hk₀⟩ := hI
  have hB : MeasurableSet[Filtration.piLT (X := fun _ : ℕ ↦ 𝓧) n] B :=
    (Filtration.measurable_piLT_apply (hLn k₀ hk₀).pos hs).inter
      (I.measurableSet_biInter fun k hk ↦ Filtration.measurable_piLT_apply (hLn k hk) hs.compl)
  have hBm : MeasurableSet B := Filtration.piLT.le n _ hB
  have hQB : μ.real s * μ.real sᶜ ^ #I ≤ (Measure.infinitePi fun _ : ℕ ↦ μ).real B :=
    mul_pow_le_measureReal_infinitePi hs hL
  -- its probability under the members of the null
  have hNB : ∀ P ∈ periodicNull μ x₀ w L, P B ≤ ENNReal.ofReal (Real.exp (-y)) := by
    have hδ : Measure.dirac (fun _ : ℕ ↦ x₀) B = 0 := by
      rw [Measure.dirac_apply' _ hBm, Set.indicator_of_notMem]
      exact fun h ↦ Set.mem_iInter₂.1 h.2 k₀ hk₀ h.1
    intro P hP
    obtain rfl | ⟨k, rfl⟩ := mem_periodicNull_iff.1 hP
    · simp [hδ]
    rw [add_apply, smul_apply, smul_apply, hδ, smul_zero, zero_add, smul_eq_mul]
    by_cases hk : k ∈ I
    · have h : μ.periodicLaw (L k) B = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 ?_
        filter_upwards [μ.ae_periodicLaw_add_mem_iff (L k) hs 0] with ω hω hωB
        rw [zero_add] at hω
        exact Set.mem_iInter₂.1 hωB.2 k hk (hω.2 hωB.1)
      simp [h]
    · exact (mul_le_of_le_one_right' prob_le_one).trans (hwy k hk)
  -- the binary relative entropy of the event
  have hp : Real.exp (-y) ∈ Set.Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by simpa)⟩
  have hq : max ((Measure.infinitePi fun _ : ℕ ↦ μ).real B) (Real.exp (-y)) ∈ Set.Icc 0 1 :=
    ⟨le_max_of_le_right hp.1.le, max_le measureReal_le_one hp.2.le⟩
  have h := klBer_max_le_of_forall_isEVar_eintegral_log_le (Filtration.piLT.le n) hN1 hB hNB
    (Measure.infinitePi fun _ ↦ μ) fun Y hY hYm ↦ hY.eintegral_log_le_seqLogGrowth hYm _
  refine le_trans ?_ h
  rw [LMLExplore.coe_klBer_eq_klBerReal hq (Set.Ioo_subset_Icc_self hp)
    (LMLExplore.klBer_ne_top hp), EReal.coe_le_coe_iff, sub_le_iff_le_add]
  refine le_trans ?_ (LMLExplore.mul_neg_log_le_klBerReal_add_log_two hq hp)
  rw [Real.log_exp, neg_neg]
  gcongr
  exact hQB.trans (le_max_left _ _)

/-- For `c, q > 0` and every `K`, the number `K (2 ^ (i ^ 3 + i) + 1)` is at most
`c q ^ (i + 1) 2 ^ ((i + 1) ^ 3) - log 2` for all large `i`. -/
private lemma eventually_mul_two_pow_add_one_le {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (K : ℝ) :
    ∀ᶠ i : ℕ in atTop, K * ((2 : ℝ) ^ (i ^ 3 + i) + 1) ≤
      c * q ^ (i + 1) * 2 ^ (i + 1) ^ 3 - Real.log 2 := by
  have h : Tendsto (fun i : ℕ ↦ q * (2 : ℝ) ^ i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hq
  filter_upwards [h.eventually_ge_atTop 1, h.eventually_ge_atTop ((2 * |K| + 1) / c)] with i h1 h2
  have h3 : (1 : ℝ) ≤ 2 ^ (i ^ 3 + i) := one_le_pow₀ one_le_two
  have h4 : 2 * |K| + 1 ≤ c * (q ^ (i + 1) * 2 ^ (3 * i ^ 2 + 2 * i + 1)) := by
    rw [div_le_iff₀' hc] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    calc q * 2 ^ i
    _ ≤ (q * 2 ^ i) ^ (i + 1) := le_self_pow₀ h1 i.succ_ne_zero
    _ = q ^ (i + 1) * 2 ^ (i * (i + 1)) := by rw [mul_pow, ← pow_mul]
    _ ≤ q ^ (i + 1) * 2 ^ (3 * i ^ 2 + 2 * i + 1) := by
      gcongr
      · exact one_le_two
      · nlinarith
  calc K * ((2 : ℝ) ^ (i ^ 3 + i) + 1)
  _ ≤ |K| * (2 ^ (i ^ 3 + i) + 2 ^ (i ^ 3 + i)) := by
    gcongr
    exact le_abs_self K
  _ = 2 ^ (i ^ 3 + i) * (2 * |K| + 1) - 2 ^ (i ^ 3 + i) := by ring
  _ ≤ 2 ^ (i ^ 3 + i) * (c * (q ^ (i + 1) * 2 ^ (3 * i ^ 2 + 2 * i + 1))) - Real.log 2 := by
    gcongr
    linarith [Real.log_le_sub_one_of_pos two_pos]
  _ = c * q ^ (i + 1) * 2 ^ (i + 1) ^ 3 - Real.log 2 := by
    rw [show (i + 1) ^ 3 = i ^ 3 + i + (3 * i ^ 2 + 2 * i + 1) by ring, pow_add 2 (i ^ 3 + i)]
    ring

/-- **A weakly compact null of stationary laws against which the evidence has no rate**
[EVR26, Note 62, Proposition 8 (3)]. Let `μ` be a probability measure that gives a probability in
`(0, 1)` to a measurable set `s`, for instance the law of a fair bit, and let `Q` be the law of a
sequence of independent letters of law `μ`. There is a nonempty null `N` of probability measures on
the sequences, weakly compact, such that

* every member of `N` is invariant by the shift, and at infinite relative entropy from `Q` on the
  first `n` letters for all large `n`;
* the largest e-power for the first `n` letters under `Q`, divided by `n`, has the lower limit `0`
  and the upper limit `∞`. -/
theorem exists_isCompact_measurePreserving_shift_linearGrowth_seqLogGrowth [TopologicalSpace 𝓧]
    [OpensMeasurableSpace (ℕ → 𝓧)] (μ : Measure 𝓧) [IsProbabilityMeasure μ] {s : Set 𝓧}
    (hs : MeasurableSet s) (hμs : μ s ≠ 0) (hμs' : μ sᶜ ≠ 0) :
    ∃ N : Set (Measure (ℕ → 𝓧)), N.Nonempty ∧ (∀ P ∈ N, IsProbabilityMeasure P) ∧
      IsCompact {P : ProbabilityMeasure (ℕ → 𝓧) | (P : Measure (ℕ → 𝓧)) ∈ N} ∧
      (∀ P ∈ N, MeasurePreserving (shift 𝓧) P P ∧ ∀ᶠ n in atTop,
        klDiv ((Measure.infinitePi fun _ ↦ μ).map (initSeg n)) (P.map (initSeg n)) = ∞) ∧
      linearGrowthInf (seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (Measure.infinitePi fun _ ↦ μ) N) = 0 ∧
      linearGrowthSup (seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (Measure.infinitePi fun _ ↦ μ) N) = ⊤ := by
  obtain ⟨x₀⟩ := μ.nonempty_of_neZero
  -- the weights and the lengths of the blocks
  set w : ℕ → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (Real.exp (-2 ^ i ^ 3))
  set L : ℕ → ℕ := fun i ↦ 2 ^ (i ^ 3 + i)
  have hLr (i : ℕ) : (L i : ℝ) = 2 ^ (i ^ 3 + i) := by simp [L]
  have hw (i : ℕ) : w i ≤ 1 :=
    ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have hLt : Tendsto L atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
    (tendsto_atTop_mono (fun i ↦ Nat.le_add_left i (i ^ 3)) tendsto_id)
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have h : Tendsto (fun i : ℕ ↦ (2 : ℝ) ^ i ^ 3) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_pow_atTop three_ne_zero)
    simpa [w] using ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp h)
  have hN := isProbabilityMeasure_of_mem_periodicNull (μ := μ) (x₀ := x₀) (L := L) hw
  refine ⟨periodicNull μ x₀ w L, ⟨_, dirac_mem_periodicNull μ x₀ _ _⟩, hN,
    isCompact_setOfPred_mem_periodicNull hw hw0,
    fun P hP ↦ ⟨measurePreserving_shift_of_mem_periodicNull hP,
      eventually_klDiv_map_initSeg_eq_top_of_mem_periodicNull hs hμs hμs' (by simp [L]) hP⟩,
    le_antisymm ((linearGrowthInf_seqLogGrowth_piLT_periodicNull_le hw hLt).trans_eq ?_) ?_, ?_⟩
  · -- `log (1 / w i) / L i = 2 ^ (-i)`
    have h (i : ℕ) : ENNReal.log (w i)⁻¹ / L i = (((2 : ℝ)⁻¹ ^ i : ℝ) : EReal) := by
      rw [ENNReal.log_inv, ENNReal.log_ofReal_exp, ← EReal.coe_neg, neg_neg,
        ← EReal.coe_natCast, ← EReal.coe_div, hLr, pow_add, inv_pow]
      congr 1
      field_simp
    simp_rw [h]
    exact (EReal.tendsto_coe.2 (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num))).liminf_eq
  · refine Eventually.le_linearGrowthInf (.of_forall fun n ↦ ?_)
    rw [zero_mul]
    exact seqLogGrowth_nonneg _ _ (fun P hP ↦ have := hN P hP; prob_le_one) n
  · -- for `n = L i + 1`, the members `0, …, i` can be excluded
    refine EReal.eq_top_iff_forall_lt _ |>.2 fun K ↦ ?_
    refine lt_of_lt_of_le (b := ((K + 1 : ℝ) : EReal)) (by exact_mod_cast lt_add_one K) ?_
    refine Frequently.le_linearGrowthSup
      (((tendsto_add_atTop_nat 1).comp hLt).frequently (Eventually.frequently ?_))
    filter_upwards [eventually_mul_two_pow_add_one_le (measureReal_pos_of_ne_zero hμs)
      (measureReal_pos_of_ne_zero hμs') (K + 1)] with i hi
    have h := mul_pow_mul_sub_log_two_le_seqLogGrowth_piLT_periodicNull (μ := μ) (x₀ := x₀) (L := L)
      (n := L i + 1) (y := 2 ^ (i + 1) ^ 3) hw hs (I := Finset.range (i + 1)) (by simp)
      (by simp [L]) (fun k hk ↦ Nat.lt_succ_of_le ?_) fun k hk ↦ ?_
    · refine le_trans ?_ h
      rw [Finset.card_range]
      calc ((K + 1 : ℝ) : EReal) * ((L i + 1 : ℕ) : EReal)
      _ = (((K + 1) * ((2 : ℝ) ^ (i ^ 3 + i) + 1) : ℝ) : EReal) := by
        rw [← hLr]
        push_cast
        rfl
      _ ≤ _ := EReal.coe_le_coe_iff.2 hi
    · have hki : k ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      simp only [L]
      gcongr
    · have hki : i + 1 ≤ k := not_lt.1 (Finset.mem_range.not.1 hk)
      simp only [w]
      gcongr
      exact one_le_two

end ProbabilityTheory
