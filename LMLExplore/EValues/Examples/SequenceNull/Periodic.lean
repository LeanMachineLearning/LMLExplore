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
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LMLExplore.InformationTheory.KullbackLeibler.Mixture
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.MeasureTheory.Measure.Portmanteau
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# A weakly compact null of stationary laws against which the evidence is at most logarithmic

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
* `ProbabilityTheory.IsLevelStoppingTime.mul_measure_le_le_of_periodicNull`: for `n ≤ L i`, a
  level-`α` sequential test stops after at most `n` independent letters with a probability `p` such
  that `w i * p ≤ α`.
* `ProbabilityTheory.IsLevelStoppingTime.inv_two_mul_le_lintegral_of_periodicNull`: for blocks of
  `i + 1` letters with weights `1 / (i + 1)`, a level-`α` sequential test with `α < 1` has an
  expected number of observations of at least `1 / (2 * α)` for independent letters.
* `ProbabilityTheory.exists_isCompact_measurePreserving_shift_seqLogGrowth_le_log`: the example,
  for a probability measure `μ` that gives a probability in `(0, 1)` to a measurable set
  [EVR26, Note 62, Proposition 8 (1)].

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DependentNulls/PeriodicNulls.lean` and
`EValuesResearch/Results/DependentNulls/Ergodic.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, stated there for fair bits and for blocks of at least two letters. With the block of one
letter, the expected number of observations is at least `1 / (2 * α)` for `α < 1`; the bound of the
source is `1 / (2 * α) - α`, for every `α`.

Weak compactness is stated, as in the rest of the library, for the set of the elements of
`ProbabilityMeasure (ℕ → 𝓧)` that are in the null, which is a set of measures.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62.
-/

public section

open Filter InformationTheory MeasureTheory TauCeti.Probability
open scoped ENNReal Topology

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

end ProbabilityTheory
