/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EDetector.AverageRunLength
public import LMLExplore.EValues.EDetector.SureCertificate
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.UniformOn
import LMLExplore.EValues.BipolarRate.Saturation
import LMLExplore.EValues.EDetector.Detectability
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.Examples.BipolarRate.PairwiseIndependent
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Kernel.Representation

/-!
# Ordinary average run lengths do not characterize detectability

Let `Q` be the law of `(Y, B)` on `𝓨 × (ℕ → Bool)`, with `Y` of law `ν` and independent fair bits
`B k`, and let the pre-change laws be `P_k = Q[|B k = 1]`, under which the `k`-th bit is `1` almost
surely. The bipolar rate of `Q` against this null is zero
(`ProbabilityTheory.bipolarRate_prod_infinitePi_uniformOn_cond_eq_zero`), so that no family of
alarms satisfying the fixed-horizon validity bounds detects the change to `Q` after `o(γ)`
observations at the scale `γ`.

If only the ordinary average run lengths are asked to be large, the change is detected at once.
Let `J` be a function of `Y` that takes each value `j : ℕ` with a positive probability `w_j`. The
alarm reads a value `j` of `J` from the first observation, and is raised at the first observation
whose `j`-th bit is `0`, or after `⌈γ / w_j⌉` observations. Under `P_k`, the value `k` has
probability `w_k` and then the alarm waits for `⌈γ / w_k⌉` observations, so that the average run
length is at least `γ`; all other values, and all values after the change, lead to an alarm after
at most `2` observations in expectation. The average run length is thus carried by an event of
small probability, and these alarms do not satisfy the fixed-horizon bounds at every scale.

There is no sure certificate for this null and the alternative `Q`: no event of finitely many
observations separates `Q` from the null, since its probability under `Q ^ n` is at most the
supremum over `k` of its probabilities under `P_k ^ n`. The null is countable. By
`ProbabilityTheory.hasSureCertificate_iff_exists_le_robustARL`, for a null that is finite, or whose
laws are absolutely continuous with respect to one of finitely many of its laws, alarms with average
run lengths at least `γ` and bounded delays do give a sure certificate.

## Main statements

* `ProbabilityTheory.exists_le_lintegral_lt_lordenDelay_le_two_prod_infinitePi_uniformOn_cond`:
  for a measurable `J : 𝓨 → ℕ` that takes every value with positive probability under `ν`, there
  are alarms `T γ`, `γ > 0`, with `γ ≤ 𝔼 T γ < γ + 2` under the i.i.d. law of every `P_k`, and with
  robust Lorden delay under `Q` at most `2`.
* `exists_le_lintegral_lt_lordenDelay_le_two_prod_infinitePi_uniformOn_cond_unitInterval`:
  this is the case for the uniform law `ν` on `𝓨 = [0, 1]`.
* `ProbabilityTheory.not_exists_tendsto_lordenDelay_div_prod_infinitePi_uniformOn_cond`: for every
  probability measure `ν`, no family of fixed-horizon ARL-valid alarms has a robust Lorden delay
  under `Q` of order `o(γ)`.
* `ProbabilityTheory.measure_pi_le_iSup_prod_infinitePi_uniformOn_cond`,
  `ProbabilityTheory.not_hasSureCertificate_prod_infinitePi_uniformOn_cond`: for every probability
  measure `ν`, no measurable event of finitely many observations separates `Q` from the laws `P_k`,
  and there is no sure certificate.

## Implementation notes

The alarms are adapted from `Ramdas2026Complete/Ram2026/Example4_21.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `8021b21f454e6fbeca5799b3fe91e6641be177b9`, where
`𝓨 = [0, 1]` and `J` is `⌊1 / Y⌋ - 1`. Here `J` is any function with positive probabilities, and for
`𝓨 = [0, 1]` it comes from the representation of a geometric law as an image of the uniform law.

The absence of a sure certificate is adapted from
`EValuesResearch/Results/DelayCertificates/FixedBit.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 65, Section 1.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### The first failure of a selected event -/

section SelectedAlarm

variable {𝓧 : Type*} {J : 𝓧 → ℕ} {F : ℕ → Set 𝓧} {c : ℕ → ℕ}

/-- The number of observations up to the first one outside the event `F j`, this one included,
where `j` is the value of `J` at the first observation, and at most `c j` when `c j ≠ 0`. -/
private noncomputable def selectedAlarm (J : 𝓧 → ℕ) (F : ℕ → Set 𝓧) (c : ℕ → ℕ) (ω : ℕ → 𝓧) :
    WithTop ℕ :=
  hittingAfter (fun n (ω : ℕ → 𝓧) ↦ (J (ω 0), n, ω n))
    {p | p.2.2 ∈ F p.1 → c p.1 ≤ p.2.1 + 1} 0 ω + 1

/-- The alarm comes after time `n` exactly when the first `n` observations are in the selected event
and the time `n` is before the cap. -/
private lemma natCast_lt_selectedAlarm_iff {ω : ℕ → 𝓧} {n : ℕ} :
    (n : WithTop ℕ) < selectedAlarm J F c ω ↔
      ∀ i < n, ω i ∈ F (J (ω 0)) ∧ i + 1 < c (J (ω 0)) := by
  rcases n with - | n
  · simp [selectedAlarm]
  · rw [← not_le, selectedAlarm, Nat.cast_add_one, WithTop.add_le_add_iff_right WithTop.one_ne_top,
      Nat.cast_withTop, hittingAfter_le_iff]
    simp

variable [MeasurableSpace 𝓧]

/-- The first failure of the selected event, with a cap, is an alarm. -/
private lemma isAlarm_selectedAlarm (hJ : Measurable J) (hF : ∀ j, MeasurableSet (F j)) :
    IsAlarm (selectedAlarm J F c) Filtration.piLT where
  isStoppingTime := by
    have hu : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ 𝓧))
        fun n (ω : ℕ → 𝓧) ↦ (J (ω 0), n, ω n) := fun n ↦
      (hJ.comp (Filtration.measurable_piLE_apply (Nat.zero_le n))).prodMk
        (measurable_const.prodMk (Filtration.measurable_piLE_apply le_rfl))
    refine (isStoppingTime_add_one_iff Filtration.piLT_add_one).2
      (hu.isStoppingTime_hittingAfter ?_)
    have hset : {p : ℕ × ℕ × 𝓧 | p.2.2 ∈ F p.1} = ⋃ j, {j} ×ˢ univ ×ˢ F j := by
      ext p
      simp
    have h : MeasurableSet {p : ℕ × ℕ × 𝓧 | p.2.2 ∈ F p.1} := by
      rw [hset]
      exact .iUnion fun j ↦ (measurableSet_singleton j).prod (.prod .univ (hF j))
    exact h.imp (measurableSet_le (by fun_prop) (by fun_prop))
  one_le _ := le_add_self

/-- **The delay of the alarm once the event is selected**: after at least one pre-change
observation, the conditional expected delay is at most `1 / Q (F j)ᶜ`, with `j` the value of `J` at
the first observation. -/
private lemma lintegral_selectedAlarm_appendSeq_sub_le (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hF : ∀ j, MeasurableSet (F j)) {k : ℕ} (hk : 0 < k) (x : Fin k → 𝓧) :
    ∫⁻ y, (ENat.toENNReal (selectedAlarm J F c (appendSeq x y)) - k)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ (Q (F (J (x ⟨0, hk⟩)))ᶜ)⁻¹ := by
  set j := J (x ⟨0, hk⟩)
  refine (lintegral_toENNReal_appendSeq_sub_le_div Q one_ne_zero
    (B := Function.eval 0 ⁻¹' (F j)ᶜ) (measurable_pi_apply 0 (hF j).compl)
    fun q y hq ↦ not_lt.1 fun hlt ↦ ?_).trans_eq ?_
  · have h := (natCast_lt_selectedAlarm_iff.1 hlt (k + q) (by omega)).1
    rw [appendSeq_add, appendSeq_of_lt _ _ hk] at h
    exact hq (by simpa [seqBlock_apply] using h)
  · rw [(measurePreserving_eval (fun _ : Fin 1 ↦ Q) 0).measure_preimage
      (hF j).compl.nullMeasurableSet, Nat.cast_one, one_div]

/-- Under the i.i.d. law of `R`, if `{J = j}` and `F j` are independent, the first observation
selects `j` and the first `n` observations are in `F j` with probability
`R {J = j} * R (F j) ^ n`. -/
private lemma infinitePi_setOf_eq_and_forall_mem (R : Measure 𝓧) [IsProbabilityMeasure R]
    (hJ : Measurable J) (hF : ∀ j, MeasurableSet (F j)) (j : ℕ)
    (hJF : R (J ⁻¹' {j} ∩ F j) = R (J ⁻¹' {j}) * R (F j)) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ R) {ω | J (ω 0) = j ∧ ∀ i < n, ω i ∈ F j} =
      R (J ⁻¹' {j}) * R (F j) ^ n := by
  have hJj : MeasurableSet (J ⁻¹' {j}) := hJ (measurableSet_singleton j)
  rcases n with - | n
  · have h : {ω : ℕ → 𝓧 | J (ω 0) = j ∧ ∀ i < 0, ω i ∈ F j} =
        Function.eval 0 ⁻¹' (J ⁻¹' {j}) := by
      ext ω
      simp
    rw [h, (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ R) 0).measure_preimage
      hJj.nullMeasurableSet, pow_zero, mul_one]
  · -- a box over the first `n + 1` observations
    have h : {ω : ℕ → 𝓧 | J (ω 0) = j ∧ ∀ i < n + 1, ω i ∈ F j} =
        (Finset.range (n + 1) : Set ℕ).pi
          fun i ↦ if i = 0 then J ⁻¹' {j} ∩ F j else F j := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_pi, Finset.coe_range, mem_Iio]
      refine ⟨fun h i hi ↦ ?_, fun h ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
      · split_ifs with hi0
        · exact ⟨hi0 ▸ h.1, h.2 i hi⟩
        · exact h.2 i hi
      · exact (by simpa using h 0 n.succ_pos : J (ω 0) = j ∧ ω 0 ∈ F j).1
      · have := h i hi
        split_ifs at this
        exacts [this.2, this]
    rw [h, Measure.infinitePi_pi _ fun i _ ↦ by split_ifs; exacts [hJj.inter (hF j), hF j],
      Finset.prod_range_succ']
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, hJF,
      Finset.prod_const, Finset.card_range]
    ring

/-- Under the i.i.d. law of `R`, if `{J = j}` and `F j` are independent for every `j`, the alarm
comes after `n` with probability `∑ j, 𝟙 {n < c j} * R {J = j} * R (F j) ^ n`. -/
private lemma infinitePi_setOf_natCast_lt_selectedAlarm (R : Measure 𝓧) [IsProbabilityMeasure R]
    (hJ : Measurable J) (hF : ∀ j, MeasurableSet (F j)) (hc : ∀ j, c j ≠ 0)
    (hJF : ∀ j, R (J ⁻¹' {j} ∩ F j) = R (J ⁻¹' {j}) * R (F j)) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ R) {ω | (n : WithTop ℕ) < selectedAlarm J F c ω} =
      ∑' j, if n < c j then R (J ⁻¹' {j}) * R (F j) ^ n else 0 := by
  set A : ℕ → Set (ℕ → 𝓧) := fun j ↦ {ω | n < c j ∧ J (ω 0) = j ∧ ∀ i < n, ω i ∈ F j}
  have hset : {ω | (n : WithTop ℕ) < selectedAlarm J F c ω} = ⋃ j, A j := by
    ext ω
    simp only [A, mem_ofPred_eq, mem_iUnion, natCast_lt_selectedAlarm_iff]
    refine ⟨fun h ↦ ⟨_, ?_, rfl, fun i hi ↦ (h i hi).1⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Nat.pos_of_ne_zero (hc _)
      · have := (h (n - 1) (by omega)).2
        omega
    · rintro ⟨_, hj, rfl, h⟩ i hi
      exact ⟨h i hi, by omega⟩
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦
    Set.disjoint_left.2 fun ω (h1 : ω ∈ A i) (h2 : ω ∈ A j) ↦ hij (h1.2.1.symm.trans h2.2.1)
  have hA (j : ℕ) : MeasurableSet (A j) := by
    have hJj : MeasurableSet {ω : ℕ → 𝓧 | J (ω 0) = j} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hFj : MeasurableSet {ω : ℕ → 𝓧 | ∀ i < n, ω i ∈ F j} := by
      simp only [ofPred_forall]
      exact .iInter fun i ↦ .iInter fun _ ↦ measurable_pi_apply i (hF j)
    exact (MeasurableSet.const (n < c j)).inter (hJj.inter hFj)
  rw [hset, measure_iUnion hdisj hA]
  refine tsum_congr fun j ↦ ?_
  split_ifs with hj
  · simpa only [A, hj, true_and] using infinitePi_setOf_eq_and_forall_mem R hJ hF j (hJF j) n
  · simp [A, hj]

/-- Under the i.i.d. law of `R`, if `{J = j}` and `F j` are independent for every `j`, the expected
alarm time is `∑ j, R {J = j} * ∑ n < c j, R (F j) ^ n`. -/
private lemma lintegral_selectedAlarm (R : Measure 𝓧) [IsProbabilityMeasure R]
    (hJ : Measurable J) (hF : ∀ j, MeasurableSet (F j)) (hc : ∀ j, c j ≠ 0)
    (hJF : ∀ j, R (J ⁻¹' {j} ∩ F j) = R (J ⁻¹' {j}) * R (F j)) :
    ∫⁻ ω, ENat.toENNReal (selectedAlarm J F c ω) ∂Measure.infinitePi (fun _ : ℕ ↦ R) =
      ∑' j, R (J ⁻¹' {j}) * ∑ n ∈ Finset.range (c j), R (F j) ^ n := by
  rw [lintegral_toENNReal_eq_tsum_measure_lt
    (isAlarm_selectedAlarm hJ hF).isStoppingTime.measurable'.aemeasurable]
  simp_rw [infinitePi_setOf_natCast_lt_selectedAlarm R hJ hF hc hJF]
  rw [tsum_comm]
  refine tsum_congr fun j ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (c j)) fun n hn ↦ ite_eq_right (by simpa using hn),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.1 hn)

end SelectedAlarm

/-! ### The selected bit -/

variable {𝓨 : Type*} [MeasurableSpace 𝓨]

/-- Let `w j` be weights of sum `1`, and let `c k` be a time with `w k * c k ≤ γ + w k`. If the
branch `k` lasts for `c k` steps and the other branches are geometric times of ratio `1 / 2` stopped
at `c j`, then the mean time is less than `γ + 2`. -/
private lemma tsum_mul_sum_range_ite_pow_lt {w : ℕ → ℝ≥0∞} (hw : ∑' j, w j = 1) {k : ℕ}
    (hk : w k ≠ 0) {c : ℕ → ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hc : w k * c k ≤ ENNReal.ofReal γ + w k) :
    ∑' j, w j * ∑ n ∈ Finset.range (c j), (if j = k then 1 else 2⁻¹) ^ n <
      ENNReal.ofReal (γ + 2) := by
  set t : ℕ → ℝ≥0∞ := fun j ↦
    w j * ∑ n ∈ Finset.range (c j), (if j = k then 1 else 2⁻¹) ^ n
  -- the terms `j ≠ k` are at most `2 w j`, and the term `k` is at most `γ + w k`
  have hle : ∑' j, t j + w k ≤ ENNReal.ofReal γ + 2 := by
    calc ∑' j, t j + w k
    _ = ∑' j, (t j + if j = k then w k else 0) := by rw [tsum_add, tsum_ite_eq]
    _ ≤ ∑' j, ((if j = k then ENNReal.ofReal γ else 0) + w j * 2) := by
      refine tsum_le_tsum fun j ↦ ?_
      by_cases hj : j = k
      · simp only [t, hj, ite_true, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
        rw [mul_two, ← add_assoc]
        gcongr
      · simp only [t, hj, ite_false, add_zero, zero_add]
        gcongr
        exact (sum_le_tsum _).trans_eq ENNReal.tsum_geometric_two
    _ = ENNReal.ofReal γ + 2 := by
      rw [tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right, hw, one_mul]
  rw [ENNReal.ofReal_add hγ zero_le_two, ENNReal.ofReal_ofNat]
  exact (ENNReal.lt_add_right (ne_top_of_le_ne_top (by simp) (le_self_add.trans hle)) hk).trans_le
    hle

/-- The cap `⌈γ / ν {J = j}⌉` of the alarm that selects the bit `j`. -/
private noncomputable def bitCap (ν : Measure 𝓨) (J : 𝓨 → ℕ) (γ : ℝ) (j : ℕ) : ℕ :=
  ⌈γ / (ν (J ⁻¹' {j})).toReal⌉₊

/-- The probability `ν {J = j}` times the cap `⌈γ / ν {J = j}⌉` is between `γ` and
`γ + ν {J = j}`. -/
private lemma ofReal_le_measure_mul_bitCap_and_le (ν : Measure 𝓨) [IsFiniteMeasure ν] {J : 𝓨 → ℕ}
    {j : ℕ} (hj : ν (J ⁻¹' {j}) ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    ENNReal.ofReal γ ≤ ν (J ⁻¹' {j}) * bitCap ν J γ j ∧
      ν (J ⁻¹' {j}) * bitCap ν J γ j ≤ ENNReal.ofReal γ + ν (J ⁻¹' {j}) := by
  rw [bitCap]
  set r := (ν (J ⁻¹' {j})).toReal
  have hr : 0 < r := ENNReal.toReal_pos hj (measure_ne_top _ _)
  rw [← ofReal_measureReal (μ := ν) (s := J ⁻¹' {j}), measureReal_def,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add hγ hr.le]
  refine ⟨ENNReal.ofReal_le_ofReal ((div_le_iff₀' hr).1 (Nat.le_ceil _)),
    ENNReal.ofReal_le_ofReal ?_⟩
  calc r * ⌈γ / r⌉₊
  _ ≤ r * (γ / r + 1) := by
    gcongr
    exact (Nat.ceil_lt_add_one (by positivity)).le
  _ = γ + r := by field_simp

/-- **The expected time of the alarm that selects a bit**, when the first coordinate has law `ν` and
is independent of the bits, of law `β`. -/
private lemma lintegral_selectedAlarm_bit (ν : Measure 𝓨) [IsProbabilityMeasure ν] {J : 𝓨 → ℕ}
    (hJ : Measurable J) (hJν : ∀ j, ν (J ⁻¹' {j}) ≠ 0) (β : Measure (ℕ → Bool))
    [IsProbabilityMeasure β] {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ ω, ENat.toENNReal (selectedAlarm (fun x : 𝓨 × (ℕ → Bool) ↦ J x.1)
        (fun j ↦ {x | x.2 j = true}) (bitCap ν J γ) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ ν.prod β) =
      ∑' j, ν (J ⁻¹' {j}) * ∑ n ∈ Finset.range (bitCap ν J γ j), β {z | z j = true} ^ n := by
  have hJβ (j : ℕ) : ν.prod β ((fun x ↦ J x.1) ⁻¹' {j}) = ν (J ⁻¹' {j}) :=
    measurePreserving_fst.measure_preimage (hJ (measurableSet_singleton j)).nullMeasurableSet
  have hFβ (j : ℕ) : ν.prod β {x | x.2 j = true} = β {z | z j = true} :=
    measurePreserving_snd.measure_preimage (measurableSet_setOf_apply_eq_true j).nullMeasurableSet
  have hcap (j : ℕ) : bitCap ν J γ j ≠ 0 :=
    (Nat.ceil_pos.2 (div_pos hγ (ENNReal.toReal_pos (hJν j) (measure_ne_top _ _)))).ne'
  -- `{J = j}` and the event of the `j`-th bit are the sides of a rectangle
  have hrect (j : ℕ) : (fun x : 𝓨 × (ℕ → Bool) ↦ J x.1) ⁻¹' {j} ∩ {x | x.2 j = true} =
      (J ⁻¹' {j}) ×ˢ {z | z j = true} := by
    ext
    simp
  refine (lintegral_selectedAlarm _ (hJ.comp measurable_fst) measurableSet_setOf_snd_eq_true hcap
    fun j ↦ ?_).trans (tsum_congr fun j ↦ ?_)
  · exact ((congrArg _ (hrect j)).trans (Measure.prod_prod _ _)).trans
      (congrArg₂ _ (hJβ j) (hFβ j)).symm
  · exact congrArg₂ _ (hJβ j) (by rw [hFβ])

/-- **Alarms with large ordinary average run lengths and a bounded delay** [Ram26, Example 4.21].
Let `Q` be the product of a probability measure `ν` on `𝓨` and of independent fair bits on
`ℕ → Bool`, and let the pre-change laws be the conditional laws `Q[|{x | x.2 k = true}]`, `k : ℕ`.
If a measurable `J : 𝓨 → ℕ` takes every value with positive probability under `ν`, there are
alarms `T γ`, for `γ > 0`, whose expectation is at least `γ` and less than `γ + 2` under the i.i.d.
law of every pre-change law, and whose robust Lorden delay under `Q` is at most `2`. -/
theorem exists_le_lintegral_lt_lordenDelay_le_two_prod_infinitePi_uniformOn_cond
    (ν : Measure 𝓨) [IsProbabilityMeasure ν] {J : 𝓨 → ℕ} (hJ : Measurable J)
    (hJν : ∀ j, ν (J ⁻¹' {j}) ≠ 0) :
    ∃ T : ℝ → (ℕ → 𝓨 × (ℕ → Bool)) → WithTop ℕ, ∀ γ, 0 < γ →
      IsAlarm (T γ) Filtration.piLT ∧
      (∀ P ∈ range fun k : ℕ ↦
          (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
            {x | x.2 k = true}],
        ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ∧
        ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) <
          ENNReal.ofReal (γ + 2)) ∧
      lordenDelay (T γ) (range fun k : ℕ ↦
          (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
            {x | x.2 k = true}])
        (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool))) ≤ 2 := by
  set B := Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)
  have hw : ∑' j, ν (J ⁻¹' {j}) = 1 := by
    have h := tsum_measure_preimage_singleton (μ := ν) countable_univ
      fun j _ ↦ hJ (measurableSet_singleton j)
    rwa [tsum_univ fun j ↦ ν (J ⁻¹' {j}), preimage_univ, measure_univ] at h
  refine ⟨fun γ ↦ selectedAlarm (fun x ↦ J x.1) (fun j ↦ {x | x.2 j = true}) (bitCap ν J γ),
    fun γ hγ ↦ ⟨isAlarm_selectedAlarm (hJ.comp measurable_fst) measurableSet_setOf_snd_eq_true,
      ?_, ?_⟩⟩
  · -- Step 1: the average run lengths under the pre-change laws
    rintro _ ⟨k, rfl⟩
    have hBk : IsProbabilityMeasure B[|{z | z k = true}] :=
      cond_isProbabilityMeasure (by
        rw [infinitePi_uniformOn_setOf_eq_true]
        simp)
    have hPk : (ν.prod B)[|{x | x.2 k = true}] = ν.prod B[|{z | z k = true}] :=
      cond_prod_preimage_snd ν B {z | z k = true}
    obtain ⟨hcap, hcap'⟩ := ofReal_le_measure_mul_bitCap_and_le ν (hJν k) hγ.le
    simp only [hPk, lintegral_selectedAlarm_bit ν hJ hJν _ hγ, B,
      infinitePi_uniformOn_cond_setOf_eq_true]
    -- the branch `k` lasts until the cap
    exact ⟨(hcap.trans_eq (by simp [bitCap])).trans (le_tsum _ k),
      tsum_mul_sum_range_ite_pow_lt hw (hJν k) hγ.le hcap'⟩
  · -- Step 2: the delay under `Q`
    refine lordenDelay_le_iff.2 fun P _ k ↦ essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- a change before the first observation
      simp only [appendSeq_left_nil, Nat.cast_zero, tsub_zero]
      simp only [lintegral_selectedAlarm_bit ν hJ hJν _ hγ, B, infinitePi_uniformOn_setOf_eq_true]
      calc ∑' j, ν (J ⁻¹' {j}) * ∑ n ∈ Finset.range (bitCap ν J γ j), 2⁻¹ ^ n
      _ ≤ ∑' j, ν (J ⁻¹' {j}) * 2 := by
        gcongr
        exact (sum_le_tsum _).trans_eq ENNReal.tsum_geometric_two
      _ = 2 := by
        rw [ENNReal.tsum_mul_right, hw, one_mul]
    · refine (lintegral_selectedAlarm_appendSeq_sub_le _ measurableSet_setOf_snd_eq_true hk
        x).trans_eq ?_
      rw [prob_compl_eq_one_sub (measurableSet_setOf_snd_eq_true _),
        prod_infinitePi_uniformOn_setOf_snd_eq_true, ENNReal.one_sub_inv_two, inv_inv]

/-- **Alarms with large ordinary average run lengths and a bounded delay, for a uniform
coordinate** [Ram26, Example 4.21]. Let `Q` be the product of the uniform law on `[0, 1]` and of
independent fair bits on `ℕ → Bool`, and let the pre-change laws be the conditional laws
`Q[|{x | x.2 k = true}]`, `k : ℕ`. There are alarms `T γ`, for `γ > 0`, whose expectation is at
least `γ` and less than `γ + 2` under the i.i.d. law of every pre-change law, and whose robust
Lorden delay under `Q` is at most `2`. -/
theorem exists_le_lintegral_lt_lordenDelay_le_two_prod_infinitePi_uniformOn_cond_unitInterval :
    ∃ T : ℝ → (ℕ → unitInterval × (ℕ → Bool)) → WithTop ℕ, ∀ γ, 0 < γ →
      IsAlarm (T γ) Filtration.piLT ∧
      (∀ P ∈ range fun k : ℕ ↦ ((volume : Measure unitInterval).prod
          (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|{x | x.2 k = true}],
        ENNReal.ofReal γ ≤ ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ∧
        ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) <
          ENNReal.ofReal (γ + 2)) ∧
      lordenDelay (T γ) (range fun k : ℕ ↦ ((volume : Measure unitInterval).prod
          (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|{x | x.2 k = true}])
        ((volume : Measure unitInterval).prod
          (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool))) ≤ 2 := by
  -- a function of the uniform coordinate with a geometric law
  set p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp0 : p ≠ 0 := fun h ↦ by simpa [p] using congrArg Subtype.val h
  have hp1 : p ≠ 1 := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [p] at this
  obtain ⟨J, hJ, hJp⟩ := Measure.exists_measurable_map_eq (geometricMeasure p)
  refine exists_le_lintegral_lt_lordenDelay_le_two_prod_infinitePi_uniformOn_cond volume hJ
    fun j ↦ ?_
  rw [← Measure.map_apply hJ (measurableSet_singleton j), hJp]
  refine fun h ↦ (geometricMeasure_real_singleton_pos hp0 hp1 j).ne' ?_
  rw [measureReal_def, h, ENNReal.toReal_zero]

/-- The conditional law of the product of a probability measure and of independent fair bits given
that the `k`-th bit is `1` is a probability measure. -/
private lemma isProbabilityMeasure_prod_infinitePi_uniformOn_cond (ν : Measure 𝓨)
    [IsProbabilityMeasure ν] (k : ℕ) : IsProbabilityMeasure
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
        {x | x.2 k = true}] :=
  cond_isProbabilityMeasure (by
    rw [prod_infinitePi_uniformOn_setOf_snd_eq_true]
    simp)

/-- **No detection with fixed-horizon validity** [Ram26, Example 4.21]. Let `Q` be the product of a
probability measure `ν` on `𝓨` and of independent fair bits on `ℕ → Bool`, and let the pre-change
laws be the conditional laws `Q[|{x | x.2 k = true}]`, `k : ℕ`. No family of alarms that are
fixed-horizon ARL-valid at the scales `γ ≥ 1` has a robust Lorden delay under `Q` of order
`o(γ)`. -/
theorem not_exists_tendsto_lordenDelay_div_prod_infinitePi_uniformOn_cond (ν : Measure 𝓨)
    [IsProbabilityMeasure ν] :
    ¬ ∃ T : ℝ → (ℕ → 𝓨 × (ℕ → Bool)) → WithTop ℕ,
      (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid (T γ) Filtration.piLT
        (iidNull (range fun k : ℕ ↦
          (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
            {x | x.2 k = true}])) (ENNReal.ofReal γ)) ∧
      Tendsto (fun γ : ℝ ↦ lordenDelay (T γ) (range fun k : ℕ ↦
          (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
            {x | x.2 k = true}])
        (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool))) /
          ENNReal.ofReal γ) atTop (𝓝 0) :=
  fun h ↦ ((bipolarRate_pos_iff_exists_tendsto_lordenDelay_div
    (forall_mem_range.2 (isProbabilityMeasure_prod_infinitePi_uniformOn_cond ν)) _).2 h).ne'
    (bipolarRate_prod_infinitePi_uniformOn_cond_eq_zero ν)

/-- **No event separates the fair bits from the laws with one fixed bit** [Ram26, Example 4.21]. Let
`Q` be the product of a probability measure `ν` on `𝓨` and of independent fair bits on `ℕ → Bool`.
The probability under `Q ^ n` of a measurable event of `n` observations is at most the supremum
over `k : ℕ` of its probabilities under the `n`-fold products of the conditional laws
`Q[|{x | x.2 k = true}]`. -/
theorem measure_pi_le_iSup_prod_infinitePi_uniformOn_cond (ν : Measure 𝓨) [IsProbabilityMeasure ν]
    {n : ℕ} {B : Set (Fin n → 𝓨 × (ℕ → Bool))} (hB : MeasurableSet B) :
    Measure.pi (fun _ : Fin n ↦
        ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool))) B ≤
      ⨆ k : ℕ, Measure.pi (fun _ : Fin n ↦
        (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
          {x | x.2 k = true}]) B := by
  have := isProbabilityMeasure_prod_infinitePi_uniformOn_cond ν
  rcases eq_or_ne n 0 with rfl | hn
  · -- all the laws of an empty sample are equal
    refine le_iSup_of_le 0 (le_of_eq ?_)
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
  · -- `Q` is in the i.i.d. saturation of the null, of bipolar rate zero
    have hsat := (bipolarRate_eq_zero_iff_mem_iidSaturation _
      (forall_mem_range.2 fun k ↦ prob_le_one)).1
      (bipolarRate_prod_infinitePi_uniformOn_cond_eq_zero ν)
    refine (measure_le_iSup_of_mem_effectiveSet ((mem_iidSaturation_iff.1 hsat).2 n hn)
      hB).trans_eq ?_
    rw [sampleNull_def, iSup_image, iSup_range]

/-- **No sure certificate for the laws with one fixed bit** [EVR26, Note 65, Theorem 1.2 (ii)]. Let
`Q` be the product of a probability measure `ν` on `𝓨` and of independent fair bits on `ℕ → Bool`.
There is no sure certificate for the null of the conditional laws `Q[|{x | x.2 k = true}]`, `k : ℕ`,
and the alternative `Q`. -/
theorem not_hasSureCertificate_prod_infinitePi_uniformOn_cond (ν : Measure 𝓨)
    [IsProbabilityMeasure ν] :
    ¬ HasSureCertificate
      (range fun k : ℕ ↦ (ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool)))[|
        {x | x.2 k = true}])
      {ν.prod (Measure.infinitePi fun _ : ℕ ↦ uniformOn (univ : Set Bool))} := by
  rw [hasSureCertificate_def]
  rintro ⟨B, hB, hnull, hpos⟩
  obtain ⟨n, hn⟩ := hpos _ (mem_singleton _)
  refine hn (nonpos_iff_eq_zero.1 ((measure_pi_le_iSup_prod_infinitePi_uniformOn_cond ν
    (hB n)).trans (iSup_le fun k ↦ (hnull n _ (mem_range_self k)).le)))

end ProbabilityTheory
