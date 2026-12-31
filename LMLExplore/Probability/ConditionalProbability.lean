/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
import LeanMachineLearning.ForMathlib.Probability.ConditionalProbability
import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Conditional probability measures

Complements to Mathlib's `ProbabilityTheory.cond`.

## Main statements

* `ProbabilityTheory.cond_apply₀'`: `μ[t | s] = (μ s)⁻¹ * μ (s ∩ t)` for a null-measurable set `t`
  and any set `s`.
* `ProbabilityTheory.measure_sdiff_le_of_le_cond`: if `ε ≤ μ[t | s]`, then
  `μ (s \ t) ≤ (1 - ε) * μ s`.
* `ProbabilityTheory.cond_smul`: conditioning a measure on a set does not change when the measure
  is multiplied by a constant `c ∉ {0, ∞}`.
* `ProbabilityTheory.restrict_absolutelyContinuous_cond`: the restriction of a measure to a set of
  finite measure is absolutely continuous with respect to the measure conditioned on that set.
* `ProbabilityTheory.lintegral_cond_le_iff`: the mean of `f` given a set `s` of finite measure is at
  most `c` if and only if `∫⁻ x in s, f x ∂μ ≤ c * μ s`.
* `MeasureTheory.Integrable.cond`: a function integrable under a measure is integrable under that
  measure conditioned on any set.
* `ProbabilityTheory.integral_condExp_cond`: under a measure conditioned on an `m`-measurable set, a
  function has the same integral as its conditional expectation given `m`.
* `ProbabilityTheory.cond_prod_preimage_snd`: conditioning `μ.prod ν`, with `μ` a probability
  measure, on an event of the second coordinate conditions `ν`.
* `ProbabilityTheory.cond_map`: conditioning the image of a measure on a set is the image of the
  measure conditioned on the preimage of that set.
* `ProbabilityTheory.measureReal_mul_abs_cond_sub`: for a measurable set `s` of finite measure,
  `μ(s) |μ[t | s] - c| = |μ(t ∩ s) - c μ(s)|`.
* `ProbabilityTheory.sum_cond_preimage_smul_cond_fiber`: the law of total probability for a random
  variable `Y` with finitely many values, under a finite measure conditioned on an event `{Y ∈ B}`.
* `ProbabilityTheory.abs_measureReal_cond_preimage_sub_le`: given an event `{Y ∈ B}` of positive
  measure of such a random variable, the probability of an event differs from a number `c` by at
  most the mean of the absolute differences between its probabilities given the values of `Y` and
  `c`.
* `ProbabilityTheory.hasLaw_pi_cond_of_measure_inter_forall_mem`: if
  `P(F ∩ {∀ i, Z i ∈ B i}) = P(F) ∏ i, μ i (B i)` for all measurable boxes `B`, then `Z` has law
  `Measure.pi μ` under `P` conditioned on `F`.
* `ProbabilityTheory.indepFun_of_forall_hasLaw_cond`: if `Y` has the same law under `P` conditioned
  on every event of `X` of positive probability, then `X` and `Y` are independent.
* `ProbabilityTheory.tvDist_cond_compl`: for a probability measure and a measurable set `s` that
  does not have probability one, the total variation distance between the measure and the measure
  conditioned on `sᶜ` is twice the probability of `s`.
-/

public section

open MeasureTheory

open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The conditional probability of a null-measurable set `t` given any set `s` is
`(μ s)⁻¹ * μ (s ∩ t)`. This extends Mathlib's `ProbabilityTheory.cond_apply'`, stated for a
measurable set `t`. -/
lemma cond_apply₀' {μ : Measure Ω} {s t : Set Ω} (ht : NullMeasurableSet t (μ.restrict s)) :
    μ[t | s] = (μ s)⁻¹ * μ (s ∩ t) := by
  rw [cond, smul_apply, Measure.restrict_apply₀ ht, Set.inter_comm, smul_eq_mul]

/-- If a null-measurable set `t` has conditional probability at least `ε` given `s`, then the
measure of `s \ t` is at most `(1 - ε) * μ s`. The set `s` may have measure `0` or `∞`. -/
lemma measure_sdiff_le_of_le_cond {μ : Measure Ω} {s t : Set Ω} (ht : NullMeasurableSet t μ)
    {ε : ℝ≥0∞} (h : ε ≤ μ[t | s]) : μ (s \ t) ≤ (1 - ε) * μ s := by
  rcases eq_or_ne (μ s) ∞ with hs | hs
  · -- given a set of infinite measure, every conditional probability is `0`
    have hε : ε = 0 := by simpa [cond_eq_zero.2 (.inl hs)] using h
    simpa [hε] using measure_mono Set.sdiff_subset
  have hε : ε * μ s ≤ μ (s ∩ t) := by
    refine ENNReal.mul_le_of_le_div ?_
    rwa [div_eq_mul_inv, mul_comm,
      ← cond_apply₀' (ht.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
  rw [ENNReal.sub_mul fun _ _ ↦ hs, one_mul]
  refine ENNReal.le_sub_of_add_le_right
    (ne_top_of_le_ne_top hs (hε.trans (measure_mono Set.inter_subset_left))) ?_
  calc μ (s \ t) + ε * μ s
  _ ≤ μ (s \ t) + μ (s ∩ t) := by gcongr
  _ = μ s := by rw [add_comm, measure_inter_add_sdiff₀ s ht]

/-- Conditioning a measure on a set does not change when the measure is multiplied by a constant
`c ∉ {0, ∞}`. -/
lemma cond_smul (μ : Measure Ω) (s : Set Ω) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) :
    (c • μ)[|s] = μ[|s] := by
  rw [cond, cond, Measure.restrict_smul, smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hc), mul_right_comm, ENNReal.inv_mul_cancel hc0 hc,
    one_mul]

/-- The restriction of `μ` to a set `s` of finite measure is absolutely continuous with respect to
`μ` conditioned on `s`. -/
lemma restrict_absolutelyContinuous_cond {μ : Measure Ω} {s : Set Ω} (hs : μ s ≠ ∞) :
    μ.restrict s ≪ μ[|s] := by
  -- `μ[|s]` is `(μ s)⁻¹ • μ.restrict s` by definition of `ProbabilityTheory.cond`
  rw [cond]
  exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hs)

/-- The mean of `f` under `μ` conditioned on a set `s` of finite measure is at most `c` if and only
if the integral of `f` over `s` is at most `c * μ s`. -/
lemma lintegral_cond_le_iff {μ : Measure Ω} {s : Set Ω} (hs : μ s ≠ ∞) {f : Ω → ℝ≥0∞} {c : ℝ≥0∞} :
    ∫⁻ ω, f ω ∂μ[|s] ≤ c ↔ ∫⁻ ω in s, f ω ∂μ ≤ c * μ s := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · simp [h0, lintegral_cond, setLIntegral_measure_zero]
  · rw [lintegral_cond, ENNReal.inv_mul_le_iff h0 hs, mul_comm]

/-- Conditioning the image of `μ` by `f` on a measurable set `s` is the image by `f` of `μ`
conditioned on the preimage `f ⁻¹' s`. -/
lemma cond_map {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {f : Ω → Ω'}
    (hf : AEMeasurable f μ) {s : Set Ω'} (hs : MeasurableSet s) :
    (μ.map f)[|s] = (μ[|f ⁻¹' s]).map f := by
  rw [cond, cond, Measure.map_smul _ (hf.mono_measure Measure.restrict_le_self),
    Measure.restrict_map_of_aemeasurable hf hs, Measure.map_apply_of_aemeasurable hf hs]

/-- Conditioning a product measure, with a first factor of mass one, on an event of the second
coordinate conditions the second factor. -/
lemma cond_prod_preimage_snd {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [SFinite ν] (s : Set β) :
    (μ.prod ν)[|Prod.snd ⁻¹' s] = μ.prod ν[|s] := by
  have h := Measure.prod_restrict (μ := μ) (ν := ν) Set.univ s
  rw [Measure.restrict_univ, Set.univ_prod] at h
  rw [cond, cond, Measure.prod_smul_right, h, ← Set.univ_prod, Measure.prod_prod, measure_univ,
    one_mul]

/-- A function integrable under `μ` is integrable under `μ` conditioned on any set `s`: the
conditioned measure is `0` or `(μ s)⁻¹ • μ.restrict s` with `(μ s)⁻¹ ≠ ∞`. -/
lemma _root_.MeasureTheory.Integrable.cond {E : Type*} [NormedAddCommGroup E] {μ : Measure Ω}
    {f : Ω → E} (hf : Integrable f μ) (s : Set Ω) : Integrable f μ[|s] := by
  rcases eq_or_ne (μ s) 0 with h | h
  · rw [cond_eq_zero_of_meas_eq_zero h]
    exact integrable_zero_measure
  · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.2 h)

/-- Under a measure `μ` conditioned on an `m`-measurable set, an integrable function has the same
integral as its conditional expectation given `m` under `μ`, when the restriction of `μ` to `m` is
σ-finite. -/
lemma integral_condExp_cond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} {m : MeasurableSpace Ω} (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] {f : Ω → E}
    (hf : Integrable f μ) {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫ ω, (μ[f | m]) ω ∂μ[|s] = ∫ ω, f ω ∂μ[|s] := by
  rw [cond, integral_smul_measure, integral_smul_measure, setIntegral_condExp hm hf hs]

/-- For a measurable set `s` of finite measure and a real number `c`, the absolute difference
between `μ[t | s]` and `c`, multiplied by the measure of `s`, is the absolute difference between
`μ (t ∩ s)` and `c * μ s`. -/
lemma measureReal_mul_abs_cond_sub {μ : Measure Ω} {s : Set Ω} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (t : Set Ω) (c : ℝ) :
    μ.real s * |μ[|s].real t - c| = |μ.real (t ∩ s) - c * μ.real s| := by
  have h : μ.real (t ∩ s) = μ.real s * μ[|s].real t := by
    simp only [measureReal_def]
    rw [Set.inter_comm, ← cond_mul_eq_inter' hs hμs, ENNReal.toReal_mul, mul_comm]
  rw [h, mul_comm c, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]

section Fiber

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {μ : Measure Ω}
  [IsFiniteMeasure μ] {Y : Ω → β}

/-- **Law of total probability under a conditioned measure**: for a random variable `Y` with
finitely many values, a finite measure `μ` conditioned on an event `{Y ∈ B}` is the mixture, with
the probabilities of the values of `Y` under the conditioned measure as weights, of the measures `μ`
conditioned on the values of `Y`. -/
lemma sum_cond_preimage_smul_cond_fiber (hY : Measurable Y) (B : Set β) :
    ∑ y, μ[|Y ⁻¹' B] (Y ⁻¹' {y}) • μ[|Y ⁻¹' {y}] = μ[|Y ⁻¹' B] := by
  have hB : MeasurableSet (Y ⁻¹' B) := hY (Set.toFinite B).measurableSet
  conv_rhs => rw [← sum_meas_smul_cond_fiber hY μ[|Y ⁻¹' B]]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy : MeasurableSet (Y ⁻¹' {y}) := hY (measurableSet_singleton y)
  by_cases hyB : y ∈ B
  · rw [cond_cond_eq_cond_inter hB hy, ← Set.preimage_inter,
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hyB)]
  · have h0 : μ[|Y ⁻¹' B] (Y ⁻¹' {y}) = 0 := by
      rw [cond_apply hB, ← Set.preimage_inter, Set.inter_singleton_eq_empty.2 hyB]
      simp
    rw [h0, zero_smul, zero_smul]

/-- For a random variable `Y` with finitely many values, conditioning a finite measure `μ` on an
event `{Y ∈ B}` of positive measure gives to an event `A` a probability that differs from a real
number `c` by at most the mean, under the conditioned measure, of the absolute differences between
the probabilities of `A` given the values of `Y` and `c`. -/
lemma abs_measureReal_cond_preimage_sub_le (hY : Measurable Y) {B : Set β} (hB : μ (Y ⁻¹' B) ≠ 0)
    (A : Set Ω) (c : ℝ) :
    |μ[|Y ⁻¹' B].real A - c| ≤
      ∑ y, μ[|Y ⁻¹' B].real (Y ⁻¹' {y}) * |μ[|Y ⁻¹' {y}].real A - c| := by
  have hprob := cond_isProbabilityMeasure hB
  have h1 : μ[|Y ⁻¹' B].real A =
      ∑ y, μ[|Y ⁻¹' B].real (Y ⁻¹' {y}) * μ[|Y ⁻¹' {y}].real A := by
    conv_lhs => rw [← sum_cond_preimage_smul_cond_fiber hY B]
    simp only [measureReal_def, sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum fun y _ ↦ by finiteness]
    simp only [ENNReal.toReal_mul]
  have h2 : c = ∑ y, μ[|Y ⁻¹' B].real (Y ⁻¹' {y}) * c := by
    rw [← Finset.sum_mul, sum_measureReal_preimage_singleton _ fun y _ ↦ hY (.singleton y)]
    simp
  calc |μ[|Y ⁻¹' B].real A - c|
      = |∑ y, μ[|Y ⁻¹' B].real (Y ⁻¹' {y}) * (μ[|Y ⁻¹' {y}].real A - c)| := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← h1, ← h2]
    _ ≤ ∑ y, μ[|Y ⁻¹' B].real (Y ⁻¹' {y}) * |μ[|Y ⁻¹' {y}].real A - c| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]

end Fiber

/-- **Product law under a conditioned measure.** Let `Z` be a measurable random vector indexed by a
finite type and `F` an event of finite positive probability. If for every measurable box `B` the
probability that `F` holds and that `Z i ∈ B i` for all `i` is `P(F) ∏ i, μ i (B i)`, then under
`P` conditioned on `F` the coordinates of `Z` are independent, `Z i` having law `μ i`. -/
lemma hasLaw_pi_cond_of_measure_inter_forall_mem {ι : Type*} [Fintype ι] {𝓨 : ι → Type*}
    [∀ i, MeasurableSpace (𝓨 i)] {μ : ∀ i, Measure (𝓨 i)} [∀ i, SigmaFinite (μ i)]
    {P : Measure Ω} {Z : Ω → ∀ i, 𝓨 i} (hZ : Measurable Z) {F : Set Ω} (hPF : P F ≠ 0)
    (hPF_top : P F ≠ ∞)
    (h : ∀ B : ∀ i, Set (𝓨 i), (∀ i, MeasurableSet (B i)) →
      P (F ∩ {ω | ∀ i, Z ω i ∈ B i}) = P F * ∏ i, μ i (B i)) :
    HasLaw Z (Measure.pi μ) P[|F] := by
  refine ⟨hZ.aemeasurable, (Measure.pi_eq fun B hB ↦ ?_).symm⟩
  rw [Measure.map_apply hZ (.univ_pi hB), cond_apply' (hZ (.univ_pi hB))]
  simp only [Set.preimage, Set.mem_univ_pi]
  rw [h B hB, ← mul_assoc, ENNReal.inv_mul_cancel hPF hPF_top, one_mul]

/-- If a random variable `Y` has the law `ν` under a probability measure `P` conditioned on every
event `X ⁻¹' s` of positive probability, with `s` a measurable set, then `X` and `Y` are
independent. -/
lemma indepFun_of_forall_hasLaw_cond {𝓧 𝓨 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨} {ν : Measure 𝓨}
    (hX : Measurable X)
    (h : ∀ s, MeasurableSet s → P (X ⁻¹' s) ≠ 0 → HasLaw Y ν P[|X ⁻¹' s]) : X ⟂ᵢ[P] Y := by
  have hY : HasLaw Y ν P := by
    simpa only [Set.preimage_univ, cond_univ] using h Set.univ .univ (by simp)
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht ↦ ?_
  have h_eq {Q : Measure Ω} (hQ : HasLaw Y ν Q) : Q (Y ⁻¹' t) = ν t := hQ.measure_eq ht
  rcases eq_or_ne (P (X ⁻¹' s)) 0 with h0 | h0
  · rw [h0, zero_mul, measure_inter_null_of_null_left _ h0]
  · rw [← cond_mul_eq_inter (hX hs), h_eq (h s hs h0), h_eq hY, mul_comm]

/-- **The total variation distance between a law and the law conditioned on `sᶜ`** is twice the
probability of `s`, if `s` does not have probability one. If it does, `Q[|sᶜ]` is `0`. -/
lemma tvDist_cond_compl (Q : Measure Ω) [IsProbabilityMeasure Q] {s : Set Ω}
    (hs : MeasurableSet s) (hs1 : Q s ≠ 1) : tvDist Q Q[|sᶜ] = 2 * Q.real s := by
  have h0 : Q sᶜ ≠ 0 := (prob_compl_eq_zero_iff hs).not.2 hs1
  have := cond_isProbabilityMeasure h0
  have hreal (t : Set Ω) : Q[|sᶜ].real t = (Q.real sᶜ)⁻¹ * Q.real (sᶜ ∩ t) := by
    simp only [measureReal_def, cond_apply hs.compl, ENNReal.toReal_mul, ENNReal.toReal_inv]
  refine le_antisymm ((tvDist_le_two_mul_iff (by simp)).2 fun t ht ↦ ?_) ?_
  · have h1 : Q.real (t ∩ sᶜ) ≤ Q[|sᶜ].real t := by
      rw [hreal, Set.inter_comm]
      exact le_mul_of_one_le_left measureReal_nonneg
        ((one_le_inv₀ (ENNReal.toReal_pos h0 (measure_ne_top _ _))).2 measureReal_le_one)
    have h2 : Q.real t ≤ Q.real (t ∩ sᶜ) + Q.real s := by
      refine (measureReal_mono (s₂ := (t ∩ sᶜ) ∪ s) fun x hx ↦ ?_).trans (measureReal_union_le _ _)
      by_cases hxs : x ∈ s
      · exact .inr hxs
      · exact .inl ⟨hx, hxs⟩
    linarith
  · have h1 : Q[|sᶜ].real s = 0 := by simp [hreal]
    have h2 := abs_measureReal_sub_measureReal_le_tvDist_div_two (μ := Q) (ν := Q[|sᶜ]) (by simp) hs
    rw [h1, sub_zero, abs_of_nonneg measureReal_nonneg] at h2
    linarith

end ProbabilityTheory
