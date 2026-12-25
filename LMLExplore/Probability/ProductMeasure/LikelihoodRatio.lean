/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.LikelihoodRatio
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
import LMLExplore.Data.ENat.Basic
import LMLExplore.MeasureTheory.Constructions.Pi
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Changes of measure for independent observations

Let `Q k` and `P k` be the laws of the observation `k` under two hypotheses, on the space `ℕ → 𝓧` of
sequences of independent observations. The i.i.d. case is that of the constant sequences `fun _ ↦ Q`
and `fun _ ↦ P`.

If `P k` has the density `g k` with respect to `Q k`, the product `∏ k < n, g k (ω k)` changes the
law of the first `n` observations under the first hypothesis into their law under the second. If the
measure of density `g k` with respect to `Q k` is only at most `P k`, there is an inequality. This
is the case of the likelihood ratios `MeasureTheory.likelihoodRatio (P k) (Q k)`, and of the
inverses of `likelihoodRatio (Q k) (P k)`, without any absolute continuity between the laws.

The same holds at a stopping time `τ` of the filtration `Filtration.piLT`, whose time `n` has seen
`n` observations: the integrals are then on the event that `τ` is finite, of functions measurable
with respect to the σ-algebra of the events before `τ`.

## Main statements

* `ProbabilityTheory.lintegral_mul_prod_eq_of_withDensity_eq`,
  `ProbabilityTheory.lintegral_mul_prod_le_of_withDensity_le`: the change of measure for densities,
  for functions of the first `n` observations.
* `ProbabilityTheory.setLIntegral_mul_stoppedValue_prod_eq_of_withDensity_eq`,
  `ProbabilityTheory.setLIntegral_mul_stoppedValue_prod_le_of_withDensity_le`: the same at a
  stopping time.
* `ProbabilityTheory.lintegral_mul_prod_likelihoodRatio_le`,
  `ProbabilityTheory.lintegral_mul_inv_prod_likelihoodRatio_le`: the case of the likelihood ratios,
  multiplied or divided by their product.
* `ProbabilityTheory.setLIntegral_mul_stoppedValue_prod_likelihoodRatio_le`,
  `ProbabilityTheory.setLIntegral_mul_inv_stoppedValue_prod_likelihoodRatio_le`: the same at a
  stopping time. `ProbabilityTheory.setLIntegral_inv_stoppedValue_prod_likelihoodRatio_le` is the
  case of the constant function `1`.
* `ProbabilityTheory.mul_measure_ne_top_le_of_le_stoppedValue_prod_likelihoodRatio`: if the product
  of the likelihood ratios of `Q k` against `P k` is at least `c` when `τ` stops, then
  `c P(τ < ∞) ≤ Q(τ < ∞)`.

## Implementation notes

Statlib's `trim_piLE_infinitePi_eq_withDensity` and `trim_stoppingTime_infinitePi_eq_withDensity`,
and `MeasureTheory.Measure.rnDeriv_trim_piLT_infinitePi`, are about Radon–Nikodym derivatives, which
say nothing on the part of a law that is singular with respect to the other.

Adapted from `EValuesResearch/ForLMLExplore/Probability/ProductMeasure/LikelihoodRatio.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for i.i.d. observations and, at a
stopping time, for constant functions.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q P : ℕ → Measure 𝓧} {g : ℕ → 𝓧 → ℝ≥0∞} {n : ℕ}

section Density

variable [∀ k, IsProbabilityMeasure (Q k)]

/-- The integral of a function of the first `n` observations with the factor `∏ k < n, g k (ω k)`
is its integral for the product of the measures of densities `g k`. -/
private lemma lintegral_comp_initSeg_mul_prod (hg : ∀ k, Measurable (g k))
    [∀ k, SigmaFinite ((Q k).withDensity (g k))] {F : (Fin n → 𝓧) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (initSeg n ω) * ∏ k ∈ range n, g k (ω k) ∂Measure.infinitePi Q =
      ∫⁻ x, F x ∂Measure.pi fun k : Fin n ↦ (Q k).withDensity (g k) := by
  have hprod : Measurable fun x : Fin n → 𝓧 ↦ ∏ k : Fin n, g k (x k) := by fun_prop
  calc ∫⁻ ω, F (initSeg n ω) * ∏ k ∈ range n, g k (ω k) ∂Measure.infinitePi Q
  _ = ∫⁻ x, F x * ∏ k : Fin n, g k (x k) ∂(Measure.pi fun k : Fin n ↦ Q k) := by
    refine Eq.trans ?_ ((measurePreserving_initSeg Q n).lintegral_comp (hF.mul hprod))
    simp [prod_range]
  _ = ∫⁻ x, F x ∂Measure.pi fun k : Fin n ↦ (Q k).withDensity (g k) := by
    rw [TauCeti.pi_withDensity (fun k : Fin n ↦ Q k) fun k ↦ hg k,
      lintegral_withDensity_eq_lintegral_mul _ hprod hF]
    simp [mul_comm]

/-- **Change of measure for densities.** If `P k` has the density `g k` with respect to `Q k` for
every `k`, then for every function `f` of the first `n` observations, the integral of
`f * ∏ k < n, g k (ω k)` under the law of the observations of laws `Q k` is the integral of `f`
under that of the observations of laws `P k`. -/
theorem lintegral_mul_prod_eq_of_withDensity_eq [∀ k, IsProbabilityMeasure (P k)]
    (hg : ∀ k, Measurable (g k)) (h : ∀ k, (Q k).withDensity (g k) = P k) {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) :
    ∫⁻ ω, f ω * ∏ k ∈ range n, g k (ω k) ∂Measure.infinitePi Q =
      ∫⁻ ω, f ω ∂Measure.infinitePi P := by
  obtain rfl : (fun k ↦ (Q k).withDensity (g k)) = P := funext h
  obtain ⟨F, hF, rfl⟩ := hf.exists_eq_comp_initSeg_of_piLT
  exact (lintegral_comp_initSeg_mul_prod hg hF).trans
    ((measurePreserving_initSeg (fun k ↦ (Q k).withDensity (g k)) n).lintegral_comp hF).symm

/-- **Change of measure for densities, as an inequality.** If the measure of density `g k` with
respect to `Q k` is at most `P k` for every `k`, then for every function `f` of the first `n`
observations, the integral of `f * ∏ k < n, g k (ω k)` under the law of the observations of laws
`Q k` is at most the integral of `f` under that of the observations of laws `P k`. -/
theorem lintegral_mul_prod_le_of_withDensity_le [∀ k, IsProbabilityMeasure (P k)]
    (hg : ∀ k, Measurable (g k)) (h : ∀ k, (Q k).withDensity (g k) ≤ P k) {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) :
    ∫⁻ ω, f ω * ∏ k ∈ range n, g k (ω k) ∂Measure.infinitePi Q ≤
      ∫⁻ ω, f ω ∂Measure.infinitePi P := by
  obtain ⟨F, hF, rfl⟩ := hf.exists_eq_comp_initSeg_of_piLT
  have (k : ℕ) := isFiniteMeasure_of_le (P k) (h k)
  calc ∫⁻ ω, F (initSeg n ω) * ∏ k ∈ range n, g k (ω k) ∂Measure.infinitePi Q
  _ = ∫⁻ x, F x ∂Measure.pi fun k : Fin n ↦ (Q k).withDensity (g k) :=
    lintegral_comp_initSeg_mul_prod hg hF
  _ ≤ ∫⁻ x, F x ∂(Measure.pi fun k : Fin n ↦ P k) :=
    lintegral_mono' (Measure.pi_mono fun k : Fin n ↦ h k) le_rfl
  _ = ∫⁻ ω, F (initSeg n ω) ∂Measure.infinitePi P :=
    ((measurePreserving_initSeg P n).lintegral_comp hF).symm

end Density

section StoppingTime

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}

/-- A function measurable at a stopping time `τ`, cut to the event `{τ = n}`, is measurable at time
`n`. -/
private lemma measurable_indicator_setOf_eq (hτ : IsStoppingTime ℱ τ) {f : Ω → ℝ≥0∞}
    (hf : Measurable[hτ.measurableSpace] f) (n : ℕ) :
    Measurable[ℱ n] ({ω | τ ω = n}.indicator f) := fun s hs ↦ by
  rw [Set.indicator_preimage, Set.ite]
  exact ((hτ.measurableSet_inter_eq_iff _ n).1
    ((hf hs).inter (hτ.measurableSet_eq_of_countable' n))).union
    (((measurable_const (a := (0 : ℝ≥0∞))) hs).diff (hτ.measurableSet_eq n))

/-- An integral of `f` times a process stopped at `τ`, on the event that `τ` is finite, as a sum
over the values of `τ`. -/
private lemma setLIntegral_mul_stoppedValue_eq_tsum (hτ : IsStoppingTime ℱ τ) (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) (M : ℕ → Ω → ℝ≥0∞) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω * stoppedValue M τ ω ∂μ =
      ∑' n : ℕ, ∫⁻ ω, {ω | τ ω = n}.indicator f ω * M n ω ∂μ := by
  have hm (n : ℕ) : MeasurableSet {ω | τ ω = n} := ℱ.le n _ (hτ.measurableSet_eq n)
  have h : {ω | τ ω ≠ ⊤} = ⋃ n : ℕ, {ω | τ ω = n} := by
    ext ω
    simp [WithTop.ne_top_iff_exists, eq_comm]
  rw [h, lintegral_iUnion hm fun i j hij ↦ Set.disjoint_left.2 fun ω hi hj ↦ hij
    (WithTop.coe_injective ((show τ ω = i from hi).symm.trans hj))]
  refine tsum_congr fun n ↦ ?_
  rw [← lintegral_indicator (hm n)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : τ ω = n
  · simp [Set.indicator, stoppedValue, hω, WithTop.untopA_natCast]
  · simp [Set.indicator, hω]

/-- An integral on the event that `τ` is finite, as a sum over the values of `τ`. -/
private lemma setLIntegral_ne_top_eq_tsum (hτ : IsStoppingTime ℱ τ) (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂μ = ∑' n : ℕ, ∫⁻ ω, {ω | τ ω = n}.indicator f ω ∂μ := by
  simpa [stoppedValue] using setLIntegral_mul_stoppedValue_eq_tsum hτ μ f fun _ _ ↦ 1

end StoppingTime

section DensityStoppingTime

variable [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
  {τ : (ℕ → 𝓧) → WithTop ℕ}

/-- **Change of measure for densities at a stopping time.** If `P k` has the density `g k` with
respect to `Q k` for every `k`, then for every function `f` measurable at a stopping time `τ`, the
integral on `{τ < ∞}` of `f * ∏ k < τ, g k (ω k)` under the law of the observations of laws `Q k` is
the integral of `f` on `{τ < ∞}` under that of the observations of laws `P k`. -/
theorem setLIntegral_mul_stoppedValue_prod_eq_of_withDensity_eq (hg : ∀ k, Measurable (g k))
    (h : ∀ k, (Q k).withDensity (g k) = P k) (hτ : IsStoppingTime Filtration.piLT τ)
    {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω * stoppedValue (fun n ω ↦ ∏ k ∈ range n, g k (ω k)) τ ω
        ∂Measure.infinitePi Q =
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂Measure.infinitePi P := by
  rw [setLIntegral_mul_stoppedValue_eq_tsum hτ, setLIntegral_ne_top_eq_tsum hτ]
  exact tsum_congr fun n ↦
    lintegral_mul_prod_eq_of_withDensity_eq hg h (measurable_indicator_setOf_eq hτ hf n)

/-- **Change of measure for densities at a stopping time, as an inequality.** If the measure of
density `g k` with respect to `Q k` is at most `P k` for every `k`, then for every function `f`
measurable at a stopping time `τ`, the integral on `{τ < ∞}` of `f * ∏ k < τ, g k (ω k)` under the
law of the observations of laws `Q k` is at most the integral of `f` on `{τ < ∞}` under that of the
observations of laws `P k`. -/
theorem setLIntegral_mul_stoppedValue_prod_le_of_withDensity_le (hg : ∀ k, Measurable (g k))
    (h : ∀ k, (Q k).withDensity (g k) ≤ P k) (hτ : IsStoppingTime Filtration.piLT τ)
    {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω * stoppedValue (fun n ω ↦ ∏ k ∈ range n, g k (ω k)) τ ω
        ∂Measure.infinitePi Q ≤
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂Measure.infinitePi P := by
  rw [setLIntegral_mul_stoppedValue_eq_tsum hτ, setLIntegral_ne_top_eq_tsum hτ]
  exact tsum_le_tsum fun n ↦
    lintegral_mul_prod_le_of_withDensity_le hg h (measurable_indicator_setOf_eq hτ hf n)

end DensityStoppingTime

section LikelihoodRatio

variable [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
  {τ : (ℕ → 𝓧) → WithTop ℕ}

/-- The product of the likelihood ratios of the first `n` observations is known at time `n`. -/
theorem adapted_prod_likelihoodRatio (Q P : ℕ → Measure 𝓧) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      fun n ω ↦ ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k) := fun _ ↦
  Finset.measurable_fun_prod _ fun k hk ↦ (measurable_likelihoodRatio (Q k) (P k)).comp
    (Filtration.measurable_piLT_apply (mem_range.1 hk))

/-- **Change of measure without absolute continuity.** For every function `f` of the first `n`
observations, the integral under the laws `P k` of `f` multiplied by the product of the likelihood
ratios of `Q k` against `P k` is at most the integral of `f` under the laws `Q k`. -/
theorem lintegral_mul_prod_likelihoodRatio_le {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) :
    ∫⁻ ω, f ω * ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k) ∂Measure.infinitePi P ≤
      ∫⁻ ω, f ω ∂Measure.infinitePi Q :=
  lintegral_mul_prod_le_of_withDensity_le (fun k ↦ measurable_likelihoodRatio (Q k) (P k))
    (fun k ↦ withDensity_likelihoodRatio_le (Q k) (P k)) hf

/-- **Change of measure at a stopping time without absolute continuity.** For every function `f`
measurable at a stopping time `τ`, the integral on `{τ < ∞}`, under the laws `P k`, of `f`
multiplied by the product at `τ` of the likelihood ratios of `Q k` against `P k` is at most the
integral of `f` on `{τ < ∞}` under the laws `Q k`. -/
theorem setLIntegral_mul_stoppedValue_prod_likelihoodRatio_le
    (hτ : IsStoppingTime Filtration.piLT τ) {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω *
        stoppedValue (fun n ω ↦ ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k)) τ ω
        ∂Measure.infinitePi P ≤
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂Measure.infinitePi Q :=
  setLIntegral_mul_stoppedValue_prod_le_of_withDensity_le
    (fun k ↦ measurable_likelihoodRatio (Q k) (P k))
    (fun k ↦ withDensity_likelihoodRatio_le (Q k) (P k)) hτ hf

/-- Under the laws `Q k`, the inverse of the product of the likelihood ratios of `Q k` against `P k`
is the product of those of `P k` against `Q k`. -/
private lemma ae_inv_prod_likelihoodRatio_eq :
    ∀ᵐ ω ∂Measure.infinitePi Q, ∀ n, (∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k))⁻¹ =
      ∏ k ∈ range n, likelihoodRatio (P k) (Q k) (ω k) := by
  have h (k : ℕ) : ∀ᵐ ω ∂Measure.infinitePi Q, likelihoodRatio (Q k) (P k) (ω k) ≠ 0 ∧
      (likelihoodRatio (Q k) (P k) (ω k))⁻¹ = likelihoodRatio (P k) (Q k) (ω k) :=
    (measurePreserving_eval_infinitePi Q k).quasiMeasurePreserving.ae
      ((ae_likelihoodRatio_ne_zero (Q k) (P k)).and
        ((Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)).ae_le
          (likelihoodRatio_inv_ae_eq (Q k) (P k))))
  filter_upwards [ae_all_iff.2 h] with ω hω n
  rw [ENNReal.prod_inv_distrib fun i _ j _ _ ↦ .inl (hω i).1]
  exact prod_congr rfl fun k _ ↦ (hω k).2

/-- **Change of measure without absolute continuity.** For every function `f` of the first `n`
observations, the integral under the laws `Q k` of `f` divided by the product of the likelihood
ratios of `Q k` against `P k` is at most the integral of `f` under the laws `P k`. -/
theorem lintegral_mul_inv_prod_likelihoodRatio_le {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) :
    ∫⁻ ω, f ω * (∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k))⁻¹ ∂Measure.infinitePi Q ≤
      ∫⁻ ω, f ω ∂Measure.infinitePi P := by
  refine (lintegral_congr_ae ?_).trans_le (lintegral_mul_prod_likelihoodRatio_le hf)
  filter_upwards [ae_inv_prod_likelihoodRatio_eq (Q := Q) (P := P)] with ω hω
  rw [hω n]

/-- **Change of measure at a stopping time without absolute continuity.** For every function `f`
measurable at a stopping time `τ`, the integral on `{τ < ∞}`, under the laws `Q k`, of `f` divided
by the product at `τ` of the likelihood ratios of `Q k` against `P k` is at most the integral of `f`
on `{τ < ∞}` under the laws `P k`. -/
theorem setLIntegral_mul_inv_stoppedValue_prod_likelihoodRatio_le
    (hτ : IsStoppingTime Filtration.piLT τ) {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω *
        (stoppedValue (fun n ω ↦ ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k)) τ ω)⁻¹
        ∂Measure.infinitePi Q ≤
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂Measure.infinitePi P := by
  refine (lintegral_congr_ae (ae_restrict_of_ae ?_)).trans_le
    (setLIntegral_mul_stoppedValue_prod_likelihoodRatio_le hτ hf)
  filter_upwards [ae_inv_prod_likelihoodRatio_eq (Q := Q) (P := P)] with ω hω
  simp only [stoppedValue, hω]

/-- For every stopping time `τ`, the integral on `{τ < ∞}`, under the laws `Q k`, of the inverse of
the product at `τ` of the likelihood ratios of `Q k` against `P k` is at most the probability that
`τ` is finite under the laws `P k`. -/
theorem setLIntegral_inv_stoppedValue_prod_likelihoodRatio_le
    (hτ : IsStoppingTime Filtration.piLT τ) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤},
        (stoppedValue (fun n ω ↦ ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k)) τ ω)⁻¹
        ∂Measure.infinitePi Q ≤
      Measure.infinitePi P {ω | τ ω ≠ ⊤} := by
  simpa using setLIntegral_mul_inv_stoppedValue_prod_likelihoodRatio_le (Q := Q) (P := P) hτ
    (measurable_const (a := (1 : ℝ≥0∞)))

/-- **Ville's inequality at a stopping time**: if almost surely under the laws `P k` the product of
the likelihood ratios of `Q k` against `P k` is at least `c` when `τ` stops, then `c` times the
probability that `τ` is finite under the laws `P k` is at most this probability under the laws
`Q k`. -/
theorem mul_measure_ne_top_le_of_le_stoppedValue_prod_likelihoodRatio
    (hτ : IsStoppingTime Filtration.piLT τ) {c : ℝ≥0∞}
    (hc : ∀ᵐ ω ∂Measure.infinitePi P, τ ω ≠ ⊤ →
      c ≤ stoppedValue (fun n ω ↦ ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k)) τ ω) :
    c * Measure.infinitePi P {ω | τ ω ≠ ⊤} ≤ Measure.infinitePi Q {ω | τ ω ≠ ⊤} := by
  have hm : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  rw [← setLIntegral_const]
  refine (setLIntegral_mono_ae' hm hc).trans ?_
  simpa using setLIntegral_mul_stoppedValue_prod_likelihoodRatio_le (Q := Q) (P := P) hτ
    (measurable_const (a := (1 : ℝ≥0∞)))

end LikelihoodRatio

end ProbabilityTheory
