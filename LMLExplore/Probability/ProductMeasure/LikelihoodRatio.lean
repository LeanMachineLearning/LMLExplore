/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.LikelihoodRatio
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Process.Adapted
import LMLExplore.Probability.Process.ChangeOfMeasure
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Process.StoppedValue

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
with respect to the σ-algebra of the events before `τ`. The stopping time can read auxiliary
variables that are independent of the observations, with the same law under the two hypotheses.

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
* `ProbabilityTheory.setLIntegral_prod_mul_inv_stoppedValue_prod_likelihoodRatio_le`: the division
  by the product of the likelihood ratios at a stopping time that reads auxiliary variables.
* `ProbabilityTheory.mul_measure_ne_top_le_of_le_stoppedValue_prod_likelihoodRatio`: if the product
  of the likelihood ratios of `Q k` against `P k` is at least `c` when `τ` stops, then
  `c P(τ < ∞) ≤ Q(τ < ∞)`.

## Implementation notes

Statlib's `trim_piLE_infinitePi_eq_withDensity` and `trim_stoppingTime_infinitePi_eq_withDensity`,
and `MeasureTheory.Measure.rnDeriv_trim_piLT_infinitePi`, are about Radon–Nikodym derivatives, which
say nothing on the part of a law that is singular with respect to the other.

Adapted from `EValuesResearch/ForLMLExplore/Probability/ProductMeasure/LikelihoodRatio.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for i.i.d. observations and, at a
stopping time, for constant functions. The statement with auxiliary variables is adapted from
`EValuesResearch/ForLMLExplore/EValues/EDetector/SeededTest.lean` in the same project at the same
commit, with the same restrictions.
-/

public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q P : ℕ → Measure 𝓧} {g : ℕ → 𝓧 → ℝ≥0∞} {n : ℕ}

section Density

variable [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]

/-- The product of the densities of the first `n` observations is measurable. -/
private lemma measurable_prod_range (hg : ∀ k < n, Measurable (g k)) :
    Measurable fun ω : ℕ → 𝓧 ↦ ∏ k ∈ range n, g k (ω k) :=
  Finset.measurable_fun_prod _ fun k hk ↦ (hg k (mem_range.1 hk)).comp (measurable_pi_apply k)

/-- On the events of the first `n` observations, the measure whose density with respect to the law
of the observations of laws `Q k` is `∏ k < n, g k (ω k)` is at most the law of the observations of
laws `P k`. -/
private lemma trim_withDensity_prod_le (hg : ∀ k < n, Measurable (g k))
    (h : ∀ k < n, (Q k).withDensity (g k) ≤ P k) :
    ((Measure.infinitePi Q).withDensity fun ω ↦ ∏ k ∈ range n, g k (ω k)).trim
      (Filtration.piLT.le n) ≤ (Measure.infinitePi P).trim (Filtration.piLT.le n) := by
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [trim_measurableSet_eq _ hs, trim_measurableSet_eq _ hs,
    withDensity_apply _ (Filtration.piLT.le n s hs)]
  exact Measure.setLIntegral_prod_range_le_infinitePi hg h hs

/-- On the events of the first `n` observations, if `P k` has the density `g k` with respect to
`Q k` for every `k < n`, the measure whose density with respect to the law of the observations of
laws `Q k` is `∏ k < n, g k (ω k)` is the law of the observations of laws `P k`. -/
private lemma trim_withDensity_prod_eq (hg : ∀ k < n, Measurable (g k))
    (h : ∀ k < n, (Q k).withDensity (g k) = P k) :
    ((Measure.infinitePi Q).withDensity fun ω ↦ ∏ k ∈ range n, g k (ω k)).trim
      (Filtration.piLT.le n) = (Measure.infinitePi P).trim (Filtration.piLT.le n) := by
  have hle := trim_withDensity_prod_le hg fun k hk ↦ (h k hk).le
  have := isFiniteMeasure_of_le _ hle
  -- one measure is at most the other and both have total mass `1`
  refine Measure.eq_of_le_of_measure_univ_eq hle ?_
  have hg' (k : Fin n) : Measurable (g k) := hg k k.isLt
  have h1 (k : Fin n) : ∫⁻ x, g k x ∂Q k = 1 := by
    rw [← withDensity_apply_univ, h k k.isLt, measure_univ]
  have hprod : Measurable fun x : Fin n → 𝓧 ↦ ∏ k : Fin n, g k (x k) := by fun_prop
  rw [trim_measurableSet_eq _ .univ, trim_measurableSet_eq _ .univ, withDensity_apply_univ,
    measure_univ]
  simpa [prod_range, TauCeti.lintegral_fintype_prod_eq_prod _ hg', h1] using
    (measurePreserving_initSeg Q n).lintegral_comp hprod

/-- **Change of measure for densities.** If `P k` has the density `g k` with respect to `Q k` for
every `k < n`, then for every function `f` of the first `n` observations, the integral of
`f * ∏ k < n, g k (ω k)` under the law of the observations of laws `Q k` is the integral of `f`
under that of the observations of laws `P k`. -/
theorem lintegral_mul_prod_eq_of_withDensity_eq (hg : ∀ k < n, Measurable (g k))
    (h : ∀ k < n, (Q k).withDensity (g k) = P k) {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) :
    ∫⁻ ω, f ω * ∏ k ∈ range n, g k (ω k) ∂Measure.infinitePi Q =
      ∫⁻ ω, f ω ∂Measure.infinitePi P :=
  lintegral_mul_eq_lintegral_of_trim_withDensity_eq (Filtration.piLT.le n)
    (measurable_prod_range hg).aemeasurable (trim_withDensity_prod_eq hg h) hf

/-- **Change of measure for densities, as an inequality.** If the measure of density `g k` with
respect to `Q k` is at most `P k` for every `k < n`, then for every function `f` of the first `n`
observations, the integral of `f * ∏ k < n, g k (ω k)` under the law of the observations of laws
`Q k` is at most the integral of `f` under that of the observations of laws `P k`. -/
theorem lintegral_mul_prod_le_of_withDensity_le (hg : ∀ k < n, Measurable (g k))
    (h : ∀ k < n, (Q k).withDensity (g k) ≤ P k) {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) :
    ∫⁻ ω, f ω * ∏ k ∈ range n, g k (ω k) ∂Measure.infinitePi Q ≤
      ∫⁻ ω, f ω ∂Measure.infinitePi P :=
  lintegral_mul_le_lintegral_of_trim_withDensity_le (Filtration.piLT.le n)
    (measurable_prod_range hg).aemeasurable (trim_withDensity_prod_le hg h) hf

end Density

section DensityStoppingTime

/-- The product `∏ k < n, g k (ω k)` is known at time `n`. -/
private lemma adapted_prod_piLT (hg : ∀ k, Measurable (g k)) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) fun n ω ↦ ∏ k ∈ range n, g k (ω k) := by
  simpa using adapted_mul_prod_range (M₀ := fun _ ↦ 1) measurable_const
    fun k ↦ (hg k).comp (Filtration.measurable_piLT_apply k.lt_succ_self)

variable [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
  {τ : (ℕ → 𝓧) → WithTop ℕ}

/-- The product of the densities of the observations before a stopping time is measurable. -/
private lemma measurable_stoppedValue_prod (hg : ∀ k, Measurable (g k))
    (hτ : IsStoppingTime Filtration.piLT τ) :
    Measurable (stoppedValue (fun n (ω : ℕ → 𝓧) ↦ ∏ k ∈ range n, g k (ω k)) τ) :=
  (Adapted.measurable_stoppedValue (adapted_prod_piLT hg) hτ).mono hτ.measurableSpace_le le_rfl

/-- **Change of measure for densities at a stopping time.** If `P k` has the density `g k` with
respect to `Q k` for every `k`, then for every function `f` measurable at a stopping time `τ`, the
integral on `{τ < ∞}` of `f * ∏ k < τ, g k (ω k)` under the law of the observations of laws `Q k` is
the integral of `f` on `{τ < ∞}` under that of the observations of laws `P k`. -/
theorem setLIntegral_mul_stoppedValue_prod_eq_of_withDensity_eq (hg : ∀ k, Measurable (g k))
    (h : ∀ k, (Q k).withDensity (g k) = P k) (hτ : IsStoppingTime Filtration.piLT τ)
    {f : (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω * stoppedValue (fun n ω ↦ ∏ k ∈ range n, g k (ω k)) τ ω
        ∂Measure.infinitePi Q =
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂Measure.infinitePi P :=
  lintegral_mul_eq_lintegral_of_trim_withDensity_eq hτ.measurableSpace_le
    (measurable_stoppedValue_prod hg hτ).aemeasurable
    (hτ.trim_withDensity_stoppedValue_eq fun _ ↦
      trim_withDensity_prod_eq (fun k _ ↦ hg k) fun k _ ↦ h k) hf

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
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂Measure.infinitePi P :=
  lintegral_mul_le_lintegral_of_trim_withDensity_le hτ.measurableSpace_le
    (measurable_stoppedValue_prod hg hτ).aemeasurable
    (hτ.trim_withDensity_stoppedValue_le fun _ ↦
      trim_withDensity_prod_le (fun k _ ↦ hg k) fun k _ ↦ h k) hf

end DensityStoppingTime

section LikelihoodRatio

variable [∀ k, IsProbabilityMeasure (Q k)] [∀ k, IsProbabilityMeasure (P k)]
  {τ : (ℕ → 𝓧) → WithTop ℕ}

/-- The product of the likelihood ratios of the first `n` observations is known at time `n`. -/
theorem adapted_prod_likelihoodRatio (Q P : ℕ → Measure 𝓧) :
    Adapted (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      fun n ω ↦ ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k) :=
  adapted_prod_piLT fun k ↦ measurable_likelihoodRatio (Q k) (P k)

/-- **Change of measure without absolute continuity.** For every function `f` of the first `n`
observations, the integral under the laws `P k` of `f` multiplied by the product of the likelihood
ratios of `Q k` against `P k` is at most the integral of `f` under the laws `Q k`. -/
theorem lintegral_mul_prod_likelihoodRatio_le {f : (ℕ → 𝓧) → ℝ≥0∞}
    (hf : Measurable[Filtration.piLT n] f) :
    ∫⁻ ω, f ω * ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω k) ∂Measure.infinitePi P ≤
      ∫⁻ ω, f ω ∂Measure.infinitePi Q :=
  lintegral_mul_prod_le_of_withDensity_le (fun k _ ↦ measurable_likelihoodRatio (Q k) (P k))
    (fun k _ ↦ withDensity_likelihoodRatio_le (Q k) (P k)) hf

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
  filter_upwards [Measure.ae_forall_apply_infinitePi Q fun k ↦
    (ae_likelihoodRatio_ne_zero (Q k) (P k)).and
      ((Measure.AbsolutelyContinuous.rfl.add_right (P k)).ae_le
        (inv_likelihoodRatio_ae_eq (Q k) (P k)))] with ω hω n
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

/-- **Change of measure at a randomized stopping time**, without absolute continuity. Let `τ` be a
stopping time that reads auxiliary variables of law `π`, independent of the observations and
revealed along a filtration `𝓖`. For every function `f` measurable at `τ`, the integral on
`{τ < ∞}`, when the observations have the laws `Q k`, of `f` divided by the product at `τ` of the
likelihood ratios of `Q k` against `P k` is at most the integral of `f` on `{τ < ∞}` when they have
the laws `P k`. For `f = 1`, the latter is the probability of `{τ < ∞}`. -/
theorem setLIntegral_prod_mul_inv_stoppedValue_prod_likelihoodRatio_le {𝓢 : Type*}
    {m𝓢 : MeasurableSpace 𝓢} {𝓖 : Filtration ℕ m𝓢} (π : Measure 𝓢)
    {τ : 𝓢 × (ℕ → 𝓧) → WithTop ℕ} (hτ : IsStoppingTime (𝓖.prod Filtration.piLT) τ)
    {f : 𝓢 × (ℕ → 𝓧) → ℝ≥0∞} (hf : Measurable[hτ.measurableSpace] f) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω *
        (stoppedValue (fun n ω ↦ ∏ k ∈ range n, likelihoodRatio (Q k) (P k) (ω.2 k)) τ ω)⁻¹
        ∂π.prod (Measure.infinitePi Q) ≤
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, f ω ∂π.prod (Measure.infinitePi P) := by
  have hs : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  have hfm : Measurable f := hf.mono hτ.measurableSpace_le le_rfl
  rw [← lintegral_indicator hs, ← lintegral_indicator hs,
    lintegral_prod _ (hfm.indicator hs).aemeasurable]
  refine (lintegral_prod_le _).trans (lintegral_mono fun u ↦ ?_)
  -- for a fixed value `u` of the auxiliary variables, `τ` is a stopping time of the observations
  have hu (n : ℕ) := Filtration.measurable_prod_prodMk_left 𝓖
    (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) n u
  have h := setLIntegral_mul_inv_stoppedValue_prod_likelihoodRatio_le (Q := Q) (P := P)
    (hτ.comp hu) (hf.comp (hτ.measurable_comp hu))
  have hsu := (hτ.comp hu).measurableSet_eq_top.compl
  exact (lintegral_indicator hsu _).trans_le (h.trans_eq (lintegral_indicator hsu _).symm)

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
