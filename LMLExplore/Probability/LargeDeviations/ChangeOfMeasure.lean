/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Statlib.EValues.RIPr
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.Probability.LargeDeviations.EmpiricalAverage
import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd

/-!
# Change of measure between i.i.d. laws, by the weak law of large numbers

Let `Q` be a probability measure and `R` a finite measure on `𝓧`, and let `r` be a real number
above the relative entropy `∫ log (dQ/dR) dQ`. Under the law `Q ^ n` of `n` independent observations
of law `Q`, the log-likelihood ratio `∑ i, log (dQ/dR) (x i)` of `Q ^ n` with respect to `R ^ n` is
at most `n r`, except with a probability that tends to `0`. Hence
`Q ^ n ≤ exp (n r) • R ^ n + ζ n` for measures `ζ n` whose masses tend to `0`. In particular, events
of probability at least `c > 0` under `Q ^ n` have measure at least `c / 2 * exp (- (n r))` under
`R ^ n`, for all large `n`. The mass of `R` may be smaller or larger than `1`.

## Main statements

* `ProbabilityTheory.exists_pi_le_smul_pi_add`: the change of measure.

## Implementation notes

The integral `∫ log (dQ/dR) dQ` is Statlib's `klIntegral Q R`, with values in `EReal`: it is `⊤`
when `Q` is not absolutely continuous with respect to `R` and when the log-likelihood ratio is not
`Q`-integrable. For a finite `R` with `Q ≪ R` it is the extended integral
`∫ᵉ x, ENNReal.log (Q.rnDeriv R x) ∂Q`
(`ProbabilityTheory.klIntegral_eq_eintegral_log_rnDeriv`). It differs from Mathlib's `klDiv Q R` by
the difference of the masses (`ProbabilityTheory.klIntegral_eq_klDiv_add_sub`). The hypothesis
`klIntegral Q R < r` contains the absolute continuity and the integrability of the log-likelihood
ratio. The theorem is stated for a σ-finite `R`.

The statement is adapted from
`EValuesResearch/ForLMLExplore/Probability/ProductMeasure/ChangeOfMeasure.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where `R` is finite.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {Q R : Measure 𝓧}

/-- **Change of measure on `n` independent observations.** Let `Q` be a probability measure, `R` a
σ-finite measure and `r` a real number with `klIntegral Q R < r`. There are measures
`ζ n ≤ Q ^ n`, whose masses tend to `0`, such that `Q ^ n ≤ exp (n r) • R ^ n + ζ n` for every
`n`. -/
theorem exists_pi_le_smul_pi_add [IsProbabilityMeasure Q] [SigmaFinite R] {r : ℝ}
    (hr : klIntegral Q R < r) :
    ∃ ζ : (n : ℕ) → Measure (Fin n → 𝓧), (∀ n, ζ n ≤ Measure.pi fun _ ↦ Q) ∧
      (∀ n : ℕ, Measure.pi (fun _ : Fin n ↦ Q) ≤
        ENNReal.ofReal (Real.exp (n * r)) • Measure.pi (fun _ : Fin n ↦ R) + ζ n) ∧
      Tendsto (fun n ↦ ζ n univ) atTop (𝓝 0) := by
  have htop : klIntegral Q R ≠ ⊤ := (hr.trans (EReal.coe_lt_top r)).ne
  have hQR := absolutelyContinuous_of_klIntegral_ne_top htop
  have hint := integrable_llr_of_klIntegral_ne_top htop
  rw [klIntegral_of_ac_of_integrable hQR hint, EReal.coe_lt_coe_iff] at hr
  -- `ζ n` is the restriction of `Q ^ n` to the event where its log-likelihood ratio exceeds `n r`
  let Qn (n : ℕ) : Measure (Fin n → 𝓧) := Measure.pi fun _ ↦ Q
  let Rn (n : ℕ) : Measure (Fin n → 𝓧) := Measure.pi fun _ ↦ R
  let s (n : ℕ) : Set (Fin n → 𝓧) := {x | llr (Qn n) (Rn n) x ≤ n * r}
  have hs (n : ℕ) : MeasurableSet (s n) := measurableSet_le (measurable_llr _ _) measurable_const
  refine ⟨fun n ↦ (Qn n).restrict (s n)ᶜ, fun n ↦ Measure.restrict_le_self, fun n ↦ ?_, ?_⟩
  · calc Qn n
    _ = (Qn n).restrict (s n) + (Qn n).restrict (s n)ᶜ :=
      (Measure.restrict_add_restrict_compl (hs n)).symm
    _ ≤ ENNReal.ofReal (Real.exp (n * r)) • Rn n + (Qn n).restrict (s n)ᶜ := by
      gcongr
      exact restrict_setOf_llr_le_le_smul (Measure.AbsolutelyContinuous.pi' fun _ ↦ hQR) _
  · refine (tendsto_measure_pi_mul_lt_sum (measurable_llr Q R) hint hr).congr fun n ↦ ?_
    rw [Measure.restrict_apply_univ]
    refine measure_congr ?_
    filter_upwards [llr_pi_ae_eq (μ := fun _ : Fin n ↦ Q) (ν := fun _ ↦ R) fun _ ↦ hQR] with x hx
    simp only [Qn, Rn, s, mem_compl_iff, mem_ofPred_eq, not_le, hx]

end ProbabilityTheory
