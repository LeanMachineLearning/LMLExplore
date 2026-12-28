/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Exchangeability.Basic
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Probability.Independence.CycleLemma
import LMLExplore.Probability.LargeDeviations.HalfLine
import TauCeti.Probability.Exchangeability.IID

/-!
# The exponent of the probability that all the partial sums are nonpositive

Let `X 0, X 1, …` be almost everywhere measurable exchangeable variables, for instance independent
identically distributed ones, with values in `ℝ`, in `EReal`, or in another monoid as in
`LMLExplore.Probability.Independence.CycleLemma`. By the cycle lemma, for `t ≠ 0`,
`P(∑ i < t, X i ≤ 0)` is at most `t * P(∀ n ≤ t, ∑ i < n, X i ≤ 0)`, and the factor `t` has
exponential rate `0`: the two probabilities have the same lower and the same upper exponential
growth. For independent identically distributed variables, Chernoff's theorem [Che52] gives the
exponential rate of both. The statements are also given for products, with the events
`∏ i < n, X i ≤ 1`.

## Main statements

* `TauCeti.Probability.Exchangeable.expGrowthInf_measure_forall_sum_nonpos_eq`,
  `TauCeti.Probability.Exchangeable.expGrowthSup_measure_forall_sum_nonpos_eq`,
  `TauCeti.Probability.Exchangeable.expGrowthInf_measure_forall_prod_le_one_eq`,
  `TauCeti.Probability.Exchangeable.expGrowthSup_measure_forall_prod_le_one_eq`: the two
  probabilities have the same lower and the same upper exponential growth.
* `TauCeti.Probability.Exchangeable.tendsto_log_measure_forall_sum_nonpos_div_iff`,
  `TauCeti.Probability.Exchangeable.tendsto_log_measure_forall_prod_le_one_div_iff`: one of the two
  probabilities has the exponential rate `a` if and only if the other has.
* `ProbabilityTheory.iIndepFun.tendsto_log_measure_forall_sum_nonpos_div`,
  `ProbabilityTheory.iIndepFun.tendsto_log_measure_forall_sum_real_nonpos_div`: for independent
  identically distributed variables with values in `(-∞, ∞]`, or in `ℝ`,
  `(1 / t) log P(∀ n ≤ t, ∑ i < n, X i ≤ 0)` tends to `log inf_{s ≥ 0} E[exp (-(s X))]`.
* `ProbabilityTheory.iIndepFun.tendsto_log_measure_forall_prod_le_one_div`: the statement for
  products of variables with values in `(0, ∞]`.

## References

* [Che52] H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the
  sum of observations*, Ann. Math. Statist. 23 (1952), 493–507.
-/

public section

open MeasureTheory ProbabilityTheory Filter ExpGrowth
open scoped ENNReal NNReal Topology

variable {Ω M : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace TauCeti.Probability.Exchangeable

variable [CommMonoid M] [LinearOrder M] [IsOrderedMonoid M] [TopologicalSpace M]
  [ClosedIicTopology M] [MeasurableSpace M] [OpensMeasurableSpace M] [MeasurableMul₂ M]
  {X : ℕ → Ω → M}

/-- For almost everywhere measurable exchangeable variables, the probability that all the partial
products up to time `t` are at most `1` has the same lower exponential growth as the probability
that the product at time `t` is at most `1`. -/
@[to_additive
/-- For almost everywhere measurable exchangeable variables, the probability that all the partial
sums up to time `t` are nonpositive has the same lower exponential growth as the probability that
the sum at time `t` is nonpositive. -/]
theorem expGrowthInf_measure_forall_prod_le_one_eq (h : Exchangeable P X)
    (hX : ∀ i, AEMeasurable (X i) P) :
    expGrowthInf (fun t ↦ P {ω | ∀ n ≤ t, ∏ i ∈ Finset.range n, X i ω ≤ 1}) =
      expGrowthInf fun t ↦ P {ω | ∏ i ∈ Finset.range t, X i ω ≤ 1} := by
  refine le_antisymm (expGrowthInf_monotone fun t ↦ measure_mono fun ω hω ↦ hω t le_rfl) ?_
  refine (expGrowthInf_eventually_monotone ?_).trans_eq (expGrowthInf_mul_of_tendsto_zero
    (u := fun t ↦ t) (by simpa using tendsto_log_natCast_pow_div 1))
  filter_upwards [eventually_ne_atTop 0] with t ht
  simpa using (h t).measure_prod_le_one_le_mul_measure_forall (fun i ↦ hX i) ht

/-- For almost everywhere measurable exchangeable variables, the probability that all the partial
products up to time `t` are at most `1` has the same upper exponential growth as the probability
that the product at time `t` is at most `1`. -/
@[to_additive
/-- For almost everywhere measurable exchangeable variables, the probability that all the partial
sums up to time `t` are nonpositive has the same upper exponential growth as the probability that
the sum at time `t` is nonpositive. -/]
theorem expGrowthSup_measure_forall_prod_le_one_eq (h : Exchangeable P X)
    (hX : ∀ i, AEMeasurable (X i) P) :
    expGrowthSup (fun t ↦ P {ω | ∀ n ≤ t, ∏ i ∈ Finset.range n, X i ω ≤ 1}) =
      expGrowthSup fun t ↦ P {ω | ∏ i ∈ Finset.range t, X i ω ≤ 1} := by
  refine le_antisymm (expGrowthSup_monotone fun t ↦ measure_mono fun ω hω ↦ hω t le_rfl) ?_
  refine (expGrowthSup_eventually_monotone ?_).trans_eq (expGrowthSup_mul_of_tendsto_zero
    (u := fun t ↦ t) (by simpa using tendsto_log_natCast_pow_div 1))
  filter_upwards [eventually_ne_atTop 0] with t ht
  simpa using (h t).measure_prod_le_one_le_mul_measure_forall (fun i ↦ hX i) ht

/-- For almost everywhere measurable exchangeable variables, the probability that all the partial
products up to time `t` are at most `1` has the exponential rate `a`, finite or infinite, if and
only if the probability that the product at time `t` is at most `1` has this rate. -/
@[to_additive tendsto_log_measure_forall_sum_nonpos_div_iff
/-- For almost everywhere measurable exchangeable variables, the probability that all the partial
sums up to time `t` are nonpositive has the exponential rate `a`, finite or infinite, if and only if
the probability that the sum at time `t` is nonpositive has this rate. -/]
theorem tendsto_log_measure_forall_prod_le_one_div_iff (h : Exchangeable P X)
    (hX : ∀ i, AEMeasurable (X i) P) {a : EReal} :
    Tendsto (fun t : ℕ ↦
      ENNReal.log (P {ω | ∀ n ≤ t, ∏ i ∈ Finset.range n, X i ω ≤ 1}) / t) atTop (𝓝 a) ↔
    Tendsto (fun t : ℕ ↦ ENNReal.log (P {ω | ∏ i ∈ Finset.range t, X i ω ≤ 1}) / t) atTop
      (𝓝 a) := by
  simp only [tendsto_log_div_iff_expGrowth, h.expGrowthInf_measure_forall_prod_le_one_eq hX,
    h.expGrowthSup_measure_forall_prod_le_one_eq hX]

end TauCeti.Probability.Exchangeable

namespace ProbabilityTheory

open TauCeti.Probability

/-- **Chernoff's theorem for all the partial sums** [Che52]. For independent identically distributed
variables `X i` with values in `(-∞, ∞]`, without a condition on the moments,
`(1 / t) log P(∀ n ≤ t, ∑ i < n, X i ≤ 0)` tends to the logarithm of `inf_{s ≥ 0} E[exp (-(s X))]`,
which is `-∞` when this infimum is `0`. The expectation is over the event `X ≠ ∞`: this is the
convention `exp (-(s ∞)) = 0` for every `s ≥ 0`, also at `s = 0`. -/
theorem iIndepFun.tendsto_log_measure_forall_sum_nonpos_div {X : ℕ → Ω → EReal}
    (hX : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hbot : ∀ᵐ ω ∂P, X 0 ω ≠ ⊥) :
    Tendsto (fun t : ℕ ↦
      ENNReal.log (P {ω | ∀ n ≤ t, ∑ i ∈ Finset.range n, X i ω ≤ 0}) / t) atTop
      (𝓝 (ENNReal.log (⨅ s : ℝ≥0,
        ∫⁻ ω in {ω | X 0 ω ≠ ⊤}, EReal.exp (-((s : ℝ) * X 0 ω)) ∂P))) :=
  ((Exchangeable.of_iIndepFun_identDistrib hX hident).tendsto_log_measure_forall_sum_nonpos_div_iff
    fun i ↦ (hident i).aemeasurable_fst).2 (hX.tendsto_log_measure_sum_nonpos_div hident hbot)

/-- **Chernoff's theorem for all the partial sums** [Che52] of independent identically distributed
real variables, without a condition on the moments: `(1 / t) log P(∀ n ≤ t, ∑ i < n, X i ≤ 0)` tends
to the logarithm of `inf_{s ≥ 0} E[exp (-(s X))]`, which is `-∞` when this infimum is `0`. -/
theorem iIndepFun.tendsto_log_measure_forall_sum_real_nonpos_div {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    Tendsto (fun t : ℕ ↦
      ENNReal.log (P {ω | ∀ n ≤ t, ∑ i ∈ Finset.range n, X i ω ≤ 0}) / t) atTop
      (𝓝 (ENNReal.log (⨅ s : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s * X 0 ω))) ∂P))) :=
  ((Exchangeable.of_iIndepFun_identDistrib hX hident).tendsto_log_measure_forall_sum_nonpos_div_iff
    fun i ↦ (hident i).aemeasurable_fst).2 (hX.tendsto_log_measure_sum_real_nonpos_div hident)

/-- **Chernoff's theorem for all the partial products.** For independent identically distributed
variables `Y i` with values in `(0, ∞]`, without a condition on the moments,
`(1 / t) log P(∀ n ≤ t, ∏ i < n, Y i ≤ 1)` tends to the logarithm of `inf_{s ≥ 0} E[Y ^ (-s)]`,
which is `-∞` when this infimum is `0`. The expectation is over the event `Y ≠ ∞`: this is the
convention `∞ ^ (-s) = 0` for every `s ≥ 0`, also at `s = 0`. -/
theorem iIndepFun.tendsto_log_measure_forall_prod_le_one_div {Y : ℕ → Ω → ℝ≥0∞}
    (hY : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h0 : ∀ᵐ ω ∂P, Y 0 ω ≠ 0) :
    Tendsto (fun t : ℕ ↦
      ENNReal.log (P {ω | ∀ n ≤ t, ∏ i ∈ Finset.range n, Y i ω ≤ 1}) / t) atTop
      (𝓝 (ENNReal.log (⨅ s : ℝ≥0, ∫⁻ ω in {ω | Y 0 ω ≠ ∞}, Y 0 ω ^ (-s : ℝ) ∂P))) :=
  ((Exchangeable.of_iIndepFun_identDistrib hY hident).tendsto_log_measure_forall_prod_le_one_div_iff
    fun i ↦ (hident i).aemeasurable_fst).2 (hY.tendsto_log_measure_prod_le_one_div hident h0)

end ProbabilityTheory
