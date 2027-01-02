/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import LMLExplore.Analysis.SpecificLimits.Basic
import LMLExplore.Analysis.SpecificLimits.Normed
import LMLExplore.Basic.ENNReal.Floor
import LMLExplore.Data.ENat.Basic
import LMLExplore.Probability.ConditionalProbability

/-!
# Lebesgue integral of a `WithTop ℕ`-valued function

A random time, such as a stopping time of a filtration indexed by `ℕ`, takes values in `WithTop ℕ`
with its Borel σ-algebra. The expectation of such an `f` is the sum of its tail probabilities:
`∫⁻ f ∂μ = ∑ n, μ {n < f}` (the discrete layer cake formula). Tau Ceti proves it for functions with
values in `ℕ∞` and measurable superlevel sets (`MeasureTheory.lintegral_enat_eq_tsum`); here it is
stated for a.e.-measurable `f` with values in `WithTop ℕ`. As a consequence, a random time that is
at most `T` on an event `E T` for every `T ≥ T₀` has expectation at most
`T₀ + ∑_{T ≥ T₀} μ (E T)ᶜ` under a probability measure. This is the form in which upper bounds on
the expected stopping time of sequential algorithms are proved: the events `E T` are good events of
the first `T` rounds on which the algorithm must have stopped. If the random time is only compared
with finitely many checkpoints `N 0, …, N J`, its expectation is at most `N 0`, plus each gap
`N (j + 1) - N j` times the probability that it is not known to be at most `N j`, plus the mean of
the time that is left after `N J`.

If the probability that a random time exceeds `s + k m` is multiplied by at most `q < 1` from each
`k` to the next, the terms of the tail sum after `s` decrease geometrically along the blocks of `m`
integers, and the expectation of `(f - s)⁺` is at most `m μ {s < f} / (1 - q)`. It follows that a
random time of expectation larger than `n / ε` is, at some time `k`, unlikely to stop soon: given
that it exceeds `k`, it is at most `k + n` with conditional probability at most `ε`. Moreover, the
expectation of `(f - k)⁺` is at least that of `f` minus `n / ε`.

In the other direction, a random time that is at most `t` with probability at most `t γ`, for every
`t`, has expectation at least `1 / (2 γ)` under a probability measure: it is unlikely to stop at
times much smaller than `1 / γ`. For instance, if for each `t ≠ 0` the law of the first `t`
observations under some member of a null hypothesis is at least `1 / t` times their law under the
alternative, then a sequential test of level `γ` stops by the time `t` with probability at most
`t γ` under the alternative.

The generating function `∫_{f < ∞} r ^ f ∂μ` of `f`, for `r < 1`, is the sum
`∑ t, (1 - r) r ^ t μ {f ≤ t}` (summation by parts). A random time with `μ {f ≤ t} ≤ t / γ` for
every `t`, such as an alarm time with false-alarm bounds at the scale `γ`, therefore has
`∫_{f < ∞} r ^ f ∂μ ≤ r / ((1 - r) γ)` [Ram26, proof of Proposition 4.7].

## Main statements

* `MeasureTheory.lintegral_toENNReal_eq_tsum_measure_lt`: `∫⁻ f ∂μ = ∑' n, μ {n < f}` for
  a.e.-measurable `f`.
* `MeasureTheory.lintegral_toENNReal_comp_fst`, `MeasureTheory.lintegral_toENNReal_comp_snd`: under
  a product measure whose other factor is a probability measure, the integral of a measurable `f`
  that reads only one of the two coordinates is its integral under the law of this coordinate.
* `MeasureTheory.natCast_mul_measure_univ_le_sum_measure_le_add`:
  `n * μ univ ≤ ∑ t < n, μ {f ≤ t} + ∫⁻ f ∂μ` for a.e.-measurable `f`.
* `MeasureTheory.sq_measure_univ_div_le_lintegral_toENNReal_add_tsum`: if
  `μ {f ≤ t} ≤ t * γ + e t` for every `t`, then `(μ univ) ^ 2 / (2 * γ) ≤ ∫⁻ f ∂μ + ∑' t, e t`, for
  a.e.-measurable `f`.
* `MeasureTheory.lintegral_toENNReal_le_add_tsum_measure_compl`: if `f ≤ T` on `E T` for every
  `T ≥ T₀`, then `∫⁻ f ∂μ ≤ T₀ + ∑' T, μ (E (T + T₀))ᶜ`.
* `MeasureTheory.lintegral_toENNReal_le_add_sum_mul_measure_compl_add`: if `f ≤ N j` on `E j` for
  every `j ≤ J` and `f ≤ N J + g` outside `E J`, then
  `∫⁻ f ∂μ ≤ N 0 + ∑ j < J, (N (j + 1) - N j) μ (E j)ᶜ + ∫⁻_{(E J)ᶜ} g ∂μ`.
* `MeasureTheory.lintegral_toENNReal_sub_le_mul_div`: if
  `μ {s + (k + 1) m < f} ≤ q μ {s + k m < f}` for every `k`, then
  `∫⁻ (f - s)⁺ ∂μ ≤ m μ {s < f} / (1 - q)`.
* `MeasureTheory.exists_cond_le_and_lintegral_toENNReal_le_add`: if `n / ε * μ univ < ∫⁻ f ∂μ`, then
  there is `k` with `μ[{f ≤ k + n} | {k < f}] ≤ ε` and
  `∫⁻ f ∂μ ≤ n / ε * μ univ + ∫⁻ (f - k)⁺ ∂μ`.
* `MeasureTheory.exists_measure_lt_ne_zero_and_cond_le`: if `n / ε * μ univ < ∫⁻ f ∂μ`, then
  there is `k` with `μ {k < f} ≠ 0` and `μ[{f ≤ k + n} | {k < f}] ≤ ε`.
* `MeasureTheory.measure_natCast_lt_le_lintegral_toENNReal_div`,
  `MeasureTheory.measure_univ_sub_lintegral_toENNReal_div_le`: Markov's inequality
  `μ {k < f} ≤ (∫⁻ f ∂μ) / (k + 1)`, and `μ univ - (∫⁻ f ∂μ) / (k + 1) ≤ μ {f ≤ k}`.
* `MeasureTheory.one_sub_div_le_measureReal_le`: Markov's inequality with real numbers: if the mean
  of `f` under a probability measure `μ` is at most `D`, then `μ {f ≤ k} ≥ 1 - D / (k + 1)`.
* `MeasureTheory.one_le_lintegral_toENNReal`: if `f ≥ 1` almost everywhere under a probability
  measure `μ`, then `1 ≤ ∫⁻ f ∂μ`.
* `MeasureTheory.lintegral_toENNReal_min_natCast`: if `f` is almost everywhere infinite, then
  `∫⁻ min f c ∂μ = c * μ univ`.
* `MeasureTheory.lintegral_toENNReal_eq_top_of_measure_ne_zero`: a function with values in
  `WithTop ℕ` that is infinite on a set of positive measure has infinite integral.
* `MeasureTheory.mul_measure_univ_le_lintegral_toENNReal`: a lower bound `c * μ {f ≠ ⊤}` on the
  integral of a function with values in `WithTop ℕ` gives the lower bound `c * μ univ`, and so does
  a lower bound `c * μ {f ≤ f, f < ⊤}`
  (`MeasureTheory.mul_measure_univ_le_lintegral_toENNReal_of_le_self`).
* `MeasureTheory.setLIntegral_pow_toNat_eq_tsum`:
  `∫_{f < ∞} r ^ f ∂μ = ∑ t, (1 - r) r ^ t μ {f ≤ t}` for `r < 1`.
* `MeasureTheory.setLIntegral_pow_toNat_le_div`: if `μ {f ≤ t} ≤ t / γ` for every `t`, then
  `∫_{f < ∞} r ^ f ∂μ ≤ r / ((1 - r) γ)` for `r < 1`, and
  `MeasureTheory.setLIntegral_ofReal_mul_pow_toNat_le_one`: `∫_{f < ∞} γ (1 - r) / r * r ^ f ∂μ ≤ 1`
  for `r ∈ (0, 1)`.

## Implementation notes

Mathlib's `IsStoppingTime` is stated for times with values in `WithTop ℕ`, on which the σ-algebra is
the Borel one. The type `ℕ∞` is `WithTop ℕ` by definition, but its instances are declared
separately, so statements about `ℕ∞` apply to the values of stopping times only by unfolding this
definition. The proofs of this file unfold it where they apply Tau Ceti's `lintegral_enat_eq_tsum`,
and where they apply Mathlib's `ENat.toENNReal_le`, `ENat.toENNReal_eq_top`,
`ENat.toENNReal_ne_top` and `ENat.natCast_add_one_le_iff` as terms, which unify with `WithTop ℕ` at
default transparency. Only `rw` and `simp`, which match up to reducible transparency, need the
versions for `WithTop ℕ` of `LMLExplore.Data.ENat.Basic`, such as `ENat.toENNReal_withTop_natCast`.

`MeasureTheory.setLIntegral_pow_toNat_eq_tsum`, `MeasureTheory.setLIntegral_pow_toNat_le_div` and
`MeasureTheory.setLIntegral_ofReal_mul_pow_toNat_le_one` are adapted from
`Ramdas2026Complete/ForLMLExplore/EValues/InformationBound/AlarmTime.lean` in
`RemyDegenne/Ramdas2026Complete` at commit `2f4e03df30bb`.
`MeasureTheory.natCast_mul_measure_univ_le_sum_measure_le_add` is adapted from a step of
`exists_test_of_isFixedHorizonARLValid` in `Ramdas2026Complete/Ram2026/Theorem4_6.lean` of the same
project at commit `8021b21f454e6fbeca5799b3fe91e6641be177b9`.
`MeasureTheory.lintegral_toENNReal_sub_le_mul_div` and
`MeasureTheory.exists_measure_lt_ne_zero_and_cond_le` are adapted from
`EValuesResearch/ForLMLExplore/MeasureTheory/Integral/Lebesgue/ENat.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There the first one assumes
`μ {t + m < f} ≤ q μ {t < f}` for every `t` and bounds `∫⁻ f ∂μ`, and the second one is stated for
`n ≠ 0`, `ε ≤ 1` and probability measures.
`MeasureTheory.exists_cond_le_and_lintegral_toENNReal_le_add` is adapted from steps of proofs of
`EValuesResearch/Results/DetectionDelay/AverageRunLengthLowerBound/RareFalseAlarms.lean` in the same
project at commit `d64e10e`, where the conditional probability is at most `2 n / b` for a mean of
`f` at least `b`.
`MeasureTheory.sq_measure_univ_div_le_lintegral_toENNReal_add_tsum` is adapted from
`inv_two_mul_le_lintegral_add` in `EValuesResearch/Results/DependentNulls/PeriodicNulls.lean` of the
same project at the same commit, stated there for probability measures.
`MeasureTheory.lintegral_toENNReal_min_natCast` is adapted from
`EValuesResearch/Results/DelayCertificates/FirstBlock.lean` in the same project at the same commit,
where it is stated for probability measures.
`MeasureTheory.lintegral_toENNReal_le_add_sum_mul_measure_compl_add` is adapted from a step of
`exists_minSampleSize_le_checkpoints` in `EValuesResearch/Results/SecondOrderRate/Bounds.lean` in
the same project at the same commit, where the checkpoints are ordered and the sets are events of
the numeraires.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : Ω → WithTop ℕ}

/-- **Tail-sum formula** (discrete layer cake formula): the integral of an a.e.-measurable
function with values in `WithTop ℕ` is the sum of the measures of the sets where it exceeds each
natural number. This extends Tau Ceti's `lintegral_enat_eq_tsum`, stated for `ℕ∞`-valued functions
with measurable superlevel sets, to a.e.-measurable functions with values in `WithTop ℕ`, such as
random times. -/
lemma lintegral_toENNReal_eq_tsum_measure_lt (hf : AEMeasurable f μ) :
    ∫⁻ ω, ENat.toENNReal (f ω) ∂μ = ∑' n : ℕ, μ {ω | (n : WithTop ℕ) < f ω} := by
  rw [lintegral_congr_ae (hf.ae_eq_mk.mono fun ω hω ↦ by rw [hω]),
    -- Tau Ceti's formula reads the values of `f` in `ℕ∞`, which is by definition `WithTop ℕ`
    lintegral_enat_eq_tsum μ fun n ↦
      hf.measurable_mk (.of_discrete (s := Set.Ioi (n : WithTop ℕ)))]
  exact tsum_congr fun n ↦ measure_congr (hf.ae_eq_mk.preimage (Set.Ioi (n : WithTop ℕ))).symm

/-- The integral of a measurable function of the first coordinate, with values in `WithTop ℕ`, under
the product of a measure `μ` and a probability measure is its integral under `μ`. -/
lemma lintegral_toENNReal_comp_fst {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    (ν : Measure Ω') [IsProbabilityMeasure ν] (hf : Measurable f) :
    ∫⁻ ω, ENat.toENNReal (f ω.1) ∂μ.prod ν = ∫⁻ ω, ENat.toENNReal (f ω) ∂μ :=
  measurePreserving_fst.lintegral_comp (f := fun ω ↦ ENat.toENNReal (f ω)) (by fun_prop)

/-- The integral of a measurable function of the second coordinate, with values in `WithTop ℕ`,
under the product of a probability measure and an s-finite measure `μ` is its integral under `μ`. -/
lemma lintegral_toENNReal_comp_snd {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} [SFinite μ]
    (ν : Measure Ω') [IsProbabilityMeasure ν] (hf : Measurable f) :
    ∫⁻ ω, ENat.toENNReal (f ω.2) ∂ν.prod μ = ∫⁻ ω, ENat.toENNReal (f ω) ∂μ :=
  measurePreserving_snd.lintegral_comp (f := fun ω ↦ ENat.toENNReal (f ω)) (by fun_prop)

/-- For an a.e.-measurable function `f` with values in `WithTop ℕ` and a natural number `n`,
`n * μ univ ≤ ∑ t < n, μ {f ≤ t} + ∫⁻ f ∂μ`. For a random time with a small expectation, the
probabilities of the events `{f ≤ t}`, `t < n`, therefore have a large sum. -/
lemma natCast_mul_measure_univ_le_sum_measure_le_add (hf : AEMeasurable f μ) (n : ℕ) :
    n * μ Set.univ ≤
      ∑ t ∈ Finset.range n, μ {ω | f ω ≤ t} + ∫⁻ ω, ENat.toENNReal (f ω) ∂μ := by
  have h (t : ℕ) : μ Set.univ ≤ μ {ω | f ω ≤ t} + μ {ω | (t : WithTop ℕ) < f ω} :=
    (measure_mono fun ω _ ↦ le_or_gt (f ω) t).trans (measure_union_le _ _)
  calc n * μ Set.univ
  _ = ∑ t ∈ Finset.range n, μ Set.univ := by simp
  _ ≤ ∑ t ∈ Finset.range n, (μ {ω | f ω ≤ t} + μ {ω | (t : WithTop ℕ) < f ω}) :=
    Finset.sum_le_sum fun t _ ↦ h t
  _ ≤ ∑ t ∈ Finset.range n, μ {ω | f ω ≤ t} + ∫⁻ ω, ENat.toENNReal (f ω) ∂μ := by
    rw [Finset.sum_add_distrib, lintegral_toENNReal_eq_tsum_measure_lt hf]
    gcongr
    exact sum_le_tsum _

/-- **A lower bound on the expectation of a random time.** Let `f` be a.e.-measurable with values in
`WithTop ℕ`. If `μ {f ≤ t} ≤ t * γ + e t` for every natural number `t`, then
`(μ univ) ^ 2 / (2 * γ) ≤ ∫⁻ f ∂μ + ∑' t, e t`. For a probability measure and `e = 0`, a random time
that is at most `t` with probability at most `t * γ` has expectation at least `1 / (2 * γ)`. -/
lemma sq_measure_univ_div_le_lintegral_toENNReal_add_tsum (hf : AEMeasurable f μ) {γ : ℝ≥0∞}
    {e : ℕ → ℝ≥0∞} (h : ∀ t : ℕ, μ {ω | f ω ≤ t} ≤ t * γ + e t) :
    μ Set.univ ^ 2 / (2 * γ) ≤ ∫⁻ ω, ENat.toENNReal (f ω) ∂μ + ∑' t, e t := by
  refine ENNReal.sq_div_two_mul_le_of_forall_natCast_mul_le fun n ↦ ?_
  have hsum : ∑ t ∈ Finset.range n, (t : ℝ≥0∞) = n.choose 2 := by
    rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]
  calc n * μ Set.univ
  _ ≤ ∑ t ∈ Finset.range n, μ {ω | f ω ≤ t} + ∫⁻ ω, ENat.toENNReal (f ω) ∂μ :=
    natCast_mul_measure_univ_le_sum_measure_le_add hf n
  _ ≤ ∑ t ∈ Finset.range n, (t * γ + e t) + ∫⁻ ω, ENat.toENNReal (f ω) ∂μ := by
    gcongr with t
    exact h t
  _ = n.choose 2 * γ + (∫⁻ ω, ENat.toENNReal (f ω) ∂μ + ∑ t ∈ Finset.range n, e t) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
    ring
  _ ≤ n.choose 2 * γ + (∫⁻ ω, ENat.toENNReal (f ω) ∂μ + ∑' t, e t) := by
    gcongr
    exact sum_le_tsum _

/-- If a function with values in `WithTop ℕ` is at most `T` on a set `E T` for every `T ≥ T₀`, then
its integral under a probability measure is at most `T₀ + ∑_{T ≥ T₀} μ (E T)ᶜ`. For a random time,
`E T` is an event on which it is at most `T`. -/
lemma lintegral_toENNReal_le_add_tsum_measure_compl [IsZeroOrProbabilityMeasure μ]
    (hf : AEMeasurable f μ) {E : ℕ → Set Ω} {T₀ : ℕ} (hE : ∀ T ≥ T₀, ∀ ω ∈ E T, f ω ≤ T) :
    ∫⁻ ω, ENat.toENNReal (f ω) ∂μ ≤ T₀ + ∑' T, μ (E (T + T₀))ᶜ := by
  rw [lintegral_toENNReal_eq_tsum_measure_lt hf,
    ← Summable.sum_add_tsum_nat_add' (k := T₀) CompleteLattice.summable]
  gcongr with T
  · -- The first `T₀` tail probabilities are at most `1`.
    calc ∑ n ∈ Finset.range T₀, μ {ω | (n : WithTop ℕ) < f ω}
    _ ≤ ∑ n ∈ Finset.range T₀, 1 := Finset.sum_le_sum fun _ _ ↦ prob_le_one
    _ = T₀ := by simp
  · -- From `T₀` on, `f` exceeds `T` only outside `E T`.
    exact fun ω hω hωE ↦ (hE (T + T₀) (Nat.le_add_left _ _) ω hωE).not_gt hω

/-- **A random time that is checked finitely many times.** Let `f` have values in `WithTop ℕ`, and
let `N 0, …, N J` be natural numbers and `E 0, …, E J` sets. If `f ≤ N j` on `E j` for every
`j ≤ J`, and `f ≤ N J + g` outside `E J`, then the integral of `f` under a probability measure is at
most `N 0 + ∑ j < J, (N (j + 1) - N j) * μ (E j)ᶜ + ∫⁻ g ∂μ`, where the last integral is over
`(E J)ᶜ`. For a random time, `E j` is an event on which it is at most the checkpoint `N j`, and `g`
bounds the time that is left after the last checkpoint. The function, the sets and `g` need not be
measurable, nor the checkpoints be ordered. -/
lemma lintegral_toENNReal_le_add_sum_mul_measure_compl_add [IsZeroOrProbabilityMeasure μ]
    {E : ℕ → Set Ω} {N : ℕ → ℕ} {J : ℕ} (hE : ∀ j ≤ J, ∀ ω ∈ E j, f ω ≤ N j) {g : Ω → ℝ≥0∞}
    (hg : ∀ ω ∉ E J, ENat.toENNReal (f ω) ≤ N J + g ω) :
    ∫⁻ ω, ENat.toENNReal (f ω) ∂μ ≤ N 0 +
      ∑ j ∈ Finset.range J, ((N (j + 1) - N j : ℕ) : ℝ≥0∞) * μ (E j)ᶜ +
        ∫⁻ ω in (E J)ᶜ, g ω ∂μ := by
  have hE' (j : ℕ) (hj : j ≤ J) (ω : Ω) (hω : ω ∈ E j) : ENat.toENNReal (f ω) ≤ N j := by
    rw [← ENat.toENNReal_withTop_natCast]
    exact ENat.toENNReal_le.2 (hE j hj ω hω)
  induction J generalizing g with
  | zero =>
    calc ∫⁻ ω, ENat.toENNReal (f ω) ∂μ
    _ ≤ ∫⁻ ω, (N 0 + (E 0)ᶜ.indicator g ω) ∂μ := lintegral_mono fun ω ↦ by
      by_cases hω : ω ∈ E 0
      · simpa [hω] using hE' 0 le_rfl ω hω
      · simpa [hω] using hg ω hω
    _ ≤ N 0 + ∑ j ∈ Finset.range 0, ((N (j + 1) - N j : ℕ) : ℝ≥0∞) * μ (E j)ᶜ +
        ∫⁻ ω in (E 0)ᶜ, g ω ∂μ := by
      rw [lintegral_add_left measurable_const, lintegral_const, Finset.sum_range_zero, add_zero]
      exact add_le_add (mul_le_of_le_one_right' prob_le_one) (lintegral_indicator_le _ _)
  | succ J ih =>
    -- after the time `N J`, wait until the time `N (J + 1)`, and then for the time `g`
    refine (ih (g := fun ω ↦ (N (J + 1) - N J : ℕ) + (E (J + 1))ᶜ.indicator g ω)
      (fun j hj ↦ hE j (by omega)) (fun ω _ ↦ ?_) fun j hj ↦ hE' j (by omega)).trans ?_
    · have hN : (N (J + 1) : ℝ≥0∞) ≤ N J + (N (J + 1) - N J : ℕ) := by
        exact_mod_cast (by omega : N (J + 1) ≤ N J + (N (J + 1) - N J))
      rw [← add_assoc]
      by_cases hω : ω ∈ E (J + 1)
      · exact (hE' _ le_rfl ω hω).trans (le_add_right hN)
      · rw [Set.indicator_of_mem (Set.mem_compl hω)]
        exact (hg ω hω).trans (by gcongr)
    · rw [lintegral_add_left measurable_const, setLIntegral_const, Finset.sum_range_succ,
        ← add_assoc, ← add_assoc]
      exact add_le_add le_rfl
        ((setLIntegral_le_lintegral _ _).trans (lintegral_indicator_le _ _))

/-- **Mean residual time of a random time with a geometric tail along blocks.** Let `f` be
a.e.-measurable with values in `WithTop ℕ` and `m ≠ 0`. If
`μ {s + (k + 1) * m < f} ≤ q * μ {s + k * m < f}` for every `k`, in particular if
`μ {t + m < f} ≤ q * μ {t < f}` for every `t ≥ s`, then the integral of `(f - s)⁺` is at most
`m * μ {s < f} / (1 - q)`. The bound is useful for `q < 1`: it is infinite for `q ≥ 1`, unless
`μ {s < f} = 0`. -/
lemma lintegral_toENNReal_sub_le_mul_div (hf : AEMeasurable f μ) {m : ℕ} (hm : m ≠ 0) {q : ℝ≥0∞}
    {s : ℕ} (hq : ∀ k : ℕ, μ {ω | ((s + (k + 1) * m : ℕ) : WithTop ℕ) < f ω} ≤
      q * μ {ω | ((s + k * m : ℕ) : WithTop ℕ) < f ω}) :
    ∫⁻ ω, (ENat.toENNReal (f ω) - s) ∂μ ≤ m * μ {ω | (s : WithTop ℕ) < f ω} / (1 - q) := by
  have hanti : Antitone fun i : ℕ ↦ μ {ω | ((s + i : ℕ) : WithTop ℕ) < f ω} := fun i j hij ↦
    measure_mono (Set.ofPred_subset_ofPred.2 fun ω ↦
      (Nat.cast_le.2 (Nat.add_le_add_left hij s)).trans_lt)
  have h := lintegral_toENNReal_eq_tsum_measure_lt (f := fun ω ↦ f ω - (s : WithTop ℕ))
    ((Measurable.of_discrete (f := fun t : WithTop ℕ ↦ t - (s : WithTop ℕ))).comp_aemeasurable hf)
  simp only [ENat.toENNReal_withTop_sub, ENat.toENNReal_withTop_natCast, lt_tsub_iff_left,
    ← Nat.cast_add] at h
  rw [h]
  exact hanti.tsum_le_mul_div_one_sub hm hq

/-- If the measures of the sets `{i * n < f}` decrease geometrically, with ratio `1 - ε`, the
integral of `f` is at most `n / ε * μ univ`. -/
private lemma lintegral_toENNReal_le_div_mul (hf : AEMeasurable f μ) {n : ℕ} (hn : n ≠ 0)
    {ε : ℝ≥0∞} (hε : ε ≤ 1) (h : ∀ i : ℕ, μ {ω | (((i + 1) * n : ℕ) : WithTop ℕ) < f ω} ≤
      (1 - ε) * μ {ω | ((i * n : ℕ) : WithTop ℕ) < f ω}) :
    ∫⁻ ω, ENat.toENNReal (f ω) ∂μ ≤ n / ε * μ Set.univ := by
  have h1 := lintegral_toENNReal_sub_le_mul_div hf hn (s := 0) (by simpa only [zero_add] using h)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hε, ENNReal.mul_div_right_comm] at h1
  simp only [Nat.cast_zero, tsub_zero] at h1
  grw [h1, measure_mono (Set.subset_univ _)]

/-- If, given `{k < f}`, the event `{f ≤ k + n}` has conditional probability at least `ε`, then
`μ {k + n < f} ≤ (1 - ε) * μ {k < f}`. -/
private lemma measure_add_lt_le_of_le_cond (hf : AEMeasurable f μ) {k n : ℕ} {ε : ℝ≥0∞}
    (h : ε ≤ μ[{ω | f ω ≤ (k + n : ℕ)} | {ω | (k : WithTop ℕ) < f ω}]) :
    μ {ω | ((k + n : ℕ) : WithTop ℕ) < f ω} ≤ (1 - ε) * μ {ω | (k : WithTop ℕ) < f ω} := by
  have hle : NullMeasurableSet {ω | f ω ≤ (k + n : ℕ)} μ :=
    hf.nullMeasurableSet_preimage (.of_discrete (s := Set.Iic ((k + n : ℕ) : WithTop ℕ)))
  refine (measure_mono fun ω hω ↦ ?_).trans (ProbabilityTheory.measure_sdiff_le_of_le_cond hle h)
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hω ⊢
  exact ⟨(Nat.cast_le.2 (Nat.le_add_right k n)).trans_lt hω, hω⟩

/-- **A random time of large expectation is, at some time, unlikely to stop soon.** Let `f` be
a.e.-measurable with values in `WithTop ℕ`. If its integral is larger than `n / ε * μ univ`, that is
`n / ε` for a probability measure, then there is a natural number `k` such that the conditional
probability of `{f ≤ k + n}` given `{k < f}` is at most `ε`, and such that
`∫⁻ f ∂μ ≤ n / ε * μ univ + ∫⁻ (f - k)⁺ ∂μ`. So the integral of the time `(f - k)⁺` that is left
after `k` is at least the difference between the integral of `f` and `n / ε * μ univ`. -/
lemma exists_cond_le_and_lintegral_toENNReal_le_add (hf : AEMeasurable f μ) {n : ℕ} {ε : ℝ≥0∞}
    (h : n / ε * μ Set.univ < ∫⁻ ω, ENat.toENNReal (f ω) ∂μ) :
    ∃ k : ℕ, μ[{ω | f ω ≤ (k + n : ℕ)} | {ω | (k : WithTop ℕ) < f ω}] ≤ ε ∧
      ∫⁻ ω, ENat.toENNReal (f ω) ∂μ ≤
        n / ε * μ Set.univ + ∫⁻ ω, (ENat.toENNReal (f ω) - k) ∂μ := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · -- given `{0 < f}`, the event `{f ≤ 0}` has probability `0`
    have hlt : NullMeasurableSet {ω | ((0 : ℕ) : WithTop ℕ) < f ω} μ :=
      hf.nullMeasurableSet_preimage (.of_discrete (s := Set.Ioi ((0 : ℕ) : WithTop ℕ)))
    have hnull : μ[{ω | f ω ≤ (0 + 0 : ℕ)} | {ω | ((0 : ℕ) : WithTop ℕ) < f ω}] = 0 := by
      simpa [ae_iff] using ProbabilityTheory.ae_cond_mem₀ hlt
    exact ⟨0, hnull.trans_le zero_le, by simp⟩
  -- Step 1: some multiple of `n` has the first property, otherwise `∫⁻ f ∂μ ≤ n / ε * μ univ`
  set p : ℕ → ℝ≥0∞ := fun i ↦
    μ[{ω | f ω ≤ (i * n + n : ℕ)} | {ω | ((i * n : ℕ) : WithTop ℕ) < f ω}]
  have hstep (i : ℕ) (hi : ε < p i) : μ {ω | (((i + 1) * n : ℕ) : WithTop ℕ) < f ω} ≤
      (1 - ε) * μ {ω | ((i * n : ℕ) : WithTop ℕ) < f ω} := by
    simpa only [add_one_mul] using measure_add_lt_le_of_le_cond hf hi.le
  have hex : ∃ i, p i ≤ ε := by
    by_contra! hcon
    exact h.not_ge (lintegral_toENNReal_le_div_mul hf hn ((hcon 0).trans_le prob_le_one).le
      fun i ↦ hstep i (hcon i))
  -- Step 2: for the first such multiple `k = j n`, `∫⁻ min f k ∂μ ≤ n / ε * μ univ`
  refine ⟨Nat.find hex * n, Nat.find_spec hex, ?_⟩
  have hj (i : ℕ) (hi : i < Nat.find hex) : ε < p i := not_le.1 (Nat.find_min hex hi)
  set j := Nat.find hex
  have hm : AEMeasurable (fun ω ↦ (min (f ω) (j * n : ℕ) : WithTop ℕ)) μ :=
    hf.min aemeasurable_const
  have hm' : AEMeasurable (fun ω ↦ ENat.toENNReal (min (f ω) (j * n : ℕ) : WithTop ℕ)) μ :=
    Measurable.of_discrete.comp_aemeasurable hm
  have hmin : ∫⁻ ω, ENat.toENNReal (min (f ω) (j * n : ℕ) : WithTop ℕ) ∂μ ≤ n / ε * μ Set.univ := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · simp [h0]
    refine lintegral_toENNReal_le_div_mul hm hn ((hj 0 h0).trans_le prob_le_one).le fun i ↦ ?_
    simp only [lt_min_iff, Nat.cast_lt, Nat.mul_lt_mul_right (Nat.pos_of_ne_zero hn)]
    rcases lt_or_ge (i + 1) j with hij | hij
    · simpa only [hij, i.lt_succ_self.trans hij, and_true] using hstep i (hj i (by omega))
    · simp [hij.not_gt]
  grw [← hmin, ← lintegral_add_left' hm']
  refine lintegral_mono fun ω ↦ ?_
  rcases le_total (f ω) (j * n : ℕ) with hω | hω
  · simp only [min_eq_left hω]
    exact le_self_add
  · simp only [min_eq_right hω, ENat.toENNReal_withTop_natCast]
    exact le_add_tsub

/-- **A random time of large expectation is, at some time, unlikely to stop soon.** Let `f` be
a.e.-measurable with values in `WithTop ℕ`. If its integral is larger than `n / ε * μ univ`, that is
`n / ε` for a probability measure, then there is a natural number `k` such that `{k < f}` has a
positive measure and the conditional probability of `{f ≤ k + n}` given `{k < f}` is at most `ε`. -/
lemma exists_measure_lt_ne_zero_and_cond_le (hf : AEMeasurable f μ) {n : ℕ} {ε : ℝ≥0∞}
    (h : n / ε * μ Set.univ < ∫⁻ ω, ENat.toENNReal (f ω) ∂μ) :
    ∃ k : ℕ, μ {ω | (k : WithTop ℕ) < f ω} ≠ 0 ∧
      μ[{ω | f ω ≤ (k + n : ℕ)} | {ω | (k : WithTop ℕ) < f ω}] ≤ ε := by
  obtain ⟨k, hk, hle⟩ := exists_cond_le_and_lintegral_toENNReal_le_add hf h
  refine ⟨k, fun h0 ↦ h.not_ge (hle.trans_eq ?_), hk⟩
  -- otherwise `f ≤ k` almost everywhere, and the integral of `(f - k)⁺` is `0`
  have h1 : ∫⁻ ω, (ENat.toENNReal (f ω) - k) ∂μ = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    rw [Pi.zero_apply, tsub_eq_zero_iff_le, ← ENat.toENNReal_withTop_natCast]
    exact ENat.toENNReal_le.2 (not_lt.1 hω)
  rw [h1, add_zero]

/-- **Markov's inequality for a function with values in `WithTop ℕ`**: for an a.e.-measurable `f`
and a natural number `k`, `μ {k < f} ≤ (∫⁻ f ∂μ) / (k + 1)`. -/
lemma measure_natCast_lt_le_lintegral_toENNReal_div (hf : AEMeasurable f μ) (k : ℕ) :
    μ {ω | (k : WithTop ℕ) < f ω} ≤ (∫⁻ ω, ENat.toENNReal (f ω) ∂μ) / (k + 1) := by
  refine (measure_mono fun ω hω ↦ ?_).trans
    (meas_ge_le_lintegral_div (f := fun ω ↦ ENat.toENNReal (f ω))
      (Measurable.of_discrete.comp_aemeasurable hf) (ε := k + 1) (by positivity) (by simp))
  calc (k : ℝ≥0∞) + 1 = ENat.toENNReal (k + 1 : WithTop ℕ) := by simp
  _ ≤ ENat.toENNReal (f ω) := ENat.toENNReal_le.2 (ENat.natCast_add_one_le_iff.2 hω)

/-- **Markov's inequality for a function with values in `WithTop ℕ`**, for the complementary set:
for an a.e.-measurable `f` and a natural number `k`,
`μ univ - (∫⁻ f ∂μ) / (k + 1) ≤ μ {f ≤ k}`. -/
lemma measure_univ_sub_lintegral_toENNReal_div_le (hf : AEMeasurable f μ) (k : ℕ) :
    μ Set.univ - (∫⁻ ω, ENat.toENNReal (f ω) ∂μ) / (k + 1) ≤ μ {ω | f ω ≤ k} := by
  have h : μ Set.univ ≤ μ {ω | f ω ≤ k} + μ {ω | (k : WithTop ℕ) < f ω} :=
    (measure_mono fun ω _ ↦ le_or_gt (f ω) k).trans (measure_union_le _ _)
  exact tsub_le_iff_right.2 (h.trans (by
    gcongr
    exact measure_natCast_lt_le_lintegral_toENNReal_div hf k))

/-- Markov's inequality for a function `f` with values in `WithTop ℕ` whose mean under a probability
measure `μ` is at most the real number `D`: the probability of `{f ≤ k}` is at least
`1 - D / (k + 1)`. -/
lemma one_sub_div_le_measureReal_le [IsProbabilityMeasure μ] (hf : AEMeasurable f μ) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : ∫⁻ ω, ENat.toENNReal (f ω) ∂μ ≤ ENNReal.ofReal D) (k : ℕ) :
    1 - D / (k + 1) ≤ μ.real {ω | f ω ≤ k} := by
  have h : 1 - ENNReal.ofReal (D / (k + 1)) ≤ μ {ω | f ω ≤ k} := by
    refine le_trans ?_ (measure_univ_sub_lintegral_toENNReal_div_le hf k)
    rw [measure_univ, ENNReal.ofReal_div_of_pos (by positivity)]
    gcongr
    simp [ENNReal.ofReal_add]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

/-- A function with values in `WithTop ℕ` that is almost everywhere at least `1`, such as a random
time that is almost surely not `0`, has integral at least `1` under a probability measure. -/
lemma one_le_lintegral_toENNReal [IsProbabilityMeasure μ] (hf : ∀ᵐ ω ∂μ, 1 ≤ f ω) :
    1 ≤ ∫⁻ ω, ENat.toENNReal (f ω) ∂μ := by
  simpa using lintegral_mono_ae (hf.mono fun _ h ↦ ENat.toENNReal_mono h)

/-- The integral of the minimum of a natural number `c` and of an almost everywhere infinite
function with values in `WithTop ℕ`, such as a random time that is almost surely infinite, is `c`
times the total mass. -/
lemma lintegral_toENNReal_min_natCast (hf : μ {ω | f ω < ⊤} = 0) (c : ℕ) :
    ∫⁻ ω, ENat.toENNReal (min (f ω) c : WithTop ℕ) ∂μ = c * μ Set.univ := by
  rw [← lintegral_const]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hf] with ω hω
  rw [not_lt_top_iff.1 hω, min_eq_right le_top, ENat.toENNReal_withTop_natCast]

/-- An a.e.-measurable function with values in `WithTop ℕ` that is infinite on a set of positive
measure, such as a random time that is infinite with positive probability, has infinite
integral. -/
lemma lintegral_toENNReal_eq_top_of_measure_ne_zero (hf : AEMeasurable f μ)
    (h : μ {ω | f ω = ⊤} ≠ 0) : ∫⁻ ω, ENat.toENNReal (f ω) ∂μ = ∞ :=
  lintegral_eq_top_of_measure_eq_top_ne_zero ((measurable_of_countable _).comp_aemeasurable hf)
    (ne_of_eq_of_ne (congrArg μ (Set.ext fun _ ↦ ENat.toENNReal_eq_top)) h)

/-- If `c` times the measure of the set where an a.e.-measurable function with values in `WithTop ℕ`
is finite is at most its integral, then `c` times the total mass is at most its integral. -/
lemma mul_measure_univ_le_lintegral_toENNReal {c : ℝ≥0∞} (hf : AEMeasurable f μ)
    (h : c * μ {ω | f ω ≠ ⊤} ≤ ∫⁻ ω, ENat.toENNReal (f ω) ∂μ) :
    c * μ Set.univ ≤ ∫⁻ ω, ENat.toENNReal (f ω) ∂μ := by
  by_cases htop : μ {ω | f ω = ⊤} = 0
  · -- `f` is finite almost everywhere, so the set where it is finite has full measure
    have hfull : μ {ω | f ω ≠ ⊤} = μ Set.univ :=
      measure_congr (ae_eq_univ.2 (by simpa [Set.compl_ofPred] using htop))
    rwa [← hfull]
  · -- `f` is infinite on a set of positive measure, so its integral is infinite
    rw [lintegral_toENNReal_eq_top_of_measure_ne_zero hf htop]
    exact le_top

/-- If `c` times the measure of the event `{f ≤ f, f < ⊤}` is at most the integral of an
a.e.-measurable function `f` with values in `WithTop ℕ`, then `c` times the total mass is at most
its integral. This is the form of a bound `c * μ {f ≤ σ, f < ⊤} ≤ ∫⁻ σ` on a random time `f` at the
horizon `σ = f`. -/
lemma mul_measure_univ_le_lintegral_toENNReal_of_le_self {c : ℝ≥0∞} (hf : AEMeasurable f μ)
    (h : c * μ {ω | f ω ≤ f ω ∧ f ω < ⊤} ≤ ∫⁻ ω, ENat.toENNReal (f ω) ∂μ) :
    c * μ Set.univ ≤ ∫⁻ ω, ENat.toENNReal (f ω) ∂μ :=
  mul_measure_univ_le_lintegral_toENNReal hf (by simpa [lt_top_iff_ne_top] using h)

/-- An a.e.-measurable function with values in `WithTop ℕ` with finite integral, such as a random
time with finite mean, is almost everywhere finite. -/
lemma ae_ne_top_of_lintegral_toENNReal_ne_top (hf : AEMeasurable f μ)
    (h : ∫⁻ ω, ENat.toENNReal (f ω) ∂μ ≠ ∞) : ∀ᵐ ω ∂μ, f ω ≠ ⊤ := by
  filter_upwards [ae_lt_top' ((measurable_of_countable _).comp_aemeasurable hf) h] with ω hω
  exact ENat.toENNReal_ne_top.1 hω.ne

/-- **Summation by parts** for the generating function of a function `f` with values in `WithTop ℕ`:
for `r < 1`, `∫_{f < ∞} r ^ f ∂μ = ∑ t, (1 - r) r ^ t μ {f ≤ t}`. -/
lemma setLIntegral_pow_toNat_eq_tsum (hf : AEMeasurable f μ) {r : ℝ≥0∞} (hr : r < 1) :
    ∫⁻ ω in {ω | f ω ≠ ⊤}, r ^ ENat.toNat (f ω) ∂μ =
      ∑' t : ℕ, (1 - r) * r ^ t * μ {ω | f ω ≤ t} := by
  have hs : NullMeasurableSet {ω | f ω ≠ ⊤} μ :=
    hf.nullMeasurableSet_preimage (.of_discrete (s := {t : WithTop ℕ | t ≠ ⊤}))
  have hle (t : ℕ) : NullMeasurableSet {ω | f ω ≤ t} μ :=
    hf.nullMeasurableSet_preimage (.of_discrete (s := Set.Iic (t : WithTop ℕ)))
  -- `r ^ s = ∑_{t ≥ s} (1 - r) r ^ t` for every finite value `s` of `f`
  have hpt (ω : Ω) : {ω | f ω ≠ ⊤}.indicator (fun ω ↦ r ^ ENat.toNat (f ω)) ω =
      ∑' t : ℕ, {ω | f ω ≤ t}.indicator (fun _ ↦ (1 - r) * r ^ t) ω := by
    rcases eq_or_ne (f ω) ⊤ with h | h
    · simp [h]
    · obtain ⟨s, h⟩ := WithTop.exists_eq_natCast_of_ne_top h
      rw [Set.indicator_of_mem (by simp [h]), h, ENat.toNat_withTop_natCast,
        ← ENNReal.tsum_indicator_Ici_one_sub_mul_pow hr s]
      congr 1 with t
      by_cases hst : s ≤ t <;> simp [h, hst]
  rw [← lintegral_indicator₀ hs]
  simp_rw [hpt]
  rw [lintegral_tsum fun t ↦ aemeasurable_const.indicator₀ (hle t)]
  exact tsum_congr fun t ↦ lintegral_indicator_const₀ (hle t) _

/-- **The generating function of an alarm time** [Ram26, proof of Proposition 4.7]: if
`μ {f ≤ t} ≤ t / γ` for every `t`, then `∫_{f < ∞} r ^ f ∂μ ≤ r / ((1 - r) γ)` for `r < 1`. -/
lemma setLIntegral_pow_toNat_le_div (hf : AEMeasurable f μ) {r : ℝ≥0∞} (hr : r < 1) {γ : ℝ≥0∞}
    (hfγ : ∀ t : ℕ, μ {ω | f ω ≤ t} ≤ t / γ) :
    ∫⁻ ω in {ω | f ω ≠ ⊤}, r ^ ENat.toNat (f ω) ∂μ ≤ r / ((1 - r) * γ) := by
  have h0 : 1 - r ≠ 0 := (tsub_pos_of_lt hr).ne'
  have htop : 1 - r ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  rw [setLIntegral_pow_toNat_eq_tsum hf hr]
  calc ∑' t : ℕ, (1 - r) * r ^ t * μ {ω | f ω ≤ t}
  _ ≤ ∑' t : ℕ, (1 - r) * r ^ t * (t / γ) := tsum_le_tsum fun t ↦ by gcongr; exact hfγ t
  _ = (1 - r) * γ⁻¹ * ∑' t : ℕ, (t : ℝ≥0∞) * r ^ t := by
    rw [← ENNReal.tsum_mul_left]
    congr 1 with t
    rw [div_eq_mul_inv]
    ring
  _ = r / ((1 - r) * γ) := by
    rw [ENNReal.tsum_coe_mul_geometric, div_eq_mul_inv, div_eq_mul_inv, ENNReal.inv_pow,
      ENNReal.mul_inv (.inl h0) (.inl htop)]
    calc (1 - r) * γ⁻¹ * (r * ((1 - r)⁻¹ ^ 2))
    _ = ((1 - r) * (1 - r)⁻¹) * (r * ((1 - r)⁻¹ * γ⁻¹)) := by ring
    _ = r * ((1 - r)⁻¹ * γ⁻¹) := by rw [ENNReal.mul_inv_cancel h0 htop, one_mul]

/-- **The bet on an alarm time** [Ram26, proof of Proposition 4.7]: if `μ {f ≤ t} ≤ t / γ` for every
`t`, where `γ > 0`, then `∫_{f < ∞} γ (1 - r) / r * r ^ f ∂μ ≤ 1` for every `r ∈ (0, 1)`. For a
stopping time `f` with these false-alarm bounds under a null, `γ (1 - r) / r * r ^ f` is thus an
e-variable at the time `f`. -/
lemma setLIntegral_ofReal_mul_pow_toNat_le_one (hf : AEMeasurable f μ) {γ r : ℝ} (hγ : 0 < γ)
    (hr0 : 0 < r) (hr1 : r < 1) (hfγ : ∀ t : ℕ, μ {ω | f ω ≤ t} ≤ t / ENNReal.ofReal γ) :
    ∫⁻ ω in {ω | f ω ≠ ⊤}, ENNReal.ofReal (γ * ((1 - r) / r)) *
      ENNReal.ofReal r ^ ENat.toNat (f ω) ∂μ ≤ 1 := by
  have hc : 0 < γ * ((1 - r) / r) := mul_pos hγ (div_pos (by linarith) hr0)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (setLIntegral_pow_toNat_le_div hf (ENNReal.ofReal_lt_one.2 hr1) hfγ)
    _).trans_eq ?_
  -- the real identity `γ ((1 - r) / r) * (r / ((1 - r) γ)) = 1`, transferred by `toReal`
  rw [← ENNReal.toReal_eq_one_iff]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal, hc.le, hr0.le,
    hγ.le, ENNReal.toReal_sub_of_le, ENNReal.ofReal_le_one, hr1.le, ne_eq, ENNReal.one_ne_top,
    not_false_eq_true, ENNReal.toReal_one]
  have : 1 - r ≠ 0 := by linarith
  field_simp

end MeasureTheory
