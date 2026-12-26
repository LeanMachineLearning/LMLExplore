/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Stopping
import LMLExplore.MeasureTheory.Function.L2Space
import LMLExplore.Probability.Martingale.L2Convergence
import LMLExplore.Probability.Process.Stopping
import LMLExplore.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Sums of martingale increments up to a stopping time: mean and second moment

Let `ζ t`, with values in a real Hilbert space, be the increments of a martingale for a filtration
`ℱ` under a finite measure: `ζ t` is almost everywhere strongly measurable for `ℱ (t + 1)`, and
centered given `ℱ t`. Let `τ` be an almost surely finite stopping time of `ℱ` such that the sum
`∑ t < τ, E[‖ζ t‖² | ℱ t]` of the conditional second moments has a finite expectation. Then the
stopped sum `∑ t < τ, ζ t` is square integrable, it has mean zero, and

`E[‖∑ t < τ, ζ t‖²] = E[∑ t < τ, E[‖ζ t‖² | ℱ t]] = E[∑ t < τ, ‖ζ t‖²]`.

This is *Wald's second identity*, for martingale increments in place of independent variables. The
stopping time need not be bounded.

## Main statements

* `LMLExplore.lintegral_sum_range_stoppingTime_condLExp`: for functions `g t ≥ 0`, almost everywhere
  measurable, `E[∑ t < τ, E[g t | ℱ t]] = E[∑ t < τ, g t]`.
* `LMLExplore.lintegral_sum_range_toNat_le_mul`: if `g t ≤ C` for every `t`, then
  `E[∑ t < τ, g t] ≤ C E[τ]`. For conditional second moments at most `C` and `E[τ] < ∞`, the
  expected sum of the conditional second moments is finite.
* `LMLExplore.memLp_two_indicator_natCast_lt`: the increments `𝟙{t < τ} ζ t` are square integrable.
* `LMLExplore.memLp_two_sum_range_stoppingTime_of_condExp_eq_zero`: the stopped sum of the
  increments is square integrable.
* `LMLExplore.integral_sum_range_stoppingTime_eq_zero_of_condExp_eq_zero`: it has mean zero.
* `LMLExplore.lintegral_enorm_sq_sum_range_stoppingTime_of_condExp_eq_zero`: its second moment is
  the expected sum of the conditional second moments of the increments before `τ`.

## Implementation notes

The increments are centered in the form `P[𝟙{t < τ} ζ t | ℱ t] = 0`, so that nothing is asked of
the increments after `τ`, which need not be integrable. The stopped sum is the sum of the series of
the `𝟙{t < τ} ζ t`, which are pairwise orthogonal in `L²`
(`LMLExplore.pairwise_integral_inner_eq_zero_of_condExp_eq_zero`).

The conditional second moments are the conditional expectations `condLExp` of `‖ζ t‖ₑ ^ 2`, so that
no square integrability needs to be assumed.

The statements generalize a bound on the second moment of the noise of a bandit run up to a bounded
stopping time, adapted from
`EValuesResearch/ForLMLExplore/SequentialLearning/BanditCentralLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* A. Wald, *On cumulative sums of random variables*, Ann. Math. Statist. 15 (1944).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace LMLExplore

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {τ : Ω → WithTop ℕ}

/-- The expected sum over the rounds before an almost surely finite stopping time is the sum over
all rounds of the expectations on the events `{t < τ}`. -/
private lemma lintegral_sum_range_stoppingTime_eq_tsum (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ t, AEMeasurable (g t) P) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂P =
      ∑' t : ℕ, ∫⁻ ω in {ω | (t : WithTop ℕ) < τ ω}, g t ω ∂P := by
  have hS (t : ℕ) : MeasurableSet {ω | (t : WithTop ℕ) < τ ω} :=
    ℱ.le t _ (hτ.measurableSet_natCast_lt t)
  simp_rw [← lintegral_indicator (hS _)]
  rw [← lintegral_tsum fun t ↦ (hg t).indicator (hS t)]
  exact lintegral_congr_ae (hτ_top.mono fun ω hω ↦
    (tsum_indicator_natCast_lt_eq_sum_range hω fun t ↦ g t ω).symm)

/-- **Sums of conditional expectations up to a stopping time.** Let `τ` be an almost surely finite
stopping time of `ℱ`, under a finite measure `P`, and let `g t`, with values in `[0, ∞]`, be almost
everywhere measurable. Then `E[∑ t < τ, E[g t | ℱ t]] = E[∑ t < τ, g t]`. -/
theorem lintegral_sum_range_stoppingTime_condLExp [IsFiniteMeasure P] (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ t, AEMeasurable (g t) P) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[g t | ℱ t] ω ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂P := by
  rw [lintegral_sum_range_stoppingTime_eq_tsum hτ hτ_top hg,
    lintegral_sum_range_stoppingTime_eq_tsum hτ hτ_top fun t ↦
      ((measurable_condLExp _ _ _).mono (ℱ.le t) le_rfl).aemeasurable]
  exact tsum_congr fun t ↦ setLIntegral_condLExp (ℱ.le t) P (g t) (hτ.measurableSet_natCast_lt t)

/-- **Bounded functions, stopping time of finite mean.** If almost surely `g t ≤ C` for every `t`,
the expected sum of the `g t` over the rounds `t < τ` is at most `C E[τ]`, for any random time `τ`,
measurable or not. -/
lemma lintegral_sum_range_toNat_le_mul {g : ℕ → Ω → ℝ≥0∞} {C : ℝ≥0}
    (hg : ∀ᵐ ω ∂P, ∀ t, g t ω ≤ C) (τ : Ω → WithTop ℕ) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂P ≤ C * ∫⁻ ω, ENat.toENNReal (τ ω) ∂P := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae (hg.mono fun ω hω ↦ ?_)
  calc ∑ t ∈ range (ENat.toNat (τ ω)), g t ω
      ≤ (ENat.toNat (τ ω) : ℝ≥0∞) * C := by
        simpa using sum_le_card_nsmul (range (ENat.toNat (τ ω))) _ _ fun t _ ↦ hω t
    _ ≤ C * ENat.toENNReal (τ ω) := by
        rw [mul_comm]
        gcongr
        exact_mod_cast ENat.toENNReal_mono (ENat.natCast_toNat_le_self (τ ω))

section Increments

variable {E : Type*} [NormedAddCommGroup E] {ζ : ℕ → Ω → E}

/-- The stopped increment `𝟙{t < τ} ζ t` is almost everywhere strongly measurable for
`ℱ (t + 1)`. -/
private lemma aestronglyMeasurable_indicator_natCast_lt (hτ : IsStoppingTime ℱ τ)
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) (t : ℕ) :
    AEStronglyMeasurable[ℱ (t + 1)] ({ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t)) P :=
  ⟨_, (hζ t).stronglyMeasurable_mk.indicator (ℱ.mono t.le_succ _ (hτ.measurableSet_natCast_lt t)),
    (hζ t).ae_eq_mk.indicator⟩

/-- Where `τ` is finite, the stopped increments have the sum `∑ t < τ, ζ t`. -/
private lemma hasSum_indicator_natCast_lt {ω : Ω} (hω : τ ω ≠ ⊤) :
    HasSum (fun t : ℕ ↦ {ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) ω)
      (∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω) := by
  rw [← tsum_indicator_natCast_lt_eq_sum_range hω]
  obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast_of_ne_top hω
  refine (summable_of_ne_finset_zero (s := range n) fun t ht ↦ ?_).hasSum
  simp_all [Set.indicator]

/-- The sum of the second moments of the stopped increments is the expected sum of the conditional
second moments of the increments before `τ`. -/
private lemma tsum_lintegral_enorm_sq_indicator_natCast_lt [IsFiniteMeasure P]
    (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) :
    ∑' t : ℕ, ∫⁻ ω, ‖{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P := by
  have hg (t : ℕ) : AEMeasurable (fun ω ↦ ‖ζ t ω‖ₑ ^ 2) P :=
    ((hζ t).mono (ℱ.le _)).eNorm.pow_const 2
  rw [lintegral_sum_range_stoppingTime_condLExp hτ hτ_top hg,
    lintegral_sum_range_stoppingTime_eq_tsum hτ hτ_top hg]
  refine tsum_congr fun t ↦ ?_
  rw [← lintegral_indicator (ℱ.le t _ (hτ.measurableSet_natCast_lt t))]
  refine lintegral_congr fun ω ↦ ?_
  by_cases ht : (t : WithTop ℕ) < τ ω <;> simp [Set.indicator, ht]

/-- **The increments before a stopping time are square integrable.** Under a finite measure, let `τ`
be an almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a normed group, be
almost everywhere strongly measurable for `ℱ (t + 1)`, with
`E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then `𝟙{t < τ} ζ t` is square integrable for every `t`. -/
lemma memLp_two_indicator_natCast_lt [IsFiniteMeasure P] (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞)
    (t : ℕ) : MemLp ({ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t)) 2 P := by
  rw [← tsum_lintegral_enorm_sq_indicator_natCast_lt hτ hτ_top hζ] at hfin
  exact ((aestronglyMeasurable_indicator_natCast_lt hτ hζ t).mono
    (ℱ.le _)).memLp_two_iff_lintegral_enorm_sq_lt_top.2 ((le_tsum _ t).trans_lt hfin.lt_top)

variable [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]

/-- **Sums of martingale increments up to a stopping time are square integrable.** Under a finite
measure, let `τ` be an almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a
real Hilbert space, be almost everywhere strongly measurable for `ℱ (t + 1)`, with
`E[𝟙{t < τ} ζ t | ℱ t] = 0` and `E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then `∑ t < τ, ζ t` is square
integrable. -/
theorem memLp_two_sum_range_stoppingTime_of_condExp_eq_zero (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hζ_mean : ∀ t : ℕ, P[{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) | ℱ t] =ᵐ[P] 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞) :
    MemLp (fun ω ↦ ∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω) 2 P := by
  have hL2 := memLp_two_indicator_natCast_lt hτ hτ_top hζ hfin
  exact (exists_hasSum_toLp_of_pairwise_integral_inner_eq_zero hL2
    (pairwise_integral_inner_eq_zero_of_condExp_eq_zero
      (aestronglyMeasurable_indicator_natCast_lt hτ hζ) hL2 hζ_mean)
    ((tsum_lintegral_enorm_sq_indicator_natCast_lt hτ hτ_top hζ).trans_ne hfin)
    (hτ_top.mono fun _ ↦ hasSum_indicator_natCast_lt)).1

/-- **Sums of martingale increments up to a stopping time have mean zero.** Under a finite measure,
let `τ` be an almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a real
Hilbert space, be almost everywhere strongly measurable for `ℱ (t + 1)`, with
`E[𝟙{t < τ} ζ t | ℱ t] = 0` and `E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then
`E[∑ t < τ, ζ t] = 0`. -/
theorem integral_sum_range_stoppingTime_eq_zero_of_condExp_eq_zero (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hζ_mean : ∀ t : ℕ, P[{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) | ℱ t] =ᵐ[P] 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞) :
    ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω ∂P = 0 := by
  have hL2 := memLp_two_indicator_natCast_lt hτ hτ_top hζ hfin
  have h := hasSum_integral_of_pairwise_integral_inner_eq_zero hL2
    (pairwise_integral_inner_eq_zero_of_condExp_eq_zero
      (aestronglyMeasurable_indicator_natCast_lt hτ hζ) hL2 hζ_mean)
    ((tsum_lintegral_enorm_sq_indicator_natCast_lt hτ hτ_top hζ).trans_ne hfin)
    (hτ_top.mono fun _ ↦ hasSum_indicator_natCast_lt)
  -- each stopped increment has mean zero
  refine h.unique (hasSum_zero.congr_fun fun t ↦ ?_)
  rw [← integral_condExp (ℱ.le t)]
  exact integral_eq_zero_of_ae (hζ_mean t)

/-- **Wald's second identity for martingale increments.** Under a finite measure, let `τ` be an
almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a real Hilbert space, be
almost everywhere strongly measurable for `ℱ (t + 1)`, with `E[𝟙{t < τ} ζ t | ℱ t] = 0` and
`E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then
`E[‖∑ t < τ, ζ t‖ ^ 2] = E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]]`. -/
theorem lintegral_enorm_sq_sum_range_stoppingTime_of_condExp_eq_zero (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hζ_mean : ∀ t : ℕ, P[{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) | ℱ t] =ᵐ[P] 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞) :
    ∫⁻ ω, ‖∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P := by
  have hL2 := memLp_two_indicator_natCast_lt hτ hτ_top hζ hfin
  have hsum := tsum_lintegral_enorm_sq_indicator_natCast_lt hτ hτ_top hζ
  rw [← hsum]
  exact lintegral_enorm_sq_eq_tsum_of_pairwise_integral_inner_eq_zero hL2
    (pairwise_integral_inner_eq_zero_of_condExp_eq_zero
      (aestronglyMeasurable_indicator_natCast_lt hτ hζ) hL2 hζ_mean)
    (hsum.trans_ne hfin) (hτ_top.mono fun _ ↦ hasSum_indicator_natCast_lt)

end Increments

end LMLExplore
