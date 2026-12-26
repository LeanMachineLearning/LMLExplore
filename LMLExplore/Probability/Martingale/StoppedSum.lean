/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.Process.Stopping
import LMLExplore.MeasureTheory.Function.L2Space.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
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

* `MeasureTheory.IsStoppingTime.lintegral_sum_range_condLExp`: for functions `g t ≥ 0`, almost
  everywhere measurable, `E[∑ t < τ, E[g t | ℱ t]] = E[∑ t < τ, g t]`.
* `MeasureTheory.IsStoppingTime.memLp_two_indicator_natCast_lt`: the increments `𝟙{t < τ} ζ t` are
  square integrable.
* `MeasureTheory.IsStoppingTime.memLp_two_sum_range_of_condExp_eq_zero`: the stopped sum of the
  increments is square integrable.
* `MeasureTheory.IsStoppingTime.integral_sum_range_eq_zero_of_condExp_eq_zero`: it has mean zero.
* `MeasureTheory.IsStoppingTime.lintegral_enorm_sq_sum_range_of_condExp_eq_zero`: its second
  moment is the expected sum of the conditional second moments of the increments before `τ`.

## Implementation notes

The increments are centered in the form `P[𝟙{t < τ} ζ t | ℱ t] = 0`, so that nothing is asked of
the increments after `τ`, which need not be integrable. The stopped sum is the sum of the series of
the `𝟙{t < τ} ζ t`, which are pairwise orthogonal in `L²`
(`LMLExplore.pairwise_integral_inner_eq_zero_of_condExp_eq_zero`).

The conditional second moments are the conditional expectations `condLExp` of `‖ζ t‖ₑ ^ 2`, so that
no square integrability needs to be assumed. If they are at most a constant `C` and `E[τ] < ∞`,
their expected sum before `τ` is finite, by `MeasureTheory.lintegral_sum_range_toNat_le_mul`.

The statements generalize a bound on the second moment of the noise of a bandit run up to a bounded
stopping time, adapted from
`EValuesResearch/ForLMLExplore/SequentialLearning/BanditCentralLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* A. Wald, *On cumulative sums of random variables*, Ann. Math. Statist. 15 (1944).
-/

public section

open Finset LMLExplore
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {τ : Ω → WithTop ℕ}

/-- **Sums of conditional expectations up to a stopping time.** Let `τ` be an almost surely finite
stopping time of `ℱ`, under a finite measure `P`, and let `g t`, with values in `[0, ∞]`, be almost
everywhere measurable. Then `E[∑ t < τ, E[g t | ℱ t]] = E[∑ t < τ, g t]`. -/
theorem IsStoppingTime.lintegral_sum_range_condLExp [IsFiniteMeasure P] (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {g : ℕ → Ω → ℝ≥0∞} (hg : ∀ t, AEMeasurable (g t) P) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[g t | ℱ t] ω ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), g t ω ∂P := by
  have hτm : AEMeasurable τ P := hτ.measurable'.aemeasurable
  rw [lintegral_sum_range_toNat_eq_tsum hτm hτ_top fun t ↦ (hg t).restrict,
    lintegral_sum_range_toNat_eq_tsum hτm hτ_top fun t ↦
      ((measurable_condLExp _ _ _).mono (ℱ.le t) le_rfl).aemeasurable]
  exact tsum_congr fun t ↦ setLIntegral_condLExp (ℱ.le t) P (g t) (hτ.measurableSet_natCast_lt t)

section Increments

variable {E : Type*} [NormedAddCommGroup E] {ζ : ℕ → Ω → E}

/-- The stopped increment `𝟙{t < τ} ζ t` is almost everywhere strongly measurable for
`ℱ (t + 1)`. -/
private lemma IsStoppingTime.aestronglyMeasurable_indicator_natCast_lt (hτ : IsStoppingTime ℱ τ)
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) (t : ℕ) :
    AEStronglyMeasurable[ℱ (t + 1)] ({ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t)) P :=
  ⟨_, (hζ t).stronglyMeasurable_mk.indicator (ℱ.mono t.le_succ _ (hτ.measurableSet_natCast_lt t)),
    (hζ t).ae_eq_mk.indicator⟩

/-- The sum of the second moments of the stopped increments is the expected sum of the conditional
second moments of the increments before `τ`. -/
private lemma IsStoppingTime.tsum_lintegral_enorm_sq_indicator_natCast_lt [IsFiniteMeasure P]
    (hτ : IsStoppingTime ℱ τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P) :
    ∑' t : ℕ, ∫⁻ ω, ‖{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P := by
  have hg (t : ℕ) : AEMeasurable (fun ω ↦ ‖ζ t ω‖ₑ ^ 2) P :=
    ((hζ t).mono (ℱ.le _)).eNorm.pow_const 2
  rw [hτ.lintegral_sum_range_condLExp hτ_top hg,
    lintegral_sum_range_toNat_eq_tsum hτ.measurable'.aemeasurable hτ_top fun t ↦ (hg t).restrict]
  refine tsum_congr fun t ↦ ?_
  rw [← lintegral_indicator (ℱ.le t _ (hτ.measurableSet_natCast_lt t))]
  refine lintegral_congr fun ω ↦ ?_
  by_cases ht : (t : WithTop ℕ) < τ ω <;> simp [Set.indicator, ht]

/-- **The increments before a stopping time are square integrable.** Under a finite measure, let `τ`
be an almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a normed group, be
almost everywhere strongly measurable for `ℱ (t + 1)`, with
`E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then `𝟙{t < τ} ζ t` is square integrable for every `t`. -/
lemma IsStoppingTime.memLp_two_indicator_natCast_lt [IsFiniteMeasure P] (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞)
    (t : ℕ) : MemLp ({ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t)) 2 P := by
  rw [← hτ.tsum_lintegral_enorm_sq_indicator_natCast_lt hτ_top hζ] at hfin
  exact ((hτ.aestronglyMeasurable_indicator_natCast_lt hζ t).mono
    (ℱ.le _)).memLp_two_iff_lintegral_enorm_sq_lt_top.2 ((le_tsum _ t).trans_lt hfin.lt_top)

variable [InnerProductSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure P]

/-- The stopped increments `𝟙{t < τ} ζ t` form an almost everywhere convergent orthogonal series:
they are pairwise orthogonal in `L²`, the sum of their second moments is finite, and almost
everywhere they add up to `∑ t < τ, ζ t`. -/
private lemma IsStoppingTime.orthogonal_series_indicator_natCast_lt (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hζ_mean : ∀ t : ℕ, P[{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) | ℱ t] =ᵐ[P] 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞) :
    (Pairwise fun i j : ℕ ↦ ∫ ω, ⟪{ω | (i : WithTop ℕ) < τ ω}.indicator (ζ i) ω,
        {ω | (j : WithTop ℕ) < τ ω}.indicator (ζ j) ω⟫ ∂P = 0) ∧
      ∑' t : ℕ, ∫⁻ ω, ‖{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) ω‖ₑ ^ 2 ∂P ≠ ∞ ∧
      ∀ᵐ ω ∂P, HasSum (fun t : ℕ ↦ {ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) ω)
        (∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω) :=
  ⟨pairwise_integral_inner_eq_zero_of_condExp_eq_zero
      (hτ.aestronglyMeasurable_indicator_natCast_lt hζ)
      (hτ.memLp_two_indicator_natCast_lt hτ_top hζ hfin) hζ_mean,
    (hτ.tsum_lintegral_enorm_sq_indicator_natCast_lt hτ_top hζ).trans_ne hfin,
    -- at a fixed `ω`, the indicators in `ω` and in `t` are both `if t < τ ω then ζ t ω else 0`
    hτ_top.mono fun ω hω ↦ hasSum_indicator_natCast_lt hω fun t ↦ ζ t ω⟩

/-- **Sums of martingale increments up to a stopping time are square integrable.** Under a finite
measure, let `τ` be an almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a
real Hilbert space, be almost everywhere strongly measurable for `ℱ (t + 1)`, with
`E[𝟙{t < τ} ζ t | ℱ t] = 0` and `E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then `∑ t < τ, ζ t` is square
integrable. -/
theorem IsStoppingTime.memLp_two_sum_range_of_condExp_eq_zero (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hζ_mean : ∀ t : ℕ, P[{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) | ℱ t] =ᵐ[P] 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞) :
    MemLp (fun ω ↦ ∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω) 2 P := by
  obtain ⟨horth, hsq, hsum⟩ :=
    hτ.orthogonal_series_indicator_natCast_lt hτ_top hζ hζ_mean hfin
  exact (exists_hasSum_toLp_of_pairwise_integral_inner_eq_zero
    (hτ.memLp_two_indicator_natCast_lt hτ_top hζ hfin) horth hsq hsum).1

/-- **Sums of martingale increments up to a stopping time have mean zero.** Under a finite measure,
let `τ` be an almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a real
Hilbert space, be almost everywhere strongly measurable for `ℱ (t + 1)`, with
`E[𝟙{t < τ} ζ t | ℱ t] = 0` and `E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then
`E[∑ t < τ, ζ t] = 0`. -/
theorem IsStoppingTime.integral_sum_range_eq_zero_of_condExp_eq_zero (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hζ_mean : ∀ t : ℕ, P[{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) | ℱ t] =ᵐ[P] 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞) :
    ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω ∂P = 0 := by
  obtain ⟨horth, hsq, hsum⟩ :=
    hτ.orthogonal_series_indicator_natCast_lt hτ_top hζ hζ_mean hfin
  have h := hasSum_integral_of_pairwise_integral_inner_eq_zero
    (hτ.memLp_two_indicator_natCast_lt hτ_top hζ hfin) horth hsq hsum
  -- each stopped increment has mean zero
  refine h.unique (hasSum_zero.congr_fun fun t ↦ ?_)
  rw [← integral_condExp (ℱ.le t)]
  exact integral_eq_zero_of_ae (hζ_mean t)

/-- **Wald's second identity for martingale increments.** Under a finite measure, let `τ` be an
almost surely finite stopping time of `ℱ`, and let `ζ t`, with values in a real Hilbert space, be
almost everywhere strongly measurable for `ℱ (t + 1)`, with `E[𝟙{t < τ} ζ t | ℱ t] = 0` and
`E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]] < ∞`. Then
`E[‖∑ t < τ, ζ t‖ ^ 2] = E[∑ t < τ, E[‖ζ t‖ ^ 2 | ℱ t]]`. -/
theorem IsStoppingTime.lintegral_enorm_sq_sum_range_of_condExp_eq_zero (hτ : IsStoppingTime ℱ τ)
    (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (hζ : ∀ t, AEStronglyMeasurable[ℱ (t + 1)] (ζ t) P)
    (hζ_mean : ∀ t : ℕ, P[{ω | (t : WithTop ℕ) < τ ω}.indicator (ζ t) | ℱ t] =ᵐ[P] 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P ≠ ∞) :
    ∫⁻ ω, ‖∑ t ∈ range (ENat.toNat (τ ω)), ζ t ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), P⁻[fun ω ↦ ‖ζ t ω‖ₑ ^ 2 | ℱ t] ω ∂P := by
  obtain ⟨horth, hsq, hsum⟩ :=
    hτ.orthogonal_series_indicator_natCast_lt hτ_top hζ hζ_mean hfin
  rw [← hτ.tsum_lintegral_enorm_sq_indicator_natCast_lt hτ_top hζ]
  exact lintegral_enorm_sq_eq_tsum_of_pairwise_integral_inner_eq_zero
    (hτ.memLp_two_indicator_natCast_lt hτ_top hζ hfin) horth hsq hsum

end Increments

end MeasureTheory
