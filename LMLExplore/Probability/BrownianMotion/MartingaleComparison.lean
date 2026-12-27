/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.BrownianMotion.SmoothExitProbability
public import Mathlib.Probability.Martingale.Basic
import LMLExplore.Probability.Martingale.Ville.Basic
import TauCeti.Probability.Martingale.CountableStopping

/-!
# Exit probabilities of a martingale with small increments, compared with Brownian motion

Let `M` be a real martingale for a filtration `ℱ` indexed by `ℕ`, under a probability measure `P`,
started at `m`. Assume that its increments are at most `c` in absolute value and that the partial
sums of its conditional variances `P[(M (k + 1) - M k) ^ 2 | ℱ k]` are at most `t`, almost surely.
We prove that the probability that `M` ever leaves a set is at most the probability that a Brownian
motion started at `m` leaves a slightly smaller set before the time `t`, up to an error of order
`c`. When the conditional variances have sum `t`, it is at least the probability that the Brownian
motion leaves a slightly larger set, up to an error of the same order. For the interval `[-b, b]`,
the probability that `|M|` exceeds `b` is therefore the probability that `|B|` exceeds `b` before
the time `t`, for a Brownian motion `B`, up to an error that tends to `0` with `c`, uniformly over
the martingales, the filtrations and the probability spaces.

A martingale leaves `K` when it is outside `K` at some time, so `|M|` exceeds `b` when `b < |M n|`
for some `n`: the inequality is strict.

## Main statements

* `MeasureTheory.Martingale.measureReal_exists_notMem_le_exitProb_add`: for sets `K` and `K'` such
  that `K` contains the points at a distance less than `2 ρ.rOut` of `K'`, where `ρ` is a smooth
  weight, `P(∃ n, M n ∉ K) ≤ exitProb K' (Iic t) m + C c t`, where the constant `C` depends on `ρ`
  only.
* `MeasureTheory.Martingale.measureReal_exists_le_notMem_le_exitProb_add`: the same bound for the
  times `n ≤ N`, for `0 ≤ c`, with assumptions on the first `N` increments only.
* `MeasureTheory.Martingale.exitProb_le_measureReal_exists_notMem_add`: if the conditional variances
  have sum `t` and `K'` contains the points at a distance less than `3 ρ.rOut` of `K`,
  `exitProb K' (Iic t) m ≤ P(∃ n, M n ∉ K) + (C c + 3 c² / ρ.rOut⁴) t`, with the same constant `C`.
* `MeasureTheory.Martingale.exitProb_le_measureReal_exists_le_notMem_add`: the lower bound for the
  times `k ≤ n`, with partial sums of the conditional variances at most `t`, and an additional error
  proportional to the mean of the square of the time that remains after `n` steps.
* `ProbabilityTheory.eventually_measureReal_exists_lt_abs_le_exitProb_add`,
  `ProbabilityTheory.eventually_exitProb_le_measureReal_exists_lt_abs_add`: the two bounds for the
  interval `[-b, b]` and `m = 0`, with an error `η > 0` for all `c` close to `0`.

## Implementation notes

The conditional variances are the time of the Brownian motion: at the time `n` of the martingale,
the time that remains is `t` minus the sum of the first `n` conditional variances. The smoothed exit
probability in the remaining time, at the position of the martingale, changes in conditional mean by
at most `C c V` at a step of conditional variance `V`
(`ProbabilityTheory.BrownianReal.abs_condExp_smoothExitProb_add_sub_le`). With the correction
`C c` times the remaining time, it is a nonnegative supermartingale, which is at least `1` when the
martingale is outside `K`. Ville's inequality gives the bound for all times at once, with no
condition on the number of steps. The finite horizon is the case of the stopped martingale.

For the lower bound, let `L` be a closed set between `K` and `K'`. On the event that the martingale
stays in `K` until the time `n`, its position is far from the complement of `L`, so the Brownian
motion started there leaves `L` within a time `s` with probability at most `3 s² / ρ.rOut⁴`, by
Doob's maximal inequality for the fourth moment. This controls the time that a step takes from the
remaining time, whose cost is `3 c² V / ρ.rOut⁴`, and the smoothed exit probability in the time that
remains after `n` steps. When the conditional variances have sum `t`, the second term tends to `0`.

The bounds for `[-b, b]` with an error `η` use the continuity in `b` of the exit probability, which
holds for `t ≠ 0`. For `t = 0`, the martingale is almost surely constant.
-/

public section

open Filter Finset MeasureTheory Metric ProbabilityTheory ProbabilityTheory.BrownianReal
open Set (Icc Iic)
open scoped NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ρ : ContDiffBump (0 : ℝ)}
  {K K' : Set ℝ} {c : ℝ}

namespace MeasureTheory.Martingale

variable {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → ℝ} {t : ℝ≥0} {m : ℝ}

/-! ### The remaining time -/

/-- The conditional variance of the increment of `M` after the time `n`. -/
private noncomputable def stepVar (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (n : ℕ)
    (ω : Ω) : ℝ≥0 :=
  (P[fun ω' ↦ (M (n + 1) ω' - M n ω') ^ 2 | ℱ n] ω).toNNReal

/-- The time that remains before `t` after the first `n` conditional variances. -/
private noncomputable def remTime (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (t : ℝ≥0)
    (n : ℕ) (ω : Ω) : ℝ≥0 :=
  t - ∑ k ∈ range n, stepVar M ℱ P k ω

private lemma measurable_stepVar (n : ℕ) : Measurable[ℱ n] (stepVar M ℱ P n) :=
  stronglyMeasurable_condExp.measurable.real_toNNReal

/-- The conditional variances are predictable, hence so is the remaining time. -/
private lemma measurable_remTime_succ (n : ℕ) : Measurable[ℱ n] (remTime M ℱ P t (n + 1)) :=
  measurable_const.sub (Finset.measurable_fun_sum _ fun k hk ↦
    (measurable_stepVar k).mono (ℱ.mono (Nat.lt_succ_iff.1 (mem_range.1 hk))) le_rfl)

private lemma measurable_remTime (n : ℕ) : Measurable[ℱ n] (remTime M ℱ P t n) :=
  measurable_const.sub (Finset.measurable_fun_sum _ fun k hk ↦
    (measurable_stepVar k).mono (ℱ.mono (mem_range.1 hk).le) le_rfl)

private lemma remTime_le (n : ℕ) (ω : Ω) : remTime M ℱ P t n ω ≤ t := tsub_le_self

private lemma remTime_zero (ω : Ω) : remTime M ℱ P t 0 ω = t := by
  simp [remTime]

private lemma ae_coe_stepVar :
    ∀ᵐ ω ∂P, ∀ n, (stepVar M ℱ P n ω : ℝ) = P[fun ω' ↦ (M (n + 1) ω' - M n ω') ^ 2 | ℱ n] ω :=
  ae_all_iff.2 fun _ ↦ (condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)).mono fun _ ↦
    Real.coe_toNNReal _

private lemma ae_coe_remTime (hV : ∀ᵐ ω ∂P, ∀ n,
      ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t) :
    ∀ᵐ ω ∂P, ∀ n, (remTime M ℱ P t n ω : ℝ) =
      t - ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω := by
  filter_upwards [hV, ae_coe_stepVar (M := M) (ℱ := ℱ)] with ω hω hv n
  simp only [← hv, ← NNReal.coe_sum] at hω ⊢
  exact NNReal.coe_sub (NNReal.coe_le_coe.1 (hω n))

/-- The second moment of the remaining time, in terms of the conditional variances. -/
private lemma integral_remTime_sq (hV : ∀ᵐ ω ∂P, ∀ n,
      ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t) (n : ℕ) :
    ∫ ω, (remTime M ℱ P t n ω : ℝ) ^ 2 ∂P =
      ∫ ω, (t - ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω) ^ 2 ∂P :=
  integral_congr_ae ((ae_coe_remTime hV).mono fun ω hω ↦ by simp only [hω n])

/-- A step of the martingale uses its conditional variance of the remaining time. -/
private lemma ae_remTime_eq (hV : ∀ᵐ ω ∂P, ∀ n,
      ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t) :
    ∀ᵐ ω ∂P, ∀ n, remTime M ℱ P t n ω = stepVar M ℱ P n ω + remTime M ℱ P t (n + 1) ω := by
  filter_upwards [ae_coe_remTime hV, ae_coe_stepVar (M := M) (ℱ := ℱ)] with ω h1 h2 n
  rw [← NNReal.coe_inj, NNReal.coe_add, h1, h1, h2, sum_range_succ]
  ring

private lemma norm_remTime_sq_le (n : ℕ) (ω : Ω) :
    ‖(remTime M ℱ P t n ω : ℝ) ^ 2‖ ≤ (t : ℝ) ^ 2 := by
  rw [norm_pow, NNReal.norm_eq]
  gcongr
  exact remTime_le n ω

private lemma integrable_remTime_sq [IsFiniteMeasure P] (n : ℕ) :
    Integrable (fun ω ↦ (remTime M ℱ P t n ω : ℝ) ^ 2) P :=
  .of_bound (((measurable_remTime n).mono (ℱ.le n) le_rfl).coe_nnreal_real.pow_const
    2).aestronglyMeasurable (t ^ 2) (.of_forall fun ω ↦ norm_remTime_sq_le n ω)

/-- The conditional variance of an increment at most `c` in absolute value is at most `c ^ 2`. -/
private lemma ae_stepVar_le [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂P, ∀ n, (stepVar M ℱ P n ω : ℝ) ≤ c ^ 2 := by
  refine ae_all_iff.2 fun n ↦ ?_
  have h : ∀ᵐ ω ∂P, (M (n + 1) ω - M n ω) ^ 2 ≤ c ^ 2 :=
    (hc n).mono fun ω hω ↦ sq_le_sq.2 (hω.trans (le_abs_self c))
  have h' := condExp_mono (m := ℱ n) (.of_bound (((hM.integrable (n + 1)).sub
    (hM.integrable n)).aestronglyMeasurable.pow 2) (c ^ 2) (h.mono fun ω hω ↦ by simpa using hω))
    (integrable_const (c ^ 2)) h
  rw [condExp_const (ℱ.le n)] at h'
  filter_upwards [h', ae_coe_stepVar (M := M) (ℱ := ℱ)] with ω h1 h2
  exact (h2 n).trans_le h1

private lemma integrable_stepVar [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c) (n : ℕ) :
    Integrable (fun ω ↦ (stepVar M ℱ P n ω : ℝ)) P :=
  .of_bound ((measurable_stepVar n).mono (ℱ.le n) le_rfl).coe_nnreal_real.aestronglyMeasurable
    (c ^ 2) ((ae_stepVar_le hM hc).mono fun ω hω ↦ by simpa using hω n)

/-- The smoothed exit probability at the position of the martingale at the time `n`, in the
remaining time. -/
private noncomputable def remExitProb (ρ : ContDiffBump (0 : ℝ)) (K : Set ℝ) (M : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  smoothExitProb ρ K (Iic (remTime M ℱ P t n ω)) (M n ω)

private lemma remExitProb_eq (n : ℕ) : remExitProb ρ K M ℱ P t n =
    fun ω ↦ smoothExitProb ρ K (Iic (remTime M ℱ P t n ω)) (M n ω) := rfl

private lemma stronglyMeasurable_remExitProb (hM : Martingale M ℱ P) (hK : IsClosed K) (n : ℕ) :
    StronglyMeasurable[ℱ n] (remExitProb ρ K M ℱ P t n) :=
  ((measurable_smoothExitProb_Iic hK).comp
    ((measurable_remTime n).prodMk (hM.stronglyMeasurable n).measurable)).stronglyMeasurable

private lemma integrable_remExitProb [IsFiniteMeasure P] (hM : Martingale M ℱ P) (hK : IsClosed K)
    (n : ℕ) : Integrable (remExitProb ρ K M ℱ P t n) P :=
  .of_bound ((stronglyMeasurable_remExitProb hM hK n).mono (ℱ.le n)).aestronglyMeasurable 1
    (.of_forall fun _ ↦ norm_smoothExitProb_le_one _ _ _ _)

private lemma integrable_remTime [IsFiniteMeasure P] (n : ℕ) :
    Integrable (fun ω ↦ (remTime M ℱ P t n ω : ℝ)) P :=
  .of_bound ((measurable_remTime n).mono (ℱ.le n) le_rfl).coe_nnreal_real.aestronglyMeasurable t
    (.of_forall fun ω ↦ by simpa using remTime_le n ω)

/-- One step of the martingale, for the smoothed exit probability in the remaining time. -/
private lemma ae_abs_condExp_remExitProb_sub_le [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c) (hK : IsClosed K) (n : ℕ) :
    ∀ᵐ ω ∂P, |P[remExitProb ρ K M ℱ P t (n + 1) | ℱ n] ω -
        smoothExitProb ρ K ((stepVar M ℱ P n ω + ·) '' Iic (remTime M ℱ P t (n + 1) ω)) (M n ω)| ≤
      smoothStepConst ρ * (c * stepVar M ℱ P n ω) := by
  have h0 : P[M (n + 1) - M n | ℱ n] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
      hM.condExp_ae_eq n.le_succ, hM.condExp_ae_eq (le_refl n)] with ω h1 h2 h3
    simp only [h1, Pi.sub_apply, h2, h3, sub_self, Pi.zero_apply]
  have h := abs_condExp_smoothExitProb_add_sub_le (ρ := ρ) hK (ℱ.le n)
    (hM.stronglyMeasurable n).measurable (measurable_remTime_succ (M := M) (P := P) (t := t) n)
    ((hM.integrable (n + 1)).sub (hM.integrable n)).aemeasurable (hc n) h0
    (ae_all_iff.1 ae_coe_stepVar n)
  simpa only [remExitProb_eq, Pi.sub_apply, add_sub_cancel] using h

/-! ### The upper bound -/

/-- The smoothed exit probability in the remaining time, with a correction proportional to this
time, is a supermartingale. -/
private lemma supermartingale_remExitProb_add [IsFiniteMeasure P] (hM : Martingale M ℱ P)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, ∀ n, ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t)
    (hK : IsClosed K) :
    Supermartingale
      (remExitProb ρ K M ℱ P t + fun n ω ↦ smoothStepConst ρ * c * remTime M ℱ P t n ω) ℱ P := by
  have hF (n : ℕ) := integrable_remExitProb (ρ := ρ) (t := t) hM hK n
  have hR (n : ℕ) := (integrable_remTime (M := M) (ℱ := ℱ) (P := P) (t := t) n).const_mul
    (smoothStepConst ρ * c)
  refine supermartingale_nat (fun n ↦ (stronglyMeasurable_remExitProb hM hK n).add
    ((measurable_remTime n).coe_nnreal_real.const_mul _).stronglyMeasurable)
    (fun n ↦ (hF n).add (hR n)) fun n ↦ ?_
  have hR' := condExp_of_stronglyMeasurable (ℱ.le n)
    ((measurable_remTime_succ n).coe_nnreal_real.const_mul _).stronglyMeasurable (hR (n + 1))
  filter_upwards [condExp_add (hF (n + 1)) (hR (n + 1)) (ℱ n),
    ae_abs_condExp_remExitProb_sub_le (ρ := ρ) (t := t) hM hc hK n,
    ae_remTime_eq hV] with ω h1 h2 h3
  have h4 : smoothExitProb ρ K ((stepVar M ℱ P n ω + ·) '' Iic (remTime M ℱ P t (n + 1) ω))
      (M n ω) ≤ remExitProb ρ K M ℱ P t n ω := by
    refine smoothExitProb_mono hK subset_rfl ?_ _
    rintro _ ⟨u, hu, rfl⟩
    rw [h3 n]
    exact Set.mem_Iic.2 (add_le_add_right hu _)
  rw [Pi.add_apply, hR'] at h1
  have h5 := (abs_le.1 h2).2
  simp only [Pi.add_apply, h1, h3 n, NNReal.coe_add]
  linarith

variable [IsProbabilityMeasure P]

/-- **A martingale with small increments leaves a set at most as often as a Brownian motion.** Let
`M` be a martingale started at `m`, with increments at most `c` in absolute value and conditional
variances of partial sums at most `t`, almost surely. Let `ρ` be a smooth weight and let `K` contain
the points at a distance less than `2 ρ.rOut` of `K'`. The probability that `M` is outside `K` at
some time is at most the probability that a Brownian motion started at `m` is outside `K'` at some
time `u ≤ t`, plus `C c t`, where the constant `C = smoothStepConst ρ` only depends on `ρ`. -/
theorem measureReal_exists_notMem_le_exitProb_add (ρ : ContDiffBump (0 : ℝ))
    (hM : Martingale M ℱ P) (h0 : M 0 =ᵐ[P] fun _ ↦ m)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, ∀ n, ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t)
    (hK : thickening (2 * ρ.rOut) K' ⊆ K) :
    P.real {ω | ∃ n, M n ω ∉ K} ≤ exitProb K' (Iic t) m + smoothStepConst ρ * c * t := by
  have hC : 0 ≤ smoothStepConst ρ * c := by
    obtain ⟨ω, hω⟩ := (hc 0).exists
    exact mul_nonneg (smoothStepConst_nonneg ρ) ((abs_nonneg _).trans hω)
  -- the closed set `L` lies between `K'` and `K`
  let L := cthickening ρ.rOut K'
  have hL : IsClosed L := isClosed_cthickening
  have hLK : thickening ρ.rOut L ⊆ K :=
    (thickening_cthickening_subset _ ρ.rOut_pos.le _).trans (by rwa [← two_mul])
  have hU := supermartingale_remExitProb_add (ρ := ρ) hM hc hV hL
  set U := remExitProb ρ L M ℱ P t + fun n ω ↦ smoothStepConst ρ * c * remTime M ℱ P t n ω
  have hU0 (n : ℕ) (ω : Ω) : 0 ≤ U n ω :=
    add_nonneg (smoothExitProb_nonneg _ _ _ _) (by positivity)
  -- the supermartingale is at least `1` when the martingale is outside `K`
  have hsub : {ω | ∃ n, M n ω ∉ K} ⊆ {ω | ∃ n, 1 ≤ U n ω} := by
    refine fun ω ⟨n, hn⟩ ↦ ⟨n, le_add_of_le_of_nonneg ?_ (by positivity)⟩
    refine le_smoothExitProb hL fun z hz ↦ (exitProb_eq_one (Set.mem_Iic.2 zero_le) fun hzL ↦
      hn (hLK (mem_thickening_iff.2 ⟨z, hzL, ?_⟩))).ge
    rwa [dist_comm]
  have hstart : P[U 0] ≤ exitProb K' (Iic t) m + smoothStepConst ρ * c * t := by
    have h (ω : Ω) (hω : M 0 ω = m) :
        U 0 ω ≤ exitProb K' (Iic t) m + smoothStepConst ρ * c * t := by
      simp only [U, remExitProb, Pi.add_apply, remTime_zero, hω]
      gcongr
      exact smoothExitProb_le hL fun z hz ↦ exitProb_le_exitProb_of_thickening_subset
        (thickening_subset_cthickening _ _) hz _
    exact (integral_mono_ae (hU.integrable 0) (integrable_const _) (h0.mono h)).trans_eq (by simp)
  -- Ville's inequality
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal
    (add_nonneg (exitProb_nonneg _ _ _) (by positivity)) ((measure_mono hsub).trans ?_)
  refine (hU.measure_exists_le_le (fun n ↦ .of_forall (hU0 n)) one_pos).trans ?_
  rw [div_one]
  exact ENNReal.ofReal_le_ofReal hstart

/-- **Finite horizon.** Let `M` be a martingale started at `m`, whose first `N` increments are at
most `c ≥ 0` in absolute value, with conditional variances of sum at most `t`, almost surely. Let
`ρ` be a smooth weight and let `K` contain the points at a distance less than `2 ρ.rOut` of `K'`.
The probability that `M` is outside `K` at some time `n ≤ N` is at most the probability that a
Brownian motion started at `m` is outside `K'` at some time `u ≤ t`, plus `C c t`, where the
constant `C = smoothStepConst ρ` only depends on `ρ`. -/
theorem measureReal_exists_le_notMem_le_exitProb_add (ρ : ContDiffBump (0 : ℝ))
    (hM : Martingale M ℱ P) (h0 : M 0 =ᵐ[P] fun _ ↦ m) (hc0 : 0 ≤ c) (N : ℕ)
    (hc : ∀ n < N, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, ∑ k ∈ range N, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t)
    (hK : thickening (2 * ρ.rOut) K' ⊆ K) :
    P.real {ω | ∃ n ≤ N, M n ω ∉ K} ≤ exitProb K' (Iic t) m + smoothStepConst ρ * c * t := by
  -- the martingale stopped at the time `N`
  let τ : Ω → WithTop ℕ := fun _ ↦ N
  let X := stoppedProcess M τ
  have hX : Martingale X ℱ P := hM.stoppedProcess_of_countable_range (isStoppingTime_const ℱ N)
    ((Set.countable_singleton _).mono Set.range_const_subset)
  have hle (n : ℕ) (hn : n ≤ N) : X n = M n :=
    funext fun ω ↦ stoppedProcess_eq_of_le (WithTop.coe_le_coe.2 hn)
  have hge (n : ℕ) (hn : N ≤ n) : X n = M N :=
    funext fun ω ↦ stoppedProcess_eq_of_ge (τ := τ) (ω := ω) (WithTop.coe_le_coe.2 hn)
  have hXc (n : ℕ) : ∀ᵐ ω ∂P, |X (n + 1) ω - X n ω| ≤ c := by
    rcases lt_or_ge n N with hn | hn
    · simpa only [hle n hn.le, hle (n + 1) hn] using hc n hn
    · simp [hge n hn, hge (n + 1) (hn.trans n.le_succ), hc0]
  have hXV : ∀ᵐ ω ∂P, ∀ n,
      ∑ k ∈ range n, P[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω ≤ t := by
    filter_upwards [hV, ae_coe_stepVar (M := M) (ℱ := ℱ)] with ω h1 h2 n
    have h3 (k : ℕ) : P[fun ω' ↦ (X (k + 1) ω' - X k ω') ^ 2 | ℱ k] ω =
        if k < N then (stepVar M ℱ P k ω : ℝ) else 0 := by
      split_ifs with hk
      · rw [hle k hk.le, hle (k + 1) hk, h2]
      · simp [hge k (not_lt.1 hk), hge (k + 1) ((not_lt.1 hk).trans k.le_succ)]
    simp only [h3, ← sum_filter]
    simp only [← h2] at h1
    refine (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ NNReal.coe_nonneg _).trans h1
    exact mem_range.2 (mem_filter.1 hk).2
  have hX0 : X 0 =ᵐ[P] fun _ ↦ m := by rwa [hle 0 N.zero_le]
  refine (measureReal_mono ?_).trans (hX.measureReal_exists_notMem_le_exitProb_add ρ hX0 hXc hXV hK)
  rintro ω ⟨n, hn, h⟩
  exact ⟨n, by rwa [hle n hn]⟩

/-! ### The lower bound -/

omit [IsProbabilityMeasure P] in
private lemma measurableSet_forall_mem (hM : Martingale M ℱ P) (hK : IsClosed K) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | ∀ k ≤ n, M k ω ∈ K} := by
  simp only [Set.ofPred_forall]
  exact .iInter fun k ↦ .iInter fun hk ↦
    ((hM.stronglyMeasurable k).measurable.mono (ℱ.mono hk) le_rfl) hK.measurableSet

/-- One step of the martingale before it leaves `K`: the smoothed exit probability of a larger
set does not decrease by more than a multiple of the conditional variance. -/
private lemma ae_remExitProb_le (hM : Martingale M ℱ P)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, ∀ n, ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t)
    (hK : IsClosed K) (n : ℕ) :
    ∀ᵐ ω ∂P, closedBall (M n ω) (2 * ρ.rOut) ⊆ K →
      remExitProb ρ K M ℱ P t n ω ≤ P[remExitProb ρ K M ℱ P t (n + 1) | ℱ n] ω +
        (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * stepVar M ℱ P n ω := by
  filter_upwards [ae_abs_condExp_remExitProb_sub_le (ρ := ρ) (t := t) hM hc hK n, ae_remTime_eq hV,
    ae_stepVar_le hM hc] with ω h1 h2 h3 hω
  have h4 := smoothExitProb_Iic_add_le hK hω (stepVar M ℱ P n ω) (remTime M ℱ P t (n + 1) ω)
  rw [← h2 n] at h4
  have h5 := (abs_le.1 h1).1
  have h6 : 3 * (stepVar M ℱ P n ω : ℝ) ^ 2 / ρ.rOut ^ 4 ≤
      3 * c ^ 2 / ρ.rOut ^ 4 * stepVar M ℱ P n ω := by
    rw [div_mul_eq_mul_div, mul_assoc, sq]
    gcongr
    exact h3 n
  rw [remExitProb]
  linarith

/-- One step of the martingale, in mean, on the event that it stays in `K`. -/
private lemma setIntegral_one_sub_remExitProb_succ_add_le (hM : Martingale M ℱ P)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, ∀ n, ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t)
    (hK : IsClosed K) (hK' : IsClosed K') (h : ∀ x ∈ K, closedBall x (2 * ρ.rOut) ⊆ K') (n : ℕ) :
    ∫ ω in {ω | ∀ k ≤ n + 1, M k ω ∈ K}, (1 - remExitProb ρ K' M ℱ P t (n + 1) ω) ∂P +
        ∫ ω, (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * remTime M ℱ P t (n + 1) ω ∂P ≤
      ∫ ω in {ω | ∀ k ≤ n, M k ω ∈ K}, (1 - remExitProb ρ K' M ℱ P t n ω) ∂P +
        ∫ ω, (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * remTime M ℱ P t n ω ∂P := by
  have hC : 0 ≤ smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4 := by
    obtain ⟨ω, hω⟩ := (hc 0).exists
    have := smoothStepConst_nonneg ρ
    have := (abs_nonneg _).trans hω
    positivity
  set C := smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4
  set A : ℕ → Set Ω := fun n ↦ {ω | ∀ k ≤ n, M k ω ∈ K}
  have hA : MeasurableSet[ℱ n] (A n) := measurableSet_forall_mem hM hK n
  have hF (n : ℕ) : Integrable (remExitProb ρ K' M ℱ P t n) P := integrable_remExitProb hM hK' n
  have hS : Integrable (fun ω ↦ C * (stepVar M ℱ P n ω : ℝ)) P :=
    (integrable_stepVar hM hc n).const_mul C
  have hR := (integrable_remTime (M := M) (ℱ := ℱ) (P := P) (t := t) (n + 1)).const_mul C
  have h1 : ∫ ω, C * (remTime M ℱ P t n ω : ℝ) ∂P =
      ∫ ω, C * (stepVar M ℱ P n ω : ℝ) ∂P + ∫ ω, C * (remTime M ℱ P t (n + 1) ω : ℝ) ∂P := by
    rw [← integral_add hS hR]
    refine integral_congr_ae ((ae_remTime_eq hV).mono fun ω hω ↦ ?_)
    simp only [hω n, NNReal.coe_add, mul_add]
  have h2 : ∫ ω in A (n + 1), (1 - remExitProb ρ K' M ℱ P t (n + 1) ω) ∂P ≤
      ∫ ω in A n, (1 - P[remExitProb ρ K' M ℱ P t (n + 1) | ℱ n] ω) ∂P := by
    rw [integral_sub (integrable_const _) integrable_condExp.integrableOn,
      setIntegral_condExp (ℱ.le n) (hF (n + 1)) hA,
      ← integral_sub (integrable_const _) (hF (n + 1)).integrableOn]
    refine setIntegral_mono_set ((integrable_const _).sub (hF (n + 1))).integrableOn
      (.of_forall fun ω ↦ sub_nonneg.2 (smoothExitProb_le_one _ _ _ _))
      (.of_forall fun ω hω k hk ↦ hω k (hk.trans n.le_succ))
  have h3 : ∫ ω in A n, (1 - P[remExitProb ρ K' M ℱ P t (n + 1) | ℱ n] ω) ∂P ≤
      ∫ ω in A n, (1 - remExitProb ρ K' M ℱ P t n ω) ∂P + ∫ ω, C * (stepVar M ℱ P n ω : ℝ) ∂P := by
    have h4 := setIntegral_le_integral (s := A n) hS (.of_forall fun ω ↦ by positivity)
    have hF' : Integrable (fun ω ↦ 1 - remExitProb ρ K' M ℱ P t n ω) P :=
      (integrable_const _).sub (hF n)
    refine le_trans ?_ (add_le_add_right h4 _)
    rw [← integral_add hF'.integrableOn hS.integrableOn]
    refine setIntegral_mono_on_ae ((integrable_const _).sub integrable_condExp).integrableOn
      (hF'.add hS).integrableOn (ℱ.le n _ hA) ?_
    filter_upwards [ae_remExitProb_le (ρ := ρ) hM hc hV hK' n] with ω hω hωA
    linarith [hω (h _ (hωA n le_rfl))]
  linarith

/-- The mean of the smoothed exit probability at the time `n`, on the event that the martingale
stays in `K` until then, is controlled by its value at the start. -/
private lemma setIntegral_one_sub_remExitProb_le (hM : Martingale M ℱ P)
    (h0 : M 0 =ᵐ[P] fun _ ↦ m) (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, ∀ n, ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t)
    (hK : IsClosed K) (hK' : IsClosed K') (h : ∀ x ∈ K, closedBall x (2 * ρ.rOut) ⊆ K') (n : ℕ) :
    ∫ ω in {ω | ∀ k ≤ n, M k ω ∈ K}, (1 - remExitProb ρ K' M ℱ P t n ω) ∂P ≤
      1 - smoothExitProb ρ K' (Iic t) m +
        (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * t := by
  have hC : 0 ≤ smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4 := by
    obtain ⟨ω, hω⟩ := (hc 0).exists
    have := smoothStepConst_nonneg ρ
    have := (abs_nonneg _).trans hω
    positivity
  have h1 := antitone_nat_of_succ_le (f := fun n ↦
    ∫ ω in {ω | ∀ k ≤ n, M k ω ∈ K}, (1 - remExitProb ρ K' M ℱ P t n ω) ∂P +
      ∫ ω, (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * remTime M ℱ P t n ω ∂P)
    (setIntegral_one_sub_remExitProb_succ_add_le hM hc hV hK hK' h) (Nat.zero_le n)
  have h2 : 0 ≤ ∫ ω, (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) *
      (remTime M ℱ P t n ω : ℝ) ∂P := integral_nonneg fun ω ↦ by positivity
  have h3 : ∫ ω in {ω | ∀ k ≤ 0, M k ω ∈ K}, (1 - remExitProb ρ K' M ℱ P t 0 ω) ∂P ≤
      1 - smoothExitProb ρ K' (Iic t) m := by
    have hF : Integrable (fun ω ↦ 1 - remExitProb ρ K' M ℱ P t 0 ω) P :=
      (integrable_const _).sub (integrable_remExitProb hM hK' 0)
    refine (setIntegral_le_integral hF (.of_forall fun ω ↦
      sub_nonneg.2 (smoothExitProb_le_one _ _ _ _))).trans_eq ?_
    rw [integral_congr_ae (g := fun _ ↦ 1 - smoothExitProb ρ K' (Iic t) m)]
    · simp
    · filter_upwards [h0] with ω hω
      rw [remExitProb, remTime_zero, hω]
  simp only [remTime_zero, integral_const, probReal_univ, one_smul] at h1
  linarith

/-- **A martingale with small increments leaves a set at least as often as a Brownian motion, for
the times `k ≤ n`.** Let `M` be a martingale started at `m`, with increments at most `c` in absolute
value and conditional variances of partial sums at most `t`, almost surely. Let `ρ` be a smooth
weight and let `K'` contain the points at a distance less than `3 ρ.rOut` of `K`. The probability
that a Brownian motion started at `m` is outside `K'` at some time `u ≤ t` is at most the
probability that `M` is outside `K` at some time `k ≤ n`, plus `(C c + 3 c² / ρ.rOut⁴) t`, with
`C = smoothStepConst ρ`, plus `3 / ρ.rOut⁴` times the mean of the square of the difference between
`t` and the sum of the first `n` conditional variances. -/
theorem exitProb_le_measureReal_exists_le_notMem_add (ρ : ContDiffBump (0 : ℝ))
    (hM : Martingale M ℱ P) (h0 : M 0 =ᵐ[P] fun _ ↦ m)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, ∀ n, ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t)
    (hK : thickening (3 * ρ.rOut) K ⊆ K') (n : ℕ) :
    exitProb K' (Iic t) m ≤ P.real {ω | ∃ k ≤ n, M k ω ∉ K} +
      (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * t + 3 / ρ.rOut ^ 4 *
        ∫ ω, (t - ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω) ^ 2 ∂P := by
  -- the closed set `L` lies between `K` and `K'`
  let L := cthickening (2 * ρ.rOut) K
  have hL : IsClosed L := isClosed_cthickening
  have hLK : thickening ρ.rOut L ⊆ K' :=
    (thickening_cthickening_subset _ (by linarith [ρ.rOut_pos]) _).trans
      (by rwa [show ρ.rOut + 2 * ρ.rOut = 3 * ρ.rOut by ring])
  have hKL (x : ℝ) (hx : x ∈ closure K) : closedBall x (2 * ρ.rOut) ⊆ L := by
    have := closedBall_subset_cthickening hx (2 * ρ.rOut)
    rwa [cthickening_closure] at this
  have h1 := setIntegral_one_sub_remExitProb_le hM h0 hc hV isClosed_closure hL hKL n
  have h2 : exitProb K' (Iic t) m ≤ smoothExitProb ρ L (Iic t) m :=
    le_smoothExitProb hL fun z hz ↦ exitProb_le_exitProb_of_thickening_subset hLK
      (mem_ball_comm.1 hz) _
  set A : Set Ω := {ω | ∀ k ≤ n, M k ω ∈ closure K}
  have hA : MeasurableSet A := ℱ.le n _ (measurableSet_forall_mem hM isClosed_closure n)
  have h3 : 1 - P.real {ω | ∃ k ≤ n, M k ω ∉ K} ≤ P.real A := by
    have hsub : Aᶜ ⊆ {ω | ∃ k ≤ n, M k ω ∉ K} := by
      intro ω hω
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop] at hω ⊢
      exact hω.imp fun k hk ↦ ⟨hk.1, fun h ↦ hk.2 (subset_closure h)⟩
    have := measureReal_mono (μ := P) hsub
    rw [probReal_compl_eq_one_sub hA] at this
    linarith
  have h4 : P.real A - 3 / ρ.rOut ^ 4 * ∫ ω, (remTime M ℱ P t n ω : ℝ) ^ 2 ∂P ≤
      ∫ ω in A, (1 - remExitProb ρ L M ℱ P t n ω) ∂P := by
    have hR : Integrable (fun ω ↦ 3 / ρ.rOut ^ 4 * (remTime M ℱ P t n ω : ℝ) ^ 2) P :=
      (integrable_remTime_sq n).const_mul _
    have h5 := setIntegral_le_integral (s := A) hR (.of_forall fun ω ↦ by
      have := ρ.rOut_pos; positivity)
    have h6 : ∫ ω in A, (1 - 3 / ρ.rOut ^ 4 * (remTime M ℱ P t n ω : ℝ) ^ 2) ∂P ≤
        ∫ ω in A, (1 - remExitProb ρ L M ℱ P t n ω) ∂P := by
      refine setIntegral_mono_on ((integrable_const _).sub hR).integrableOn
        ((integrable_const _).sub (integrable_remExitProb hM hL n)).integrableOn hA fun ω hω ↦ ?_
      have := smoothExitProb_Iic_le hL (hKL _ (hω n le_rfl)) (remTime M ℱ P t n ω)
      rw [remExitProb, div_mul_eq_mul_div]
      linarith
    rw [integral_sub (integrable_const _) hR.integrableOn] at h6
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h6
    rw [← integral_const_mul]
    linarith
  rw [← integral_remTime_sq hV]
  linarith

/-- **A martingale with small increments leaves a set at least as often as a Brownian motion.** Let
`M` be a martingale started at `m`, with increments at most `c` in absolute value and conditional
variances of sum `t`, almost surely. Let `ρ` be a smooth weight and let `K'` contain the points at a
distance less than `3 ρ.rOut` of `K`. The probability that a Brownian motion started at `m` is
outside `K'` at some time `u ≤ t` is at most the probability that `M` is outside `K` at some time,
plus `(C c + 3 c² / ρ.rOut⁴) t`, with `C = smoothStepConst ρ`. -/
theorem exitProb_le_measureReal_exists_notMem_add (ρ : ContDiffBump (0 : ℝ))
    (hM : Martingale M ℱ P) (h0 : M 0 =ᵐ[P] fun _ ↦ m)
    (hc : ∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c)
    (hV : ∀ᵐ ω ∂P, HasSum (fun k ↦ P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω) t)
    (hK : thickening (3 * ρ.rOut) K ⊆ K') :
    exitProb K' (Iic t) m ≤ P.real {ω | ∃ n, M n ω ∉ K} +
      (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * t := by
  have hsum : ∀ᵐ ω ∂P, ∀ n,
      ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t := by
    filter_upwards [hV, ae_coe_stepVar (M := M) (ℱ := ℱ)] with ω h1 h2 n
    exact sum_le_hasSum _ (fun k _ ↦ h2 k ▸ NNReal.coe_nonneg _) h1
  have hle (n : ℕ) := exitProb_le_measureReal_exists_le_notMem_add ρ hM h0 hc hsum hK n
  -- the remaining time tends to `0`
  have hlim : Tendsto (fun n ↦
      ∫ ω, (t - ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω ↦ (remTime M ℱ P t n ω : ℝ) ^ 2) (f := fun _ ↦ 0) (fun _ ↦ (t : ℝ) ^ 2)
      (fun n ↦ (integrable_remTime_sq n).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ norm_remTime_sq_le n ω) ?_
    · simpa only [integral_zero, integral_remTime_sq hsum] using h
    · filter_upwards [hV, ae_coe_remTime hsum] with ω h1 h2
      simpa [h2] using (h1.tendsto_sum_nat.const_sub (t : ℝ)).pow 2
  refine ge_of_tendsto' ((tendsto_const_nhds (x := P.real {ω | ∃ n, M n ω ∉ K} +
    (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * t)).add
      (hlim.const_mul (3 / ρ.rOut ^ 4)) |>.trans_eq (by simp)) fun n ↦ (hle n).trans ?_
  have hsub : {ω | ∃ k ≤ n, M k ω ∉ K} ⊆ {ω | ∃ n, M n ω ∉ K} := fun ω ⟨k, _, hk⟩ ↦ ⟨k, hk⟩
  have := measureReal_mono (μ := P) hsub
  linarith

end MeasureTheory.Martingale

namespace ProbabilityTheory

universe u

/-! ### Small increments -/

/-- The exit probability of a slightly smaller or larger interval is close to the one of
`[-b, b]`. -/
private lemma tendsto_exitProb_Icc_neg_add_mul (a b : ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    Tendsto (fun r : ℝ ↦ exitProb (Icc (-(b + a * r)) (b + a * r)) (Iic t) 0) (𝓝[>] 0)
      (𝓝 (exitProb (Icc (-b) b) (Iic t) 0)) := by
  have hT : IsCompact (Iic t) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have hf := continuous_exitProb_Icc_neg hT (Set.mem_Iic.2 le_rfl) ht
  exact ((hf.comp (by fun_prop : Continuous fun r : ℝ ↦ b + a * r)).tendsto' 0 _
    (by simp)).mono_left nhdsWithin_le_nhds

/-- **A martingale with small increments exceeds `b` at most as often as a Brownian motion.** Let
`b` be a real number, `t ≥ 0` and `η > 0`. For all `c` close enough to `0`, and for every martingale
`M` started at `0`, for any filtration and on any probability space, with increments at most `c` in
absolute value and conditional variances of partial sums at most `t`, almost surely, the probability
that `b < |M n|` for some `n` is at most `exitProb (Icc (-b) b) (Iic t) 0 + η`. This exit
probability is the probability that `b < |B u|` for some `u ≤ t`, for every Brownian motion `B`
(`ProbabilityTheory.IsBrownianReal.measureReal_exists_lt_abs`). -/
theorem eventually_measureReal_exists_lt_abs_le_exitProb_add (b : ℝ) (t : ℝ≥0) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ ⦃Ω : Type u⦄ ⦃mΩ : MeasurableSpace Ω⦄ ⦃P : Measure Ω⦄
      [IsProbabilityMeasure P] ⦃ℱ : Filtration ℕ mΩ⦄ ⦃M : ℕ → Ω → ℝ⦄, Martingale M ℱ P →
      M 0 =ᵐ[P] 0 → (∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c) →
      (∀ᵐ ω ∂P, ∀ n, ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t) →
      P.real {ω | ∃ n, b < |M n ω|} ≤ exitProb (Icc (-b) b) (Iic t) 0 + η := by
  rcases eq_or_ne t 0 with rfl | ht
  · -- the exit probability is `1` for `b < 0`, and the bound for the intervals `(-ε, ε)` shows that
    -- the martingale stays at `0`
    refine .of_forall fun c Ω mΩ P _ ℱ M hM h0 hMc hV ↦ ?_
    rcases lt_or_ge b 0 with hb | hb
    · rw [exitProb_eq_one (Set.mem_Iic.2 le_rfl) fun h : 0 ∈ Icc (-b) b ↦ hb.not_ge h.2]
      exact measureReal_le_one.trans (le_add_of_nonneg_right hη.le)
    · have h (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ n, |M n ω| < ε := by
        let ρ : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
        have h1 := hM.measureReal_exists_notMem_le_exitProb_add ρ (K := ball 0 ε) (K' := {0})
          (m := 0) h0 hMc hV (by simp [ρ, thickening_singleton, mul_div_cancel₀])
        have h2 : exitProb {0} (Iic 0) 0 = 0 := by
          have hT : Iic (0 : ℝ≥0) = {0} := by ext; simp
          rw [hT, exitProb_singleton (measurableSet_singleton 0)]
          simp [measureReal_def]
        rw [h2, NNReal.coe_zero, mul_zero, add_zero] at h1
        have h3 := (measureReal_eq_zero_iff (by finiteness)).1 (h1.antisymm measureReal_nonneg)
        simpa [ae_iff] using h3
      have h4 : P.real {ω | ∃ n, b < |M n ω|} = 0 := by
        rw [measureReal_eq_zero_iff, measure_eq_zero_iff_ae_notMem]
        filter_upwards [ae_all_iff.2 fun k : ℕ ↦ h (1 / (k + 1)) (by positivity)]
          with ω hω ⟨n, hn⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hb.trans_lt hn)
        exact (hω k n).not_gt hk
      rw [h4]
      exact add_nonneg (exitProb_nonneg _ _ _) hη.le
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (((tendsto_exitProb_Icc_neg_add_mul (-2) b ht).eventually_lt_const
    (lt_add_of_pos_right _ (half_pos hη))).and self_mem_nhdsWithin).exists
  let ρ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hc : ∀ᶠ c in 𝓝 (0 : ℝ), smoothStepConst ρ * c * t < η / 2 :=
    ((by fun_prop : Continuous fun c : ℝ ↦ smoothStepConst ρ * c * t).tendsto' 0 0
      (by simp)).eventually_lt_const (half_pos hη)
  have hK : thickening (2 * r) (Icc (-(b + -2 * r)) (b + -2 * r)) ⊆ Icc (-b) b := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    rw [Real.dist_eq, abs_lt] at hxz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  filter_upwards [hc] with c hc Ω mΩ P _ ℱ M hM h0 hMc hV
  have h := hM.measureReal_exists_notMem_le_exitProb_add ρ (m := 0) h0 hMc hV hK
  simp only [Set.mem_Icc, ← abs_le, not_le] at h
  linarith

/-- **A martingale with small increments exceeds `b` at least as often as a Brownian motion.** Let
`b` be a real number, `t ≥ 0` and `η > 0`. For all `c` close enough to `0`, and for every martingale
`M` started at `0`, for any filtration and on any probability space, with increments at most `c` in
absolute value and conditional variances of sum `t`, almost surely, the probability that `b < |M n|`
for some `n` is at least `exitProb (Icc (-b) b) (Iic t) 0 - η`. -/
theorem eventually_exitProb_le_measureReal_exists_lt_abs_add (b : ℝ) (t : ℝ≥0) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ ⦃Ω : Type u⦄ ⦃mΩ : MeasurableSpace Ω⦄ ⦃P : Measure Ω⦄
      [IsProbabilityMeasure P] ⦃ℱ : Filtration ℕ mΩ⦄ ⦃M : ℕ → Ω → ℝ⦄, Martingale M ℱ P →
      M 0 =ᵐ[P] 0 → (∀ n, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c) →
      (∀ᵐ ω ∂P, HasSum (fun k ↦ P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω) t) →
      exitProb (Icc (-b) b) (Iic t) 0 ≤ P.real {ω | ∃ n, b < |M n ω|} + η := by
  rcases lt_or_ge b 0 with hb | hb
  · -- every `|M n|` exceeds `b < 0`
    refine .of_forall fun c Ω mΩ P _ ℱ M _ _ _ _ ↦ (exitProb_le_one _ _ _).trans ?_
    simp [hb.trans_le (abs_nonneg _), hη.le]
  rcases eq_or_ne t 0 with rfl | ht
  · -- a Brownian motion started at `0` is in `[-b, b]` at the time `0`
    refine .of_forall fun c Ω mΩ P _ ℱ M _ _ _ _ ↦ ?_
    have h0 : exitProb (Icc (-b) b) (Iic 0) 0 = 0 := by
      rw [← bot_eq_zero, Set.Iic_bot, bot_eq_zero, exitProb_singleton measurableSet_Icc]
      simp [measureReal_def, hb]
    rw [h0]
    positivity
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (((tendsto_exitProb_Icc_neg_add_mul 3 b ht).eventually_const_lt
    (sub_lt_self _ (half_pos hη))).and self_mem_nhdsWithin).exists
  let ρ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hc : ∀ᶠ c in 𝓝 (0 : ℝ), (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * t < η / 2 :=
    ((by fun_prop : Continuous fun c : ℝ ↦
      (smoothStepConst ρ * c + 3 * c ^ 2 / ρ.rOut ^ 4) * t).tendsto' 0 0
      (by simp)).eventually_lt_const (half_pos hη)
  have hK : thickening (3 * r) (Icc (-b) b) ⊆ Icc (-(b + 3 * r)) (b + 3 * r) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
    rw [Real.dist_eq, abs_lt] at hxz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  filter_upwards [hc] with c hc Ω mΩ P _ ℱ M hM h0 hMc hV
  have h := hM.exitProb_le_measureReal_exists_notMem_add ρ (m := 0) h0 hMc hV hK
  simp only [Set.mem_Icc, ← abs_le, not_le] at h
  linarith

end ProbabilityTheory
