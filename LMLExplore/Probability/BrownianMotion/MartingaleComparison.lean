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
`c`. For the interval `[-b, b]`, the probability that `|M|` exceeds `b` is therefore at most the
probability that `|B|` exceeds `b` before the time `t`, for a Brownian motion `B`, up to an error
that tends to `0` with `c`, uniformly over the martingales, the filtrations and the probability
spaces.

A martingale leaves `K` when it is outside `K` at some time, so `|M|` exceeds `b` when `b < |M n|`
for some `n`: the inequality is strict.

## Main statements

* `MeasureTheory.Martingale.measureReal_exists_notMem_le_exitProb_add`: for sets `K` and `K'` such
  that `K` contains the points at a distance less than `2 ρ.rOut` of `K'`, where `ρ` is a smooth
  weight, `P(∃ n, M n ∉ K) ≤ exitProb K' (Iic t) m + C c t`, where the constant `C` depends on `ρ`
  only.
* `MeasureTheory.Martingale.measureReal_exists_le_notMem_le_exitProb_add`: the same bound for the
  times `n ≤ N`, for `0 ≤ c`, with assumptions on the first `N` increments only.
* `ProbabilityTheory.eventually_measureReal_exists_lt_abs_le_exitProb_add`: the bound for the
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

The bound for `[-b, b]` with an error `η` uses the continuity in `b` of the exit probability, which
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

/-- A step of the martingale uses its conditional variance of the remaining time. -/
private lemma ae_remTime_eq (hV : ∀ᵐ ω ∂P, ∀ n,
      ∑ k ∈ range n, P[fun ω' ↦ (M (k + 1) ω' - M k ω') ^ 2 | ℱ k] ω ≤ t) :
    ∀ᵐ ω ∂P, ∀ n, remTime M ℱ P t n ω = stepVar M ℱ P n ω + remTime M ℱ P t (n + 1) ω := by
  filter_upwards [ae_coe_remTime hV, ae_coe_stepVar (M := M) (ℱ := ℱ)] with ω h1 h2 n
  rw [← NNReal.coe_inj, NNReal.coe_add, h1, h1, h2, sum_range_succ]
  ring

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

end ProbabilityTheory
