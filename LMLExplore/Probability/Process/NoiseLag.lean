/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.BernsteinIncrements
public import Mathlib.Probability.Process.Adapted
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Probability.Process.Visits

/-!
# The lag of a noise

Let `M` be a process with values in a seminormed group, for instance the noise of a statistic of the
observations. The *lag* of `M` at the time `t`, for the constants `C` and `s`, is
`max_{u ≤ t} (C ‖M t - M u‖ - s (t - u))`. If `s > 0`, it is of the order of the last large jumps of
`M`: a jump of size `v` at the time `u` counts until the time `u + C v / s` only. This is the error
of a procedure that follows a target which moves with `M`, and which catches up at the rate `s`: for
example, the difference between the numbers of pulls of the arms and the targets of a tracking
algorithm in a bandit model.

The maximum of the lag over the first `T` times typically grows like `log T`. This file proves that
the lag nevertheless adds only a constant to the time at which a process crosses a level. Let `S` be
a process with a bounded expected number of visits to each interval of length one, for instance a
process with a positive drift. The expected number of times at which `S` is above a level `y` by
less than the lag is bounded by a constant that does not depend on `y`: the lag is large at a time
`t` only if there was a large jump at a time `u` shortly before, at which `S` was close to `y`, and
there are few such times `u`.

## Main definitions

* `LMLExplore.noiseLag C s M t ω`: the lag `max_{u ≤ t} (C ‖M t ω - M u ω‖ - s (t - u))`.

## Main statements

* `LMLExplore.noiseLag_le_iff`, `LMLExplore.lt_noiseLag_iff`: the characterizations of the maximum.
* `LMLExplore.noiseLag_mono`: the lag is nondecreasing in `C` and nonincreasing in `s`.
* `LMLExplore.HasBernsteinIncrements.tsum_measure_mul_abs_sub_add_le_norm_sub_le`: for a process `M`
  whose increments have Bernstein tails given the past, with a constant `c > 0`, the expected number
  of times `u` with `‖M (u + n) - M u‖ ≥ η (|S u - y| + n)` decreases exponentially with `n`,
  uniformly in the level `y`.
* `LMLExplore.HasBernsteinIncrements.tsum_measure_le_and_lt_add_noiseLag_le`: under the same
  hypothesis, the bound of the expected number of times at which `S` is above a level by less than
  the lag.

## Implementation notes

Adapted from `EValuesResearch/Results/SecondOrderIdentification/PassageExcess.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, the process `S` is a positive drift plus
a martingale controlled by `M`, under a probability measure, and the constant is not explicit.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*, Section 5.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace LMLExplore

variable {Ω V : Type*} [SeminormedAddCommGroup V] {C C' s s' : ℝ} {M : ℕ → Ω → V} {t : ℕ} {ω : Ω}

/-- The **lag** `max_{u ≤ t} (C ‖M t - M u‖ - s (t - u))` at the time `t` of a process `M`. -/
noncomputable def noiseLag (C s : ℝ) (M : ℕ → Ω → V) (t : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one
    fun u ↦ C * ‖M t ω - M u ω‖ - s * (t - u)

/-- The lag as the maximum of a finite family. -/
theorem noiseLag_def (C s : ℝ) (M : ℕ → Ω → V) (t : ℕ) (ω : Ω) :
    noiseLag C s M t ω = (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one
      fun u ↦ C * ‖M t ω - M u ω‖ - s * (t - u) := (rfl)

/-- The lag is at most `x` if and only if `C ‖M t - M u‖ - s (t - u) ≤ x` for all `u ≤ t`. -/
theorem noiseLag_le_iff {x : ℝ} :
    noiseLag C s M t ω ≤ x ↔ ∀ u ≤ t, C * ‖M t ω - M u ω‖ - s * (t - u) ≤ x := by
  simp [noiseLag]

/-- The lag is larger than `x` if and only if `x < C ‖M t - M u‖ - s (t - u)` for some `u ≤ t`. -/
theorem lt_noiseLag_iff {x : ℝ} :
    x < noiseLag C s M t ω ↔ ∃ u ≤ t, x < C * ‖M t ω - M u ω‖ - s * (t - u) := by
  simp [noiseLag]

/-- Each term `C ‖M t - M u‖ - s (t - u)`, `u ≤ t`, is at most the lag. -/
theorem le_noiseLag (C s : ℝ) (M : ℕ → Ω → V) {u : ℕ} (hu : u ≤ t) (ω : Ω) :
    C * ‖M t ω - M u ω‖ - s * (t - u) ≤ noiseLag C s M t ω :=
  noiseLag_le_iff.1 le_rfl u hu

/-- The lag is nonnegative. -/
theorem noiseLag_nonneg (C s : ℝ) (M : ℕ → Ω → V) (t : ℕ) (ω : Ω) : 0 ≤ noiseLag C s M t ω := by
  simpa using le_noiseLag C s M le_rfl ω

/-- The lag at the time `0` is `0`. -/
@[simp]
theorem noiseLag_zero (C s : ℝ) (M : ℕ → Ω → V) (ω : Ω) : noiseLag C s M 0 ω = 0 := by
  simp [noiseLag]

/-- The lag is nondecreasing in `C` and nonincreasing in `s`. -/
@[gcongr]
theorem noiseLag_mono (hC : C ≤ C') (hs : s' ≤ s) :
    noiseLag C s M t ω ≤ noiseLag C' s' M t ω := by
  refine noiseLag_le_iff.2 fun u hu ↦ le_trans ?_ (le_noiseLag C' s' M hu ω)
  have : (0 : ℝ) ≤ t - u := sub_nonneg.2 (Nat.cast_le.2 hu)
  gcongr

/-- A nonnegative multiple of the lag is the lag with both constants multiplied. -/
theorem mul_noiseLag {b : ℝ} (hb : 0 ≤ b) :
    b * noiseLag C s M t ω = noiseLag (b * C) (b * s) M t ω := by
  rw [noiseLag, noiseLag, Finset.mul₀_sup' hb]
  simp only [mul_sub, mul_assoc]

/-- The lag at the time `t` is measurable if the norms of the increments `M t - M u`, `u ≤ t`,
are. -/
theorem measurable_noiseLag {mΩ : MeasurableSpace Ω}
    (hM : ∀ u ≤ t, Measurable fun ω ↦ ‖M t ω - M u ω‖) : Measurable (noiseLag C s M t) := by
  simp only [funext (noiseLag_def C s M t)]
  refine Finset.measurable_range_sup'' fun u hu ↦ ?_
  exact ((hM u hu).const_mul C).sub_const _

/-- If a point `z'` is above the level `y` by less than `C Δ - s n`, then every point `z` with
`|z' - z| ≤ a n + Θ Δ` is such that `|z - y| + n` is at most a multiple of `Δ`. -/
private lemma mul_abs_sub_add_le {z z' y a Θ Δ n η : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hη : 0 ≤ η)
    (hη1 : η * (Θ + C * (1 + (a + 1) / s)) ≤ 1) (hz : |z' - z| ≤ a * n + Θ * Δ) (h1 : y ≤ z')
    (h2 : z' < y + (C * Δ - s * n)) (hn : 0 ≤ n) (hΔ : 0 ≤ Δ) : η * (|z - y| + n) ≤ Δ := by
  have h3 : n ≤ C * Δ / s := by
    rw [le_div_iff₀ hs]
    linarith
  have h4 : |z - y| ≤ C * Δ + (a * n + Θ * Δ) := by
    have h5 := abs_le.1 hz
    have h6 : 0 ≤ s * n := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h7 : (a + 1) * n ≤ (a + 1) * (C * Δ / s) := by gcongr
  calc η * (|z - y| + n)
  _ ≤ η * (C * Δ + Θ * Δ + (a + 1) * (C * Δ / s)) :=
    mul_le_mul_of_nonneg_left (by linarith) hη
  _ = η * (Θ + C * (1 + (a + 1) / s)) * Δ := by ring
  _ ≤ Δ := mul_le_of_le_one_left hΔ hη1

namespace HasBernsteinIncrements

variable {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {A c : ℝ}

/-- **Large deviations over `n` steps, weighted by the distance to a level.** Let the increments of
`M` have Bernstein tails given the past, with a constant `c > 0`, and measurable norms, and let `S`
be an adapted real process whose expected number of visits to each interval `[z, z + 1)` is at most
`N`. Then for `η > 0`, the expected number of times `u` with `‖M (u + n) - M u‖ ≥ η (|S u - y| + n)`
decreases exponentially with `n`, uniformly in the level `y`. -/
theorem tsum_measure_mul_abs_sub_add_le_norm_sub_le (h : HasBernsteinIncrements ℱ M A c μ)
    (hc : 0 < c) (hM : ∀ u t, AEMeasurable (fun ω ↦ ‖M t ω - M u ω‖) μ) {S : ℕ → Ω → ℝ}
    (hS : Adapted ℱ S) {N : ℝ≥0∞} (hN : ∀ z, ∑' t, μ {ω | S t ω ∈ Ico z (z + 1)} ≤ N)
    {η : ℝ} (hη : 0 < η) (y : ℝ) (n : ℕ) :
    ∑' u, μ {ω | η * (|S u ω - y| + n) ≤ ‖M (u + n) ω - M u ω‖} ≤
      2 * N * (ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min η (η ^ 2))⁻¹) *
        ENNReal.ofReal (Real.exp (-(c * min η (η ^ 2) * n)))) := by
  set q := c * min η (η ^ 2)
  have hq : 0 < q := by positivity
  have hSm (u : ℕ) : Measurable (S u) := (hS u).mono (ℱ.le u) le_rfl
  have hJ (u : ℕ) : NullMeasurableSet {ω | η * (|S u ω - y| + n) ≤ ‖M (u + n) ω - M u ω‖} μ :=
    nullMeasurableSet_le (by fun_prop) (hM u (u + n))
  simp_rw [← fun u ↦ lintegral_indicator_one₀ (hJ u)]
  refine (hS.tsum_lintegral_le_two_mul_mul_tsum hN (y := y)
    (h := fun u k ↦ {ω | η * (k + n) ≤ ‖M (u + n) ω - M u ω‖}.indicator 1)
    (g := fun k ↦ ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(q * (k + n)))))
    (fun u k ω hk ↦ ?_) fun u k F hF ↦ ?_).trans ?_
  · refine indicator_apply_le fun hω ↦ (indicator_of_mem ?_ _).ge
    rw [mem_ofPred_eq] at hω ⊢
    exact le_trans (by gcongr) hω
  · refine (lintegral_indicator_one_le _).trans ?_
    rw [Measure.restrict_apply' (ℱ.le u F hF), inter_comm]
    exact h.measure_inter_mul_le_norm_sub_le hc.le hF hη.le (by simp)
  · have hexp (k : ℕ) : ENNReal.ofReal (Real.exp (-(q * (k + n)))) =
        ENNReal.ofReal (Real.exp (-(q * k))) * ENNReal.ofReal (Real.exp (-(q * n))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add, neg_add]
    simp_rw [hexp, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [mul_assoc (ENNReal.ofReal A)]
    gcongr
    exact ENNReal.tsum_ofReal_exp_neg_mul_natCast_le hq

/-- **The lag does not see the level.** Let the increments of `M` have Bernstein tails given the
past, with a constant `c > 0`, and measurable norms. Let `S` be an adapted real process whose
expected number of visits to each interval `[z, z + 1)` is at most `N`, and with
`|S (u + n) - S u| ≤ a n + Θ ‖M (u + n) - M u‖`, `a ≥ 0`. Then for `s > 0` and `η > 0` with
`η (Θ + C (1 + (a + 1) / s)) ≤ 1`, the expected number of times `t` at which `S t` is above a level
`y` by less than the lag of `M` is at most `2 N A (1 + 1 / (c min η (η ^ 2))) ^ 2`, uniformly in
`y`. -/
theorem tsum_measure_le_and_lt_add_noiseLag_le (h : HasBernsteinIncrements ℱ M A c μ) (hc : 0 < c)
    (hM : ∀ u t, AEMeasurable (fun ω ↦ ‖M t ω - M u ω‖) μ) {S : ℕ → Ω → ℝ} (hS : Adapted ℱ S)
    {N : ℝ≥0∞} (hN : ∀ z, ∑' t, μ {ω | S t ω ∈ Ico z (z + 1)} ≤ N) {a Θ : ℝ} (ha : 0 ≤ a)
    (hSM : ∀ u n ω, |S (u + n) ω - S u ω| ≤ a * n + Θ * ‖M (u + n) ω - M u ω‖) (hs : 0 < s)
    {η : ℝ} (hη : 0 < η) (hη1 : η * (Θ + C * (1 + (a + 1) / s)) ≤ 1) (y : ℝ) :
    ∑' t, μ {ω | y ≤ S t ω ∧ S t ω < y + noiseLag C s M t ω} ≤
      2 * N * (ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min η (η ^ 2))⁻¹) ^ 2) := by
  set J : ℕ × ℕ → Set Ω := fun p ↦
    {ω | η * (|S p.1 ω - y| + p.2) ≤ ‖M (p.1 + p.2) ω - M p.1 ω‖}
  -- the time `u ≤ t` at which the lag is attained, and `n = t - u`
  have hsub (t : ℕ) : {ω | y ≤ S t ω ∧ S t ω < y + noiseLag C s M t ω} ⊆
      ⋃ p, if p.1 + p.2 = t then J p else ∅ := by
    rintro ω ⟨h1, h2⟩
    obtain ⟨u, hu, hω⟩ := lt_noiseLag_iff.1 (sub_lt_iff_lt_add'.2 h2)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    refine mem_iUnion.2 ⟨(u, n), ?_⟩
    rw [ite_eq_left rfl, mem_ofPred_eq]
    refine mul_abs_sub_add_le ha hs hη.le hη1 (hSM u n ω) h1 ?_ n.cast_nonneg (norm_nonneg _)
    push_cast at hω
    linarith
  calc ∑' t, μ {ω | y ≤ S t ω ∧ S t ω < y + noiseLag C s M t ω}
  _ ≤ ∑' t, ∑' p, if p.1 + p.2 = t then μ (J p) else 0 := by
    refine tsum_le_tsum fun t ↦ (measure_mono (hsub t)).trans ((measure_iUnion_le _).trans_eq ?_)
    exact tsum_congr fun p ↦ by split_ifs <;> simp
  _ = ∑' p, μ (J p) := by
    rw [tsum_comm]
    exact tsum_congr fun p ↦ tsum_ite_eq' _ _
  _ = ∑' n, ∑' u, μ (J (u, n)) := by rw [tsum_prod', tsum_comm]
  _ ≤ ∑' n : ℕ, 2 * N * (ENNReal.ofReal A * ENNReal.ofReal (1 + (c * min η (η ^ 2))⁻¹) *
        ENNReal.ofReal (Real.exp (-(c * min η (η ^ 2) * n)))) :=
    tsum_le_tsum fun n ↦ h.tsum_measure_mul_abs_sub_add_le_norm_sub_le hc hM hS hN hη y n
  _ ≤ _ := by
    simp_rw [ENNReal.tsum_mul_left]
    rw [sq (ENNReal.ofReal _), ← mul_assoc (ENNReal.ofReal A)]
    gcongr
    exact ENNReal.tsum_ofReal_exp_neg_mul_natCast_le (by positivity)

end HasBernsteinIncrements

end LMLExplore
