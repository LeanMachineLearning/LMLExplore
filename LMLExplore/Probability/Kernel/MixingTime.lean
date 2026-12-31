/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Kernel.Dobrushin
public import TauCeti.Probability.MarkovChain.Mixing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import LMLExplore.Analysis.SpecialFunctions.Log.Base

/-!
# Mixing times of Markov kernels

For a Markov kernel `κ : Kernel α α` and a probability measure `π` (in the statements below, an
invariant one), the *distance to stationarity* at time `t` is
`d(t) = ⨆ x, tvDist ((κ ^ t) x) π / 2`, and the *mixing time* at level `ε` is
`t_mix(ε) = inf {t | d(t) ≤ ε}`, a value in `ℕ∞` that is `⊤` when no time works.

The distance to stationarity is nonincreasing in time and is comparable to the Dobrushin
coefficient of the `t`-step kernel: `d(t) ≤ δ(κ ^ t) ≤ 2 * d(t)`. The submultiplicativity of the
Dobrushin coefficient then gives `d((ℓ + 1) * s) ≤ d(s) * (2 * d(s)) ^ ℓ`, from which the two
standard consequences of a finite mixing time `t_mix(1/4)` follow:
* `t_mix(ε) ≤ ⌈log₂ (1 / ε)⌉ * t_mix(1/4)` for every `ε > 0`;
* `tvDist ((κ ^ t) x) π ≤ 2⁻¹ ^ ⌊t / t_mix(1/4)⌋` for every `t ≥ t_mix(1/4)`.

These quantify the convergence to equilibrium of Markov chains, and they are the form in which
the mixing of the state chains of Markov decision processes enters the comparison of discounted
and average rewards and the analysis of temporal-difference learning along a trajectory.

The distance to stationarity and the mixing time are Tau Ceti's
`ProbabilityTheory.Kernel.tvToStationary κ π t` and `ProbabilityTheory.Kernel.mixingTime κ π ε`.
Tau Ceti proves most of their properties on a finite state space. The statements below hold on
every measurable space, for an invariant probability measure.

## Main statements

* `ProbabilityTheory.Kernel.tvToStationary_le_tvContraction`,
  `ProbabilityTheory.Kernel.tvContraction_le_two_mul_tvToStationary`:
  `d(t) ≤ δ(κ ^ t) ≤ 2 * d(t)`.
* `ProbabilityTheory.Kernel.antitone_tvToStationary`: `d` is nonincreasing.
* `ProbabilityTheory.Kernel.tvToStationary_succ_mul_le`:
  `d((ℓ + 1) * s) ≤ d(s) * (2 * d(s)) ^ ℓ`.
* `ProbabilityTheory.Kernel.Invariant.mixingTime_le_iff`: `t_mix(ε) ≤ t ↔ d(t) ≤ ε`.
* `ProbabilityTheory.Kernel.Invariant.mixingTime_le_ceil_logb_mul`:
  `t_mix(ε) ≤ ⌈log₂ ε⁻¹⌉ * t_mix(1/4)`.
* `ProbabilityTheory.Kernel.tvDist_pow_apply_le_inv_two_pow_div_mixingTime`: geometric
  convergence at the rate `2⁻¹` per mixing time `t_mix(1/4)`.
* `ProbabilityTheory.Kernel.mixingTime_lt_top_of_tvContraction_pow_lt_one`: a kernel with
  `δ(κ ^ m) < 1` has finite mixing times at every positive level.

## References

* [D. A. Levin, Y. Peres and E. L. Wilmer, *Markov chains and mixing times*, 2nd edition,
  2017][LPW17], §§4.4–4.5: (4.22), (4.30), Lemmas 4.10–4.11 and (4.29)–(4.34)
* [Y. Jin and A. Sidford, *Towards tight bounds on the sample complexity of average-reward
  MDPs*, 2021][JS21], Lemma 1
-/

public section

open MeasureTheory Set Filter

namespace ProbabilityTheory.Kernel

variable {α : Type*} {mα : MeasurableSpace α} {κ : Kernel α α} {π : Measure α}

/-! ### The distance to stationarity -/

/-- A bound `c ≥ 0` on the total variation distances `tvDist ((κ ^ t) x) π / 2` bounds the
distance to stationarity. -/
lemma tvToStationary_le {c : ℝ} {t : ℕ} (hc : 0 ≤ c)
    (h : ∀ x, tvDist ((κ ^ t) x) π ≤ 2 * c) :
    tvToStationary κ π t ≤ c := by
  rw [tvToStationary_def]
  exact Real.iSup_le (fun x ↦ by linarith [h x]) hc

section Markov

variable [IsMarkovKernel κ] [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in
/-- The `t`-step law from any starting point is within twice the distance to stationarity of
`π`. -/
lemma tvDist_pow_apply_le_two_mul_tvToStationary (t : ℕ) (x : α) :
    tvDist ((κ ^ t) x) π ≤ 2 * tvToStationary κ π t := by
  linarith [κ.tvDist_pow_apply_div_two_le_tvToStationary_of_isFiniteKernel (π := π) (t := t) x]

omit [IsProbabilityMeasure π] in
/-- `d(t) ≤ c` if and only if `tvDist ((κ ^ t) x) π ≤ 2 * c` for every `x`, for every
`c ≥ 0`. -/
lemma tvToStationary_le_iff_of_nonneg {c : ℝ} {t : ℕ} (hc : 0 ≤ c) :
    tvToStationary κ π t ≤ c ↔ ∀ x, tvDist ((κ ^ t) x) π ≤ 2 * c :=
  ⟨fun h x ↦ (tvDist_pow_apply_le_two_mul_tvToStationary t x).trans (by linarith),
    tvToStationary_le hc⟩

/-- `δ(κ ^ t) ≤ 2 * d(t)`: two `t`-step laws are close when both are close to `π`. -/
theorem tvContraction_le_two_mul_tvToStationary (t : ℕ) :
    tvContraction (κ ^ t) ≤ 2 * tvToStationary κ π t := by
  refine tvContraction_le (mul_nonneg zero_le_two tvToStationary_nonneg) fun x y ↦ ?_
  have := tvDist_triangle ((κ ^ t) x) π ((κ ^ t) y)
  rw [tvDist_comm π] at this
  linarith [tvDist_pow_apply_le_two_mul_tvToStationary (κ := κ) (π := π) t x,
    tvDist_pow_apply_le_two_mul_tvToStationary (κ := κ) (π := π) t y]

variable (hπ : κ.Invariant π)
include hπ

/-- `d(t) ≤ δ(κ ^ t)` for an invariant probability measure `π`. -/
theorem tvToStationary_le_tvContraction (t : ℕ) :
    tvToStationary κ π t ≤ tvContraction (κ ^ t) :=
  tvToStationary_le (tvContraction_nonneg _) (tvDist_pow_apply_le_two_mul_tvContraction hπ t)

/-- `d(t + s) ≤ δ(κ ^ t) * d(s)` for an invariant probability measure `π`. -/
theorem Invariant.tvToStationary_add_le (t s : ℕ) :
    tvToStationary κ π (t + s) ≤ tvContraction (κ ^ t) * tvToStationary κ π s := by
  refine tvToStationary_le
    (mul_nonneg (tvContraction_nonneg _) (tvToStationary_nonneg)) fun x ↦ ?_
  -- `(κ ^ (t + s)) x = κ ^ t ∘ₘ (κ ^ s) x` and `π = κ ^ t ∘ₘ π`
  have h := tvDist_comp_right_le_tvContraction_mul (μ := (κ ^ s) x) (ν := π) (by simp) (κ ^ t)
  rw [(hπ.pow t).def, ← comp_apply, ← Kernel.pow_add] at h
  have := tvDist_pow_apply_le_two_mul_tvToStationary (κ := κ) (π := π) s x
  nlinarith [tvContraction_nonneg (κ ^ t)]

/-- The distance to stationarity from an invariant probability measure is nonincreasing. -/
theorem antitone_tvToStationary : Antitone (tvToStationary κ π) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  rw [add_comm]
  exact (hπ.tvToStationary_add_le 1 t).trans
    (mul_le_of_le_one_left (tvToStationary_nonneg) tvContraction_le_one)

/-- `d((ℓ + 1) * s) ≤ d(s) * (2 * d(s)) ^ ℓ` for an invariant probability measure `π`. -/
theorem tvToStationary_succ_mul_le (ℓ s : ℕ) :
    tvToStationary κ π ((ℓ + 1) * s) ≤
      tvToStationary κ π s * (2 * tvToStationary κ π s) ^ ℓ := by
  have h := hπ.tvToStationary_add_le (s * ℓ) s
  rw [show s * ℓ + s = (ℓ + 1) * s by ring, pow_mul] at h
  refine h.trans ?_
  rw [mul_comm]
  gcongr
  · exact tvToStationary_nonneg
  · exact (tvContraction_pow_le _ _).trans (pow_le_pow_left₀ (tvContraction_nonneg _)
      (tvContraction_le_two_mul_tvToStationary s) ℓ)

/-- If `d(s) ≤ 1 / 4`, then `d(ℓ * s) ≤ 2⁻¹ ^ (ℓ + 1)` for every `ℓ ≥ 1`. -/
theorem tvToStationary_mul_le_inv_two_pow {s : ℕ} (hs : tvToStationary κ π s ≤ 1 / 4)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    tvToStationary κ π (ℓ * s) ≤ 2⁻¹ ^ (ℓ + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
  have h0 := tvToStationary_nonneg (κ := κ) (π := π) (t := s)
  refine (tvToStationary_succ_mul_le hπ k s).trans ?_
  calc tvToStationary κ π s * (2 * tvToStationary κ π s) ^ k
      ≤ 1 / 4 * (1 / 2) ^ k := by gcongr; linarith
    _ = 2⁻¹ ^ (k + 1 + 1) := by rw [pow_succ, pow_succ]; ring

/-- **Geometric convergence**: if `d(s) ≤ 1 / 4` and `s ≤ t`, then
`tvDist ((κ ^ t) x) π ≤ 2⁻¹ ^ (t / s)`. -/
theorem tvDist_pow_apply_le_inv_two_pow_div {s t : ℕ} (hs : tvToStationary κ π s ≤ 1 / 4)
    (hst : s ≤ t) (x : α) :
    tvDist ((κ ^ t) x) π ≤ 2⁻¹ ^ (t / s) := by
  refine (tvDist_pow_apply_le_two_mul_tvToStationary t x).trans ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · -- `d(t) ≤ d(0) ≤ 1 / 4`
    have := antitone_tvToStationary hπ (Nat.zero_le t)
    rw [Nat.div_zero, _root_.pow_zero]
    linarith
  · -- `d(t) ≤ d((t / s) * s) ≤ 2⁻¹ ^ (t / s + 1)`
    have hℓ : t / s ≠ 0 := (Nat.div_pos hst hs0).ne'
    have := (antitone_tvToStationary hπ (Nat.div_mul_le_self t s)).trans
      (tvToStationary_mul_le_inv_two_pow hπ hs hℓ)
    rw [pow_succ] at this
    linarith

end Markov

/-! ### Mixing times -/

/-- At a finite mixing time `s = t_mix(ε)`, the distance to stationarity is at most `ε`: the
infimum defining the mixing time is attained. -/
lemma tvToStationary_le_of_mixingTime_eq {ε : ℝ} {s : ℕ} (hs : mixingTime κ π ε = s) :
    tvToStationary κ π s ≤ ε := by
  rw [mixingTime_def, iInf_subtype'] at hs
  obtain ⟨⟨⟨t, ht⟩, h⟩, -⟩ := ENat.iInf_eq_natCast_iff.1 hs
  exact Nat.cast_injective h ▸ ht

variable [IsMarkovKernel κ] [IsProbabilityMeasure π]

/-- For a Markov kernel and an invariant probability measure, `t_mix(ε) ≤ t` if and only if
`d(t) ≤ ε`. -/
theorem Invariant.mixingTime_le_iff (hπ : κ.Invariant π) {ε : ℝ} {t : ℕ} :
    mixingTime κ π ε ≤ t ↔ tvToStationary κ π t ≤ ε := by
  refine ⟨fun h ↦ ?_, mixingTime_le_of_tvToStationary_le⟩
  -- the mixing time is a finite `s ≤ t` with `d(s) ≤ ε`, and `d` is nonincreasing
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 (h.trans_lt (ENat.natCast_lt_top t)).ne
  exact (antitone_tvToStationary hπ (by exact_mod_cast hs ▸ h)).trans
    (tvToStationary_le_of_mixingTime_eq hs.symm)

/-- `t_mix(ε) ≤ ⌈log₂ ε⁻¹⌉ * t_mix(1/4)` for every `ε > 0`. -/
theorem Invariant.mixingTime_le_ceil_logb_mul (hπ : κ.Invariant π) {ε : ℝ} (hε : 0 < ε) :
    mixingTime κ π ε ≤ ⌈Real.logb 2 ε⁻¹⌉₊ * mixingTime κ π (1 / 4) := by
  set ℓ := ⌈Real.logb 2 ε⁻¹⌉₊
  rcases eq_or_ne ℓ 0 with hℓ | hℓ
  · -- `ε ≥ 1`, and `d(0) ≤ 1 ≤ ε`
    rw [hℓ, Nat.cast_zero, zero_mul, ← Nat.cast_zero, hπ.mixingTime_le_iff]
    have hlog : Real.logb 2 ε⁻¹ ≤ 0 := Nat.ceil_eq_zero.1 hℓ
    have h1 : 1 ≤ ε := by
      rw [Real.logb_nonpos_iff one_lt_two (inv_pos.2 hε), inv_le_one₀ hε] at hlog
      exact hlog
    exact tvToStationary_le_one.trans h1
  obtain h | ⟨s, hs⟩ : mixingTime κ π (1 / 4) = ⊤ ∨ ∃ s : ℕ, mixingTime κ π (1 / 4) = s := by
    cases mixingTime κ π (1 / 4) using ENat.recTopCoe <;> simp
  · rw [h, ENat.mul_top (by exact_mod_cast hℓ)]
    exact le_top
  -- `d(ℓ * s) ≤ 2⁻¹ ^ (ℓ + 1) ≤ 2⁻¹ ^ ℓ ≤ ε`
  have hpow : (2⁻¹ : ℝ) ^ ℓ ≤ ε := Real.inv_pow_natCeil_logb_inv_le one_lt_two hε
  have hd : tvToStationary κ π (ℓ * s) ≤ ε := by
    refine (tvToStationary_mul_le_inv_two_pow hπ (tvToStationary_le_of_mixingTime_eq hs)
      hℓ).trans (le_trans ?_ hpow)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ ℓ)
  rw [hs]
  exact_mod_cast mixingTime_le_of_tvToStationary_le hd

/-- **Geometric convergence at the mixing time**: `tvDist ((κ ^ t) x) π ≤ 2⁻¹ ^ (t / s)` for every
`t ≥ s`, when `s = t_mix(1/4)` is finite. -/
theorem tvDist_pow_apply_le_inv_two_pow_div_mixingTime (hπ : κ.Invariant π) {s t : ℕ}
    (hs : mixingTime κ π (1 / 4) = s) (hst : s ≤ t) (x : α) :
    tvDist ((κ ^ t) x) π ≤ 2⁻¹ ^ (t / s) :=
  tvDist_pow_apply_le_inv_two_pow_div hπ (tvToStationary_le_of_mixingTime_eq hs) hst x

/-- If `δ(κ ^ m) < 1` for some `m`, the mixing times from an invariant probability measure are
finite at every positive level. -/
theorem mixingTime_lt_top_of_tvContraction_pow_lt_one (hπ : κ.Invariant π) {m : ℕ}
    (hm : tvContraction (κ ^ m) < 1) {ε : ℝ} (hε : 0 < ε) :
    mixingTime κ π ε < ⊤ := by
  obtain ⟨t, ht⟩ := ((tendsto_tvContraction_pow κ hm).eventually (gt_mem_nhds hε)).exists
  exact (mixingTime_le_of_tvToStationary_le
    ((tvToStationary_le_tvContraction hπ t).trans ht.le)).trans_lt (ENat.natCast_lt_top t)

end ProbabilityTheory.Kernel
