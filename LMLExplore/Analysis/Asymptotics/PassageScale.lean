/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Asymptotics.RegularVariation.Basic
import LMLExplore.Analysis.Asymptotics.RegularVariation.UniformConvergence
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The scale of the passage times of a sequence with a drift

Consider a sequence that is equal to `n * d` up to terms of order `r n`, with `d > 0` and `r n`
negligible in front of `n`. It passes a high level `b` near the time `b / d`, and the error on this
time is of order `r ⌈b / d⌉ / d`: at the time `b / d + y * r ⌈b / d⌉ / d` the drift is above the
level by `y * r ⌈b / d⌉`, which is `y * r n` up to a factor that tends to `1`. This file defines
this scale and proves the limits that make this argument precise. For instance, `r n = √n` for a
random walk whose increments have the mean `d` and a finite variance.

## Main definitions

* `Asymptotics.IsNormalizingSequence r`: the sequence `r` is nondecreasing, positive at the positive
  integers, tends to infinity, is negligible in front of `n`, and has asymptotically equal values at
  asymptotically equal integers.
* `Asymptotics.passageScale r d b`: the scale `r ⌈b / d⌉ / d`.

## Main statements

* `Asymptotics.IsRegularlyVarying.isNormalizingSequence`: the values at the integers of a function
  that is regularly varying of index `ρ ∈ (0, 1)` at infinity form a normalizing sequence, if they
  are nondecreasing and positive. `Asymptotics.isNormalizingSequence_rpow` and
  `Asymptotics.isNormalizingSequence_sqrt` are the cases of `n ^ β` and `√n`.
* `Asymptotics.IsNormalizingSequence.tendsto_natCast_div`: for a normalizing sequence `r`, the ratio
  `n / r n` tends to infinity.
* `Asymptotics.IsNormalizingSequence.tendsto_passageScale` and
  `Asymptotics.IsNormalizingSequence.tendsto_passageScale_div`: the scale tends to infinity, and is
  negligible in front of `b / d`.
* `Asymptotics.IsNormalizingSequence.tendsto_natFloor_sub_div_passageScale` and
  `Asymptotics.IsNormalizingSequence.tendsto_natCeil_sub_div_passageScale`: the integers next to
  `b / d + y * passageScale r d b` are at the distance `(y + o(1)) * passageScale r d b` of `b / d`.
* `Asymptotics.IsNormalizingSequence.tendsto_mul_sub_add_div`: for such integers `n b`,
  `(n b * d - b + t b) / r (n b)` tends to `y`, if `t b` is negligible in front of
  `passageScale r d b`.
* `Asymptotics.isEquivalent_passageScale_rpow`, `Asymptotics.isEquivalent_passageScale_sqrt`: for
  `r n = n ^ β` the scale is equivalent to `b ^ β / d ^ (β + 1)`, and for `r n = √n` to
  `√b / d ^ (3 / 2)`.

## Implementation notes

This file is adapted from `EValuesResearch/Results/SecondOrderRate/{Basic,Scale,SqrtScale}.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 60.
-/

public section

open Filter
open scoped Topology

namespace Asymptotics

variable {r : ℕ → ℝ} {d y : ℝ}

/-! ### Normalizing sequences -/

/-- A sequence `r` of real numbers is a **normalizing sequence** if it is nondecreasing, positive at
the positive integers, tends to infinity, is negligible in front of `n`, and if
`r (u k) / r (v k) → 1` for all the sequences of integers `u k, v k → ∞` with `u k / v k → 1`
[EVR26, Note 60]. The powers `n ^ β` for `0 < β < 1` are examples
(`Asymptotics.isNormalizingSequence_rpow`). -/
structure IsNormalizingSequence (r : ℕ → ℝ) : Prop where
  /-- A normalizing sequence is nondecreasing. -/
  monotone : Monotone r
  /-- A normalizing sequence is positive at the positive integers. -/
  pos : ∀ n ≠ 0, 0 < r n
  /-- A normalizing sequence tends to infinity. -/
  tendsto_atTop : Tendsto r atTop atTop
  /-- A normalizing sequence is negligible in front of `n`. -/
  tendsto_div : Tendsto (fun n ↦ r n / n) atTop (𝓝 0)
  /-- A normalizing sequence has asymptotically equal values at asymptotically equal integers. -/
  tendsto_ratio : ∀ u v : ℕ → ℕ, Tendsto u atTop atTop → Tendsto v atTop atTop →
    Tendsto (fun k ↦ (u k : ℝ) / v k) atTop (𝓝 1) →
      Tendsto (fun k ↦ r (u k) / r (v k)) atTop (𝓝 1)

/-- A normalizing sequence has asymptotically equal values at asymptotically equal integers, along
any filter. -/
lemma IsNormalizingSequence.tendsto_comp_div {ι : Type*} {l : Filter ι}
    (hr : IsNormalizingSequence r) {u v : ι → ℕ} (hu : Tendsto u l atTop) (hv : Tendsto v l atTop)
    (huv : Tendsto (fun i ↦ (u i : ℝ) / v i) l (𝓝 1)) :
    Tendsto (fun i ↦ r (u i) / r (v i)) l (𝓝 1) := by
  -- It suffices to consider the filter of the pairs of large integers with a ratio close to `1`,
  -- which is countably generated.
  have h : Tendsto (fun p : ℕ × ℕ ↦ r p.1 / r p.2)
      ((atTop ×ˢ atTop) ⊓ comap (fun p : ℕ × ℕ ↦ (p.1 : ℝ) / p.2) (𝓝 1)) (𝓝 1) := by
    refine tendsto_of_seq_tendsto fun x hx ↦ ?_
    obtain ⟨hx1, hx2⟩ := tendsto_inf.1 hx
    exact hr.tendsto_ratio _ _ (tendsto_fst.comp hx1) (tendsto_snd.comp hx1)
      (tendsto_comap_iff.1 hx2)
  exact h.comp (tendsto_inf.2 ⟨hu.prodMk hv, tendsto_comap_iff.2 huv⟩)

/-- The ratio `n / r n` tends to infinity, for a normalizing sequence `r`. -/
lemma IsNormalizingSequence.tendsto_natCast_div (hr : IsNormalizingSequence r) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / r n) atTop atTop := by
  have h : Tendsto (fun n : ℕ ↦ r n / n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr.tendsto_div, (eventually_ne_atTop 0).mono fun n hn ↦
      div_pos (hr.pos n hn) (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))⟩
  refine h.inv_tendsto_nhdsGT_zero.congr fun n ↦ ?_
  rw [Pi.inv_apply, inv_div]

/-- The values at the integers of a function that is regularly varying of index `ρ ∈ (0, 1)` at
infinity form a normalizing sequence, if they are nondecreasing and positive at the positive
integers. -/
theorem IsRegularlyVarying.isNormalizingSequence {f : ℝ → ℝ} {ρ : ℝ}
    (hf : IsRegularlyVarying f ρ atTop) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hmono : Monotone fun n : ℕ ↦ f n) (hpos : ∀ n : ℕ, n ≠ 0 → 0 < f n) :
    IsNormalizingSequence fun n ↦ f n where
  monotone := hmono
  pos := hpos
  tendsto_atTop := (hf.tendsto_atTop hρ0).comp tendsto_natCast_atTop_atTop
  tendsto_div := by
    have h := ((isRegularlyVarying_rpow 1 (eventually_gt_atTop 0)).div hf).tendsto_atTop
      (sub_pos.2 hρ1)
    refine (h.inv_tendsto_atTop.comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp
  tendsto_ratio u v _ hv huv := by
    simpa using hf.tendsto_comp_div (tendsto_natCast_atTop_atTop.comp hv) one_pos huv

/-- The powers `n ^ β`, for `0 < β < 1`, form a normalizing sequence. -/
lemma isNormalizingSequence_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsNormalizingSequence fun n ↦ (n : ℝ) ^ β :=
  (isRegularlyVarying_rpow β (eventually_gt_atTop 0)).isNormalizingSequence hβ0 hβ1
    (fun _ _ h ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 h) hβ0.le)
    fun n hn ↦ by positivity

/-- The square roots `√n` form a normalizing sequence. -/
lemma isNormalizingSequence_sqrt : IsNormalizingSequence fun n ↦ √(n : ℝ) := by
  simpa only [Real.sqrt_eq_rpow] using
    isNormalizingSequence_rpow (β := 1 / 2) (by norm_num) (by norm_num)

/-! ### The scale of the passage times -/

/-- The scale `r ⌈b / d⌉ / d` of the time at which a sequence equal to `n * d` up to terms of order
`r n` passes the level `b` [EVR26, Note 60]. -/
noncomputable def passageScale (r : ℕ → ℝ) (d b : ℝ) : ℝ := r ⌈b / d⌉₊ / d

lemma passageScale_def (r : ℕ → ℝ) (d b : ℝ) : passageScale r d b = r ⌈b / d⌉₊ / d := (rfl)

/-- The integer `⌈b / d⌉` tends to infinity with `b`. -/
private lemma tendsto_natCeil_div_atTop (hd : 0 < d) :
    Tendsto (fun b : ℝ ↦ ⌈b / d⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_div_const hd)

/-- The integer `⌈b / d⌉` is equivalent to `b / d`. -/
private lemma tendsto_natCeil_div_div (hd : 0 < d) :
    Tendsto (fun b : ℝ ↦ (⌈b / d⌉₊ : ℝ) / (b / d)) atTop (𝓝 1) :=
  (tendsto_nat_ceil_div_atTop (R := ℝ)).comp (tendsto_id.atTop_div_const hd)

namespace IsNormalizingSequence

/-- The scale of the passage times tends to infinity. -/
lemma tendsto_passageScale (hr : IsNormalizingSequence r) (hd : 0 < d) :
    Tendsto (passageScale r d) atTop atTop :=
  (hr.tendsto_atTop.comp (tendsto_natCeil_div_atTop hd)).atTop_div_const hd

/-- The scale of the passage times is positive at every positive level. -/
lemma passageScale_pos (hr : IsNormalizingSequence r) (hd : 0 < d) {b : ℝ} (hb : 0 < b) :
    0 < passageScale r d b :=
  div_pos (hr.pos _ (Nat.ceil_pos.2 (div_pos hb hd)).ne') hd

/-- The scale of the passage times is negligible in front of `b / d`. -/
lemma tendsto_passageScale_div (hr : IsNormalizingSequence r) (hd : 0 < d) :
    Tendsto (fun b ↦ passageScale r d b / (b / d)) atTop (𝓝 0) := by
  have h := ((hr.tendsto_div.comp (tendsto_natCeil_div_atTop hd)).mul
    (tendsto_natCeil_div_div hd)).div_const d
  rw [zero_mul, zero_div] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_natCeil_div_atTop hd).eventually_ne_atTop 0,
    eventually_gt_atTop 0] with b hb hb0
  have hb' : (⌈b / d⌉₊ : ℝ) ≠ 0 := by exact_mod_cast hb
  simp only [Function.comp_apply, passageScale]
  field_simp

/-- For every real `y`, the time `b / d + y * passageScale r d b` tends to infinity. -/
lemma tendsto_add_mul_passageScale (hr : IsNormalizingSequence r) (hd : 0 < d) (y : ℝ) :
    Tendsto (fun b ↦ b / d + y * passageScale r d b) atTop atTop := by
  have h : Tendsto (fun b ↦ 1 + y * (passageScale r d b / (b / d))) atTop (𝓝 1) := by
    simpa using ((hr.tendsto_passageScale_div hd).const_mul y).const_add 1
  refine ((tendsto_id.atTop_div_const hd).atTop_mul_pos one_pos h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  simp only [id_eq]
  field_simp

/-- The integer part of `b / d + y * passageScale r d b` is at the distance
`(y + o(1)) * passageScale r d b` of `b / d`. -/
lemma tendsto_natFloor_sub_div_passageScale (hr : IsNormalizingSequence r) (hd : 0 < d) (y : ℝ) :
    Tendsto (fun b ↦ ((⌊b / d + y * passageScale r d b⌋₊ : ℝ) - b / d) / passageScale r d b)
      atTop (𝓝 y) := by
  have h0 : Tendsto (fun b ↦ y - (passageScale r d b)⁻¹) atTop (𝓝 y) := by
    simpa using ((hr.tendsto_passageScale hd).inv_tendsto_atTop).const_sub y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [(hr.tendsto_passageScale hd).eventually_gt_atTop 0] with b hb
    rw [le_div_iff₀ hb, sub_mul, inv_mul_cancel₀ hb.ne']
    linarith [Nat.lt_floor_add_one (b / d + y * passageScale r d b)]
  · filter_upwards [(hr.tendsto_passageScale hd).eventually_gt_atTop 0,
      (hr.tendsto_add_mul_passageScale hd y).eventually_ge_atTop 0] with b hb hb'
    rw [div_le_iff₀ hb]
    linarith [Nat.floor_le hb']

/-- The smallest integer above `b / d + y * passageScale r d b` is at the distance
`(y + o(1)) * passageScale r d b` of `b / d`. -/
lemma tendsto_natCeil_sub_div_passageScale (hr : IsNormalizingSequence r) (hd : 0 < d) (y : ℝ) :
    Tendsto (fun b ↦ ((⌈b / d + y * passageScale r d b⌉₊ : ℝ) - b / d) / passageScale r d b)
      atTop (𝓝 y) := by
  have h0 : Tendsto (fun b ↦ y + (passageScale r d b)⁻¹) atTop (𝓝 y) := by
    simpa using ((hr.tendsto_passageScale hd).inv_tendsto_atTop).const_add y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [(hr.tendsto_passageScale hd).eventually_gt_atTop 0] with b hb
    rw [le_div_iff₀ hb]
    linarith [Nat.le_ceil (b / d + y * passageScale r d b)]
  · filter_upwards [(hr.tendsto_passageScale hd).eventually_gt_atTop 0,
      (hr.tendsto_add_mul_passageScale hd y).eventually_ge_atTop 0] with b hb hb'
    rw [div_le_iff₀ hb, add_mul, inv_mul_cancel₀ hb.ne']
    linarith [Nat.ceil_lt_add_one hb']

variable {n : ℝ → ℕ}

/-- Integers `n b` at the distance `(y + o(1)) * passageScale r d b` of `b / d` are equivalent to
`b / d`. -/
lemma tendsto_natCast_div_of_tendsto (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hn : Tendsto (fun b ↦ ((n b : ℝ) - b / d) / passageScale r d b) atTop (𝓝 y)) :
    Tendsto (fun b ↦ (n b : ℝ) / (b / d)) atTop (𝓝 1) := by
  have h := (hn.mul (hr.tendsto_passageScale_div hd)).const_add 1
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have := hr.passageScale_pos hd hb
  field_simp
  ring

/-- Integers `n b` at the distance `(y + o(1)) * passageScale r d b` of `b / d` tend to infinity. -/
lemma tendsto_atTop_of_tendsto (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hn : Tendsto (fun b ↦ ((n b : ℝ) - b / d) / passageScale r d b) atTop (𝓝 y)) :
    Tendsto n atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  exact (tendsto_id.atTop_div_const hd).num one_pos (hr.tendsto_natCast_div_of_tendsto hd hn)

/-- A normalizing sequence has asymptotically the value `r ⌈b / d⌉` at the integers `n b` at the
distance `(y + o(1)) * passageScale r d b` of `b / d`. -/
lemma tendsto_comp_div_natCeil (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hn : Tendsto (fun b ↦ ((n b : ℝ) - b / d) / passageScale r d b) atTop (𝓝 y)) :
    Tendsto (fun b ↦ r (n b) / r ⌈b / d⌉₊) atTop (𝓝 1) := by
  refine hr.tendsto_comp_div (hr.tendsto_atTop_of_tendsto hd hn) (tendsto_natCeil_div_atTop hd) ?_
  have h := (hr.tendsto_natCast_div_of_tendsto hd hn).div (tendsto_natCeil_div_div hd) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by positivity)]

/-- At the integers `n b` at the distance `(y + o(1)) * passageScale r d b` of `b / d`, the drift
`n b * d` is above the level `b` by `(y + o(1)) * r (n b)`. This holds up to a term `t b` that is
negligible in front of the scale. -/
lemma tendsto_mul_sub_add_div (hr : IsNormalizingSequence r) (hd : 0 < d)
    (hn : Tendsto (fun b ↦ ((n b : ℝ) - b / d) / passageScale r d b) atTop (𝓝 y)) {t : ℝ → ℝ}
    (ht : Tendsto (fun b ↦ t b / passageScale r d b) atTop (𝓝 0)) :
    Tendsto (fun b ↦ (n b * d - b + t b) / r (n b)) atTop (𝓝 y) := by
  have h := (hn.add (ht.div_const d)).div (hr.tendsto_comp_div_natCeil hd hn) one_ne_zero
  rw [zero_div, add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [(hr.tendsto_atTop_of_tendsto hd hn).eventually_ne_atTop 0,
    (tendsto_natCeil_div_atTop hd).eventually_ne_atTop 0] with b hnb hNb
  have h1 := (hr.pos _ hnb).ne'
  have h2 := (hr.pos _ hNb).ne'
  simp only [Pi.div_apply, passageScale]
  field_simp

end IsNormalizingSequence

/-! ### The scale of the powers -/

/-- For `r n = n ^ β`, the scale of the passage times is equivalent to `b ^ β / d ^ (β + 1)`. -/
lemma isEquivalent_passageScale_rpow (hd : 0 < d) (β : ℝ) :
    passageScale (fun n ↦ (n : ℝ) ^ β) d ~[atTop] fun b ↦ b ^ β / d ^ (β + 1) := by
  refine (isEquivalent_iff_tendsto_one ?_).2 ?_
  · filter_upwards [eventually_gt_atTop 0] with b hb
    positivity
  have h := (tendsto_natCeil_div_div hd).rpow_const (p := β) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have h1 : 0 < b ^ β := by positivity
  have h2 : 0 < d ^ β := by positivity
  rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity), Real.div_rpow hb.le hd.le, Pi.div_apply,
    passageScale, Real.rpow_add_one hd.ne']
  field_simp

/-- For `r n = √n`, the scale of the passage times is equivalent to `√b / d ^ (3 / 2)`. -/
lemma isEquivalent_passageScale_sqrt (hd : 0 < d) :
    passageScale (fun n ↦ √(n : ℝ)) d ~[atTop] fun b ↦ √b / d ^ (3 / 2 : ℝ) := by
  have h := isEquivalent_passageScale_rpow hd (1 / 2)
  norm_num at h
  simpa only [Real.sqrt_eq_rpow] using h

end Asymptotics
