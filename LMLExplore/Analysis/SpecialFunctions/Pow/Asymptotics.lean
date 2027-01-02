/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Powers near `0` from above, powers of the natural numbers, and bounds by powers

A complement to `Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean`.

For `t > 0`, the power `x ↦ x ^ t` maps small positive numbers to small positive numbers. It
reparametrizes statements that hold for all small enough `δ > 0`, such as the asymptotic bounds of
fixed-confidence identification at small confidence levels, by the confidence level `δ ^ t`.

Along the natural numbers, constants are `o(n)`, constants and `log n` are `o(√n)`, `√n = o(n)`,
and for a sequence `f n = o(n)` and constants `c` and `d`, `c √(d f n) = o(√n)`. These are the
growth rates of the slacks of the sample complexity bounds of sequential algorithms, which must be
`o(n)` for asymptotic optimality.

A function `f = O(y ^ p)` at infinity that is monotone on `[X, ∞)`, with `X > 0`, is at most a
multiple of `y ^ p` on all of `[X, ∞)`.

## Main statements

* `Real.tendsto_rpow_nhdsGT_zero`: for `t > 0`, `x ^ t → 0⁺` as `x → 0⁺`.
* `Real.eventually_le_mul_ofReal_log_of_rpow_inv`: bounds `f (δ ^ (1 / s)) ≤ c' log (1 / δ)` for
  every `c' > t` and `s > 1` give `f δ ≤ c log (1 / δ)` for every `c > t`.
* `Real.tendsto_rpow_div_log_atTop`: `x ^ r / log x → ∞` as `x → ∞` for `r > 0`.
* `Real.eventually_atTop_natCeil_mul_le_mul`, `Real.eventually_natCeil_mul_le_mul`: for
  `0 ≤ a < c`, `⌈a x⌉₊ ≤ c x` for all large real `x`, respectively for all large integers.
* `Real.tendsto_natCeil_mul_div_log`, `Real.tendsto_sqrt_natCeil_mul_div_log`:
  `⌈c n⌉₊ / log n → ∞` and `√⌈c n⌉₊ / log n → ∞` as `n → ∞` for `c > 0`.
* `Real.isLittleO_const_natCast`: constants are `o(n)`.
* `Real.isLittleO_const_sqrt_natCast`, `Real.isLittleO_log_natCast_sqrt_natCast`: constants and
  `log n` are `o(√n)`.
* `Real.isLittleO_sqrt_natCast_natCast`: `√n = o(n)`.
* `Real.isLittleO_mul_sqrt_mul_sqrt_natCast`: if `f n = o(n)`, then `c √(d f n) = o(√n)`.
* `Asymptotics.IsBigO.exists_forall_le_mul_rpow`: if `f = O(y ^ p)` at infinity is monotone on
  `[X, ∞)`, with `X > 0`, then `f y ≤ K * y ^ p` for all `y ≥ X`.
-/

public section

open Filter Set Asymptotics

open scoped Topology ENNReal NNReal

namespace Real

/-- For `t > 0`, `x ^ t` tends to `0` from above as `x` does. -/
theorem tendsto_rpow_nhdsGT_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ x ^ t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦
    rpow_pos_of_pos hx t⟩
  simpa [zero_rpow ht.ne'] using
    ((continuousAt_rpow_const 0 t (Or.inr ht.le)).tendsto).mono_left nhdsWithin_le_nhds

/-- For `r > 0`, `x ^ r / log x → ∞` as `x → ∞`. -/
theorem tendsto_rpow_div_log_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ x ^ r / log x) atTop atTop := by
  have h := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  have hpos : ∀ᶠ x : ℝ in atTop, log x / x ^ r ∈ Ioi 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (log_pos hx) (rpow_pos_of_pos (by linarith) _)
  exact (tendsto_nhdsWithin_iff.2 ⟨h, hpos⟩).inv_tendsto_nhdsGT_zero.congr fun x ↦ by
    rw [Pi.inv_apply, inv_div]

/-- For `0 ≤ a < c`, `⌈a x⌉₊ ≤ c x` for all large real `x`. -/
theorem eventually_atTop_natCeil_mul_le_mul {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    ∀ᶠ x : ℝ in atTop, (⌈a * x⌉₊ : ℝ) ≤ c * x := by
  filter_upwards [(tendsto_nat_ceil_mul_div_atTop ha).eventually_le_const hac,
    eventually_gt_atTop 0] with x hx hx0
  exact (div_le_iff₀ hx0).1 hx

/-- For `0 ≤ a < c`, `⌈a n⌉₊ ≤ c n` for all large `n`. -/
theorem eventually_natCeil_mul_le_mul {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    ∀ᶠ n : ℕ in atTop, (⌈a * n⌉₊ : ℝ) ≤ c * n :=
  tendsto_natCast_atTop_atTop.eventually (eventually_atTop_natCeil_mul_le_mul ha hac)

/-- For `c > 0`, the natural numbers `⌈c n⌉₊` grow faster than `log n`. -/
theorem tendsto_natCeil_mul_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (⌈c * n⌉₊ : ℝ) / log n) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (((tendsto_rpow_div_log_atTop one_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  rw [Function.comp_apply, rpow_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Nat.le_ceil _) (log_natCast_nonneg n)

/-- For `c > 0`, `√⌈c n⌉₊` grows faster than `log n`. -/
theorem tendsto_sqrt_natCeil_mul_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ √(⌈c * n⌉₊ : ℝ) / log n) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_)
    (((tendsto_rpow_div_log_atTop one_half_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (sqrt_pos.2 hc))
  rw [Function.comp_apply, ← sqrt_eq_rpow, ← mul_div_assoc, ← sqrt_mul hc.le]
  exact div_le_div_of_nonneg_right (sqrt_le_sqrt (Nat.le_ceil _)) (log_natCast_nonneg n)

/-- **Rescaling the confidence level.** If for every `c' > t` and every `s > 1`, a quantity `f` of
the confidence level satisfies `f (δ ^ (1 / s)) ≤ c' log (1 / δ)` for all small enough `δ > 0`,
then for every `c > t`, `f δ ≤ c log (1 / δ)` for all small enough `δ > 0`. Together with
`LMLExplore.Identification.eventually_unionBoundThreshold_rpow_inv_le`, this turns sample
complexity bounds for thresholds `log (r n / δ)` into bounds for the union-bound thresholds
`β_{x_δ}` of `Identification/GLR.lean`. -/
lemma eventually_le_mul_ofReal_log_of_rpow_inv {f : ℝ → ℝ≥0∞} {t : ℝ≥0∞}
    (h : ∀ c' : ℝ≥0, t < c' → ∀ s : ℝ, 1 < s →
      ∀ᶠ δ in 𝓝[>] 0, f (δ ^ s⁻¹) ≤ c' * ENNReal.ofReal (log (1 / δ)))
    {c : ℝ≥0} (hc : t < c) :
    ∀ᶠ δ in 𝓝[>] 0, f δ ≤ c * ENNReal.ofReal (log (1 / δ)) := by
  -- Choose `t < c' < c` and the exponent `s = c / c' > 1`.
  obtain ⟨c', hc', hc'c⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hc'c_real : (c' : ℝ) < c := mod_cast ENNReal.coe_lt_coe.1 hc'c
  have hc'0 : (0 : ℝ) < c' := mod_cast ENNReal.coe_pos.1 (zero_le.trans_lt hc')
  set s : ℝ := c / c'
  have hs : 1 < s := (one_lt_div hc'0).2 hc'c_real
  have hs0 : 0 < s := one_pos.trans hs
  -- At `δ' = δ ^ s`, `f δ ≤ c' log (1 / δ') = c log (1 / δ)` for small `δ`.
  filter_upwards [(tendsto_rpow_nhdsGT_zero hs0).eventually (h c' hc' s hs), self_mem_nhdsWithin]
    with δ hδ hδ0
  have hδ0 : 0 < δ := Set.mem_Ioi.1 hδ0
  rw [rpow_rpow_inv hδ0.le hs0.ne'] at hδ
  have h_log : log (1 / δ ^ s) = s * log (1 / δ) := by
    rw [one_div, one_div, log_inv, log_inv, log_rpow hδ0, mul_neg]
  have hc_eq : (c' : ℝ) * s = c := by
    simp only [s]
    field_simp
  refine hδ.trans_eq ?_
  calc (c' : ℝ≥0∞) * ENNReal.ofReal (log (1 / δ ^ s))
  _ = ENNReal.ofReal (c' * s * log (1 / δ)) := by
    rw [h_log, mul_assoc, ENNReal.ofReal_mul c'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  _ = c * ENNReal.ofReal (log (1 / δ)) := by
    rw [hc_eq, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-! ### Powers of the natural numbers at infinity -/

/-- Constants are `o(n)` along the natural numbers. -/
theorem isLittleO_const_natCast (c : ℝ) :
    (fun _ : ℕ ↦ c) =o[atTop] fun n : ℕ ↦ (n : ℝ) :=
  (isLittleO_const_id_atTop c).comp_tendsto tendsto_natCast_atTop_atTop

/-- Constants are `o(√n)` along the natural numbers. -/
theorem isLittleO_const_sqrt_natCast (c : ℝ) :
    (fun _ : ℕ ↦ c) =o[atTop] fun n : ℕ ↦ √(n : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))

/-- `log n = o(√n)` along the natural numbers. -/
theorem isLittleO_log_natCast_sqrt_natCast :
    (fun n : ℕ ↦ log n) =o[atTop] fun n : ℕ ↦ √(n : ℝ) := by
  simpa only [sqrt_eq_rpow, one_div, Function.comp_def] using
    (isLittleO_log_rpow_atTop one_half_pos).comp_tendsto tendsto_natCast_atTop_atTop

/-- `√n = o(n)` along the natural numbers. -/
theorem isLittleO_sqrt_natCast_natCast :
    (fun n : ℕ ↦ √(n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  simpa only [sqrt_eq_rpow, rpow_one, Function.comp_def] using
    (TauCeti.isLittleO_rpow_rpow_atTop one_half_lt_one).comp_tendsto tendsto_natCast_atTop_atTop

/-- If `f n = o(n)` along the natural numbers, then `c √(d f n) = o(√n)` for all constants `c`
and `d`. -/
theorem isLittleO_mul_sqrt_mul_sqrt_natCast {f : ℕ → ℝ} (hf : f =o[atTop] fun n : ℕ ↦ (n : ℝ))
    (c d : ℝ) : (fun n ↦ c * √(d * f n)) =o[atTop] fun n : ℕ ↦ √(n : ℝ) :=
  ((hf.const_mul_left d).sqrt (.of_forall fun n ↦ n.cast_nonneg)).const_mul_left c

end Real

/-! ### Bounds by a power on a half-line -/

/-- If `f y = O(y ^ p)` as `y → ∞` and `f` is monotone on `[X, ∞)`, with `X > 0`, then
`f y ≤ K * y ^ p` for all `y ≥ X`, with a constant `K ≥ 0` that depends on `X`. -/
theorem Asymptotics.IsBigO.exists_forall_le_mul_rpow {f : ℝ → ℝ} {p X : ℝ}
    (hf : f =O[atTop] fun y ↦ y ^ p) (hX : 0 < X) (hmono : MonotoneOn f (Ici X)) :
    ∃ K, 0 ≤ K ∧ ∀ y, X ≤ y → f y ≤ K * y ^ p := by
  obtain ⟨c, hc⟩ := hf.bound
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hc.and (eventually_ge_atTop X))
  have hXY : X ≤ Y := (hY Y le_rfl).2
  -- the smallest value of `y ^ p` on `[X, Y]`
  set m := min (X ^ p) (Y ^ p)
  have hm : 0 < m := lt_min (Real.rpow_pos_of_pos hX p) (Real.rpow_pos_of_pos (hX.trans_le hXY) p)
  refine ⟨|c| + |f Y| / m, by positivity, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := hX.trans_le hy
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy0 p
  rw [add_mul]
  rcases le_total Y y with h | h
  · calc f y ≤ ‖f y‖ := Real.le_norm_self _
      _ ≤ c * ‖y ^ p‖ := (hY y h).1
      _ ≤ |c| * y ^ p := by
          rw [Real.norm_of_nonneg hyp.le]
          gcongr
          exact le_abs_self c
      _ ≤ |c| * y ^ p + |f Y| / m * y ^ p := le_add_of_nonneg_right (by positivity)
  · have hmy : m ≤ y ^ p := by
      rcases le_total 0 p with hp | hp
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hX.le hy hp)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hy0 h hp)
    calc f y ≤ f Y := hmono hy hXY h
      _ ≤ |f Y| := le_abs_self _
      _ = |f Y| / m * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ |f Y| / m * y ^ p := by gcongr
      _ ≤ |c| * y ^ p + |f Y| / m * y ^ p := le_add_of_nonneg_left (by positivity)
