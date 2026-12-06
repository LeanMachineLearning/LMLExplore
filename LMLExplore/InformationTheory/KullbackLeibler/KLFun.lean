/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Monotonicity of `klFun`, and `klFun` along a segment from `1`

The function `klFun x = x log x + 1 - x`, whose integral against a measure `ν` of the density
`dμ/dν` is the relative entropy `KL(μ ‖ ν)`, has derivative `log x` at every `x ≠ 0`. It is hence
strictly decreasing on `[0, 1]`, from `klFun 0 = 1` to its minimum `klFun 1 = 0`. An upper bound
`c < 1` on a ratio in `[0, 1]` thus gives the positive lower bound `klFun c` on `klFun` of that
ratio, as in the lower bound `q klFun (p / q) ≤ d(p, q)` on the binary relative entropy
(`LMLExplore.mul_klFun_div_le_klBerReal`).

Along the segment from `1` to `a ≥ 0`, `klFun` is at most `t klFun a` at the point
`1 - t + t a` by convexity, and it is `o(t)` as `t → 0⁺` since `klFun 1 = 0` and the derivative
`log 1` of `klFun` at `1` is `0`. These are the two pointwise facts behind the first-order
behaviour of the relative entropy from a mixture to one of its components
(`InformationTheory.tendsto_klDiv_mixture_div`).

## Main statements

* `InformationTheory.strictAntiOn_klFun`: `klFun` is strictly decreasing on `[0, 1]`.
* `InformationTheory.klFun_sub_add_mul_le`: `klFun (1 - t + t a) ≤ t klFun a` for `t ∈ [0, 1]`
  and `a ≥ 0`.
* `InformationTheory.tendsto_klFun_sub_add_mul_div`: `klFun (1 - t + t a) / t → 0` as
  `t → 0⁺`.
-/

public section

open Real Set Filter Topology

namespace InformationTheory

/-- `klFun x = x log x + 1 - x` is strictly decreasing on `[0, 1]`. -/
lemma strictAntiOn_klFun : StrictAntiOn klFun (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_klFun.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_klFun]
  exact log_neg hx.1 hx.2

/-- On the segment from `1` to `a ≥ 0`, `klFun` is at most `t klFun a` at the point
`1 - t + t a`, for `t ∈ [0, 1]`. -/
lemma klFun_sub_add_mul_le {a t : ℝ} (ha : 0 ≤ a) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    klFun (1 - t + t * a) ≤ t * klFun a := by
  have h := convexOn_klFun.2 (mem_Ici.2 zero_le_one) (mem_Ici.2 ha) (sub_nonneg.2 ht₁) ht₀
    (sub_add_cancel 1 t)
  simpa [klFun_one] using h

/-- On the segment from `1` to `a`, `klFun` is `o(t)` at the point `1 - t + t a` as `t → 0⁺`: its
quotient by `t` tends to `0`. -/
lemma tendsto_klFun_sub_add_mul_div (a : ℝ) :
    Tendsto (fun t ↦ klFun (1 - t + t * a) / t) (𝓝[>] 0) (𝓝 0) := by
  have h₁ : HasDerivAt klFun (log 1) (1 + id (0 : ℝ) * (a - 1)) := by
    simpa using hasDerivAt_klFun one_ne_zero
  have h := h₁.comp (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).mul_const (a - 1)).const_add 1)
  have heq (t : ℝ) : 1 - t + t * a = 1 + t * (a - 1) := by ring
  simpa [Function.comp_def, klFun_one, div_eq_inv_mul, heq] using h.tendsto_slope_zero_right

end InformationTheory
