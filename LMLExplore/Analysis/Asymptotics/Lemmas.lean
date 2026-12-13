/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic estimates and eventual bounds

## Main statements

* `Asymptotics.tendsto_div_of_eventually_mul_le`: if `g` is eventually positive, `c g ≤ f`
  eventually for every `c < L` and `f ≤ c g` eventually for every `c > L`, then `f / g → L`.
* `Asymptotics.IsLittleO.eventually_le_mul`: if `f - L g = o(g)` and `g` is eventually nonnegative,
  then `f ≤ c g` eventually for every `c > L`.

Tau Ceti's `Asymptotics.isLittleO_sub_mul_iff_tendsto_div` turns the limit `f / g → L` into the
estimate `f - L g = o(g)`.
-/

public section

open Filter Topology

namespace Asymptotics

variable {ι : Type*} {l : Filter ι}

/-- If `g` is eventually positive, `c g ≤ f` eventually for every `c < L`, and `f ≤ c g`
eventually for every `c > L`, then `f / g → L`. -/
theorem tendsto_div_of_eventually_mul_le {f g : ι → ℝ} {L : ℝ} (hg : ∀ᶠ x in l, 0 < g x)
    (hlow : ∀ c < L, ∀ᶠ x in l, c * g x ≤ f x) (hup : ∀ c, L < c → ∀ᶠ x in l, f x ≤ c * g x) :
    Tendsto (fun x ↦ f x / g x) l (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨c', hcc', hc'⟩ := exists_between hc
    filter_upwards [hlow c' hc', hg] with x hx hgx
    rw [lt_div_iff₀ hgx]
    exact (mul_lt_mul_of_pos_right hcc' hgx).trans_le hx
  · obtain ⟨c', hc', hc'c⟩ := exists_between hc
    filter_upwards [hup c' hc', hg] with x hx hgx
    rw [div_lt_iff₀ hgx]
    exact hx.trans_lt (mul_lt_mul_of_pos_right hc'c hgx)

/-- If `f - L g = o(g)` and `g` is eventually nonnegative, then `f ≤ c g` eventually for every
`c > L`. -/
theorem IsLittleO.eventually_le_mul {f g : ι → ℝ} {L c : ℝ}
    (h : (fun x ↦ f x - L * g x) =o[l] g) (hg : ∀ᶠ x in l, 0 ≤ g x) (hc : L < c) :
    ∀ᶠ x in l, f x ≤ c * g x := by
  filter_upwards [h.def (sub_pos.2 hc), hg] with x hx hgx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hgx] at hx
  linarith [le_abs_self (f x - L * g x)]

end Asymptotics
