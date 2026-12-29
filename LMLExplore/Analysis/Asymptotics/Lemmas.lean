/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic estimates and eventual bounds

## Main statements

* `Asymptotics.tendsto_div_of_eventually_mul_le`: if `g` is eventually positive, `c g ≤ f`
  eventually for every `c < L` and `f ≤ c g` eventually for every `c > L`, then `f / g → L`.
* `Asymptotics.IsLittleO.eventually_le_mul`: if `f - L g = o(g)` and `g` is eventually nonnegative,
  then `f ≤ c g` eventually for every `c > L`.
* `Asymptotics.eventually_forall_le_le_mul`: if `g n ≤ c n` for all large natural numbers `n`, with
  `c > 0`, then for all large `N`, `g n ≤ c N` for every `n ≤ N`.
* `Asymptotics.IsEquivalent.isLittleO_sub_mul`: if `f / g → L`, with `g` eventually different from
  `0` and equivalent to `g'`, then `f - L g' = o(g')`.

Tau Ceti's `Asymptotics.isLittleO_sub_mul_iff_tendsto_div` turns the limit `f / g → L` into the
estimate `f - L g = o(g)`.

## Implementation notes

`Asymptotics.IsEquivalent.isLittleO_sub_mul` generalizes a lemma of
`EValuesResearch/Results/SecondOrderRate/SqrtScale.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`.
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

/-- If `f / g → L`, with `g` eventually different from `0` and equivalent to `g'`, then
`f - L g' = o(g')`. -/
theorem IsEquivalent.isLittleO_sub_mul {f g g' : ι → ℝ} {L : ℝ} (hg : g ~[l] g')
    (hg0 : ∀ᶠ x in l, g x ≠ 0) (h : Tendsto (fun x ↦ f x / g x) l (𝓝 L)) :
    (fun x ↦ f x - L * g' x) =o[l] g' := by
  have h1 : (fun x ↦ f x - L * g x) =o[l] g' :=
    ((isLittleO_sub_mul_iff_tendsto_div hg0).2 h).trans_isEquivalent hg
  refine (h1.add (hg.isLittleO.const_mul_left L)).congr_left fun x ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- If `g n ≤ c n` for all large natural numbers `n`, with `c > 0`, then for all large `N`,
`g n ≤ c N` for every `n ≤ N`, small or large. -/
theorem eventually_forall_le_le_mul {g : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ n : ℕ in atTop, g n ≤ c * n) : ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, g n ≤ c * N := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hg
  obtain ⟨M, hM⟩ := ((Set.finite_Iio n₀).image g).bddAbove
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop M]
    with N hN n hn
  rcases lt_or_ge n n₀ with h | h
  · exact (hM (Set.mem_image_of_mem g h)).trans hN
  · exact (hn₀ n h).trans (by gcongr)

end Asymptotics
