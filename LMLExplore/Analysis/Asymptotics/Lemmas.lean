/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Asymptotic estimates and eventual bounds

## Main statements

* `Asymptotics.tendsto_div_of_eventually_mul_le`: if `g` is eventually positive, `c g ≤ f`
  eventually for every `c < L` and `f ≤ c g` eventually for every `c > L`, then `f / g → L`.
* `Asymptotics.IsLittleO.eventually_le_mul_of_lt`: if `f - L g = o(g)` and `g` is eventually
  nonnegative, then `f ≤ c g` eventually for every `c > L`.
* `Asymptotics.eventually_forall_le_le_mul`: if `g n ≤ c n` for all large natural numbers `n`, with
  `c > 0`, then for all large `N`, `g n ≤ c N` for every `n ≤ N`.
* `Asymptotics.eventually_sum_mul_le_mul_of_forall_eventually_le_mul`: for nonnegative weights `w`
  on a finite set and an eventually nonnegative `f`, if `u a ≤ c f` eventually for every `c > C a`
  and every `a` with `w a > 0`, then `∑ a, w a * u a ≤ c f` eventually for every
  `c > ∑ a, w a * C a`.
* `Asymptotics.eventually_mul_le_sum_mul_of_forall_eventually_mul_le`: the corresponding lower
  bound, for nonnegative functions `u a` and constants `C a` in `ℝ≥0∞`: if `c f ≤ u a` eventually
  for every `c < C a` and every `a` with `w a > 0`, then `c f ≤ ∑ a, w a * u a` eventually for every
  `c < ∑ a, w a * C a`, the sum being over the `a` with `w a > 0`.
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

open Filter Finset Topology
open scoped ENNReal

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
theorem IsLittleO.eventually_le_mul_of_lt {f g : ι → ℝ} {L c : ℝ}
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

/-- **Eventual upper bound on a weighted sum.** Let `f` be eventually nonnegative and `w`
nonnegative on `S`. If for every `a ∈ S` with `0 < w a` and every `c > C a`, eventually
`u a n ≤ c f n`, then for every `c > ∑ a ∈ S, w a * C a`, eventually
`∑ a ∈ S, w a * u a n ≤ c f n`. -/
theorem eventually_sum_mul_le_mul_of_forall_eventually_le_mul {α : Type*} {S : Finset α} {w : α → ℝ}
    (hw : ∀ a ∈ S, 0 ≤ w a) {f : ι → ℝ} (hf : ∀ᶠ n in l, 0 ≤ f n) {u : α → ι → ℝ} (C : α → ℝ)
    (h_le : ∀ a ∈ S, 0 < w a → ∀ c > C a, ∀ᶠ n in l, u a n ≤ c * f n) {c : ℝ}
    (hc : ∑ a ∈ S, w a * C a < c) : ∀ᶠ n in l, ∑ a ∈ S, w a * u a n ≤ c * f n := by
  -- every constant gets the slack `δ`, where `(∑ a ∈ S, w a) * δ ≤ c - ∑ a ∈ S, w a * C a`
  have hw0 : 0 ≤ ∑ a ∈ S, w a := sum_nonneg hw
  set δ := (c - ∑ a ∈ S, w a * C a) / (∑ a ∈ S, w a + 1)
  have hδ : 0 < δ := div_pos (sub_pos.2 hc) (by positivity)
  have hδS : (∑ a ∈ S, w a + 1) * δ = c - ∑ a ∈ S, w a * C a := mul_div_cancel₀ _ (by positivity)
  have hterm : ∀ a ∈ S, ∀ᶠ n in l, w a * u a n ≤ w a * ((C a + δ) * f n) := by
    intro a ha
    rcases (hw a ha).eq_or_lt with h0 | h0
    · simp [← h0]
    · filter_upwards [h_le a ha h0 _ (lt_add_of_pos_right (C a) hδ)] with n hn
      gcongr
  filter_upwards [(eventually_all_finset S).2 hterm, hf] with n hn hfn
  calc ∑ a ∈ S, w a * u a n ≤ ∑ a ∈ S, w a * ((C a + δ) * f n) := sum_le_sum hn
    _ = (∑ a ∈ S, w a * C a + (∑ a ∈ S, w a) * δ) * f n := by
        simp only [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun a _ ↦ by ring
    _ ≤ c * f n := by
        gcongr
        linarith

/-- **Eventual lower bound on a weighted sum.** Let `f` be eventually nonnegative, `w` and `u` be
nonnegative and `C : α → ℝ≥0∞`. If for every `a ∈ S` with `0 < w a` and every real `c` with
`c < C a`, eventually `c f n ≤ u a n`, then for every real `c < ∑ a ∈ S with 0 < w a, w a * C a`,
eventually `c f n ≤ ∑ a ∈ S, w a * u a n`. -/
theorem eventually_mul_le_sum_mul_of_forall_eventually_mul_le {α : Type*} {S : Finset α} {w : α → ℝ}
    (hw : ∀ a ∈ S, 0 ≤ w a) {f : ι → ℝ} (hf : ∀ᶠ n in l, 0 ≤ f n) {u : α → ι → ℝ}
    (hu : ∀ a ∈ S, ∀ n, 0 ≤ u a n) (C : α → ℝ≥0∞)
    (h_le : ∀ a ∈ S, 0 < w a → ∀ c : ℝ, ENNReal.ofReal c < C a → ∀ᶠ n in l, c * f n ≤ u a n)
    {c : ℝ} (hc : ENNReal.ofReal c < ∑ a ∈ S with 0 < w a, ENNReal.ofReal (w a) * C a) :
    ∀ᶠ n in l, c * f n ≤ ∑ a ∈ S, w a * u a n := by
  set S' := S.filter (fun a ↦ 0 < w a)
  -- The bound for an index of `S'` holds trivially for a nonpositive constant.
  have h_le' : ∀ a ∈ S', ∀ c : ℝ, (c ≤ 0 ∨ ENNReal.ofReal c < C a) →
      ∀ᶠ n in l, c * f n ≤ u a n := by
    rintro a ha c (hc | hc)
    · filter_upwards [hf] with n hfn
      exact (mul_nonpos_of_nonpos_of_nonneg hc hfn).trans (hu a (mem_filter.mp ha).1 n)
    · exact h_le a (mem_filter.mp ha).1 (mem_filter.mp ha).2 c hc
  -- It suffices to write `c ≤ ∑ a ∈ S', w a * c' a` with constants `c' a` to which `h_le'` applies.
  suffices h_split : ∃ c' : α → ℝ, (∀ a ∈ S', c' a ≤ 0 ∨ ENNReal.ofReal (c' a) < C a) ∧
      c ≤ ∑ a ∈ S', w a * c' a by
    obtain ⟨c', hc'C, hc'⟩ := h_split
    have h_arms := (eventually_all_finset S').mpr fun a ha ↦ h_le' a ha (c' a) (hc'C a ha)
    filter_upwards [h_arms, hf] with n h_arms hfn
    calc c * f n
    _ ≤ (∑ a ∈ S', w a * c' a) * f n := mul_le_mul_of_nonneg_right hc' hfn
    _ = ∑ a ∈ S', w a * (c' a * f n) := by simp_rw [sum_mul, mul_assoc]
    _ ≤ ∑ a ∈ S', w a * u a n :=
      sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (h_arms a ha) (hw a (mem_filter.mp ha).1)
    _ ≤ ∑ a ∈ S, w a * u a n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ ↦
        mul_nonneg (hw a ha) (hu a ha n)
  rcases le_or_gt c 0 with hc0 | hc0
  · exact ⟨0, fun _ _ ↦ Or.inl le_rfl, by simpa using hc0⟩
  by_cases hC : ∃ a ∈ S', C a = ∞
  · -- An index with an infinite constant carries all of `c`.
    classical
    obtain ⟨a₀, ha₀, hCa₀⟩ := hC
    have hwa₀ : 0 < w a₀ := (mem_filter.mp ha₀).2
    refine ⟨Pi.single a₀ (c / w a₀), fun a _ ↦ ?_, ?_⟩
    · rcases eq_or_ne a a₀ with rfl | ha
      · exact Or.inr (by simp [hCa₀])
      · exact Or.inl (by simp [ha])
    · rw [sum_eq_single_of_mem a₀ ha₀ fun b _ hb ↦ by simp [hb], Pi.single_eq_same,
        mul_div_cancel₀ _ hwa₀.ne']
  · -- Otherwise, every constant is scaled by `c / s < 1`, where `s = ∑ a ∈ S', w a * C a`.
    push Not at hC
    set s := ∑ a ∈ S', w a * (C a).toReal with hs_def
    have hsum : ∑ a ∈ S', ENNReal.ofReal (w a) * C a = ENNReal.ofReal s := by
      rw [hs_def, ENNReal.ofReal_sum_of_nonneg fun a ha ↦
        mul_nonneg (mem_filter.mp ha).2.le ENNReal.toReal_nonneg]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [ENNReal.ofReal_mul (mem_filter.mp ha).2.le, ENNReal.ofReal_toReal (hC a ha)]
    rw [hsum, ENNReal.ofReal_lt_ofReal_iff'] at hc
    refine ⟨fun a ↦ c / s * (C a).toReal, fun a ha ↦ ?_, ?_⟩
    · rcases eq_or_ne (C a) 0 with h0 | h0
      · exact Or.inl (by simp [h0])
      · have hpos := ENNReal.toReal_pos h0 (hC a ha)
        have hcs : c / s < 1 := (div_lt_one hc.2).mpr hc.1
        refine Or.inr ?_
        rw [← ENNReal.ofReal_toReal (hC a ha), ENNReal.ofReal_lt_ofReal_iff hpos]
        nlinarith
    · simp_rw [mul_left_comm _ (c / s), ← mul_sum, ← hs_def, div_mul_cancel₀ _ hc.2.ne', le_rfl]

end Asymptotics
