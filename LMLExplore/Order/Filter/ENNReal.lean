/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
import LMLExplore.Basic.ENNReal.Operations
import LMLExplore.Data.EReal.Basic

/-!
# The constant in front of a function that tends to infinity

Let `L : ι → ℝ≥0∞` tend to infinity along a filter `l`. The upper and lower limits of `f i / L i`
are the constants in front of `L` in the size of `f : ι → ℝ≥0∞`. In the applications, `f i` is the
cost of a statistical procedure and `L i` is a logarithm: the delay of a change detector at the
false-alarm scale `γ → ∞`, with `L γ = log γ`, or the expected number of observations of a test of
level `α → 0`, with `L α = log (1 / α)`. The bounds on these costs have lower order terms, which do
not change the constant.

* **Upper bounds.** If `f ≤ K + r L` with a finite constant `K`, then `limsup f / L ≤ r`.
* **Selection.** Let `V i y` say that the procedure `y` is valid at the index `i`, and let `D i y`
  be its cost. Suppose that for every positive `c` below a rate `d`, valid procedures have costs at
  most `K + L / c`, where the procedures and the constant `K` depend on `c`. Then one family of
  valid procedures has a cost with `limsup D / L ≤ 1 / d`.
* **Lower bounds.** If `r L ≤ K + f` with a finite constant `K`, then `r ≤ liminf f / L`. If
  `L ≤ d f + g f`, where `g x` is negligible with respect to `x`, such as `2 log (1 + x)`, then
  `1 / d ≤ liminf f / L`.
* **From the constant to an inequality.** If `limsup f / L ≤ 1 / d`, then `t f + g f < L` eventually
  for every `t < d`.

The rate `d` is an extended real, and `1 / d` is `d.toENNReal⁻¹`, with `1 / d = ∞` for `d ≤ 0` and
`1 / ∞ = 0`. A function `g : ℝ → ℝ` is negligible if for every `ε > 0` there is a constant `K` with
`g x ≤ ε x + K` for all `x ≥ 0`.

These are the last steps of the proofs that `1 / d` is the constant in front of `log γ` in the
detection delays of [EVR26, Note 61], for several rates `d`.

## Main statements

* `ENNReal.limsup_div_le_of_eventually_le_add_mul`: the upper bound on the constant.
* `ENNReal.exists_forall_and_limsup_div_le_inv_toENNReal`: the selection of one family of valid
  elements with the constant `1 / d`.
* `ENNReal.le_liminf_div_of_eventually_mul_le_add`: the lower bound on the constant.
* `ENNReal.inv_toENNReal_le_liminf_div_of_eventually_le_mul_add`: the lower bound `1 / d`, with a
  negligible term `g`.
* `ENNReal.eventually_ne_top_and_mul_add_lt_of_limsup_div_le`: the strict inequality that a constant
  at most `1 / d` gives.

## Implementation notes

The function `L` has values in `ℝ≥0∞`, so that the statements apply to the two forms of a logarithm
in the library, `ENNReal.ofReal (Real.log γ)` and `(ENNReal.log α⁻¹).toENNReal`.

This file is adapted from `EValuesResearch/ForLMLExplore/EValues/EDetector/LogDelay.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where `L` is the logarithm along `atTop`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 61, on the constant of the detection delay for a composite pre-change class.
-/

public section

open Filter Topology
open scoped ENNReal

namespace ENNReal

variable {ι β : Type*} {l : Filter ι} {f L : ι → ℝ≥0∞} {K r : ℝ≥0∞} {d : EReal}

/-- **A constant is negligible, upper bound.** If `L` tends to infinity along `l` and
`f i ≤ K + L i * r` eventually, with `K` finite, then `limsup f / L ≤ r`. -/
theorem limsup_div_le_of_eventually_le_add_mul (hL : Tendsto L l (𝓝 ∞)) (hK : K ≠ ∞)
    (h : ∀ᶠ i in l, f i ≤ K + L i * r) : limsup (fun i ↦ f i / L i) l ≤ r := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have hlim : Tendsto (fun i ↦ K / L i + r) l (𝓝 r) := by
    simpa using (ENNReal.Tendsto.const_div hL (.inr hK)).add_const r
  refine (limsup_le_limsup ?_).trans_eq hlim.limsup_eq
  filter_upwards [h] with i hi
  calc f i / L i
  _ ≤ (K + L i * r) / L i := by gcongr
  _ ≤ K / L i + r := by
    rw [ENNReal.add_div]
    gcongr
    exact ENNReal.div_le_of_le_mul' le_rfl

/-- **A constant is negligible, lower bound.** If `L` tends to infinity along `l` with finite values
eventually, and if `L i * r ≤ K + f i` eventually, with `K` finite, then `r ≤ liminf f / L`. -/
theorem le_liminf_div_of_eventually_mul_le_add (hL : Tendsto L l (𝓝 ∞)) (hL' : ∀ᶠ i in l, L i ≠ ∞)
    (hK : K ≠ ∞) (h : ∀ᶠ i in l, L i * r ≤ K + f i) : r ≤ liminf (fun i ↦ f i / L i) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have hlim : Tendsto (fun i ↦ r - K / L i) l (𝓝 r) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds (ENNReal.Tendsto.const_div hL (.inr hK))
      (.inr (by simp))
  refine hlim.liminf_eq.symm.trans_le (liminf_le_liminf ?_)
  filter_upwards [h, hL', hL.eventually_ne ENNReal.top_ne_zero] with i hi hi' hi0
  rw [tsub_le_iff_left, ← ENNReal.add_div, ENNReal.le_div_iff_mul_le (.inl hi0) (.inl hi')]
  exact (mul_comm _ _).trans_le hi

/-- **Selection of one family with the constant `1 / d`.** Let `V i y` say that `y` is valid at the
index `i`, and let `D i y` be its cost. Suppose that `L` tends to infinity along `l`, that some `y`
is valid at every index, and that for every real `0 < c < d` there is a finite constant `K` such
that, eventually along `l`, some valid `y` has a cost at most `K + L i / c`. Then there are elements
`y i`, valid at every index `i`, with `limsup D i (y i) / L i ≤ 1 / d`. For `d ≤ 0` the bound is
`∞`, and for `d = ⊤` it is `0`. -/
theorem exists_forall_and_limsup_div_le_inv_toENNReal {V : ι → β → Prop} {D : ι → β → ℝ≥0∞}
    (hL : Tendsto L l (𝓝 ∞)) (hV : ∀ i, ∃ y, V i y)
    (h : ∀ c : ℝ, 0 < c → (c : EReal) < d →
      ∃ K ≠ ∞, ∀ᶠ i in l, ∃ y, V i y ∧ D i y ≤ K + L i * ENNReal.ofReal c⁻¹) :
    ∃ y : ι → β, (∀ i, V i (y i)) ∧ limsup (fun i ↦ D i (y i) / L i) l ≤ d.toENNReal⁻¹ := by
  -- a valid element with a cost at most `1` above the cost of any other one
  have hsel (i : ι) : ∃ y, V i y ∧ ∀ z, V i z → D i y ≤ D i z + 1 := by
    have : Nonempty {y // V i y} := nonempty_subtype.2 (hV i)
    obtain ⟨⟨y, hy⟩, h⟩ := exists_forall_le_add (fun y : {y // V i y} ↦ D i y) one_ne_zero
    exact ⟨y, hy, fun z hz ↦ h ⟨z, hz⟩⟩
  choose y hyV hy using hsel
  refine ⟨y, hyV, EReal.le_inv_toENNReal_iff.2 fun c hc hcd ↦ ?_⟩
  obtain ⟨K, hK, hKD⟩ := h c hc hcd
  refine limsup_div_le_of_eventually_le_add_mul hL (ENNReal.add_ne_top.2 ⟨hK, one_ne_top⟩) ?_
  filter_upwards [hKD] with i ⟨z, hz, hzD⟩
  calc D i (y i) ≤ D i z + 1 := hy i z hz
  _ ≤ K + L i * ENNReal.ofReal c⁻¹ + 1 := by gcongr
  _ = K + 1 + L i * ENNReal.ofReal c⁻¹ := add_right_comm _ _ _

/-- **The lower bound `1 / d` with a negligible term.** Suppose that `L` tends to infinity along `l`
with finite values eventually, and that eventually, where `f i` is finite,
`L i ≤ d * f i + g (f i)` in `EReal`, for a function `g` such that for every `ε > 0`, some constant
`K` satisfies `g x ≤ ε x + K` for all `x ≥ 0`. Then `1 / d ≤ liminf f / L`. For
`g x = a log (1 + x)`, the constants are given by `Real.exists_forall_mul_log_one_add_le`. The rate
`d` is arbitrary: for `d ≤ 0` the quotient tends to `∞`. -/
theorem inv_toENNReal_le_liminf_div_of_eventually_le_mul_add {g : ℝ → ℝ} (hL : Tendsto L l (𝓝 ∞))
    (hL' : ∀ᶠ i in l, L i ≠ ∞) (hg : ∀ ε > 0, ∃ K, ∀ x, 0 ≤ x → g x ≤ ε * x + K)
    (h : ∀ᶠ i in l, f i ≠ ∞ → (L i : EReal) ≤ d * f i + g (f i).toReal) :
    d.toENNReal⁻¹ ≤ liminf (fun i ↦ f i / L i) l := by
  rcases eq_or_ne d ⊤ with rfl | hd
  · simp
  set a := max d.toReal 0
  have ha : 0 ≤ a := le_max_right _ _
  have hda : d ≤ a := (EReal.le_coe_toReal hd).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
  -- the bound for `a + ε` in place of `d`, and `ε → 0`
  have hlim : Tendsto (fun ε ↦ (ENNReal.ofReal (a + ε))⁻¹) (𝓝[>] 0) (𝓝 d.toENNReal⁻¹) := by
    have h0 : Tendsto (fun ε ↦ a + ε) (𝓝[>] 0) (𝓝 a) :=
      ((continuous_const_add a).tendsto' 0 a (add_zero a)).mono_left nhdsWithin_le_nhds
    simpa [a, EReal.toENNReal_of_ne_top hd] using (ENNReal.tendsto_ofReal h0).inv
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
  have hc : 0 < a + ε := add_pos_of_nonneg_of_pos ha hε
  rw [← ENNReal.ofReal_inv_of_pos hc]
  obtain ⟨K, hK⟩ := hg ε hε
  refine le_liminf_div_of_eventually_mul_le_add hL hL' (K := ENNReal.ofReal (K / (a + ε)))
    ENNReal.ofReal_ne_top ?_
  filter_upwards [h, hL'] with i hi hLi
  rcases eq_or_ne (f i) ∞ with hf | hf
  · simp [hf]
  set M := (f i).toReal
  have h1 : (L i).toReal ≤ a * M + g M := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_ennreal_toReal hLi, EReal.coe_add, EReal.coe_mul,
      EReal.coe_ennreal_toReal hf]
    exact (hi hf).trans (by gcongr)
  have h2 : (L i).toReal * (a + ε)⁻¹ ≤ K / (a + ε) + M := by
    rw [← div_eq_mul_inv, div_add' _ _ _ hc.ne', div_le_div_iff_of_pos_right hc]
    linarith [hK M ENNReal.toReal_nonneg]
  calc L i * ENNReal.ofReal (a + ε)⁻¹
  _ = ENNReal.ofReal ((L i).toReal * (a + ε)⁻¹) := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hLi]
  _ ≤ ENNReal.ofReal (K / (a + ε)) + ENNReal.ofReal M :=
    (ENNReal.ofReal_le_ofReal h2).trans ENNReal.ofReal_add_le
  _ = ENNReal.ofReal (K / (a + ε)) + f i := by rw [ENNReal.ofReal_toReal hf]

/-- **The inequality that a constant at most `1 / d` gives.** Suppose that `L` tends to infinity
along `l` with finite values eventually, that `limsup f / L ≤ 1 / d` for a rate `d > 0`, and that
for every `ε > 0`, some constant `K` satisfies `g x ≤ ε x + K` for all `x ≥ 0`. For every real
`t < d`, eventually along `l`, `f i` is finite and `t * f i + g (f i) < L i` in `ℝ`. -/
theorem eventually_ne_top_and_mul_add_lt_of_limsup_div_le {g : ℝ → ℝ} {t : ℝ}
    (hL : Tendsto L l (𝓝 ∞)) (hL' : ∀ᶠ i in l, L i ≠ ∞)
    (hg : ∀ ε > 0, ∃ K, ∀ x, 0 ≤ x → g x ≤ ε * x + K) (hd : 0 < d) (ht : t < d)
    (h : limsup (fun i ↦ f i / L i) l ≤ d.toENNReal⁻¹) :
    ∀ᶠ i in l, f i ≠ ∞ ∧ t * (f i).toReal + g (f i).toReal < (L i).toReal := by
  -- a rate `s` between `max t 0` and `d`
  obtain ⟨s, hts, hsd⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt ht hd)
  have hs : 0 < s := EReal.coe_pos.1 ((le_max_right _ _).trans_lt hts)
  have hts : t < s := EReal.coe_lt_coe_iff.1 ((le_max_left _ _).trans_lt hts)
  have hlt : d.toENNReal⁻¹ < ENNReal.ofReal s⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hs, ENNReal.inv_lt_inv, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_lt_toENNReal (EReal.coe_nonneg.2 hs.le) hsd
  -- the lower order term is at most `ε x + K`, with `t + ε ≤ s - ε`
  set ε := min (s - t) s / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.2 hts) hs)
  have hεt : 2 * ε ≤ s - t := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_left _ _)
  have hεs : 2 * ε ≤ s := (mul_div_cancel₀ _ two_ne_zero).trans_le (min_le_right _ _)
  obtain ⟨K, hK⟩ := hg ε hε
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt hlt), hL', hL.eventually_ne top_ne_zero,
    hL.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := K * s / ε)))] with i hi hLi hLi0 hLK
  rw [ENNReal.div_lt_iff (.inl hLi0) (.inl hLi)] at hi
  refine ⟨hi.ne_top, ?_⟩
  set M := (f i).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hLi, ENNReal.ofReal_lt_ofReal_iff'] at hLK
  have hM : M ≤ s⁻¹ * (L i).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLi) hi.le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hs.le)] at h1
  calc t * M + g M
  _ ≤ (s - ε) * M + K := by nlinarith [hK M hM0]
  _ ≤ (s - ε) * (s⁻¹ * (L i).toReal) + K := by gcongr; linarith
  _ < (L i).toReal := by
    have hLK' := (div_lt_iff₀ hε).1 hLK.1
    field_simp
    linarith

end ENNReal
