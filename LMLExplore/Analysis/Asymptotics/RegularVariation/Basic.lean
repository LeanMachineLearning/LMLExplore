/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Regularly varying functions

A measurable function `f : ℝ → ℝ`, eventually positive along a filter `l`, is regularly varying of
index `ρ` along `l` if `f (t * x) / f x` tends to `t ^ ρ` along `l`, for every `t > 0`
[BGT87, §1.4]. The two filters of interest are `atTop` (regular variation at `∞`) and `𝓝[>] 0`
(regular variation at `0⁺`), and the map `x ↦ x⁻¹` exchanges the two. A slowly varying function is a
regularly varying function of index `0`.

## Main definitions

* `Asymptotics.IsRegularlyVarying f ρ l`: `f` is regularly varying of index `ρ` along `l`.

## Main statements

* `Asymptotics.IsRegularlyVarying.index_unique`: the index is unique.
* `Asymptotics.IsRegularlyVarying.index_nonneg`: the index is nonnegative if `f (t * x) ≤ f x` holds
  frequently, for some `t` in `(0, 1)`.
* `Asymptotics.IsRegularlyVarying.tendsto_comp_const_mul_div`: if `g x / f x → a`, then
  `g (t * x) / f x → a * t ^ ρ`.
* `Asymptotics.isRegularlyVarying_const`, `Asymptotics.isRegularlyVarying_rpow`: a positive constant
  is slowly varying, and `x ↦ x ^ ρ` is regularly varying of index `ρ`.
* `Asymptotics.IsRegularlyVarying.mul`, `Asymptotics.IsRegularlyVarying.inv`,
  `Asymptotics.IsRegularlyVarying.div`, `Asymptotics.IsRegularlyVarying.rpow_const`: products,
  inverses, quotients and powers.
* `Asymptotics.isRegularlyVarying_iff_div_rpow`: `f` is regularly varying of index `ρ` if and only
  if `x ↦ f x / x ^ ρ` is slowly varying.
* `Asymptotics.IsRegularlyVarying.of_isEquivalent`: a measurable function that is asymptotically
  equivalent to a regularly varying function is regularly varying of the same index.
* `Asymptotics.IsRegularlyVarying.of_tendsto_div`: the same for a measurable function whose ratio to
  a regularly varying function has a finite positive limit.
* `Asymptotics.isRegularlyVarying_comp_inv_atTop_iff`,
  `Asymptotics.isRegularlyVarying_comp_inv_nhdsGT_zero_iff`: the passage between `∞` and `0⁺`.

## Implementation notes

The filter `l` is arbitrary in the calculus. The invariance by asymptotic equivalence needs a filter
that the maps `x ↦ t * x`, `t > 0`, preserve: `atTop` is one by `Filter.Tendsto.const_mul_atTop`,
and `𝓝[>] 0` by `eventually_nhdsGT_zero_mul_left`.

The definition is adapted from
`EValuesResearch/ForLMLExplore/Analysis/Asymptotics/RegularVariation.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [BGT87] N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987.
-/

public section

open Filter Set
open scoped Topology Pointwise

namespace Asymptotics

variable {f g : ℝ → ℝ} {ρ ρ' : ℝ} {l : Filter ℝ}

/-- A measurable function `f`, eventually positive along the filter `l`, is **regularly varying** of
index `ρ` along `l` if `f (t * x) / f x` tends to `t ^ ρ` along `l`, for every `t > 0`
[BGT87, §1.4]. For `ρ = 0`, it is slowly varying. -/
structure IsRegularlyVarying (f : ℝ → ℝ) (ρ : ℝ) (l : Filter ℝ) : Prop where
  /-- A regularly varying function is measurable. -/
  measurable : Measurable f
  /-- A regularly varying function is eventually positive. -/
  eventually_pos : ∀ᶠ x in l, 0 < f x
  /-- The ratio `f (t * x) / f x` tends to `t ^ ρ`, for every `t > 0`. -/
  tendsto_div (t : ℝ) (ht : 0 < t) : Tendsto (fun x ↦ f (t * x) / f x) l (𝓝 (t ^ ρ))

/-- If `f` is regularly varying along `l` and `t > 0`, then `f (t * x)` is positive for `x`
eventually along `l`. -/
lemma IsRegularlyVarying.eventually_pos_const_mul (hf : IsRegularlyVarying f ρ l) {t : ℝ}
    (ht : 0 < t) : ∀ᶠ x in l, 0 < f (t * x) := by
  filter_upwards [hf.eventually_pos,
    (hf.tendsto_div t ht).eventually_const_lt (Real.rpow_pos_of_pos ht ρ)] with x hx hx'
  exact (div_pos_iff_of_pos_right hx).1 hx'

/-- The index of a regularly varying function is unique. -/
lemma IsRegularlyVarying.index_unique [l.NeBot] (hf : IsRegularlyVarying f ρ l)
    (hf' : IsRegularlyVarying f ρ' l) : ρ = ρ' :=
  (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective <|
    tendsto_nhds_unique (hf.tendsto_div 2 two_pos) (hf'.tendsto_div 2 two_pos)

/-- If `f` is regularly varying of index `ρ` and, for some `t` in `(0, 1)`, the inequality
`f (t * x) ≤ f x` holds frequently along `l`, then `ρ ≥ 0`. This applies to the functions that are
monotone on `(0, ∞)`, at `∞` and at `0⁺`. -/
lemma IsRegularlyVarying.index_nonneg (hf : IsRegularlyVarying f ρ l) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (h : ∃ᶠ x in l, f (t * x) ≤ f x) : 0 ≤ ρ := by
  have h1 : t ^ ρ ≤ 1 := by
    refine le_of_tendsto_of_frequently (hf.tendsto_div t ht0) ?_
    exact (h.and_eventually hf.eventually_pos).mono fun x hx ↦ (div_le_one hx.2).2 hx.1
  by_contra! hρ
  exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht0 ht1 hρ).not_ge h1

/-- If `f` is regularly varying of index `ρ` along `l`, `g x / f x` tends to `a` along `l`, and the
map `x ↦ t * x`, with `t > 0`, preserves `l`, then `g (t * x) / f x` tends to `a * t ^ ρ`. -/
lemma IsRegularlyVarying.tendsto_comp_const_mul_div (hf : IsRegularlyVarying f ρ l) {a t : ℝ}
    (hgf : Tendsto (fun x ↦ g x / f x) l (𝓝 a)) (ht : 0 < t)
    (hl : Tendsto (fun x ↦ t * x) l l) :
    Tendsto (fun x ↦ g (t * x) / f x) l (𝓝 (a * t ^ ρ)) := by
  refine ((hgf.comp hl).mul (hf.tendsto_div t ht)).congr' ?_
  filter_upwards [hf.eventually_pos_const_mul ht] with x hx using div_mul_div_cancel₀ hx.ne'

/-! ### Calculus -/

/-- A positive constant is slowly varying. -/
lemma isRegularlyVarying_const {c : ℝ} (hc : 0 < c) (l : Filter ℝ) :
    IsRegularlyVarying (fun _ ↦ c) 0 l where
  measurable := measurable_const
  eventually_pos := .of_forall fun _ ↦ hc
  tendsto_div t _ := by simpa [hc.ne'] using tendsto_const_nhds

/-- The power `x ↦ x ^ ρ` is regularly varying of index `ρ` along every filter of positive reals. -/
lemma isRegularlyVarying_rpow (ρ : ℝ) (hl : ∀ᶠ x in l, 0 < x) :
    IsRegularlyVarying (fun x ↦ x ^ ρ) ρ l where
  measurable := by fun_prop
  eventually_pos := hl.mono fun _ hx ↦ Real.rpow_pos_of_pos hx ρ
  tendsto_div t ht := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl] with x hx
    rw [Real.mul_rpow ht.le hx.le, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx ρ).ne']

namespace IsRegularlyVarying

/-- The product of two regularly varying functions is regularly varying, and its index is the sum of
the indices. -/
lemma mul (hf : IsRegularlyVarying f ρ l) (hg : IsRegularlyVarying g ρ' l) :
    IsRegularlyVarying (fun x ↦ f x * g x) (ρ + ρ') l where
  measurable := hf.measurable.mul hg.measurable
  eventually_pos := by
    filter_upwards [hf.eventually_pos, hg.eventually_pos] with x hx hx' using mul_pos hx hx'
  tendsto_div t ht := by
    simpa only [Real.rpow_add ht, mul_div_mul_comm] using
      (hf.tendsto_div t ht).mul (hg.tendsto_div t ht)

/-- A positive multiple of a regularly varying function is regularly varying of the same index. -/
lemma const_mul (hf : IsRegularlyVarying f ρ l) {c : ℝ} (hc : 0 < c) :
    IsRegularlyVarying (fun x ↦ c * f x) ρ l := by
  simpa using (isRegularlyVarying_const hc l).mul hf

/-- The inverse of a regularly varying function of index `ρ` is regularly varying of index `-ρ`. -/
lemma inv (hf : IsRegularlyVarying f ρ l) : IsRegularlyVarying (fun x ↦ (f x)⁻¹) (-ρ) l where
  measurable := hf.measurable.inv
  eventually_pos := hf.eventually_pos.mono fun _ hx ↦ inv_pos.2 hx
  tendsto_div t ht := by
    simpa only [Real.rpow_neg ht.le, inv_div_inv, inv_div] using
      (hf.tendsto_div t ht).inv₀ (Real.rpow_pos_of_pos ht ρ).ne'

/-- The quotient of two regularly varying functions is regularly varying, and its index is the
difference of the indices. -/
lemma div (hf : IsRegularlyVarying f ρ l) (hg : IsRegularlyVarying g ρ' l) :
    IsRegularlyVarying (fun x ↦ f x / g x) (ρ - ρ') l := by
  simpa only [div_eq_mul_inv, sub_eq_add_neg] using hf.mul hg.inv

/-- The power `p` of a regularly varying function of index `ρ` is regularly varying of index
`ρ * p`. -/
lemma rpow_const (hf : IsRegularlyVarying f ρ l) (p : ℝ) :
    IsRegularlyVarying (fun x ↦ f x ^ p) (ρ * p) l where
  measurable := hf.measurable.pow_const p
  eventually_pos := hf.eventually_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx p
  tendsto_div t ht := by
    rw [Real.rpow_mul ht.le]
    refine ((hf.tendsto_div t ht).rpow_const (.inl (Real.rpow_pos_of_pos ht ρ).ne')).congr' ?_
    filter_upwards [hf.eventually_pos, hf.eventually_pos_const_mul ht] with x hx hx'
    exact Real.div_rpow hx'.le hx.le p

/-- A measurable function that is asymptotically equivalent to a regularly varying function is
regularly varying of the same index, along a filter that the maps `x ↦ t * x`, `t > 0`, preserve. -/
lemma of_isEquivalent (hf : IsRegularlyVarying f ρ l) (hg : Measurable g) (hgf : g ~[l] f)
    (hl : ∀ t : ℝ, 0 < t → Tendsto (fun x ↦ t * x) l l) : IsRegularlyVarying g ρ l := by
  have h1 : Tendsto (g / f) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hf.eventually_pos.mono fun _ hx ↦ hx.ne')).1 hgf
  refine ⟨hg, ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hf.eventually_pos, h1.eventually_const_lt one_pos] with x hx hx'
    exact (div_pos_iff_of_pos_right hx).1 hx'
  · have h2 := (hf.tendsto_comp_const_mul_div h1 ht (hl t ht)).div h1 one_ne_zero
    rw [one_mul, div_one] at h2
    refine h2.congr' ?_
    filter_upwards [hf.eventually_pos] with x hx using div_div_div_cancel_right₀ hx.ne' _ _

/-- A measurable function `g` whose ratio `g x / f x` to a regularly varying function `f` has a
finite positive limit is regularly varying of the same index, along a filter that the maps
`x ↦ t * x`, `t > 0`, preserve. -/
lemma of_tendsto_div (hf : IsRegularlyVarying f ρ l) (hg : Measurable g) {a : ℝ} (ha : 0 < a)
    (hgf : Tendsto (fun x ↦ g x / f x) l (𝓝 a))
    (hl : ∀ t : ℝ, 0 < t → Tendsto (fun x ↦ t * x) l l) : IsRegularlyVarying g ρ l := by
  refine (hf.const_mul ha).of_isEquivalent hg (isEquivalent_of_tendsto_one ?_) hl
  simpa [Pi.div_def, mul_comm a, div_mul_eq_div_div, ha.ne'] using hgf.div_const a

/-- If `f` is regularly varying of index `ρ` along `l`, then `x ↦ f x⁻¹` is regularly varying of
index `-ρ` along the image of `l` by `x ↦ x⁻¹`. -/
lemma comp_inv (hf : IsRegularlyVarying f ρ l) : IsRegularlyVarying (fun x ↦ f x⁻¹) (-ρ) l⁻¹ where
  measurable := hf.measurable.comp measurable_inv
  eventually_pos := by
    rw [← Filter.map_inv, eventually_map]
    simpa using hf.eventually_pos
  tendsto_div t ht := by
    rw [← Filter.map_inv, tendsto_map'_iff, Real.rpow_neg ht.le, ← Real.inv_rpow ht.le]
    simpa only [Function.comp_def, mul_inv, inv_inv] using hf.tendsto_div t⁻¹ (inv_pos.2 ht)

end IsRegularlyVarying

/-- Along a filter of positive reals, a measurable function `f` is regularly varying of index `ρ` if
and only if `x ↦ f x / x ^ ρ` is slowly varying. -/
lemma isRegularlyVarying_iff_div_rpow (hl : ∀ᶠ x in l, 0 < x) (hf : Measurable f) :
    IsRegularlyVarying f ρ l ↔ IsRegularlyVarying (fun x ↦ f x / x ^ ρ) 0 l := by
  refine ⟨fun h ↦ by simpa using h.div (isRegularlyVarying_rpow ρ hl), fun h ↦ ⟨hf, ?_, ?_⟩⟩
  · filter_upwards [h.eventually_pos, hl] with x hx hx0
    exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx0 ρ)).1 hx
  · intro t ht
    have h' := h.mul (isRegularlyVarying_rpow ρ hl)
    rw [zero_add] at h'
    refine (h'.tendsto_div t ht).congr' ?_
    filter_upwards [hl] with x hx
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx ρ).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos (mul_pos ht hx) ρ).ne']

/-- `x ↦ f x⁻¹` is regularly varying of index `-ρ` along `l` if and only if `f` is regularly varying
of index `ρ` along the image of `l` by `x ↦ x⁻¹`. -/
lemma isRegularlyVarying_comp_inv_iff :
    IsRegularlyVarying (fun x ↦ f x⁻¹) (-ρ) l ↔ IsRegularlyVarying f ρ l⁻¹ :=
  ⟨fun h ↦ by simpa using h.comp_inv, fun h ↦ by simpa using h.comp_inv⟩

/-- `x ↦ f x⁻¹` is regularly varying of index `-ρ` at `∞` if and only if `f` is regularly varying of
index `ρ` at `0⁺`. -/
lemma isRegularlyVarying_comp_inv_atTop_iff :
    IsRegularlyVarying (fun x ↦ f x⁻¹) (-ρ) atTop ↔ IsRegularlyVarying f ρ (𝓝[>] 0) := by
  rw [isRegularlyVarying_comp_inv_iff, inv_atTop₀]

/-- `x ↦ f x⁻¹` is regularly varying of index `-ρ` at `0⁺` if and only if `f` is regularly varying
of index `ρ` at `∞`. -/
lemma isRegularlyVarying_comp_inv_nhdsGT_zero_iff :
    IsRegularlyVarying (fun x ↦ f x⁻¹) (-ρ) (𝓝[>] 0) ↔ IsRegularlyVarying f ρ atTop := by
  rw [isRegularlyVarying_comp_inv_iff, inv_nhdsGT_zero]

end Asymptotics
