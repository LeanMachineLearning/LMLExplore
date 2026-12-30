/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.RiskSafety.Basic
public import LMLExplore.MeasureTheory.Measure.LikelihoodRatio
import LMLExplore.Topology.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Order.Monotone.Extension

/-!
# Post-hoc tests that are admissible against constant losses: a necessary criterion

Let `P` be a simple null, `Q` a simple alternative, `LR ∈ [0, ∞]` the likelihood ratio
`MeasureTheory.likelihoodRatio Q P` of `Q` against `P`, `L b ∈ (0, ∞)` the losses, indexed by any
type of scenarios, and `M = ⨆ b, L b`. This file is about the family of tests `min 1 (E / L b)` of
an e-variable `E` for `{P}`, and the following three conditions on `E`.

* **(S)** The mean of `E` under `P` is `1`, `E` is `0` where `LR = 0`, and `E` is at least `M` where
  `LR = ∞`.
* **(M)** Where `0 < LR < ∞`, `E` is almost surely a nondecreasing function of `LR`.
* **(G)** Where `0 < LR < ∞`, `E` is almost surely at most `M`, and for each gap of the set of the
  losses and of `0`, `E` is in the gap for at most one value of `LR`, up to null sets.

If the family of tests of `E` is `const`-admissible, `E` is a function of `LR` and
`1 ≤ M * P {LR ≠ 0}`, then the three conditions hold. The measure `P` is σ-finite and `Q` is finite.

## Main definitions

* `ProbabilityTheory.SatisfiesPostHocCriterion E P Q L`: the three conditions.

## Main statements

In the last three statements the losses are in `(0, ∞)`, `P` is σ-finite, `Q` is finite, `E` is an
e-variable for `{P}`, and its family of tests is `const`-admissible.

* `ProbabilityTheory.satisfiesPostHocCriterion_iff_ae_mem_Ioo`: for σ-finite `P` and `Q`, the
  conditions (M) and (G) can be asked only where `0 < LR < ∞`.
* `ProbabilityTheory.IsConstAdmissible.ae_iSup_le`: `E` is `Q`-almost surely at least `M` where
  `LR = ∞`.
* `ProbabilityTheory.IsConstAdmissible.exists_threshold`: if no loss is in `(v, w)` and `E ≤ M`
  `P`-almost surely, then there is a threshold `κ` such that `P`-almost surely `LR ≥ κ` where
  `E > v`, and `LR ≤ κ` where `E < w`.
* `ProbabilityTheory.IsConstAdmissible.satisfiesPostHocCriterion`: **the criterion is necessary**.
  If `E` is `P`-almost surely a function of `LR` and `1 ≤ M * P {LR ≠ 0}`, then the three conditions
  hold.

## Implementation notes

Each condition comes from the comparison of `E` with another e-variable. For (S) and `E ≤ M`, it is
`E` raised to `∞` where `LR = ∞`, or `min E M` increased by a positive function where `LR ≠ 0`. For
(M) and (G), a part of the value of `E` is transferred from the event `{v < E, LR < r}` to the event
`{E < w, r' < LR}`, with `r < r'`.

Adapted from `EValuesResearch/Results/PostHocAdmissibility/Defs.lean` and
`EValuesResearch/Results/PostHocAdmissibility/Necessity.lean` in `RemyDegenne/evalues_research` at
commit `6db2ef6`.

## References

* [CLRG26] B. Chugg, T. Lardy, A. Ramdas and P. Grünwald, *On admissibility in post-hoc hypothesis
  testing*, arXiv:2508.00770v3.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 65, Section 2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓑 : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {L : 𝓑 → ℝ≥0∞}
  {E F : Ω → ℝ≥0∞} {v w r r' : ℝ≥0∞}

/-! ### The three conditions -/

/-- The three conditions (S), (M) and (G) of [EVR26, Note 65, Section 2] on a statistic `E`, for the
simple null `P`, the simple alternative `Q` and the losses `L`, with `LR` the likelihood ratio of
`Q` against `P`. The first three fields are (S), the fourth one is (M) and the last two are (G). The
conditions (M) and (G) are stated `P`-almost surely, without the restriction to `{0 < LR < ∞}`: see
`satisfiesPostHocCriterion_iff_ae_mem_Ioo`. The gaps are those of the set of the losses and of `0`:
see `isGap_insert_zero_range_iff`. -/
structure SatisfiesPostHocCriterion (E : Ω → ℝ≥0∞) (P Q : Measure Ω) (L : 𝓑 → ℝ≥0∞) : Prop where
  /-- The mean of `E` under the null is `1`. -/
  lintegral_eq_one : ∫⁻ ω, E ω ∂P = 1
  /-- `E` is `0` where the likelihood ratio is `0`. -/
  ae_eq_zero : ∀ᵐ ω ∂P, likelihoodRatio Q P ω = 0 → E ω = 0
  /-- `E` is at least all the losses where the likelihood ratio is infinite. -/
  ae_iSup_le : ∀ᵐ ω ∂Q, likelihoodRatio Q P ω = ∞ → ⨆ b, L b ≤ E ω
  /-- `E` is a nondecreasing function of the likelihood ratio. -/
  exists_monotone : ∃ g : ℝ≥0∞ → ℝ≥0∞, Monotone g ∧ ∀ᵐ ω ∂P, E ω = g (likelihoodRatio Q P ω)
  /-- `E` is at most the supremum of the losses. -/
  ae_le_iSup : ∀ᵐ ω ∂P, E ω ≤ ⨆ b, L b
  /-- `E` is in a gap of the set of the losses and of `0` for at most one value of the likelihood
  ratio. -/
  exists_ae_eq_of_isGap : ∀ l u, (insert 0 (range L)).IsGap l u →
    ∃ r, ∀ᵐ ω ∂P, E ω ∈ Ioo l u → likelihoodRatio Q P ω = r

/-- For σ-finite measures, the conditions (M) and (G) of `SatisfiesPostHocCriterion` can be asked
only where the likelihood ratio is in `(0, ∞)`. -/
theorem satisfiesPostHocCriterion_iff_ae_mem_Ioo [SigmaFinite P] [SigmaFinite Q] :
    SatisfiesPostHocCriterion E P Q L ↔
      (∫⁻ ω, E ω ∂P = 1 ∧ (∀ᵐ ω ∂P, likelihoodRatio Q P ω = 0 → E ω = 0) ∧
        ∀ᵐ ω ∂Q, likelihoodRatio Q P ω = ∞ → ⨆ b, L b ≤ E ω) ∧
      (∃ g : ℝ≥0∞ → ℝ≥0∞, Monotone g ∧
        ∀ᵐ ω ∂P, likelihoodRatio Q P ω ∈ Ioo 0 ∞ → E ω = g (likelihoodRatio Q P ω)) ∧
      (∀ᵐ ω ∂P, likelihoodRatio Q P ω ∈ Ioo 0 ∞ → E ω ≤ ⨆ b, L b) ∧
      ∀ l u, (insert 0 (range L)).IsGap l u → ∃ r, ∀ᵐ ω ∂P,
        likelihoodRatio Q P ω ∈ Ioo 0 ∞ → E ω ∈ Ioo l u → likelihoodRatio Q P ω = r := by
  refine ⟨fun ⟨h1, h2, h3, ⟨g, hg, hEg⟩, h5, h6⟩ ↦ ⟨⟨h1, h2, h3⟩,
    ⟨g, hg, hEg.mono fun ω hω _ ↦ hω⟩, h5.mono fun ω hω _ ↦ hω,
    fun l u hlu ↦ (h6 l u hlu).imp fun r hr ↦ hr.mono fun ω hω _ ↦ hω⟩, ?_⟩
  rintro ⟨⟨h1, h2, h3⟩, ⟨g, hg, hEg⟩, h5, h6⟩
  -- the likelihood ratio is in `(0, ∞)`, or `E` and the likelihood ratio are `0`
  have hae : ∀ᵐ ω ∂P, likelihoodRatio Q P ω ∈ Ioo 0 ∞ ∨ likelihoodRatio Q P ω = 0 ∧ E ω = 0 := by
    filter_upwards [ae_likelihoodRatio_ne_top Q P, h2] with ω htop h0
    rcases eq_or_ne (likelihoodRatio Q P ω) 0 with h | h
    · exact .inr ⟨h, h0 h⟩
    · exact .inl ⟨pos_iff_ne_zero.2 h, htop.lt_top⟩
  refine ⟨h1, h2, h3, ⟨({0}ᶜ : Set ℝ≥0∞).indicator g, fun x y hxy ↦ ?_, ?_⟩, ?_, fun l u hlu ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simpa [hx, (pos_iff_ne_zero.2 hx |>.trans_le hxy).ne'] using hg hxy
  · filter_upwards [hae, hEg] with ω hω hω'
    rcases hω with h | ⟨h, h0⟩
    · simpa [h.1.ne'] using hω' h
    · simp [h, h0]
  · filter_upwards [hae, h5] with ω hω hω'
    rcases hω with h | ⟨-, h0⟩
    · exact hω' h
    · simp [h0]
  · obtain ⟨r, hr⟩ := h6 l u hlu
    refine ⟨r, ?_⟩
    filter_upwards [hae, hr] with ω hω hω' hlu
    rcases hω with h | ⟨-, h0⟩
    · exact hω' h hlu
    · exact absurd (h0 ▸ hlu.1) not_lt_zero

/-! ### Necessity -/

section Necessity

variable [SigmaFinite P] [IsFiniteMeasure Q]

/-- For losses in `(0, ∞)`, a σ-finite null `P` and a finite alternative `Q`, an e-variable whose
family of tests is `const`-admissible is `Q`-almost surely at least all the losses where the
likelihood ratio of `Q` against `P` is infinite. -/
theorem IsConstAdmissible.ae_iSup_le (h : IsConstAdmissible (postHocTest L E) {P} Q L)
    (hE : IsEVar E {P}) (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞) :
    ∀ᵐ ω ∂Q, likelihoodRatio Q P ω = ∞ → ⨆ b, L b ≤ E ω := by
  classical
  have hF := hE.piecewise_top (measurable_likelihoodRatio Q P (measurableSet_singleton ∞)) <| by
    simp only [mem_singleton_iff, forall_eq]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_likelihoodRatio_ne_top Q P)
  have hle (ω : Ω) : E ω ≤ (likelihoodRatio Q P ⁻¹' {∞}).piecewise (fun _ ↦ ∞) E ω := by
    by_cases hω : ω ∈ likelihoodRatio Q P ⁻¹' {∞} <;> simp [hω]
  filter_upwards [h.min_iSup_ae_eq hL₀ hL hF
    (ae_of_all _ fun ω ↦ (min_le_left _ _).trans (hle ω))] with ω hω hω'
  rw [piecewise_eq_of_mem _ _ _ (by exact hω'), min_eq_right le_top] at hω
  exact min_eq_right_iff.1 hω

/-- If `1 ≤ M * P {LR ≠ 0}`, the integral of `min E M` over `{LR ≠ 0}` is at least `1`, for an
e-variable `E` whose family of tests is `const`-admissible. -/
private theorem IsConstAdmissible.one_le_setLIntegral
    (h : IsConstAdmissible (postHocTest L E) {P} Q L) (hE : IsEVar E {P}) (hL₀ : ∀ b, L b ≠ 0)
    (hL : ∀ b, L b ≠ ∞) (hM : 1 ≤ (⨆ b, L b) * P {ω | likelihoodRatio Q P ω ≠ 0}) :
    1 ≤ ∫⁻ ω in {ω | likelihoodRatio Q P ω ≠ 0}, min (E ω) (⨆ b, L b) ∂P := by
  set A := {ω | likelihoodRatio Q P ω ≠ 0} with hA
  have hAm : MeasurableSet A := measurableSet_likelihoodRatio_ne_zero Q P
  by_contra! hlt
  obtain ⟨g, hg0, hgm, hg⟩ := exists_pos_lintegral_lt_of_sigmaFinite P (tsub_pos_of_lt hlt).ne'
  have hF : IsEVar (A.indicator fun ω ↦ min (E ω) (⨆ b, L b) + g ω) {P} := by
    refine isEVar_iff_lintegral_le_one.2 ⟨((hE.measurable.min measurable_const).add
      hgm.coe_nnreal_ennreal).indicator hAm, ?_⟩
    rintro _ rfl
    rw [lintegral_indicator hAm, lintegral_add_right _ hgm.coe_nnreal_ennreal]
    exact (add_le_add_right ((setLIntegral_le_lintegral _ _).trans hg.le) _).trans_eq
      (add_tsub_cancel_of_le hlt.le)
  have hEM : ∀ᵐ ω ∂Q, ⨆ b, L b ≤ E ω := by
    have hle : ∀ᵐ ω ∂Q, min (E ω) (⨆ b, L b) ≤
        A.indicator (fun ω ↦ min (E ω) (⨆ b, L b) + g ω) ω := by
      filter_upwards [ae_likelihoodRatio_ne_zero Q P] with ω hω
      rw [indicator_of_mem (by exact hω)]
      exact le_self_add
    filter_upwards [h.min_iSup_ae_eq hL₀ hL hF hle, ae_likelihoodRatio_ne_zero Q P] with ω hω hω0
    by_contra! hltω
    rw [indicator_of_mem (by exact hω0), min_eq_left hltω.le] at hω
    refine (lt_min (ENNReal.lt_add_right hltω.ne_top ?_) hltω).ne hω
    exact (ENNReal.coe_pos.2 (hg0 ω)).ne'
  refine hlt.not_ge (hM.trans ?_)
  rw [← setLIntegral_const]
  refine setLIntegral_mono_ae' hAm ?_
  filter_upwards [ae_likelihoodRatio_ne_zero_imp_iff.2 (hEM.mono fun _ hω _ ↦ hω)] with ω hω hωA
  exact le_min (hω hωA) le_rfl

/-- For losses in `(0, ∞)` with supremum `M`, a σ-finite null `P` and a finite alternative `Q` such
that `1 ≤ M * P {LR ≠ 0}`, where `LR` is the likelihood ratio of `Q` against `P`, an e-variable `E`
whose family of tests is `const`-admissible is `P`-almost surely equal to `min E M` where `LR ≠ 0`,
and to `0` where `LR = 0`. -/
theorem IsConstAdmissible.ae_eq_indicator (h : IsConstAdmissible (postHocTest L E) {P} Q L)
    (hE : IsEVar E {P}) (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞)
    (hM : 1 ≤ (⨆ b, L b) * P {ω | likelihoodRatio Q P ω ≠ 0}) :
    E =ᵐ[P] {ω | likelihoodRatio Q P ω ≠ 0}.indicator fun ω ↦ min (E ω) (⨆ b, L b) := by
  have hle : {ω | likelihoodRatio Q P ω ≠ 0}.indicator (fun ω ↦ min (E ω) (⨆ b, L b)) ≤ E :=
    indicator_le fun ω _ ↦ min_le_left _ _
  have hE1 : ∫⁻ ω, E ω ∂P ≤ 1 := hE.lintegral_le_one rfl
  refine (ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hle) (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono hle).trans hE1)) hE.measurable.aemeasurable ?_).symm
  rw [lintegral_indicator (measurableSet_likelihoodRatio_ne_zero Q P)]
  exact hE1.trans (h.one_le_setLIntegral hE hL₀ hL hM)

/-- **The transfer argument.** Let `r < r'`, let `u ≤ E` be `0` outside of `{LR ≤ r}`, and let `v`,
with mean at most `1` under `P`, be `0` outside of `{r' ≤ LR}`. If each loss is at most `E - u`
where `u ≠ 0`, or at least `E + v` where `v ≠ 0`, with one loss of the second kind, then `u` or `v`
has mean `0` under `P`. -/
private theorem IsConstAdmissible.lintegral_eq_zero_or_lintegral_eq_zero
    (h : IsConstAdmissible (postHocTest L E) {P} Q L) (hE : IsEVar E {P}) (hL₀ : ∀ b, L b ≠ 0)
    (hL : ∀ b, L b ≠ ∞) {u v : Ω → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) (huE : u ≤ E)
    (hv1 : ∫⁻ ω, v ω ∂P ≤ 1) (hr : r < r') (hur : ∀ ω, u ω ≠ 0 → likelihoodRatio Q P ω ≤ r)
    (hvr : ∀ ω, v ω ≠ 0 → r' ≤ likelihoodRatio Q P ω)
    (hLuv : ∀ b, (∀ ω, u ω ≠ 0 → L b ≤ E ω - u ω) ∨ ∀ ω, v ω ≠ 0 → E ω + v ω ≤ L b)
    (hLv : ∃ b, ∀ ω, v ω ≠ 0 → E ω + v ω ≤ L b) :
    ∫⁻ ω, u ω ∂P = 0 ∨ ∫⁻ ω, v ω ∂P = 0 := by
  have hu1 : ∫⁻ ω, u ω ∂P ≤ 1 := (lintegral_mono huE).trans (hE.lintegral_le_one rfl)
  -- otherwise a transfer from `u` to `v` would increase the power
  by_contra! hne
  set a := ∫⁻ ω, u ω ∂P
  set c := ∫⁻ ω, v ω ∂P
  have hcu (ω : Ω) : c * u ω ≤ u ω := mul_le_of_le_one_left' hv1
  have hav (ω : Ω) : a * v ω ≤ v ω := mul_le_of_le_one_left' hu1
  have hv' (b : 𝓑) (hb : ∀ ω, v ω ≠ 0 → E ω + v ω ≤ L b) (ω : Ω) (hω : a * v ω ≠ 0) :
      E ω + a * v ω ≤ L b :=
    (add_le_add_right (hav ω) _).trans (hb ω (right_ne_zero_of_mul hω))
  -- the transfer of `c u` to `a v` keeps the mean under `P`
  have key : ∫⁻ ω, a * v ω ∂Q ≤ ∫⁻ ω, c * u ω ∂Q := by
    refine h.lintegral_le_of_transfer hE hL₀ hL (hu.const_mul c) (hv.const_mul a)
      (fun ω ↦ (hcu ω).trans (huE ω)) ?_ (fun b ↦ (hLuv b).imp
        (fun hb ↦ ae_of_all _ fun ω hω ↦ ?_) fun hb ↦ ae_of_all _ (hv' b hb))
      (hLv.imp fun b hb ↦ ae_of_all _ (hv' b hb))
    · simp only [mem_singleton_iff, forall_eq]
      rw [lintegral_const_mul _ hv, lintegral_const_mul _ hu, mul_comm]
    · exact (hb ω (right_ne_zero_of_mul hω)).trans (tsub_le_tsub_left (hcu ω) _)
  rw [lintegral_const_mul _ hv, lintegral_const_mul _ hu] at key
  have hac : a * c ≠ 0 := mul_ne_zero hne.1 hne.2
  have hac' : a * c ≠ ∞ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hu1)
    (ne_top_of_le_ne_top ENNReal.one_ne_top hv1)
  refine hr.not_ge ((ENNReal.mul_le_mul_iff_left hac hac').1 ?_)
  calc r' * (a * c) = a * (r' * c) := by ring
  _ ≤ a * ∫⁻ ω, v ω ∂Q := by
    gcongr
    exact mul_lintegral_le_of_le_likelihoodRatio (ae_of_all _ hvr)
  _ ≤ c * ∫⁻ ω, u ω ∂Q := key
  _ ≤ c * (r * a) := by
    gcongr
    exact lintegral_le_mul_of_likelihoodRatio_le hr.ne_top (ae_of_all _ hur)
  _ = r * (a * c) := by ring

/-- If no loss is in `(v, w)` and some loss is at least `w`, then for `r < r'` one of the events
`{v < E, LR < r}` and `{E < w, r' < LR}` is `P`-null. -/
private theorem IsConstAdmissible.ae_imp_le_or_ae_imp_ge
    (h : IsConstAdmissible (postHocTest L E) {P} Q L) (hE : IsEVar E {P}) (hL₀ : ∀ b, L b ≠ 0)
    (hL : ∀ b, L b ≠ ∞) (hvw : ∀ b, L b ≤ v ∨ w ≤ L b) (hw : ∃ b, w ≤ L b) (hr : r < r') :
    (∀ᵐ ω ∂P, v < E ω → r ≤ likelihoodRatio Q P ω) ∨
      ∀ᵐ ω ∂P, E ω < w → likelihoodRatio Q P ω ≤ r' := by
  have hℓ := measurable_likelihoodRatio Q P
  obtain ⟨g, hg0, hgm, hg⟩ := exists_pos_lintegral_lt_of_sigmaFinite P one_ne_zero
  set A := {ω | (v < E ω ∧ E ω ≠ ∞) ∧ likelihoodRatio Q P ω < r}
  set B := {ω | E ω < w ∧ r' < likelihoodRatio Q P ω}
  have hAm : MeasurableSet A := ((hE.measurable measurableSet_Ioi).inter
    (hE.measurable (measurableSet_singleton ∞)).compl).inter (hℓ measurableSet_Iio)
  have hBm : MeasurableSet B := (hE.measurable measurableSet_Iio).inter (hℓ measurableSet_Ioi)
  -- the excess of `E` over `v` on `A`, and a part of what is missing in `E` to reach `w` on `B`
  let u : Ω → ℝ≥0∞ := A.indicator fun ω ↦ E ω - v
  let u' : Ω → ℝ≥0∞ := B.indicator fun ω ↦ min (w - E ω) (g ω)
  have hum : Measurable u := (hE.measurable.sub_const v).indicator hAm
  have hum' : Measurable u' :=
    ((hE.measurable.const_sub w).min hgm.coe_nnreal_ennreal).indicator hBm
  have hu'w (ω : Ω) (hω : u' ω ≠ 0) : E ω + u' ω ≤ w := by
    have hωB : ω ∈ B := mem_of_indicator_ne_zero hω
    simp only [u', indicator_of_mem hωB]
    exact (add_le_add_right (min_le_left _ _) _).trans_eq (add_tsub_cancel_of_le hωB.1.le)
  refine (h.lintegral_eq_zero_or_lintegral_eq_zero hE hL₀ hL hum hum'
    (indicator_le fun ω _ ↦ tsub_le_self)
    ((lintegral_mono (indicator_le fun ω _ ↦ min_le_right _ _)).trans hg.le) hr
    (fun ω hω ↦ (mem_of_indicator_ne_zero hω).2.le) (fun ω hω ↦ (mem_of_indicator_ne_zero hω).2.le)
    (fun b ↦ (hvw b).imp (fun hb ω hω ↦ ?_) fun hb ω hω ↦ (hu'w ω hω).trans hb)
    (hw.imp fun b hb ω hω ↦ (hu'w ω hω).trans hb)).imp (fun ha ↦ ?_) fun hb ↦ ?_
  · have hωA : ω ∈ A := mem_of_indicator_ne_zero hω
    simp only [u, indicator_of_mem hωA]
    rwa [ENNReal.sub_sub_cancel hωA.1.2 hωA.1.1.le]
  · filter_upwards [(lintegral_eq_zero_iff hum).1 ha, hE.ae_ne_top rfl] with ω hω hω' hvω
    by_contra! hlt
    have hωA : ω ∈ A := ⟨⟨hvω, hω'⟩, hlt⟩
    refine (tsub_pos_of_lt hvω).ne' ?_
    simpa only [u, indicator_of_mem hωA, Pi.zero_apply] using hω
  · filter_upwards [(lintegral_eq_zero_iff hum').1 hb] with ω hω hωw
    by_contra! hlt
    have hωB : ω ∈ B := ⟨hωw, hlt⟩
    refine (lt_min (tsub_pos_of_lt hωw) (ENNReal.coe_pos.2 (hg0 ω))).ne' ?_
    simpa only [u', indicator_of_mem hωB, Pi.zero_apply] using hω

/-- **One threshold for each interval without losses.** Consider losses in `(0, ∞)`, a σ-finite null
`P`, a finite alternative `Q`, and an e-variable `E` whose family of tests is `const`-admissible,
`P`-almost surely at most the supremum of the losses. If no loss is in the interval `(v, w)`, which
may be empty, then there is a threshold `κ` such that `P`-almost surely, the likelihood ratio of `Q`
against `P` is at least `κ` where `E > v`, and at most `κ` where `E < w`. -/
theorem IsConstAdmissible.exists_threshold (h : IsConstAdmissible (postHocTest L E) {P} Q L)
    (hE : IsEVar E {P}) (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞)
    (hEM : ∀ᵐ ω ∂P, E ω ≤ ⨆ b, L b) (hvw : ∀ b, L b ≤ v ∨ w ≤ L b) :
    ∃ κ, (∀ᵐ ω ∂P, v < E ω → κ ≤ likelihoodRatio Q P ω) ∧
      ∀ᵐ ω ∂P, E ω < w → likelihoodRatio Q P ω ≤ κ := by
  by_cases hw : ∃ b, w ≤ L b
  · exact Filter.exists_eventually_imp_le_and_eventually_imp_ge fun r r' hr ↦
      h.ae_imp_le_or_ae_imp_ge hE hL₀ hL hvw hw hr
  -- if all the losses are below `w`, they are at most `v`, and so is `E`
  push Not at hw
  have hMv : ⨆ b, L b ≤ v := iSup_le fun b ↦ (hvw b).resolve_right (hw b).not_ge
  exact ⟨∞, hEM.mono fun ω hω hvω ↦ absurd (hω.trans hMv) hvω.not_ge, by simp⟩

/-- If `E ≤ M` and `E` is a function of the likelihood ratio, `P`-almost surely, then this function
can be chosen nondecreasing, for an e-variable `E` whose family of tests is `const`-admissible. -/
private theorem IsConstAdmissible.exists_monotone
    (h : IsConstAdmissible (postHocTest L E) {P} Q L) (hE : IsEVar E {P}) (hL₀ : ∀ b, L b ≠ 0)
    (hL : ∀ b, L b ≠ ∞) (hEM : ∀ᵐ ω ∂P, E ω ≤ ⨆ b, L b) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : ∀ᵐ ω ∂P, E ω = f (likelihoodRatio Q P ω)) :
    ∃ g : ℝ≥0∞ → ℝ≥0∞, Monotone g ∧ ∀ᵐ ω ∂P, E ω = g (likelihoodRatio Q P ω) := by
  -- one threshold for each value in a countable dense set
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0∞
  have := hD.to_subtype
  choose κ hκ hκ' using fun q : D ↦
    h.exists_threshold hE hL₀ hL hEM (v := q) (w := q) fun b ↦ le_total _ _
  let s : Set Ω := {ω | E ω = f (likelihoodRatio Q P ω) ∧ ∀ q : D,
    (q < E ω → κ q ≤ likelihoodRatio Q P ω) ∧ (E ω < q → likelihoodRatio Q P ω ≤ κ q)}
  have hs : ∀ᵐ ω ∂P, ω ∈ s := by
    filter_upwards [hf, ae_all_iff.2 hκ, ae_all_iff.2 hκ'] with ω h1 h2 h3
    exact ⟨h1, fun q ↦ ⟨h2 q, h3 q⟩⟩
  have hmono : MonotoneOn f (likelihoodRatio Q P '' s) := by
    rintro _ ⟨ω, hω, rfl⟩ _ ⟨ω', hω', rfl⟩ hle
    by_contra! hlt
    rw [← hω.1, ← hω'.1] at hlt
    obtain ⟨q, hqD, hq, hq'⟩ := hDd.exists_between hlt
    have heq := hle.antisymm (((hω'.2 ⟨q, hqD⟩).2 hq).trans ((hω.2 ⟨q, hqD⟩).1 hq'))
    exact hlt.ne (by rw [hω.1, hω'.1, heq])
  obtain ⟨g, hg, hfg⟩ := hmono.exists_monotone_extension (OrderBot.bddBelow _) (OrderTop.bddAbove _)
  exact ⟨g, hg, hs.mono fun ω hω ↦ hω.1.trans (hfg ⟨ω, hω, rfl⟩)⟩

/-- **The criterion is necessary**, one direction of [EVR26, Note 65, Theorem 2.1]. Consider losses
in `(0, ∞)` with supremum `M`, a σ-finite null `P` and a finite alternative `Q`, with likelihood
ratio `LR` of `Q` against `P`, such that `1 ≤ M * P {LR ≠ 0}`. If the family of tests
`min 1 (E / L b)` of an e-variable `E` is `const`-admissible, and `E` is `P`-almost surely a
function of `LR`, then `E` satisfies the conditions (S), (M) and (G) of
`SatisfiesPostHocCriterion`. -/
theorem IsConstAdmissible.satisfiesPostHocCriterion
    (h : IsConstAdmissible (postHocTest L E) {P} Q L) (hE : IsEVar E {P})
    (hL₀ : ∀ b, L b ≠ 0) (hL : ∀ b, L b ≠ ∞)
    (hM : 1 ≤ (⨆ b, L b) * P {ω | likelihoodRatio Q P ω ≠ 0}) {f : ℝ≥0∞ → ℝ≥0∞}
    (hf : ∀ᵐ ω ∂P, E ω = f (likelihoodRatio Q P ω)) : SatisfiesPostHocCriterion E P Q L := by
  have hEM : ∀ᵐ ω ∂P, E ω ≤ ⨆ b, L b := by
    filter_upwards [h.ae_eq_indicator hE hL₀ hL hM] with ω hω
    rw [hω]
    exact indicator_apply_le' (fun _ ↦ min_le_right _ _) fun _ ↦ zero_le
  refine ⟨le_antisymm (hE.lintegral_le_one rfl) ?_, ?_, h.ae_iSup_le hE hL₀ hL,
    h.exists_monotone hE hL₀ hL hEM hf, hEM, fun l u hlu ↦ ?_⟩
  · exact (h.one_le_setLIntegral hE hL₀ hL hM).trans
      ((setLIntegral_le_lintegral _ _).trans (lintegral_mono fun ω ↦ min_le_left _ _))
  · filter_upwards [h.ae_eq_indicator hE hL₀ hL hM] with ω hω h0
    rw [hω, indicator_of_notMem (by simpa using h0)]
  · obtain ⟨κ, hκ, hκ'⟩ := h.exists_threshold hE hL₀ hL hEM (v := l) (w := u) fun b ↦ by
      by_contra! hb
      exact disjoint_left.1 hlu.disjoint hb (mem_insert_of_mem _ (mem_range_self b))
    refine ⟨κ, ?_⟩
    filter_upwards [hκ, hκ'] with ω hω hω' hωlu
    exact (hω' hωlu.2).antisymm (hω hωlu.1)

end Necessity

end ProbabilityTheory
