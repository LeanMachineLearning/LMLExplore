/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.BipolarRate.Design.Growth
public import LMLExplore.EValues.BipolarRate.Design.Saturation.Basic
public import LMLExplore.MeasureTheory.Measure.AddContent.Ultrafilter
import LMLExplore.Data.EReal.BigOperators
import LMLExplore.EValues.BipolarRate.Design.NearbyLaws
import LMLExplore.EValues.BipolarRate.Design.Saturation.Bound
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Basic
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.ChargedPart
import LMLExplore.MeasureTheory.Measure.CompleteLattice
import LMLExplore.MeasureTheory.Measure.Setwise.Convergence

/-!
# The growth of the designs is attained in the design saturation

Finitely many sources `a : α` produce observations in an arbitrary measurable space, `μ` is an
instance of probability measures and `Λ` a nonempty set of such instances. For every `x : α → ℝ≥0`,
some member `S` of the design saturation of `Λ` satisfies
`∑ a, x a * klIntegral (μ a) (S a) = designGrowth μ Λ x`. Every member gives at least the growth
(`ProbabilityTheory.designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation`), so the growth of
the designs proportional to `x` is the smallest value of this sum over the design saturation, and it
is attained [EVR26, Note 58]. No countability, topology or dominating measure is assumed.

The member `S` is a limit. There are instances `ν i ∈ Λ` and `θ i` such that the laws of the tables
under the `θ i` tend to those under `μ` on every measurable set, while
`∑ a, x a * klDiv (θ i a) (ν i a)` is at most the growth plus a quantity that tends to `0`
(`LMLExplore.EValues.BipolarRate.Design.NearbyLaws`). The `ν i` have no common dominating measure
and no limit in general, but their parts charged by the `θ i` have limits, and `S` is made of these.

## Main statements

* `ProbabilityTheory.exists_designLaw_le_ultrafilterContent_and_klIntegral_le`: if the laws of the
  tables under the `θ i` tend to those under `μ` along an ultrafilter, there is a family `S` of
  measures such that the law of every table under `S` is below the limit of its laws under the
  `ν i`, and `klIntegral (μ a) (S a)` is at most the lower limit of the
  `klIntegral (θ i a) (ν i a)`.
* `ProbabilityTheory.exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le`: if the growth is
  finite, some family `S` with `∑ a, x a * klIntegral (μ a) (S a) ≤ designGrowth μ Λ x` is such that
  the laws of all the tables under `S` are below the limits of their laws under the members of `Λ`,
  along one ultrafilter.
* `ProbabilityTheory.le_ultrafilterContent_of_designLaw_le`: then each `S a` is below the limit of
  the laws of the source `a` under the members of `Λ`.
* `ProbabilityTheory.exists_mem_designSaturation_sum_mul_klIntegral_eq_designGrowth`: the growth is
  attained in the design saturation.
* `ProbabilityTheory.designGrowth_eq_iInf_designSaturation`: the growth is the infimum over the
  design saturation.
* `ProbabilityTheory.designRate_eq_iSup_iInf_designSaturation`: with at least one source, the rate
  of the designs is the supremum of these infima over the probability vectors.
* `ProbabilityTheory.designRate_eq_iSup_designGrowth`: with at least one source, the rate of the
  designs is the supremum of the growths of the designs proportional to the probability vectors.

## Implementation notes

* The part of `ν i a` on which `dθ i a/dν i a` is larger than `c` is at most `c⁻¹ • θ i a`, which
  converges. So these parts have a limit `T c a` along an ultrafilter which is a measure
  (`MeasureTheory.exists_measure_le_forall_tendsto_ultrafilter`), and their products tend to the
  products of the `T c a` (`MeasureTheory.tendsto_measure_pi_of_le_of_tendsto`). The measure `S a`
  is the supremum of the `T c a` for `c = 1 / (k + 1)`.
* The second statement gives more than a member of the design saturation: the laws of the tables of
  all the designs are below limits of laws of `Λ` along one ultrafilter, without mixtures.

The statements are adapted from `EValuesResearch/Results/SingleLetterRate/Limit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the family `S` comes from the countably
additive parts of a generalized law of the null.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 58, *The bipolar rate is a single-letter relative entropy, on every measurable
  space*, Sections 2 and 5.
-/

public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

variable {α 𝓧 : Type*} [Fintype α] {m𝓧 : MeasurableSpace 𝓧} {Λ : Set (α → Measure 𝓧)}

/-! ### Limits of instances with convergent nearby laws -/

section Limit

variable {ι : Type*} {𝓤 : Ultrafilter ι} {θ ν : ι → α → Measure 𝓧} {μ : α → Measure 𝓧}
  [∀ i a, IsProbabilityMeasure (θ i a)] [∀ i a, IsProbabilityMeasure (ν i a)]
  [∀ a, IsProbabilityMeasure (μ a)] {s : Set α}

omit [∀ i a, IsProbabilityMeasure (θ i a)] [∀ a, IsProbabilityMeasure (μ a)] in
/-- If the laws of the tables of all the designs that observe only sources in `s` converge on the
measurable sets, then the laws of the sources in `s` converge. -/
private lemma tendsto_measure_of_forall_tendsto_designLaw {l : Filter ι}
    (hθ : ∀ n : α → ℕ, (∀ a ∉ s, n a = 0) → ∀ B, MeasurableSet B →
      Tendsto (fun i ↦ designLaw (θ i) n B) l (𝓝 (designLaw μ n B))) {a : α} (ha : a ∈ s)
    {B : Set 𝓧} (hB : MeasurableSet B) : Tendsto (fun i ↦ θ i a B) l (𝓝 (μ a B)) := by
  classical
  have h (ρ : α → Measure 𝓧) :=
    measurePreserving_designLaw_single ρ (a := a) ⟨a, 0, by simp⟩
  have h1 := hθ (Pi.single a 1) (fun b hb ↦ by grind) _ ((h μ).measurable hB)
  rw [(h μ).measure_preimage hB.nullMeasurableSet] at h1
  exact h1.congr fun i ↦ (h (θ i)).measure_preimage hB.nullMeasurableSet

omit [∀ i a, IsProbabilityMeasure (θ i a)] in
/-- If the laws of the tables under the `θ i` converge along an ultrafilter, for the designs that
observe only sources in `s`, then the parts of the `ν i a` on which `dθ i a/dν i a` is larger than
`c` converge to a finite measure `T a`, for `a ∈ s`. For every design, the law of the table under
`T` is below the limit of its laws under the `ν i`. -/
private lemma exists_measure_tendsto_chargedPart
    (hθ : ∀ n : α → ℕ, (∀ a ∉ s, n a = 0) → ∀ B, MeasurableSet B →
      Tendsto (fun i ↦ designLaw (θ i) n B) 𝓤 (𝓝 (designLaw μ n B))) {c : ℝ≥0∞} (hc : c ≠ 0) :
    ∃ T : α → Measure 𝓧, (∀ a ∉ s, T a = 0) ∧ (∀ a, IsFiniteMeasure (T a)) ∧
      (∀ a ∈ s, ∀ B, MeasurableSet B →
        Tendsto (fun i ↦ (ν i a).chargedPart (θ i a) c B) 𝓤 (𝓝 (T a B))) ∧
      ∀ n B, MeasurableSet B →
        designLaw T n B ≤ ultrafilterContent 𝓤 (fun i ↦ designLaw (ν i) n) B := by
  have hc' : c⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc
  -- the charged parts are below multiples of the `θ i a`, which converge
  have hT (a : α) : ∃ T : Measure 𝓧, (a ∉ s → T = 0) ∧ IsFiniteMeasure T ∧ (a ∈ s →
      ∀ B, MeasurableSet B → Tendsto (fun i ↦ (ν i a).chargedPart (θ i a) c B) 𝓤 (𝓝 (T B))) := by
    by_cases ha : a ∈ s
    swap
    · exact ⟨0, fun _ ↦ rfl, inferInstance, fun h ↦ absurd h ha⟩
    have : IsFiniteMeasure (c⁻¹ • μ a) := Measure.smul_finite _ hc'
    obtain ⟨T, hTμ, hT⟩ := exists_measure_le_forall_tendsto_ultrafilter 𝓤 (ξ := c⁻¹ • μ a)
      (P := fun i ↦ (ν i a).chargedPart (θ i a) c) fun B hB ↦ by
        exact le_of_tendsto_of_tendsto (tendsto_ultrafilterContent 𝓤 _ B)
          (ENNReal.Tendsto.const_mul (tendsto_measure_of_forall_tendsto_designLaw hθ ha hB)
            (.inr hc')) (.of_forall fun i ↦ Measure.chargedPart_le_smul (ν i a) (θ i a) c B)
    exact ⟨T, fun h ↦ absurd ha h, isFiniteMeasure_of_le _ hTμ, fun _ ↦ hT⟩
  choose T hT0 hTf hT using hT
  refine ⟨T, hT0, hTf, hT, fun n B hB ↦ ?_⟩
  by_cases hn : ∀ a ∉ s, n a = 0
  swap
  · push Not at hn
    obtain ⟨a, ha, hna⟩ := hn
    simp [designLaw_eq_zero hna (hT0 a ha)]
  -- the laws of the tables converge as well, since they are below multiples of those of the `θ i`
  have hlim : Tendsto (fun i ↦ designLaw (fun a ↦ (ν i a).chargedPart (θ i a) c) n B) 𝓤
      (𝓝 (designLaw T n B)) := by
    simp_rw [designLaw_def]
    have : IsFiniteMeasure (c⁻¹ ^ (∑ a, n a) • designLaw μ n) :=
      Measure.smul_finite _ (ENNReal.pow_ne_top hc')
    refine tendsto_measure_pi_of_le_of_tendsto (νs := fun i p ↦ c⁻¹ • θ i p.1)
      (ξ := c⁻¹ ^ (∑ a, n a) • designLaw μ n)
      (fun i p ↦ Measure.chargedPart_le_smul (ν i p.1) (θ i p.1) c)
      (fun p B hB ↦ hT p.1 (by_contra fun h ↦ (Fin.pos p.2).ne' (hn _ h)) B hB) (fun B hB ↦ ?_) hB
    have h (i : ι) := designLaw_const_smul hc' (θ i) n
    simp_rw [designLaw_def (fun a ↦ c⁻¹ • θ _ a)] at h
    simp_rw [h]
    exact ENNReal.Tendsto.const_mul (hθ n hn B hB) (.inr (ENNReal.pow_ne_top hc'))
  exact le_of_tendsto_of_tendsto hlim (tendsto_ultrafilterContent 𝓤 _ B)
    (.of_forall fun i ↦ designLaw_mono (fun a ↦ Measure.chargedPart_le_self (ν i a) (θ i a) c) B)

/-- **The limit of instances that have convergent nearby laws** [EVR26, Note 58, Section 5]. Let
`θ i` and `ν i` be instances of probability measures such that, for the designs that observe only
sources in `s`, the laws of the tables under the `θ i` tend along an ultrafilter to those under an
instance `μ` of probability measures, on every measurable set. Then there is a family `S` of
measures of mass at most one, zero outside `s`, such that the law of the table of every design
under `S` is below the limit of its laws under the `ν i`, and `klIntegral (μ a) (S a)` is at most
the lower limit of the `klIntegral (θ i a) (ν i a)` for every `a ∈ s`. The `ν i` need not
converge. -/
theorem exists_designLaw_le_ultrafilterContent_and_klIntegral_le
    (hθ : ∀ n : α → ℕ, (∀ a ∉ s, n a = 0) → ∀ B, MeasurableSet B →
      Tendsto (fun i ↦ designLaw (θ i) n B) 𝓤 (𝓝 (designLaw μ n B))) :
    ∃ S : α → Measure 𝓧, (∀ a ∉ s, S a = 0) ∧ (∀ a, S a univ ≤ 1) ∧
      (∀ n B, MeasurableSet B →
        designLaw S n B ≤ ultrafilterContent 𝓤 (fun i ↦ designLaw (ν i) n) B) ∧
      ∀ a ∈ s, klIntegral (μ a) (S a) ≤ liminf (fun i ↦ klIntegral (θ i a) (ν i a)) 𝓤 := by
  -- the limits `T k` of the charged parts at the levels `1 / (k + 1)`, which increase with `k`
  let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hc (k : ℕ) : 0 < c k := by positivity
  choose T hT0 hTf hT hTn using fun k ↦ exists_measure_tendsto_chargedPart (ν := ν) hθ
    (ENNReal.ofReal_pos.2 (hc k)).ne'
  have hmono (a : α) : Monotone fun k ↦ T k a := by
    intro k m hkm
    by_cases ha : a ∈ s
    · refine Measure.le_iff.2 fun B hB ↦ le_of_tendsto_of_tendsto (hT k a ha B hB)
        (hT m a ha B hB) (.of_forall fun i ↦ Measure.chargedPart_anti ?_ B)
      exact ENNReal.ofReal_le_ofReal (Nat.one_div_le_one_div hkm)
    · simp [hT0 _ a ha]
  have hS (a : α) {B : Set 𝓧} (hB : MeasurableSet B) : (⨆ k, T k a) B = ⨆ k, T k a B :=
    Measure.iSup_apply_of_directed (hmono a).directed_le hB
  have hS1 (a : α) : (⨆ k, T k a) univ ≤ 1 := by
    refine (hS a .univ).trans_le (iSup_le fun k ↦ ?_)
    by_cases ha : a ∈ s
    · exact le_of_tendsto (hT k a ha _ .univ) (.of_forall fun i ↦
        (Measure.chargedPart_le_self _ _ _ _).trans_eq measure_univ)
    · simp [hT0 _ a ha]
  have (a : α) : IsFiniteMeasure (⨆ k, T k a) := ⟨(hS1 a).trans_lt ENNReal.one_lt_top⟩
  refine ⟨fun a ↦ ⨆ k, T k a, fun a ha ↦ by simp [hT0 _ a ha], hS1, fun n B hB ↦ ?_,
    fun a ha ↦ ?_⟩
  · simp_rw [designLaw_def]
    refine (measure_pi_le_liminf_measure_pi (l := atTop) (μs := fun k p ↦ T k p.1)
      (fun p B hB ↦ ?_) hB).trans ((liminf_le_liminf (.of_forall fun k ↦ ?_)).trans_eq
        (liminf_const _))
    · rw [hS p.1 hB]
      exact (tendsto_atTop_iSup fun k m hkm ↦ hmono p.1 hkm B).liminf_eq.ge
    · simpa only [designLaw_def] using hTn k n B hB
  · exact klIntegral_le_liminf_of_tendsto_chargedPart (M := 1)
      (fun B hB ↦ tendsto_measure_of_forall_tendsto_designLaw hθ ha hB) (fun i ↦ by simp) hc
      tendsto_one_div_add_atTop_nhds_zero_nat (T := fun k ↦ T k a)
      (fun k ↦ le_iSup (fun k ↦ T k a) k)
      fun k B hB ↦ hT k a ha B hB

omit [∀ a, IsProbabilityMeasure (μ a)] in
/-- If `∑ a, x a * klDiv (θ i a) (ν i a) ≤ d i` along an ultrafilter and `d i` tends to `D`, lower
bounds `klIntegral (μ a) (S a)` on the lower limits of the terms with `x a ≠ 0` add up to at most
`D`. -/
private lemma sum_mul_klIntegral_le_of_tendsto {x : α → ℝ≥0} {S : α → Measure 𝓧} {d : ι → ℝ≥0∞}
    {D : ℝ≥0∞} (hd : Tendsto d 𝓤 (𝓝 D))
    (h : ∀ i, ∑ a, (x a : ℝ≥0∞) * klDiv (θ i a) (ν i a) ≤ d i)
    (hS : ∀ a, x a ≠ 0 →
      klIntegral (μ a) (S a) ≤ liminf (fun i ↦ klIntegral (θ i a) (ν i a)) 𝓤) :
    ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (S a) ≤ D := by
  -- the relative entropies `klDiv (θ i a) (ν i a)` have limits `ℓ a` in `[0, ∞]`
  have hℓ (a : α) : ∃ ℓ : ℝ≥0∞, Tendsto (fun i ↦ klDiv (θ i a) (ν i a)) 𝓤 (𝓝 ℓ) :=
    ⟨_, (𝓤.map fun i ↦ klDiv (θ i a) (ν i a)).le_nhds_lim⟩
  choose ℓ hℓ using hℓ
  have hsum : ∑ a, (x a : ℝ≥0∞) * ℓ a ≤ D :=
    le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun a _ ↦
      ENNReal.Tendsto.const_mul (hℓ a) (.inr ENNReal.coe_ne_top)) hd (.of_forall h)
  refine le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 hsum)
  rw [EReal.coe_ennreal_finsetSum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [EReal.coe_ennreal_mul, EReal.coe_nnreal_eq_coe_real]
  rcases eq_or_ne (x a) 0 with ha | ha
  · simp [ha]
  refine mul_le_mul_of_nonneg_left ((hS a ha).trans_eq ?_) (EReal.coe_nonneg.2 (x a).coe_nonneg)
  simp_rw [klIntegral_eq_klDiv (by simp : θ _ a univ = ν _ a univ)]
  exact ((continuous_coe_ennreal_ereal.tendsto _).comp (hℓ a)).liminf_eq

end Limit

/-! ### The growth of the designs -/

/-- **The growth of the designs in the limit of one ultrafilter** [EVR26, Note 58, Section 5]. Let
`μ` and the members of `Λ` be instances of probability measures, and let the growth of the designs
proportional to `x` be finite. Then there are an ultrafilter on the instances that contains `Λ`, and
a family `S` of measures of mass at most one with
`∑ a, x a * klIntegral (μ a) (S a) ≤ designGrowth μ Λ x`, such that the law of the table of every
design `n` under `S` is below the limit of the laws `designLaw ν n` along the ultrafilter. -/
theorem exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    {x : α → ℝ≥0} (hx : designGrowth μ Λ x ≠ ⊤) :
    ∃ (𝓥 : Ultrafilter (α → Measure 𝓧)) (S : α → Measure 𝓧), Λ ∈ 𝓥 ∧ (∀ a, S a univ ≤ 1) ∧
      (∀ n B, MeasurableSet B →
        designLaw S n B ≤ ultrafilterContent 𝓥 (fun ν ↦ designLaw ν n) B) ∧
      ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (S a) ≤ designGrowth μ Λ x := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, designGrowth μ Λ x = ((D : ℝ≥0∞) : EReal) := by
    have h0 := EReal.coe_toENNReal
      (designGrowth_nonneg μ (fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) x)
    lift (designGrowth μ Λ x).toENNReal to ℝ≥0 using (EReal.toENNReal_ne_top_iff.2 hx) with D
    exact ⟨D, h0.symm⟩
  -- Step 1: instances `ν i ∈ Λ` and laws `θ i`, for finitely many events and a precision
  let E := {e : Σ n : α → ℕ, Set ((Σ a, Fin (n a)) → 𝓧) //
    MeasurableSet e.2 ∧ ∀ a, x a = 0 → e.1 a = 0}
  choose ν hν θ hθ hkl hev using fun i : Finset E × ℕ ↦
    exists_sum_mul_klDiv_le_and_forall_abs_sub_le μ hΛ hD.le (η := i.1) (n := fun e ↦ e.val.val.1)
      (fun e ↦ e.val.property.2) (B := fun e ↦ e.val.val.2) (fun e ↦ e.val.property.1)
      (ε := 1 / ((i.2 : ℝ≥0) + 1)) (by positivity)
  have hν1 (i a) : IsProbabilityMeasure (ν i a) := hΛ _ (hν i) a
  let 𝓤 : Ultrafilter (Finset E × ℕ) := .of atTop
  have h𝓤 : (𝓤 : Filter (Finset E × ℕ)) ≤ atTop := Ultrafilter.of_le _
  have hε : Tendsto (fun i : Finset E × ℕ ↦ 1 / ((i.2 : ℝ≥0) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (prod_atTop_atTop_eq (α := Finset E) (β := ℕ) ▸
      tendsto_snd)
  -- Step 2: the laws of the tables under the `θ i` converge to those under `μ`
  have hlim (n : α → ℕ) (hn : ∀ a ∉ {a | x a ≠ 0}, n a = 0) (B) (hB : MeasurableSet B) :
      Tendsto (fun i ↦ designLaw (θ i) n B) 𝓤 (𝓝 (designLaw μ n B)) := by
    refine (ENNReal.tendsto_toReal_iff (by finiteness) (by finiteness)).1
      (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        (h𝓤 ?_) ((NNReal.tendsto_coe.2 hε).mono_left h𝓤)))
    let e : E := ⟨⟨n, B⟩, hB, fun a ha ↦ hn a (by simpa using ha)⟩
    filter_upwards [eventually_ge_atTop (({e}, 0) : Finset E × ℕ)] with i hi
    exact hev i ⟨e, Finset.singleton_subset_iff.1 hi.1⟩
  -- Step 3: the limits
  obtain ⟨S, -, hS1, hSn, hSkl⟩ := exists_designLaw_le_ultrafilterContent_and_klIntegral_le
    (ν := ν) hlim
  refine ⟨𝓤.map ν, S, Ultrafilter.mem_map.2 (Ultrafilter.mem_coe.1 (univ_mem' hν)), hS1,
    fun n B hB ↦ (hSn n B hB).trans_eq ?_, ?_⟩
  · exact ultrafilterContent_eq_iff.2 (tendsto_map'_iff.1 (tendsto_ultrafilterContent _ _ B))
  · rw [hD]
    refine sum_mul_klIntegral_le_of_tendsto ?_ hkl fun a ha ↦ hSkl a ha
    simpa using tendsto_const_nhds.add ((ENNReal.tendsto_coe.2 hε).mono_left h𝓤)

/-- If the law of the table of every design under `S` is below the limit of its laws under the `ν i`
along an ultrafilter, then every `S a` is below the limit of the `ν i a` on the measurable sets. -/
theorem le_ultrafilterContent_of_designLaw_le {ι : Type*} {𝓤 : Ultrafilter ι}
    {ν : ι → α → Measure 𝓧} {S : α → Measure 𝓧} (h : ∀ n B, MeasurableSet B →
      designLaw S n B ≤ ultrafilterContent 𝓤 (fun i ↦ designLaw (ν i) n) B) (a : α) {B : Set 𝓧}
    (hB : MeasurableSet B) : S a B ≤ ultrafilterContent 𝓤 (fun i ↦ ν i a) B := by
  classical
  have hp (ρ : α → Measure 𝓧) := measurePreserving_designLaw_single ρ (a := a) ⟨a, 0, by simp⟩
  have h1 := h (Pi.single a 1) _ ((hp S).measurable hB)
  rw [(hp S).measure_preimage hB.nullMeasurableSet] at h1
  refine h1.trans_eq (ultrafilterContent_eq_iff.2 ?_)
  exact (tendsto_ultrafilterContent 𝓤 _ B).congr fun i ↦
    ((hp (ν i)).measure_preimage hB.nullMeasurableSet).symm

/-- **The growth of the designs is attained in the design saturation** [EVR26, Note 58, Theorem 2].
For an instance `μ` of probability measures, a nonempty set `Λ` of instances of probability measures
and `x : α → ℝ≥0`, some member `S` of the design saturation of `Λ` satisfies
`∑ a, x a * klIntegral (μ a) (S a) = designGrowth μ Λ x`, with `0 * ⊤ = 0`. For `Λ = ∅` and `x = 0`,
the growth is `⊤` and the sum is `0`. -/
theorem exists_mem_designSaturation_sum_mul_klIntegral_eq_designGrowth (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a))
    (hne : Λ.Nonempty) (x : α → ℝ≥0) :
    ∃ S ∈ designSaturation Λ,
      ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (S a) = designGrowth μ Λ x := by
  suffices h : ∃ S ∈ designSaturation Λ,
      ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (S a) ≤ designGrowth μ Λ x by
    obtain ⟨S, hS, hle⟩ := h
    exact ⟨S, hS, hle.antisymm (designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation μ
      (fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) hne hS x)⟩
  rcases eq_or_ne (designGrowth μ Λ x) ⊤ with hx | hx
  · exact ⟨0, zero_mem_designSaturation Λ, hx ▸ le_top⟩
  obtain ⟨𝓥, S, h𝓥, hS1, hSn, hS⟩ :=
    exists_ultrafilter_designLaw_le_and_sum_mul_klIntegral_le μ hΛ hx
  refine ⟨S, mem_designSaturation_iff.2 ⟨fun a ↦ ⟨(hS1 a).trans_lt ENNReal.one_lt_top⟩,
    fun n _ ↦ ?_⟩, hS⟩
  exact mem_effectiveSet_of_measure_le_liminf (l := 𝓥) (μs := fun ν ↦ designLaw ν n)
    (mem_of_superset h𝓥 fun ν hν ↦ subset_effectiveSet (mem_image_of_mem _ hν))
    fun B hB ↦ (hSn n B hB).trans_eq (tendsto_ultrafilterContent 𝓥 _ B).liminf_eq.symm

/-- **A formula for the growth of the designs** [EVR26, Note 58, Theorem 2]. For an instance `μ` of
probability measures and a nonempty set `Λ` of instances of probability measures, the growth of the
designs proportional to `x` is the infimum of `∑ a, x a * klIntegral (μ a) (S a)` over the design
saturation of `Λ`, with `0 * ⊤ = 0`. -/
theorem designGrowth_eq_iInf_designSaturation (μ : α → Measure 𝓧) [∀ a, IsProbabilityMeasure (μ a)]
    (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) (hne : Λ.Nonempty) (x : α → ℝ≥0) :
    designGrowth μ Λ x =
      ⨅ S ∈ designSaturation Λ, ∑ a, ((x a : ℝ) : EReal) * klIntegral (μ a) (S a) := by
  obtain ⟨S, hS, h⟩ := exists_mem_designSaturation_sum_mul_klIntegral_eq_designGrowth μ hΛ hne x
  exact le_antisymm (le_iInf₂ fun S hS ↦ designGrowth_le_sum_mul_klIntegral_of_mem_designSaturation
    μ (fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) hne hS x) (h ▸ iInf₂_le S hS)

/-- **A formula for the rate of the designs** [EVR26, Note 58, Theorem 2]. For an instance `μ` of
probability measures and a set `Λ` of instances of probability measures, the rate of the designs is
`⨆ w ∈ Δ, ⨅ S ∈ designSaturation Λ, ∑ a, w a * klIntegral (μ a) (S a)` over the probability vectors
`w`, with `0 * ⊤ = 0`. There is at least one source: with none, the supremum over the empty simplex
is `⊥`, while the rate of the designs is `0`. -/
theorem designRate_eq_iSup_iInf_designSaturation [Nonempty α] (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) :
    designRate μ Λ = ⨆ w ∈ LMLExplore.simplex α, ⨅ S ∈ designSaturation Λ,
      ∑ a, (w a : EReal) * klIntegral (μ a) (S a) := by
  refine le_antisymm (designRate_le_iSup_iInf_designSaturation μ
    fun ν hν a ↦ (hΛ ν hν a).measure_univ.le) (iSup₂_le fun w hw ↦ ?_)
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · simp [designRate_empty]
  have h := designGrowth_toNNReal_le_designRate (μ := μ) (Λ := Λ) hw
  simpa only [designGrowth_eq_iInf_designSaturation μ hΛ hne,
    Real.coe_toNNReal _ ((LMLExplore.mem_simplex_iff.1 hw).1 _)] using h

/-- **The rate of the designs is the largest growth over the probability vectors.** For an instance
`μ` of probability measures and a set `Λ` of instances of probability measures, the rate of the
designs is the supremum of the growths of the designs proportional to the probability vectors `w`.
There is at least one source: with none, the supremum over the empty simplex is `⊥`, while the rate
of the designs is `0`. -/
theorem designRate_eq_iSup_designGrowth [Nonempty α] (μ : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (μ a)] (hΛ : ∀ ν ∈ Λ, ∀ a, IsProbabilityMeasure (ν a)) :
    designRate μ Λ = ⨆ w ∈ LMLExplore.simplex α, designGrowth μ Λ (fun a ↦ (w a).toNNReal) := by
  refine le_antisymm ?_ (iSup₂_le fun w hw ↦ designGrowth_toNNReal_le_designRate hw)
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨w, hw⟩ := LMLExplore.simplex_nonempty α
    exact le_iSup₂_of_le w hw (by simp)
  refine (designRate_eq_iSup_iInf_designSaturation μ hΛ).trans_le (iSup₂_mono fun w hw ↦ ?_)
  simp_rw [designGrowth_eq_iInf_designSaturation μ hΛ hne,
    Real.coe_toNNReal _ ((LMLExplore.mem_simplex_iff.1 hw).1 _), le_refl]

end ProbabilityTheory
