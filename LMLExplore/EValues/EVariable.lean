/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import LMLExplore.MeasureTheory.Measure.AbsolutelyContinuousSet
public import LMLExplore.Probability.Independence.Integration
public import LMLExplore.Probability.QuasiSure
public import Statlib.EValues.EVariable
import LMLExplore.MeasureTheory.Integral.EReal
import LMLExplore.MeasureTheory.Integral.Lebesgue.Add
import LMLExplore.MeasureTheory.Measure.Singletons

/-!
# Exact e-variables, Markov's inequality and products of independent e-variables

An e-variable for a null hypothesis `S : Set (Measure Ω)` (Statlib's `ProbabilityTheory.IsEVar`)
is a measurable `E : Ω → ℝ≥0∞` with `∫⁻ E ∂P ≤ 1` for every `P ∈ S`
(`ProbabilityTheory.IsEVar.lintegral_le_one`). This file develops the first properties of
e-variables that hypothesis testing uses:

* the exact e-variables, with `∫⁻ E ∂P = 1` for every `P ∈ S`;
* the e-variable equal to `∞` on a set null for every member of `S`, the measures under which
  every e-variable for `S` is almost surely finite, which are those absolutely continuous with
  respect to `S`, and the finiteness of e-variables at the points charged by a member of `S`;
* Markov's inequality, which makes `{α⁻¹ ≤ E}` the rejection region of a level-`α` test, and the
  almost sure bound on e-variables that it gives;
* products of e-variables from a family that is independent under every member of the null.

Following Statlib, the null is an arbitrary set of measures, with no dominating measure, and
e-variables are `ℝ≥0∞`-valued.

## Main definitions

* `ProbabilityTheory.IsExactEVar E S`: `E` is an e-variable for `S` with `∫⁻ E ∂P = 1` for every
  `P ∈ S`.

## Main statements

* `Function.mem_fsupport`: a point is in Statlib's finite support `Function.fsupport` of a function
  exactly when the value there is neither `⊤` nor `0`.
* `ProbabilityTheory.measure_fsupport_eq_measure_ne_top`: the finite support of an almost surely
  positive function has the measure of the set where it is finite, and
  `ProbabilityTheory.measure_fsupport_eq_measure_univ`: the finite support of a `Q`-almost surely
  positive and finite function has full measure under `Q`.
* `ProbabilityTheory.isEVar_iff_lintegral_le_one`, `ProbabilityTheory.isExactEVar_iff`: the
  e-variables and the exact e-variables in terms of `∫⁻`.
* `ProbabilityTheory.IsEVar.congr_quasiSure`, `ProbabilityTheory.IsEVar.mono_ae`: the set
  of e-variables is closed under quasi-sure equality and solid in the quasi-sure order
  (`ProbabilityTheory.quasiSure`), among measurable functions, and
  `ProbabilityTheory.IsEVar.min_const`: the truncation `min E c` of an e-variable is an e-variable.
* `ProbabilityTheory.IsEVar.exists_isEVar_le_add_toReal_eq`: for finite-valued e-variables
  `X` and `Y` and real weights `a, b ≥ 0` with `a + b = 1`, there is an e-variable bounded by
  `X + Y` whose real values are the convex combination with weights `a` and `b`.
* `ProbabilityTheory.IsExactEVar.integral_toReal_sub_one_eq_zero`: under a probability measure of
  the null, the gain `E - 1` of an exact e-variable has expectation `0`.
* `ProbabilityTheory.isEVar_rnDeriv`, `ProbabilityTheory.isExactEVar_rnDeriv`: a likelihood
  ratio `Q.rnDeriv P` is an e-variable for `{P}` when `Q` has mass at most one, and an exact
  e-variable when `Q ≪ P` is a probability measure.
* `ProbabilityTheory.isEVar_rnDeriv_comp`: if a measurable statistic `φ` has the law `P₀` under
  every member of the null, then the likelihood ratio `Q.rnDeriv P₀ ∘ φ` of the statistic is an
  e-variable when `Q` has mass at most one.
* `ProbabilityTheory.isEVar_div_singleton`: on a countable space, the likelihood ratio
  `x ↦ Q {x} / P {x}` against a probability measure `P` that charges every point is an
  e-variable for `{P}`.
* `ProbabilityTheory.IsEVar.ofReal_one_sub_mul_add_ofReal`: for `ε ∈ [0, 1]`, the mixture
  `(1 - ε) E + ε` of an e-variable with the constant `1` is an e-variable.
* `ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log`: an expected
  logarithm `∫ᵉ log E ∂Q > c` of an e-variable is beaten by the mean of a bounded measurable `f`
  with `exp f` an e-variable.
* `ProbabilityTheory.isEVar_iSup_iff`: the supremum of a quasi-surely nondecreasing sequence of
  measurable functions is an e-variable exactly when every term is an e-variable.
* `ProbabilityTheory.isEVar_tsum_mul`, `ProbabilityTheory.isEVar_finsetSum_mul`: a countable or
  finite mixture `∑ i, w i * E i` of e-variables, with weights of sum at most `1`, is an
  e-variable; `ProbabilityTheory.isExactEVar_tsum_mul`,
  `ProbabilityTheory.isExactEVar_finsetSum_mul`: a countable or finite mixture of exact
  e-variables, with weights of sum `1`, is an exact e-variable.
* `ProbabilityTheory.isEVar_lintegral`, `ProbabilityTheory.isExactEVar_lintegral`: for a null of
  s-finite measures, a mixture `∫⁻ θ, E θ ω ∂π` of a jointly measurable family of e-variables
  over a measure of mass at most one is an e-variable, and a mixture of exact e-variables over a
  probability measure is an exact e-variable.
* `ProbabilityTheory.IsEVar.piecewise_top`: the function equal to `∞` on a measurable set null
  for every member of `S`, and to an e-variable for `S` elsewhere, is an e-variable for `S`.
* `ProbabilityTheory.absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top`: a measure `Q` is
  absolutely continuous with respect to `S` (`MeasureTheory.Measure.AbsolutelyContinuousSet`)
  exactly when every e-variable for `S` is `Q`-almost surely finite [LRR25, Theorem 2.6].
* `ProbabilityTheory.IsEVar.lt_top_of_mem_effectiveDomain`: an e-variable for `S` is finite on the
  effective domain of `S` (`ProbabilityTheory.effectiveDomain`), the set of the points charged by
  a member of `S`.
* `ProbabilityTheory.IsEVar.measure_inv_le_le`: **Markov's inequality** for e-variables,
  `P {ω | α⁻¹ ≤ E ω} ≤ α`.
* `ProbabilityTheory.isEVar_indicator_const_iff`: `c` times the indicator of a measurable set `N` is
  an e-variable for `S` exactly when `P N ≤ c⁻¹` for every `P ∈ S`. In particular
  (`ProbabilityTheory.isEVar_indicator_inv_iSup`), it is one for `c = (⨆ P ∈ S, P N)⁻¹`.
* `ProbabilityTheory.IsEVar.ae_le_of_forall_inv_le_iSup_measure`: if `c⁻¹ ≤ ⨆ P ∈ S, P B` for every
  measurable set `B` charged by `Q`, then every e-variable for `S` is `Q`-almost everywhere at most
  `c`.
* `ProbabilityTheory.isEVar_finsetProd`, `ProbabilityTheory.isExactEVar_finsetProd`: a finite
  product of (exact) e-variables, from a family that is independent under every member of the
  null, is an (exact) e-variable. Statlib's `ProbabilityTheory.IsEVar.prod` treats the two
  coordinates of a product space, where independence holds by construction.

## Implementation notes

The convex combination lemma `IsEVar.exists_isEVar_le_add_toReal_eq` is adapted from the
paper project `nickwkoning/lean_utility_optimal`.

The truncation lemma `ProbabilityTheory.IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log` is
adapted from `exists_bounded_lt_integral_of_lt_eintegral_log` of
`EValuesResearch/Results/PartitionRate.lean` (commit `83205cb`) in the paper project
`RemyDegenne/evalues_research`, and `ProbabilityTheory.isEVar_iSup_iff` from
`DeHeide2026Dynamic/ForLMLExplore/EValues/EProcess/Monotone.lean` (commit `137bb0b`) in the paper
project `RemyDegenne/DeHeide2026Dynamic`.

The bound `ProbabilityTheory.IsEVar.ae_le_of_forall_inv_le_iSup_measure` is adapted from a step of
`maxEPower_le_coe_log` in `EValuesResearch/ForLMLExplore/EValues/KLInf/Bounds.lean` of
`RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [LRR25] M. Larsson, A. Ramdas and J. Ruf, *The numeraire e-variable and reverse information
  projection*, Ann. Statist. 53 (2025), arXiv:2402.18810v4, Theorem 2.6.
* A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6: Definition 1.2, Fact 1.3 and Proposition 2.1.
* V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist. 49
  (2021).
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- A point is in the finite support of a function exactly when the value there is neither `⊤`
nor `0`: the positive form of Statlib's `Function.not_mem_fsupport_iff`. -/
theorem Function.mem_fsupport {α β : Type*} [Top β] [Zero β] {f : α → β} {x : α} :
    x ∈ f.fsupport ↔ f x ≠ ⊤ ∧ f x ≠ 0 :=
  Iff.rfl

namespace ProbabilityTheory

variable {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨}
  {S T : Set (Measure Ω)} {E F : Ω → ℝ≥0∞} {P : Measure Ω}

/-- Under `Q`, the finite support of a `Q`-almost surely positive function has the measure of the
set where the function is finite. -/
theorem measure_fsupport_eq_measure_ne_top {Q : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX₀ : ∀ᵐ ω ∂Q, X ω ≠ 0) : Q X.fsupport = Q {ω | X ω ≠ ∞} :=
  measure_congr <| by
    filter_upwards [hX₀] with ω hω
    simp [hω]

/-- The finite support of a `Q`-almost surely positive and finite function has full measure under
`Q`. -/
theorem measure_fsupport_eq_measure_univ {Q : Measure Ω} {X : Ω → ℝ≥0∞}
    (hX_top : ∀ᵐ ω ∂Q, X ω ≠ ∞) (hX₀ : ∀ᵐ ω ∂Q, X ω ≠ 0) : Q X.fsupport = Q univ :=
  measure_congr <| ae_eq_univ.mpr <| mem_ae_iff.mp <| by
    filter_upwards [hX_top, hX₀] with ω h_top h_zero using ⟨h_top, h_zero⟩

/-- `E` is an e-variable exactly when it is measurable and has expectation at most one under every
member of the null. -/
theorem isEVar_iff_lintegral_le_one :
    IsEVar E S ↔ Measurable E ∧ ∀ P ∈ S, ∫⁻ ω, E ω ∂P ≤ 1 :=
  ⟨fun hE ↦ ⟨hE.measurable, fun _ hP ↦ hE.lintegral_le_one hP⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A constant `c` on a measurable set `N`, and `0` elsewhere, is an e-variable exactly when `N`
has mass at most `c⁻¹` under every member of the null. -/
theorem isEVar_indicator_const_iff {N : Set Ω} (hN : MeasurableSet N) {c : ℝ≥0∞} :
    IsEVar (N.indicator fun _ ↦ c) S ↔ ∀ P ∈ S, P N ≤ c⁻¹ := by
  simp only [isEVar_iff_lintegral_le_one, measurable_const.indicator hN, true_and,
    lintegral_indicator_const hN, ENNReal.le_inv_iff_mul_le, mul_comm c]

/-- **The bet on a test**: the inverse of the size `⨆ P ∈ S, P N` of a measurable set `N` on this
set, and `0` elsewhere, is an e-variable for `S`. Its value on `N` is `∞` if the size is `0`. -/
theorem isEVar_indicator_inv_iSup {N : Set Ω} (hN : MeasurableSet N) (S : Set (Measure Ω)) :
    IsEVar (N.indicator fun _ ↦ (⨆ P ∈ S, P N)⁻¹) S :=
  (isEVar_indicator_const_iff hN).2 fun P hP ↦ by
    simpa using le_biSup (fun P : Measure Ω ↦ P N) hP

/-! ### Exact e-variables -/

/-- An e-variable `E` for `S` is **exact** when `∫⁻ E ∂P = 1` for every `P ∈ S`. -/
structure IsExactEVar (E : Ω → ℝ≥0∞) (S : Set (Measure Ω)) : Prop extends IsEVar E S where
  lintegral_eq_one ⦃P : Measure Ω⦄ (hP : P ∈ S) : ∫⁻ ω, E ω ∂P = 1

/-- `E` is an exact e-variable exactly when it is measurable and has expectation one under every
member of the null. -/
theorem isExactEVar_iff :
    IsExactEVar E S ↔ Measurable E ∧ ∀ P ∈ S, ∫⁻ ω, E ω ∂P = 1 :=
  ⟨fun hE ↦ ⟨hE.measurable, fun _ hP ↦ hE.lintegral_eq_one hP⟩,
    fun h ↦ ⟨⟨h.1, fun P hP ↦ (h.2 P hP).le⟩, h.2⟩⟩

theorem IsExactEVar.of_lintegral_eq_one (hE : Measurable E) (h : ∀ P ∈ S, ∫⁻ ω, E ω ∂P = 1) :
    IsExactEVar E S :=
  isExactEVar_iff.2 ⟨hE, h⟩

/-- The constant `1` is an exact e-variable for every null of probability measures. -/
theorem isExactEVar_one (hS : ∀ P ∈ S, IsProbabilityMeasure P) : IsExactEVar 1 S :=
  .of_lintegral_eq_one measurable_one fun P hP ↦ by have := hS P hP; simp

theorem IsExactEVar.anti_set (hST : S ⊆ T) (hE : IsExactEVar E T) : IsExactEVar E S where
  toIsEVar := hE.toIsEVar.anti_set hST
  lintegral_eq_one _ hP := hE.lintegral_eq_one (hST hP)

/-- A measurable function quasi-surely equal to an e-variable is an e-variable: Statlib's
`IsEVar.congr` with the quasi-sure filter. -/
theorem IsEVar.congr_quasiSure (hE : IsEVar E S) (hF : Measurable F) (hEF : E =ᶠ[quasiSure S] F) :
    IsEVar F S :=
  hE.congr hF (eventuallyEq_quasiSure_iff.1 hEF)

/-- The set of e-variables is solid in the quasi-sure order: a measurable function quasi-surely
below an e-variable is an e-variable. Measurability cannot be dropped, as every e-variable is
measurable. -/
theorem IsEVar.mono_ae (hF : IsEVar F S) (hE : Measurable E) (hEF : E ≤ᶠ[quasiSure S] F) :
    IsEVar E S :=
  ⟨hE, fun _ hP ↦ (lintegral_mono_ae (ae_of_eventually_quasiSure hEF hP)).trans
    (hF.lintegral_le_one hP)⟩

/-- The truncation `min X c` of an e-variable `X` for `S` at any level `c` is an e-variable for
`S`. -/
theorem IsEVar.min_const {X : Ω → ℝ≥0∞} (hX : IsEVar X S) (c : ℝ≥0∞) :
    IsEVar (fun ω ↦ min (X ω) c) S :=
  hX.mono (hX.measurable.min measurable_const) fun _ ↦ min_le_left _ _

/-- For finite-valued e-variables `X` and `Y` and weights `a, b ≥ 0` with `a + b = 1`, there is an
e-variable `Z ≤ X + Y` whose real values are `a X + b Y`. -/
theorem IsEVar.exists_isEVar_le_add_toReal_eq {X Y : Ω → ℝ≥0∞}
    (hX : IsEVar X S) (hY : IsEVar Y S) (hXfin : ∀ ω, X ω ≠ ⊤) (hYfin : ∀ ω, Y ω ≠ ⊤) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ Z, IsEVar Z S ∧ (∀ ω, Z ω ≤ X ω + Y ω) ∧
      ∀ ω, (Z ω).toReal = a * (X ω).toReal + b * (Y ω).toReal := by
  let Z (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal a * X ω + ENNReal.ofReal b * Y ω
  have ha' : ENNReal.ofReal a ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith only [hb, hab])
  have hb' : ENNReal.ofReal b ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith only [ha, hab])
  have hab' : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  refine ⟨Z, convex_isEVar S hX hY zero_le zero_le hab', fun ω ↦ ?_, fun ω ↦ ?_⟩
  · calc
      Z ω ≤ 1 * X ω + 1 * Y ω := by dsimp only [Z]; gcongr
      _ = X ω + Y ω := by rw [one_mul, one_mul]
  · rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hXfin ω))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hYfin ω))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- A measurable function quasi-surely equal to an exact e-variable is an exact e-variable. -/
theorem IsExactEVar.congr (hE : IsExactEVar E S) (hF : Measurable F)
    (hEF : E =ᶠ[quasiSure S] F) : IsExactEVar F S where
  toIsEVar := hE.toIsEVar.congr_quasiSure hF hEF
  lintegral_eq_one P hP := by
    rw [← lintegral_congr_ae (ae_of_eventually_quasiSure hEF hP), hE.lintegral_eq_one hP]

/-- The composition of an exact e-variable with a measurable map is an exact e-variable for the
null of the measures whose image is in the original null. -/
theorem IsExactEVar.comp {Y : 𝓨 → ℝ≥0∞} {φ : Ω → 𝓨} (hφ : Measurable φ)
    (h : IsExactEVar Y {P.map φ | P ∈ S}) : IsExactEVar (Y ∘ φ) S where
  toIsEVar := h.toIsEVar.comp hφ
  lintegral_eq_one P hP := by
    have h_eq := h.lintegral_eq_one ⟨P, hP, rfl⟩
    rwa [lintegral_map h.measurable hφ] at h_eq

/-- Under a probability measure of the null, the gain `E - 1` of an exact e-variable has
expectation `0`. -/
theorem IsExactEVar.integral_toReal_sub_one_eq_zero (hE : IsExactEVar E S) (hP : P ∈ S)
    [IsProbabilityMeasure P] : ∫ ω, ((E ω).toReal - 1) ∂P = 0 := by
  have hfin : ∫⁻ ω, E ω ∂P ≠ ∞ := by rw [hE.lintegral_eq_one hP]; exact ENNReal.one_ne_top
  rw [integral_sub (integrable_toReal_of_lintegral_ne_top hE.measurable.aemeasurable hfin)
    (integrable_const 1), integral_toReal hE.measurable.aemeasurable (ae_lt_top hE.measurable hfin),
    hE.lintegral_eq_one hP]
  simp

/-- A likelihood ratio `Q.rnDeriv P` of a measure `Q` of mass at most one is an e-variable for the
simple null `{P}`. -/
theorem isEVar_rnDeriv {Q : Measure Ω} (hQ : Q Set.univ ≤ 1) : IsEVar (Q.rnDeriv P) {P} :=
  ⟨Measure.measurable_rnDeriv Q P, fun _ h ↦ by
    rw [Set.mem_singleton_iff.1 h]
    exact Measure.lintegral_rnDeriv_le.trans hQ⟩

/-- **The likelihood ratio of a statistic with a common null law.** If a measurable statistic `φ`
has the law `P₀` under every member of the null `S`, then for a measure `Q` of mass at most one, the
likelihood ratio `ω ↦ Q.rnDeriv P₀ (φ ω)` of the statistic is an e-variable for `S`. -/
theorem isEVar_rnDeriv_comp {φ : Ω → 𝓨} (hφ : Measurable φ) {P₀ Q : Measure 𝓨}
    (hS : ∀ P ∈ S, P.map φ = P₀) (hQ : Q univ ≤ 1) :
    IsEVar (fun ω ↦ Q.rnDeriv P₀ (φ ω)) S :=
  ((isEVar_rnDeriv hQ).anti_set (by
    rintro _ ⟨P, hP, rfl⟩
    exact mem_singleton_iff.2 (hS P hP))).comp hφ

/-- A likelihood ratio `Q.rnDeriv P` of a probability measure `Q ≪ P` is an exact e-variable for
the simple null `{P}`. -/
theorem isExactEVar_rnDeriv {Q : Measure Ω} [IsProbabilityMeasure Q]
    [Q.HaveLebesgueDecomposition P] (hQP : Q ≪ P) :
    IsExactEVar (Q.rnDeriv P) {P} :=
  .of_lintegral_eq_one (Measure.measurable_rnDeriv Q P) fun _ hP ↦ by
    rw [Set.mem_singleton_iff.1 hP, Measure.lintegral_rnDeriv hQP, measure_univ]

/-- On a countable space, the likelihood ratio `x ↦ Q {x} / P {x}` of a probability measure `Q`
against a probability measure `P` that charges every point is an e-variable for `{P}`: its
expectation under `P` is `1`. -/
theorem isEVar_div_singleton [MeasurableSingletonClass Ω] [Countable Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hP : ∀ ω, P {ω} ≠ 0) :
    IsEVar (fun ω ↦ Q {ω} / P {ω}) {P} := by
  refine ⟨Measurable.of_discrete, fun _ h ↦ ?_⟩
  rw [Set.mem_singleton_iff.1 h, lintegral_countable',
    tsum_congr fun ω ↦ ENNReal.div_mul_cancel (hP ω) (measure_ne_top _ _)]
  simp

/-! ### Mixing with a constant -/

/-- **Mixing with a constant.** For a null of measures of mass at most one and `ε ∈ [0, 1]`, the
mixture `(1 - ε) E + ε` of an e-variable `E` with the constant `1` is an e-variable. -/
theorem IsEVar.ofReal_one_sub_mul_add_ofReal (hS : ∀ P ∈ S, P univ ≤ 1) (hE : IsEVar E S) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsEVar (fun x ↦ ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε) S := by
  have h : IsEVar (ENNReal.ofReal (1 - ε) • E + ENNReal.ofReal ε • 1) S :=
    convex_isEVar S hE (isEVar_one hS) (zero_le : 0 ≤ ENNReal.ofReal (1 - ε))
      (zero_le : 0 ≤ ENNReal.ofReal ε)
      (by rw [← ENNReal.ofReal_add (by linarith) hε0, sub_add_cancel, ENNReal.ofReal_one])
  convert h using 1
  ext x
  simp

/-- **Bounded logarithms of e-variables.** If an e-variable `E` for a null of measures of mass at
most one has expected logarithm larger than `c` under a probability measure `Q`, then some bounded
measurable `f`, with `exp f` an e-variable for the null, has mean larger than `c` under `Q`: the
logarithm of the mixture `(1 - ε) E + ε`, truncated above, for `ε` small and a large truncation
level. -/
theorem IsEVar.exists_bounded_lt_integral_of_lt_eintegral_log (Q : Measure Ω)
    [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1) (hE : IsEVar E S) {c : ℝ}
    (hc : (c : EReal) < ∫ᵉ x, ENNReal.log (E x) ∂Q) :
    ∃ (N : ℝ) (f : Ω → ℝ), Measurable f ∧ (∀ x, |f x| ≤ N) ∧
      (∀ P ∈ S, ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂P ≤ 1) ∧ c < ∫ x, f x ∂Q := by
  obtain ⟨c', hcc', hc'⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  rw [EReal.coe_lt_coe_iff] at hcc'
  -- `ε ∈ (0, 1)` with `log (1 - ε) = c - c'`
  set ε := 1 - Real.exp (c - c') with hε
  have hexp : Real.exp (c - c') < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hε0 : 0 < ε := by linarith
  have hε1 : ε < 1 := by linarith [Real.exp_pos (c - c')]
  have hlogε : Real.log (1 - ε) = c - c' := by rw [hε, sub_sub_cancel, Real.log_exp]
  -- the logarithm of the mixture `(1 - ε) E + ε`, truncated at a large level `k`
  obtain ⟨k, hk⟩ := exists_lt_integral_truncLog_of_lt_eintegral_log hE.measurable hε0 hε1
    (by rwa [hlogε, sub_sub_cancel])
  refine ⟨_, _, (ENNReal.measurable_truncLog _).comp
      ((measurable_const.mul hE.measurable).add measurable_const),
    fun x ↦ ENNReal.abs_truncLog_le hε0 le_add_self, fun P hP ↦ ?_, hk⟩
  calc ∫⁻ x, ENNReal.ofReal (Real.exp
        (ENNReal.truncLog k (ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε))) ∂P
  _ ≤ ∫⁻ x, ENNReal.ofReal (1 - ε) * E x + ENNReal.ofReal ε ∂P :=
    lintegral_mono fun x ↦ ENNReal.ofReal_exp_truncLog_le (by simp [hε0])
  _ ≤ 1 := (hE.ofReal_one_sub_mul_add_ofReal hS hε0.le hε1.le).lintegral_le_one hP

/-! ### E-variables and null sets -/

/-- For a measurable set `s` that is null for every member of `S`, the function equal to `∞` on
`s` and to an e-variable for `S` elsewhere is an e-variable for `S`. -/
theorem IsEVar.piecewise_top (hE : IsEVar E S) {s : Set Ω} [DecidablePred (· ∈ s)]
    (hs : MeasurableSet s) (hS : ∀ P ∈ S, P s = 0) : IsEVar (s.piecewise (fun _ ↦ ∞) E) S :=
  hE.congr (measurable_const.piecewise hs hE.measurable) fun P hP ↦ by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hS P hP)] with ω hω
    simp [hω]

/-- An e-variable for `S` is almost surely finite under a measure absolutely continuous with
respect to `S` [LRR25, Theorem 2.6]. -/
theorem _root_.MeasureTheory.Measure.AbsolutelyContinuousSet.ae_ne_top {Q : Measure Ω}
    (hQS : Q.AbsolutelyContinuousSet S) (hE : IsEVar E S) : ∀ᵐ ω ∂Q, E ω ≠ ∞ :=
  hQS.ae_of_forall_ae ((measurableSet_singleton ∞).compl.preimage hE.measurable)
    fun _ hP ↦ hE.ae_ne_top hP

/-- A measure is absolutely continuous with respect to `S` exactly when every e-variable for `S`
is almost surely finite under it [LRR25, Theorem 2.6]. -/
theorem absolutelyContinuousSet_iff_forall_isEVar_ae_ne_top {Q : Measure Ω} :
    Q.AbsolutelyContinuousSet S ↔ ∀ E, IsEVar E S → ∀ᵐ ω ∂Q, E ω ≠ ∞ := by
  classical
  refine ⟨fun hQS _ hE ↦ hQS.ae_ne_top hE,
    fun h ↦ Measure.absolutelyContinuousSet_iff.mpr fun s hs hS ↦ ?_⟩
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (h _ (isEVar_zero.piecewise_top hs hS)))
  simp [hω]

/-- An e-variable for `S` is finite on the effective domain of `S`, that is, at every point charged
by a member of `S`. -/
theorem IsEVar.lt_top_of_mem_effectiveDomain (hE : IsEVar E S) {ω : Ω}
    (hω : ω ∈ effectiveDomain S) : E ω < ∞ :=
  -- `E` is quasi-surely finite, and a quasi-sure property holds on the effective domain
  Filter.eventually_principal.1 ((eventually_quasiSure_iff.2 fun _ hP ↦ hE.ae_lt_top hP).filter_mono
    (principal_le_quasiSure_iff.2 subset_rfl)) ω hω

/-! ### Markov's inequality -/

/-- **Markov's inequality** for e-variables: for every probability measure `P` of the null and
every level
`α`, the e-variable reaches `α⁻¹` with probability at most `α`. -/
theorem IsEVar.measure_inv_le_le (hE : IsEVar E S) (hP : P ∈ S) (α : ℝ≥0∞) :
    P {ω | α⁻¹ ≤ E ω} ≤ α := by
  rcases eq_or_ne α 0 with rfl | hα₀
  · -- at level `0`, the event is `{E = ∞}`, which is null since `E` is almost surely finite
    refine (measure_eq_zero_iff_ae_notMem.2 ?_).le
    filter_upwards [hE.ae_lt_top hP] with ω hω
    simpa using hω.ne
  rcases eq_or_ne α ∞ with rfl | hα_top
  · exact le_top
  calc P {ω | α⁻¹ ≤ E ω}
  _ ≤ (∫⁻ ω, E ω ∂P) / α⁻¹ :=
    meas_ge_le_lintegral_div hE.measurable.aemeasurable (by simpa) (by simpa)
  _ ≤ 1 / α⁻¹ := by
    gcongr
    exact hE.lintegral_le_one hP
  _ = α := by simp

/-- If every measurable set charged by `Q` has mass at least `c⁻¹` under the members of the null, in
supremum, then every e-variable is `Q`-almost everywhere at most `c`. -/
theorem IsEVar.ae_le_of_forall_inv_le_iSup_measure {Q : Measure Ω} {c : ℝ≥0∞} (hE : IsEVar E S)
    (h : ∀ B, MeasurableSet B → Q B ≠ 0 → c⁻¹ ≤ ⨆ P ∈ S, P B) : ∀ᵐ ω ∂Q, E ω ≤ c := by
  refine (ae_le_const_iff_forall_gt_measure_zero _ _).2 fun b hcb ↦ ?_
  by_contra hb
  refine hcb.not_ge (ENNReal.inv_le_inv.1 ?_)
  refine (h _ (measurableSet_le measurable_const hE.measurable) hb).trans (iSup₂_le fun P hP ↦ ?_)
  simpa using hE.measure_inv_le_le hP b⁻¹

/-! ### Suprema of nondecreasing sequences -/

/-- **Monotone convergence for e-variables.** The supremum of a quasi-surely nondecreasing sequence
of measurable functions is an e-variable exactly when every term is an e-variable. -/
theorem isEVar_iSup_iff {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, Measurable (X n))
    (hmono : ∀ n, X n ≤ᶠ[quasiSure S] X (n + 1)) :
    IsEVar (fun ω ↦ ⨆ n, X n ω) S ↔ ∀ n, IsEVar (X n) S := by
  refine ⟨fun h n ↦ h.mono (hX n) fun ω ↦ le_iSup (X · ω) n, fun h ↦ ⟨.iSup hX, fun P hP ↦ ?_⟩⟩
  rw [lintegral_iSup_ae hX fun n ↦ ae_of_eventually_quasiSure (hmono n) hP]
  exact iSup_le fun n ↦ (h n).lintegral_le_one hP

/-! ### Mixtures -/

/-- **Countable mixtures of e-variables.** For a countable family of e-variables `E i` and weights
`w i` with `∑' i, w i ≤ 1`, the mixture `∑' i, w i * E i` is an e-variable. -/
theorem isEVar_tsum_mul {ι : Type*} [Countable ι] {E : ι → Ω → ℝ≥0∞} (hE : ∀ i, IsEVar (E i) S)
    {w : ι → ℝ≥0∞} (hw : ∑' i, w i ≤ 1) :
    IsEVar (fun ω ↦ ∑' i, w i * E i ω) S :=
  ⟨Measurable.tsum fun i ↦ (hE i).measurable.const_mul (w i), fun _ hP ↦
    lintegral_tsum_mul_le (fun i ↦ (hE i).measurable.aemeasurable)
      (fun i ↦ (hE i).lintegral_le_one hP) hw⟩

/-- **Finite mixtures of e-variables.** For e-variables `E i`, `i ∈ s`, and weights `w i` with
`∑ i ∈ s, w i ≤ 1`, the mixture `∑ i ∈ s, w i * E i` is an e-variable. -/
theorem isEVar_finsetSum_mul {ι : Type*} {E : ι → Ω → ℝ≥0∞} (s : Finset ι)
    (hE : ∀ i ∈ s, IsEVar (E i) S) {w : ι → ℝ≥0∞} (hw : ∑ i ∈ s, w i ≤ 1) :
    IsEVar (fun ω ↦ ∑ i ∈ s, w i * E i ω) S := by
  convert isEVar_tsum_mul (fun i : s ↦ hE i i.property) (w := fun i ↦ w i)
    (by rwa [Finset.tsum_subtype s w]) using 2 with ω
  exact (Finset.tsum_subtype s fun i ↦ w i * E i ω).symm

/-- **Countable mixtures of exact e-variables.** For a countable family of exact e-variables `E i`
and weights `w i` with `∑' i, w i = 1`, the mixture `∑' i, w i * E i` is an exact e-variable. -/
theorem isExactEVar_tsum_mul {ι : Type*} [Countable ι] {E : ι → Ω → ℝ≥0∞}
    (hE : ∀ i, IsExactEVar (E i) S) {w : ι → ℝ≥0∞} (hw : ∑' i, w i = 1) :
    IsExactEVar (fun ω ↦ ∑' i, w i * E i ω) S := by
  refine ⟨isEVar_tsum_mul (fun i ↦ (hE i).toIsEVar) hw.le, fun P hP ↦ ?_⟩
  rw [lintegral_tsum_const_mul w fun i ↦ (hE i).measurable.aemeasurable]
  simp [(hE _).lintegral_eq_one hP, hw]

/-- **Finite mixtures of exact e-variables.** For exact e-variables `E i`, `i ∈ s`, and weights
`w i` with `∑ i ∈ s, w i = 1`, the mixture `∑ i ∈ s, w i * E i` is an exact e-variable. -/
theorem isExactEVar_finsetSum_mul {ι : Type*} {E : ι → Ω → ℝ≥0∞} (s : Finset ι)
    (hE : ∀ i ∈ s, IsExactEVar (E i) S) {w : ι → ℝ≥0∞} (hw : ∑ i ∈ s, w i = 1) :
    IsExactEVar (fun ω ↦ ∑ i ∈ s, w i * E i ω) S := by
  convert isExactEVar_tsum_mul (fun i : s ↦ hE i i.property) (w := fun i ↦ w i)
    (by rwa [Finset.tsum_subtype s w]) using 2 with ω
  exact (Finset.tsum_subtype s fun i ↦ w i * E i ω).symm

/-- **Integral mixtures of e-variables.** For a null of s-finite measures, a measure `π` of mass
at most one and a jointly measurable family `E θ` of functions that are e-variables for
`π`-almost every `θ`, the mixture `∫⁻ θ, E θ ω ∂π` is an e-variable. -/
theorem isEVar_lintegral {Θ : Type*} {mΘ : MeasurableSpace Θ} {π : Measure Θ}
    (hπ : π univ ≤ 1) (hS : ∀ P ∈ S, SFinite P) {E : Θ → Ω → ℝ≥0∞}
    (hE_meas : Measurable (Function.uncurry E)) (hE : ∀ᵐ θ ∂π, IsEVar (E θ) S) :
    IsEVar (fun ω ↦ ∫⁻ θ, E θ ω ∂π) S := by
  have : IsFiniteMeasure π := ⟨hπ.trans_lt ENNReal.one_lt_top⟩
  refine ⟨hE_meas.lintegral_prod_left', fun P hP ↦ ?_⟩
  have := hS P hP
  calc ∫⁻ ω, ∫⁻ θ, E θ ω ∂π ∂P
  _ = ∫⁻ θ, ∫⁻ ω, E θ ω ∂P ∂π :=
    lintegral_lintegral_swap (hE_meas.comp measurable_swap).aemeasurable
  _ ≤ ∫⁻ _, 1 ∂π := lintegral_mono_ae (hE.mono fun _ hθ ↦ hθ.lintegral_le_one hP)
  _ ≤ 1 := by simpa using hπ

/-- **Integral mixtures of exact e-variables.** For a null of s-finite measures, a probability
measure `π` and a jointly measurable family `E θ` of functions that are exact e-variables for
`π`-almost every `θ`, the mixture `∫⁻ θ, E θ ω ∂π` is an exact e-variable. -/
theorem isExactEVar_lintegral {Θ : Type*} {mΘ : MeasurableSpace Θ} {π : Measure Θ}
    [IsProbabilityMeasure π] (hS : ∀ P ∈ S, SFinite P) {E : Θ → Ω → ℝ≥0∞}
    (hE_meas : Measurable (Function.uncurry E)) (hE : ∀ᵐ θ ∂π, IsExactEVar (E θ) S) :
    IsExactEVar (fun ω ↦ ∫⁻ θ, E θ ω ∂π) S := by
  refine ⟨isEVar_lintegral prob_le_one hS hE_meas (hE.mono fun _ hθ ↦ hθ.toIsEVar),
    fun P hP ↦ ?_⟩
  have := hS P hP
  rw [lintegral_lintegral_swap (f := fun ω θ ↦ E θ ω) (hE_meas.comp measurable_swap).aemeasurable,
    lintegral_congr_ae (hE.mono fun _ hθ ↦ hθ.lintegral_eq_one hP)]
  simp

/-! ### Products of independent e-variables -/

/-- A finite product `∏ i ∈ s, E i` of e-variables is an e-variable when the whole family `E` is
independent under every member of the null, which makes the null a set of probability
measures. -/
theorem isEVar_finsetProd {ι : Type*} {E : ι → Ω → ℝ≥0∞} (s : Finset ι)
    (hE : ∀ i ∈ s, IsEVar (E i) S) (hind : ∀ P ∈ S, iIndepFun E P) :
    IsEVar (fun ω ↦ ∏ i ∈ s, E i ω) S := by
  refine ⟨Finset.measurable_fun_prod s fun i hi ↦ (hE i hi).measurable, fun P hP ↦ ?_⟩
  have := (hind P hP).isProbabilityMeasure
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun' s (hind P hP)
    fun i hi ↦ (hE i hi).measurable.aemeasurable]
  exact Finset.prod_le_one fun i hi ↦ (hE i hi).lintegral_le_one hP

/-- A finite product `∏ i ∈ s, E i` of exact e-variables is an exact e-variable when the whole
family `E` is independent under every member of the null, which makes the null a set of
probability measures. -/
theorem isExactEVar_finsetProd {ι : Type*} {E : ι → Ω → ℝ≥0∞} (s : Finset ι)
    (hE : ∀ i ∈ s, IsExactEVar (E i) S) (hind : ∀ P ∈ S, iIndepFun E P) :
    IsExactEVar (fun ω ↦ ∏ i ∈ s, E i ω) S := by
  refine .of_lintegral_eq_one (Finset.measurable_fun_prod s fun i hi ↦ (hE i hi).measurable)
    fun P hP ↦ ?_
  have := (hind P hP).isProbabilityMeasure
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun' s (hind P hP)
    fun i hi ↦ (hE i hi).measurable.aemeasurable]
  exact Finset.prod_eq_one fun i hi ↦ (hE i hi).lintegral_eq_one hP

end ProbabilityTheory
