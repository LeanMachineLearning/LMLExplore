/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EVariable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# P-variables and tests

A p-variable for a null hypothesis `S : Set (Measure Ω)` is a measurable `p : Ω → ℝ≥0∞` with
`P {ω | p ω ≤ α} ≤ α` for every member `P` of the null and every level `α`: rejecting when
`p ≤ α` is a level-`α` test for every `α` at once. As for Statlib's e-variables, the null is an
arbitrary set of measures and p-variables are `ℝ≥0∞`-valued; values above `1` carry no evidence.

A test of level `α` is a measurable `φ : Ω → ℝ≥0∞` with values in `[0, 1]` and expectation at most
`α` under every member of the null: `φ ω` is the probability of rejecting after observing `ω`.

This file defines p-variables, exact p-variables and tests. It proves that, for `0 < α < ∞`, the
tests of level `α` are the functions `α * X` for e-variables `X` with values in `[0, α⁻¹]`, that
Markov's inequality and its smoothed form give tests of level `α` from an e-variable, and that a
p-variable is a family of rejection regions, one of level `α` for every `α`. It also proves that,
for every null, the inverse `E⁻¹` of an e-variable is a p-variable (the e-to-p calibration, with
`0⁻¹ = ∞` and no truncation at `1`), that, for a null of measures of mass at most one, a
measurable function above `t ↦ min 1 t⁻¹` turns every e-variable into a p-variable and that,
conversely, every function that does so on `[0, 1]` is above `t ↦ min 1 t⁻¹`, and that a
p-variable is stochastically larger than the uniform law on `[0, 1]`.

## Main definitions

* `ProbabilityTheory.IsPVar p S`: `p` is a p-variable for `S`.
* `ProbabilityTheory.IsExactPVar p S`: `p` is a p-variable for `S` with `P {ω | p ω ≤ α} = α` for
  every `P ∈ S` and every `α ≤ 1`.
* `ProbabilityTheory.IsTest φ S α`: `φ` is a test of level `α` for `S`.

## Main statements

* `ProbabilityTheory.isTest_iff_isEVar_div`: for `0 < α < ∞`, `φ` is a test of level `α` exactly
  when `φ ≤ 1` and `φ / α` is an e-variable;
  `ProbabilityTheory.isTest_iff_measurable_isEVar_div`: with the measurability of `φ` on the
  right, the same holds at every level.
* `ProbabilityTheory.isTest_indicator_iff`: the indicator of a set is a test of level `α` exactly
  when the set is measurable and has measure at most `α` under every member of the null.
* `ProbabilityTheory.IsEVar.isTest_indicator` and `ProbabilityTheory.IsEVar.isTest_min_mul`: for an
  e-variable `E`, the indicator of `{α⁻¹ ≤ E}` and `min (α * E) 1` are tests of level `α`.
* `ProbabilityTheory.isPVar_iff_forall_isTest_indicator`: `p` is a p-variable exactly when, for
  every `α`, the indicator of `{p ≤ α}` is a test of level `α`.
* `ProbabilityTheory.IsEVar.isPVar_inv`: for every null, the inverse of an e-variable is a
  p-variable.
* `ProbabilityTheory.IsEVar.isPVar_comp`: for a null of measures of mass at most one and a
  measurable `f` with `min 1 t⁻¹ ≤ f t` for every `t`, `f ∘ E` is a p-variable for every
  e-variable `E`.
* `ProbabilityTheory.min_one_inv_le_of_isPVar_comp`: a function `f` such that `f ∘ E` is a
  p-variable for every e-variable `E` on `[0, 1]` with the Lebesgue measure satisfies
  `min 1 t⁻¹ ≤ f t` for every `t`, and `ProbabilityTheory.isPVar_comp_iff_min_one_inv_le`: for a
  measurable `f`, the two are equivalent: `t ↦ min 1 t⁻¹` is the least function that turns
  e-variables into p-variables [RW, Proposition 2.4; VW21, Proposition 2.2].
* `ProbabilityTheory.isExactPVar_ofReal_volume`: the identity of `[0, 1]` under Lebesgue measure is
  an exact p-variable, and `ProbabilityTheory.isExactPVar_ofReal_of_map_eq`: so is every random
  variable uniformly distributed on `[0, 1]` under every member of the null.
* `ProbabilityTheory.volume_restrict_Icc_ofReal_le` and
  `ProbabilityTheory.volume_restrict_Icc_ofReal_lt`: the distribution function of the uniform law
  on `[0, 1]`.
* `ProbabilityTheory.IsExactPVar.ae_le_one`: an exact p-variable is almost surely at most `1`
  under every probability measure of the null, and
  `ProbabilityTheory.IsExactPVar.measure_le_eq_min`: its distribution function is `α ↦ min α 1`.
* `ProbabilityTheory.IsPVar.lintegral_comp_le`: under a measure of mass at most `1`, the integral
  of an antitone function of a p-variable is at most its integral against the uniform law on
  `[0, 1]`: a p-variable is stochastically larger than the uniform law.
* `ProbabilityTheory.IsPVar.lintegral_min_one_div_le`: for `a ≤ 1`, the expectation of
  `min 1 (a / p)` is at most `a * (1 - log a)`, its value for a uniform p-variable
  (`ProbabilityTheory.setLIntegral_Icc_min_one_div`), which is the calibration behind the
  FDR-linking theorem of [Su18], and `ProbabilityTheory.IsPVar.lintegral_min_inv_le`: for `a ≥ 1`,
  the expectation of `min p⁻¹ a` is at most `1 + log a`.
* `ProbabilityTheory.IsPVar.lintegral_inv_rpow_le`: for `0 ≤ r < 1`, the expectation of `p⁻¹ ^ r`
  is at most `1 / (1 - r)`.

## References

* A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6 [RW]: Definition 1.2, Propositions 2.1 and 2.4 and
  Fact 3.6.
* [Su18] W. J. Su, *The FDR-linking theorem*, arXiv:1812.08965.
* V. Vovk and R. Wang, *E-values: calibration, combination and applications*, Ann. Statist. 49
  (2021), arXiv:1912.06116v4 [VW21]: Proposition 2.2.

The definition of `IsTest` and the statement of `isTest_iff_isEVar_div` follow the prototype in
`notes/book/Suggested.lean` (commit `1411a5b`) of the project `RemyDegenne/evalues_research`.
The e-to-p calibration results are adapted from
`Vovk2021EValues/ForLMLExplore/EValues/Calibrator.lean` in `RemyDegenne/Vovk2021EValues` at commit
`8f6e8250c69fb499783f98326b5a6873b32599f0`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓨 : MeasurableSpace 𝓨}
  {S T : Set (Measure Ω)} {p q : Ω → ℝ≥0∞} {E : Ω → ℝ≥0∞} {P : Measure Ω}
  {f : ℝ≥0∞ → ℝ≥0∞} {φ ψ : Ω → ℝ≥0∞} {α β : ℝ≥0∞}

/-- A measurable `p : Ω → ℝ≥0∞` is a **p-variable** for the null `S` when
`P {ω | p ω ≤ α} ≤ α` for every `P ∈ S` and every level `α`. -/
structure IsPVar (p : Ω → ℝ≥0∞) (S : Set (Measure Ω)) : Prop where
  measurable : Measurable p := by fun_prop
  measure_le_le : ∀ P ∈ S, ∀ α : ℝ≥0∞, P {ω | p ω ≤ α} ≤ α

/-- For a simple null `{P}`, a p-variable is a measurable `p` with `P {p ≤ α} ≤ α` for every
`α`. -/
theorem isPVar_singleton_iff :
    IsPVar p {P} ↔ Measurable p ∧ ∀ α : ℝ≥0∞, P {ω | p ω ≤ α} ≤ α :=
  ⟨fun h ↦ ⟨h.measurable, h.measure_le_le P rfl⟩, fun h ↦ ⟨h.1, fun _ hQ ↦ hQ ▸ h.2⟩⟩

theorem IsPVar.anti_set (hST : S ⊆ T) (hp : IsPVar p T) : IsPVar p S where
  measurable := hp.measurable
  measure_le_le P hP := hp.measure_le_le P (hST hP)

theorem IsPVar.union (hS : IsPVar p S) (hT : IsPVar p T) : IsPVar p (S ∪ T) where
  measurable := hS.measurable
  measure_le_le P hP := hP.elim (hS.measure_le_le P) (hT.measure_le_le P)

theorem isPVar_union_iff : IsPVar p (S ∪ T) ↔ IsPVar p S ∧ IsPVar p T :=
  ⟨fun h ↦ ⟨h.anti_set subset_union_left, h.anti_set subset_union_right⟩,
    fun h ↦ h.1.union h.2⟩

/-- A measurable function quasi-surely at least a p-variable is a p-variable. -/
theorem IsPVar.mono (hp : IsPVar p S) (hq : Measurable q) (hpq : p ≤ᶠ[quasiSure S] q) :
    IsPVar q S where
  measurable := hq
  measure_le_le P hP α := by
    refine le_trans (measure_mono_ae ?_) (hp.measure_le_le P hP α)
    filter_upwards [ae_of_eventually_quasiSure hpq hP] with ω hω hqα using hω.trans hqα

/-- A measurable function quasi-surely equal to a p-variable is a p-variable. -/
theorem IsPVar.congr (hp : IsPVar p S) (hq : Measurable q) (hpq : p =ᶠ[quasiSure S] q) :
    IsPVar q S :=
  hp.mono hq hpq.le

/-- The composition of a p-variable with a measurable map is a p-variable for the null of the
measures whose image is in the original null. -/
theorem IsPVar.comp {q : 𝓨 → ℝ≥0∞} {φ : Ω → 𝓨} (hφ : Measurable φ)
    (h : IsPVar q {P.map φ | P ∈ S}) : IsPVar (q ∘ φ) S where
  measurable := h.measurable.comp hφ
  measure_le_le P hP α := by
    have h_le := h.measure_le_le (P.map φ) ⟨P, hP, rfl⟩ α
    rwa [Measure.map_apply hφ (measurableSet_le h.measurable measurable_const)] at h_le

/-- **Bonferroni's correction for two p-variables**: twice the smaller of two p-variables is a
p-variable, whatever their dependence. -/
theorem IsPVar.two_mul_min (hp : IsPVar p S) (hq : IsPVar q S) :
    IsPVar (fun ω ↦ 2 * min (p ω) (q ω)) S where
  measurable := by have := hp.measurable; have := hq.measurable; fun_prop
  measure_le_le P hP α := by
    have h_sub : {ω | 2 * min (p ω) (q ω) ≤ α} ⊆ {ω | p ω ≤ α / 2} ∪ {ω | q ω ≤ α / 2} := by
      intro ω hω
      have hω' : min (p ω) (q ω) ≤ α / 2 := by
        rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
        exact hω
      exact min_le_iff.1 hω'
    calc P {ω | 2 * min (p ω) (q ω) ≤ α}
        ≤ P {ω | p ω ≤ α / 2} + P {ω | q ω ≤ α / 2} := (measure_mono h_sub).trans
          (measure_union_le _ _)
      _ ≤ α / 2 + α / 2 := add_le_add (hp.measure_le_le P hP _) (hq.measure_le_le P hP _)
      _ = α := ENNReal.add_halves α

/-- A p-variable capped at `1` is a p-variable for a null of measures of mass at most one. -/
theorem IsPVar.min_one (hp : IsPVar p S) (hS : ∀ P ∈ S, P univ ≤ 1) :
    IsPVar (fun ω ↦ min (p ω) 1) S where
  measurable := hp.measurable.min measurable_const
  measure_le_le P hP α := by
    rcases le_or_gt 1 α with hα | hα
    · exact (measure_mono (subset_univ _)).trans ((hS P hP).trans hα)
    · have h_set : {ω | min (p ω) 1 ≤ α} = {ω | p ω ≤ α} := by
        ext ω
        simp [min_le_iff, not_le.2 hα]
      rw [h_set]
      exact hp.measure_le_le P hP α

/-- **E-to-p calibration**: the inverse `E⁻¹` of an e-variable `E` is a p-variable, for every
null, by Markov's inequality. -/
theorem IsEVar.isPVar_inv (hE : IsEVar E S) :
    IsPVar (fun ω ↦ (E ω)⁻¹) S where
  measurable := hE.measurable.inv
  measure_le_le P hP α := by
    have h_set : {ω | (E ω)⁻¹ ≤ α} = {ω | α⁻¹ ≤ E ω} :=
      Set.ext fun _ ↦ ENNReal.inv_le_iff_inv_le
    rw [h_set]
    exact hE.measure_inv_le_le hP α

/-! ### Tests -/

/-- A **test of level `α`** for the null `S` is a measurable `φ : Ω → ℝ≥0∞` with values in
`[0, 1]` and `∫⁻ φ ∂P ≤ α` for every `P ∈ S`. The value `φ ω` is the probability of rejecting the
null after observing `ω`: the indicator of a rejection region is a test, and a test that takes
values strictly between `0` and `1` is a randomized rejection rule. As for e-variables, the null is
any set of measures. -/
structure IsTest (φ : Ω → ℝ≥0∞) (S : Set (Measure Ω)) (α : ℝ≥0∞) : Prop where
  measurable : Measurable φ := by fun_prop
  le_one : ∀ ω, φ ω ≤ 1
  lintegral_le : ∀ P ∈ S, ∫⁻ ω, φ ω ∂P ≤ α

/-- For a simple null `{P}`, a test of level `α` is a measurable `φ ≤ 1` with `∫⁻ φ ∂P ≤ α`. -/
theorem isTest_singleton_iff :
    IsTest φ {P} α ↔ Measurable φ ∧ (∀ ω, φ ω ≤ 1) ∧ ∫⁻ ω, φ ω ∂P ≤ α :=
  ⟨fun h ↦ ⟨h.measurable, h.le_one, h.lintegral_le P rfl⟩,
    fun h ↦ ⟨h.1, h.2.1, fun _ hQ ↦ hQ ▸ h.2.2⟩⟩

theorem IsTest.anti_set (hST : S ⊆ T) (h : IsTest φ T α) : IsTest φ S α where
  measurable := h.measurable
  le_one := h.le_one
  lintegral_le P hP := h.lintegral_le P (hST hP)

theorem IsTest.union (hS : IsTest φ S α) (hT : IsTest φ T α) : IsTest φ (S ∪ T) α where
  measurable := hS.measurable
  le_one := hS.le_one
  lintegral_le P hP := hP.elim (hS.lintegral_le P) (hT.lintegral_le P)

theorem isTest_union_iff : IsTest φ (S ∪ T) α ↔ IsTest φ S α ∧ IsTest φ T α :=
  ⟨fun h ↦ ⟨h.anti_set subset_union_left, h.anti_set subset_union_right⟩,
    fun h ↦ h.1.union h.2⟩

/-- A test of level `α` is a test of every larger level. -/
theorem IsTest.mono_level (h : IsTest φ S α) (hαβ : α ≤ β) : IsTest φ S β where
  measurable := h.measurable
  le_one := h.le_one
  lintegral_le P hP := (h.lintegral_le P hP).trans hαβ

/-- A measurable function below a test of level `α` is a test of level `α`. -/
theorem IsTest.mono (h : IsTest φ S α) (hψ : Measurable ψ) (hψφ : ψ ≤ φ) : IsTest ψ S α where
  measurable := hψ
  le_one ω := (hψφ ω).trans (h.le_one ω)
  lintegral_le P hP := (lintegral_mono hψφ).trans (h.lintegral_le P hP)

/-- The test that never rejects has every level. -/
@[simp]
theorem isTest_zero : IsTest 0 S α where
  le_one _ := zero_le_one
  lintegral_le _ _ := by simp

/-- The indicator of a rejection region `A` is a test of level `α` exactly when `A` is measurable
and has measure at most `α` under every member of the null. -/
theorem isTest_indicator_iff {A : Set Ω} :
    IsTest (A.indicator 1) S α ↔ MeasurableSet A ∧ ∀ P ∈ S, P A ≤ α := by
  refine ⟨fun h ↦ ⟨(measurable_indicator_const_iff (1 : ℝ≥0∞)).1 h.measurable, fun P hP ↦ ?_⟩,
    fun h ↦ ⟨measurable_one.indicator h.1, fun ω ↦ ?_, fun P hP ↦ ?_⟩⟩
  · rw [← lintegral_indicator_one ((measurable_indicator_const_iff (1 : ℝ≥0∞)).1 h.measurable)]
    exact h.lintegral_le P hP
  · by_cases hω : ω ∈ A <;> simp [hω]
  · rw [lintegral_indicator_one h.1]
    exact h.2 P hP

/-- **Tests at every level** [RW, Fact 3.6]: a test of level `α` is, up to the factor `α`, an
e-variable with values in `[0, α⁻¹]`. With the measurability of `φ` on the right, the equivalence
holds at every level, including `0` (where `φ / 0` is an e-variable exactly when `φ` vanishes
almost surely) and `∞` (where `φ / ∞ = 0`). -/
theorem isTest_iff_measurable_isEVar_div :
    IsTest φ S α ↔ Measurable φ ∧ (∀ ω, φ ω ≤ 1) ∧ IsEVar (fun ω ↦ φ ω / α) S := by
  have h_iff (hφ : Measurable φ) (P : Measure Ω) :
      ∫⁻ ω, φ ω / α ∂P ≤ 1 ↔ ∫⁻ ω, φ ω ∂P ≤ α := by
    simp_rw [div_eq_mul_inv, lintegral_mul_const _ hφ, ← div_eq_mul_inv]
    rw [ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inr one_ne_zero), one_mul]
  refine ⟨fun h ↦ ⟨h.measurable, h.le_one, h.measurable.div_const α, fun P hP ↦ ?_⟩,
    fun ⟨hφ, h1, hE⟩ ↦ ⟨hφ, h1, fun P hP ↦ (h_iff hφ P).1 (hE.lintegral_le_one hP)⟩⟩
  exact (h_iff h.measurable P).2 (h.lintegral_le P hP)

/-- **A test of level `α` divided by `α` is an e-variable** [RW, Fact 3.6]. -/
theorem IsTest.isEVar_div (h : IsTest φ S α) : IsEVar (fun ω ↦ φ ω / α) S :=
  (isTest_iff_measurable_isEVar_div.1 h).2.2

/-- **Tests and e-variables** [RW, Fact 3.6]: for a level `0 < α < ∞`, `φ` is a test of level
`α` exactly when `φ ≤ 1` and `φ / α` is an e-variable. -/
theorem isTest_iff_isEVar_div (hα₀ : α ≠ 0) (hα : α ≠ ∞) :
    IsTest φ S α ↔ (∀ ω, φ ω ≤ 1) ∧ IsEVar (fun ω ↦ φ ω / α) S := by
  rw [isTest_iff_measurable_isEVar_div]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  -- `φ = (φ / α) * α`, which is measurable
  have hφ : φ = fun ω ↦ φ ω / α * α := funext fun ω ↦ (ENNReal.div_mul_cancel hα₀ hα).symm
  rw [hφ]
  exact h.2.measurable.mul_const α

/-- **Markov's inequality as a test**: the test that rejects when an e-variable reaches `α⁻¹` has
level `α`. -/
theorem IsEVar.isTest_indicator (hE : IsEVar E S) (α : ℝ≥0∞) :
    IsTest ({ω | α⁻¹ ≤ E ω}.indicator 1) S α :=
  isTest_indicator_iff.2 ⟨measurableSet_le measurable_const hE.measurable,
    fun _ hP ↦ hE.measure_inv_le_le hP α⟩

/-- The randomized test `min (α * E) 1` of an e-variable `E` has level `α`. -/
theorem IsEVar.isTest_min_mul (hE : IsEVar E S) (α : ℝ≥0∞) :
    IsTest (fun ω ↦ min (α * E ω) 1) S α where
  measurable := (hE.measurable.const_mul α).min measurable_const
  le_one _ := min_le_right _ _
  lintegral_le P hP :=
    calc ∫⁻ ω, min (α * E ω) 1 ∂P
    _ ≤ ∫⁻ ω, α * E ω ∂P := lintegral_mono fun _ ↦ min_le_left _ _
    _ = α * ∫⁻ ω, E ω ∂P := lintegral_const_mul α hE.measurable
    _ ≤ α * 1 := by
      gcongr
      exact hE.lintegral_le_one hP
    _ = α := mul_one α

/-- **P-variables are families of tests**: `p` is a p-variable exactly when, for every level `α`,
rejecting when `p ≤ α` is a test of level `α`. -/
theorem isPVar_iff_forall_isTest_indicator :
    IsPVar p S ↔ ∀ α, IsTest ({ω | p ω ≤ α}.indicator 1) S α := by
  simp_rw [isTest_indicator_iff]
  exact ⟨fun hp α ↦ ⟨measurableSet_le hp.measurable measurable_const,
      fun P hP ↦ hp.measure_le_le P hP α⟩,
    fun h ↦ ⟨measurable_of_Iic fun α ↦ (h α).1, fun P hP α ↦ (h α).2 P hP⟩⟩

/-- Rejecting when a p-variable is at most `α` is a test of level `α`. -/
theorem IsPVar.isTest_indicator (hp : IsPVar p S) (α : ℝ≥0∞) :
    IsTest ({ω | p ω ≤ α}.indicator 1) S α :=
  isPVar_iff_forall_isTest_indicator.1 hp α

/-! ### Exact p-variables -/

/-- A p-variable `p` for `S` is **exact** when `P {ω | p ω ≤ α} = α` for every `P ∈ S` and every
`α ≤ 1`: under a probability measure of the null, `p` is then almost surely at most `1`
(`IsExactPVar.ae_le_one`) and uniformly distributed on `[0, 1]`. -/
structure IsExactPVar (p : Ω → ℝ≥0∞) (S : Set (Measure Ω)) : Prop extends IsPVar p S where
  measure_le_eq : ∀ P ∈ S, ∀ α ≤ 1, P {ω | p ω ≤ α} = α

theorem IsExactPVar.anti_set (hST : S ⊆ T) (hp : IsExactPVar p T) : IsExactPVar p S where
  toIsPVar := hp.toIsPVar.anti_set hST
  measure_le_eq P hP := hp.measure_le_eq P (hST hP)

/-- A measurable function quasi-surely equal to an exact p-variable is an exact p-variable. -/
theorem IsExactPVar.congr (hp : IsExactPVar p S) (hq : Measurable q)
    (hpq : p =ᶠ[quasiSure S] q) : IsExactPVar q S where
  toIsPVar := hp.toIsPVar.congr hq hpq
  measure_le_eq P hP α hα := by
    refine (measure_congr ?_).trans (hp.measure_le_eq P hP α hα)
    filter_upwards [ae_of_eventually_quasiSure hpq hP] with ω hω
    simp [hω]

/-- The composition of an exact p-variable with a measurable map is an exact p-variable for the
null of the measures whose image is in the original null. -/
theorem IsExactPVar.comp {q : 𝓨 → ℝ≥0∞} {φ : Ω → 𝓨} (hφ : Measurable φ)
    (h : IsExactPVar q {P.map φ | P ∈ S}) : IsExactPVar (q ∘ φ) S where
  toIsPVar := h.toIsPVar.comp hφ
  measure_le_eq P hP α hα := by
    have h_eq := h.measure_le_eq (P.map φ) ⟨P, hP, rfl⟩ α hα
    rwa [Measure.map_apply hφ (measurableSet_le h.measurable measurable_const)] at h_eq

/-- An exact p-variable is almost surely at most `1` under every probability measure of the
null. -/
theorem IsExactPVar.ae_le_one (hp : IsExactPVar p S) (hP : P ∈ S) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P, p ω ≤ 1 := by
  rw [ae_iff_measure_eq (measurableSet_le hp.measurable measurable_const).nullMeasurableSet,
    hp.measure_le_eq P hP 1 le_rfl, measure_univ]

/-- The distribution function of an exact p-variable under a probability measure of the null is
that of the uniform law on `[0, 1]`: it gives mass `min α 1` to `{ω | p ω ≤ α}`. -/
theorem IsExactPVar.measure_le_eq_min (hp : IsExactPVar p S) (hP : P ∈ S)
    [IsProbabilityMeasure P] (α : ℝ≥0∞) :
    P {ω | p ω ≤ α} = min α 1 := by
  rcases le_total α 1 with hα | hα
  · rw [hp.measure_le_eq P hP α hα, min_eq_left hα]
  · rw [min_eq_right hα]
    refine le_antisymm prob_le_one ?_
    rw [← hp.measure_le_eq P hP 1 le_rfl]
    exact measure_mono fun ω (hω : p ω ≤ 1) ↦ hω.trans hα

/-! ### The uniform law on `[0, 1]` -/

/-- The distribution function of the uniform law on `[0, 1]`: it gives mass `min α 1` to
`{x | x ≤ α}`. -/
theorem volume_restrict_Icc_ofReal_le (α : ℝ≥0∞) :
    volume.restrict (Icc (0 : ℝ) 1) {x | ENNReal.ofReal x ≤ α} = min α 1 := by
  rcases eq_or_ne α ∞ with rfl | hα
  · simp
  have h_set : {x : ℝ | ENNReal.ofReal x ≤ α} ∩ Icc 0 1 = Icc 0 (min α.toReal 1) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, le_min_iff,
      ENNReal.ofReal_le_iff_le_toReal hα]
    tauto
  rw [Measure.restrict_apply (measurableSet_le ENNReal.measurable_ofReal measurable_const), h_set]
  simp [ENNReal.ofReal_min, hα]

/-- The uniform law on `[0, 1]` gives mass `min a 1` to `{x | x < a}`. -/
theorem volume_restrict_Icc_ofReal_lt (a : ℝ≥0∞) :
    volume.restrict (Icc (0 : ℝ) 1) {x | ENNReal.ofReal x < a} = min a 1 := by
  rw [Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  rcases le_or_gt a 1 with ha | ha
  · have ha' : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
    have h_set : {x : ℝ | ENNReal.ofReal x < a} ∩ Icc 0 1 = Ico 0 a.toReal := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h, h0, -⟩
        exact ⟨h0, (ENNReal.ofReal_lt_iff_lt_toReal h0 ha').1 h⟩
      · rintro ⟨h0, h⟩
        have h_lt := (ENNReal.ofReal_lt_iff_lt_toReal h0 ha').2 h
        exact ⟨h_lt, h0, ENNReal.ofReal_le_one.1 (h_lt.le.trans ha)⟩
    rw [h_set, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal ha', min_eq_left ha]
  · have h_set : {x : ℝ | ENNReal.ofReal x < a} ∩ Icc 0 1 = Icc 0 1 :=
      inter_eq_right.2 fun x hx ↦ (ENNReal.ofReal_le_one.2 hx.2).trans_lt ha
    simp [h_set, min_eq_right ha.le]

/-- A measure under which a real random variable has the uniform law on `[0, 1]` is a probability
measure. -/
theorem isProbabilityMeasure_of_map_eq_volume_restrict_Icc {U : Ω → ℝ} (hU : AEMeasurable U P)
    (hU_law : P.map U = volume.restrict (Icc 0 1)) : IsProbabilityMeasure P := by
  have : IsProbabilityMeasure (P.map U) := ⟨by simp [hU_law]⟩
  exact Measure.isProbabilityMeasure_of_map hU

/-- The identity of `[0, 1]`, under the Lebesgue measure on `[0, 1]`, is an exact p-variable. -/
theorem isExactPVar_ofReal_volume :
    IsExactPVar (fun x : ℝ ↦ ENNReal.ofReal x) {volume.restrict (Icc 0 1)} := by
  refine ⟨⟨ENNReal.measurable_ofReal, fun P hP α ↦ ?_⟩, fun P hP α hα ↦ ?_⟩
  · rw [mem_singleton_iff.1 hP, volume_restrict_Icc_ofReal_le]
    exact min_le_left α 1
  · rw [mem_singleton_iff.1 hP, volume_restrict_Icc_ofReal_le, min_eq_left hα]

/-- A real random variable `U` uniformly distributed on `[0, 1]` under every member of the null
`S` is an exact p-variable for `S`. -/
theorem isExactPVar_ofReal_of_map_eq {U : Ω → ℝ} (hU : Measurable U)
    (hU_law : ∀ P ∈ S, P.map U = volume.restrict (Icc 0 1)) :
    IsExactPVar (fun ω ↦ ENNReal.ofReal (U ω)) S := by
  refine IsExactPVar.comp (q := fun x : ℝ ↦ ENNReal.ofReal x) hU
    (isExactPVar_ofReal_volume.anti_set ?_)
  rintro _ ⟨P, hP, rfl⟩
  exact hU_law P hP

/-! ### E-to-p calibration -/

/-- **E-to-p calibration above `t ↦ min 1 t⁻¹`**: for a null of measures of mass at most one and a
measurable `f` with `min 1 t⁻¹ ≤ f t` for every `t`, `f ∘ E` is a p-variable for every e-variable
`E`. With `f t = min 1 t⁻¹`, this is one half of [VW21, Proposition 2.2]. -/
theorem IsEVar.isPVar_comp (hE : IsEVar E S) (hS : ∀ P ∈ S, P univ ≤ 1) (hf : Measurable f)
    (hf_le : ∀ t, min 1 t⁻¹ ≤ f t) :
    IsPVar (f ∘ E) S :=
  (hE.isPVar_inv.min_one hS).mono (hf.comp hE.measurable)
    (Filter.Eventually.of_forall fun ω ↦ (min_comm _ _).trans_le (hf_le (E ω)))

/-- **`t ↦ min 1 t⁻¹` is below every e-to-p calibrator**, the other half of
[VW21, Proposition 2.2] and of [RW, Proposition 2.4]: if `f ∘ E` is a p-variable for every
e-variable `E` on `[0, 1]` with the Lebesgue measure, then `min 1 t⁻¹ ≤ f t` for every `t`.
The function `f` need not be antitone, nor measurable. -/
theorem min_one_inv_le_of_isPVar_comp
    (hf : ∀ E : ℝ → ℝ≥0∞, IsEVar E {volume.restrict (Icc 0 1)} →
      IsPVar (f ∘ E) {volume.restrict (Icc 0 1)}) (t : ℝ≥0∞) :
    min 1 t⁻¹ ≤ f t := by
  -- the e-variable equal to `t` on `A = {x ≤ t⁻¹}`, a set of measure `min 1 t⁻¹`, and to `0`
  -- elsewhere: `f ∘ E` is `f t` on `A`, so `min 1 t⁻¹ ≤ P {f ∘ E ≤ f t} ≤ f t`
  set A : Set ℝ := {x | ENNReal.ofReal x ≤ t⁻¹}
  have hA : MeasurableSet A := measurableSet_le ENNReal.measurable_ofReal measurable_const
  have hA_eq : volume.restrict (Icc (0 : ℝ) 1) A = min 1 t⁻¹ := by
    rw [volume_restrict_Icc_ofReal_le, min_comm]
  have hE : IsEVar (A.indicator fun _ ↦ t) {volume.restrict (Icc 0 1)} := by
    refine ⟨measurable_const.indicator hA, fun P hP ↦ ?_⟩
    rw [mem_singleton_iff.1 hP, lintegral_indicator_const hA, hA_eq]
    calc t * min 1 t⁻¹ ≤ t * t⁻¹ := by gcongr; exact min_le_right _ _
      _ ≤ 1 := ENNReal.mul_inv_le_one t
  calc min 1 t⁻¹ = volume.restrict (Icc (0 : ℝ) 1) A := hA_eq.symm
    _ ≤ volume.restrict (Icc (0 : ℝ) 1) {x | (f ∘ A.indicator fun _ ↦ t) x ≤ f t} :=
        measure_mono fun x hx ↦ by simp [indicator_of_mem hx]
    _ ≤ f t := (hf _ hE).measure_le_le _ (mem_singleton _) _

/-- **The e-to-p calibrators** [RW, Proposition 2.4; VW21, Proposition 2.2], on `[0, 1]` with
the Lebesgue measure: a measurable `f` turns every e-variable `E` into a p-variable `f ∘ E` exactly
when `min 1 t⁻¹ ≤ f t` for every `t`: `t ↦ min 1 t⁻¹` is the least such function. -/
theorem isPVar_comp_iff_min_one_inv_le (hf : Measurable f) :
    (∀ E : ℝ → ℝ≥0∞, IsEVar E {volume.restrict (Icc 0 1)} →
      IsPVar (f ∘ E) {volume.restrict (Icc 0 1)}) ↔ ∀ t, min 1 t⁻¹ ≤ f t :=
  ⟨min_one_inv_le_of_isPVar_comp, fun hf_le _ hE ↦ hE.isPVar_comp
    (fun _ hP ↦ by simp [mem_singleton_iff.1 hP]) hf hf_le⟩

/-! ### P-variables are stochastically larger than the uniform law -/

/-- Under a measure of total mass at most `1`, a p-variable charges every lower set of `ℝ≥0∞` at
most as much as a uniform variable on `[0, 1]` does. -/
theorem IsPVar.measure_preimage_le (hp : IsPVar p S) (hP : P ∈ S) (hP1 : P univ ≤ 1)
    {L : Set ℝ≥0∞} (hL : IsLowerSet L) :
    P (p ⁻¹' L) ≤ volume.restrict (Icc (0 : ℝ) 1) (ENNReal.ofReal ⁻¹' L) := by
  have h_sub : Iio (sSup L) ⊆ L := fun x hx ↦ by
    obtain ⟨y, hyL, hxy⟩ := lt_sSup_iff.1 (mem_Iio.1 hx)
    exact hL hxy.le hyL
  calc P (p ⁻¹' L) ≤ min (sSup L) 1 := by
        refine le_min ?_ ((measure_mono (subset_univ _)).trans hP1)
        have h_sub' : p ⁻¹' L ⊆ {ω | p ω ≤ sSup L} := fun ω (hω : p ω ∈ L) ↦ le_sSup hω
        exact (measure_mono h_sub').trans (hp.measure_le_le P hP _)
    _ = volume.restrict (Icc (0 : ℝ) 1) {x | ENNReal.ofReal x < sSup L} :=
        (volume_restrict_Icc_ofReal_lt _).symm
    _ ≤ _ := measure_mono fun _ hx ↦ h_sub hx

/-- **A p-variable is stochastically larger than the uniform law**: under a measure of total mass
at most `1`, the integral of an antitone function of a p-variable is at most its integral against
the uniform law on `[0, 1]`. -/
theorem IsPVar.lintegral_comp_le (hp : IsPVar p S) (hP : P ∈ S) (hP1 : P univ ≤ 1)
    (hf : Antitone f) :
    ∫⁻ ω, f (p ω) ∂P ≤ ∫⁻ x in Icc (0 : ℝ) 1, f (ENNReal.ofReal x) := by
  -- the layer cake formula on both sides reduces the claim to the superlevel sets of `f`, which
  -- are lower sets since `f` is antitone
  have h_cake_P := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul P
    (hf.measurable.comp hp.measurable).aemeasurable one_pos
  have h_cake_U := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul
    (volume.restrict (Icc (0 : ℝ) 1))
    (hf.measurable.comp ENNReal.measurable_ofReal).aemeasurable one_pos
  simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero,
    mul_one, Function.comp_apply] at h_cake_P h_cake_U
  rw [h_cake_P, h_cake_U]
  exact lintegral_mono fun t ↦ hp.measure_preimage_le hP hP1
    (L := {y | ENNReal.ofReal t < f y}) fun _ _ hxy hy ↦ hy.trans_le (hf hxy)

/-- **The calibration integral of the FDR-linking theorem**: for `0 ≤ b ≤ 1`, the integral of
`min 1 (b / x)` over `x ∈ [0, 1]` is `b * (1 - log b) = b * (1 + log (1 / b))`. -/
theorem setLIntegral_Icc_min_one_div {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫⁻ x in Icc (0 : ℝ) 1, min 1 (ENNReal.ofReal b / ENNReal.ofReal x) =
      ENNReal.ofReal (b * (1 - Real.log b)) := by
  rcases hb0.eq_or_lt with rfl | hb0
  · simp
  -- the integrand is `1` on `[0, b]` and `b / x` on `(b, 1]`
  have h₁ : ∫⁻ x in Icc 0 b, min 1 (ENNReal.ofReal b / ENNReal.ofReal x) = ENNReal.ofReal b := by
    rw [setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ min_eq_left
      ((ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_pos.2 hb0).ne')
        (Or.inr ENNReal.ofReal_ne_top)).2 (by rw [one_mul]; exact ENNReal.ofReal_le_ofReal hx.2)),
      setLIntegral_const, one_mul, Real.volume_Icc, sub_zero]
  have h₂ : ∫⁻ x in Ioc b 1, min 1 (ENNReal.ofReal b / ENNReal.ofReal x) =
      ENNReal.ofReal (b * -Real.log b) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ b / x) (Icc b 1) :=
      continuousOn_const.div continuousOn_id fun x hx ↦ (hb0.trans_le hx.1).ne'
    rw [setLIntegral_congr_fun (g := fun x ↦ ENNReal.ofReal (b / x)) measurableSet_Ioc
      fun x (hx : x ∈ Ioc b 1) ↦ by
        rw [← ENNReal.ofReal_div_of_pos (hb0.trans hx.1)]
        exact min_eq_right (ENNReal.ofReal_le_one.2 ((div_le_one (hb0.trans hx.1)).2 hx.1.le)),
      ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx ↦
          div_nonneg hb0.le (hb0.trans hx.1).le)),
      ← intervalIntegral.integral_of_le hb1]
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, integral_inv_of_pos hb0 one_pos,
      one_mul, Real.log_inv]
  rw [← Icc_union_Ioc_eq_Icc hb0.le hb1, lintegral_union measurableSet_Ioc
    (disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_lt hx'.1).false), h₁, h₂,
    ← ENNReal.ofReal_add hb0.le (mul_nonneg hb0.le (neg_nonneg.2 (Real.log_nonpos hb0.le hb1)))]
  congr 1
  ring

/-- **The calibration of the FDR-linking theorem** [Su18]: under a measure of total mass at most
`1`, for `a ≤ 1`, the expectation of `min 1 (a / p)` for a p-variable `p` is at most
`a * (1 - log a) = a * (1 + log (1 / a))`, its value for a uniform p-variable on `[0, 1]`. -/
theorem IsPVar.lintegral_min_one_div_le (hp : IsPVar p S) (hP : P ∈ S) (hP1 : P univ ≤ 1)
    {a : ℝ≥0∞} (ha : a ≤ 1) :
    ∫⁻ ω, min 1 (a / p ω) ∂P ≤ ENNReal.ofReal (a.toReal * (1 - Real.log a.toReal)) := by
  refine (hp.lintegral_comp_le hP hP1 fun x y hxy ↦
    min_le_min le_rfl (ENNReal.div_le_div_left hxy a)).trans_eq ?_
  have ha' : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ha
  conv_lhs => rw [← ENNReal.ofReal_toReal ha']
  exact setLIntegral_Icc_min_one_div ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (ha.trans_eq ENNReal.ofReal_one.symm))

/-- Under a measure of total mass at most `1`, for a real `a ≥ 1`, the expectation of the inverse of
a p-variable truncated at `a` is at most `1 + log a`. The inverse of a p-variable need not be
integrable. -/
theorem IsPVar.lintegral_min_inv_le (hp : IsPVar p S) (hP : P ∈ S) (hP1 : P univ ≤ 1) {a : ℝ}
    (ha : 1 ≤ a) :
    ∫⁻ ω, min (p ω)⁻¹ (ENNReal.ofReal a) ∂P ≤ ENNReal.ofReal (1 + Real.log a) := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have ha' : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha0).ne'
  have h := hp.lintegral_min_one_div_le hP hP1 (ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 ha))
  -- multiply the bound at the level `a⁻¹` by `a`
  calc ∫⁻ ω, min (p ω)⁻¹ (ENNReal.ofReal a) ∂P
      = ENNReal.ofReal a * ∫⁻ ω, min 1 ((ENNReal.ofReal a)⁻¹ / p ω) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [mul_min, mul_one, div_eq_mul_inv, ← mul_assoc,
          ENNReal.mul_inv_cancel ha' ENNReal.ofReal_ne_top, one_mul, min_comm]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal (a⁻¹ * (1 + Real.log a)) := by
        gcongr
        simpa [ENNReal.toReal_ofReal ha0.le] using h
    _ = ENNReal.ofReal (1 + Real.log a) := by
        rw [← ENNReal.ofReal_mul ha0.le, mul_inv_cancel_left₀ ha0.ne']

/-- **Moments of the inverse of a p-variable.** For a p-variable `p`, a measure of the null of mass
at most one and `0 ≤ r < 1`, the expectation of `p⁻¹ ^ r` is at most `1 / (1 - r)`, its value for a
uniform variable on `[0, 1]`. -/
theorem IsPVar.lintegral_inv_rpow_le (hp : IsPVar p S) (hP : P ∈ S) (hP1 : P univ ≤ 1) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ ω, (p ω)⁻¹ ^ r ∂P ≤ ENNReal.ofReal (1 - r)⁻¹ := by
  refine (hp.lintegral_comp_le hP hP1 (f := fun x ↦ x⁻¹ ^ r) fun x y hxy ↦ by
    dsimp only
    gcongr).trans_eq ?_
  rw [← setLIntegral_congr Ioo_ae_eq_Icc, setLIntegral_congr_fun measurableSet_Ioo
    (g := fun x ↦ ENNReal.ofReal (x ^ (-r))) fun x hx ↦ by
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hx.1],
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) zero_le_one]
  rw [Real.one_rpow, one_div, neg_add_eq_sub]

end ProbabilityTheory
