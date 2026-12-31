/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Function.ConditionalLExpectation
public import LMLExplore.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import LMLExplore.Probability.QuasiSure
public import Statlib.EValues.EVariable
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.MeasureTheory.Function.SimpleFunc.Dense
import LMLExplore.Probability.ConditionalProbability
import LMLExplore.Probability.Independence.Integration
import LeanMachineLearning.ForMathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.WithDensity.Trim

/-!
# Conditional e-variables

A conditional e-variable given a σ-algebra `m` for a set of measures `S` is a measurable
`X : Ω → ℝ≥0∞` whose conditional expectation given `m` is at most `1` under every `P ∈ S`. It is
stated with set integrals, `∫⁻ ω in s, X ω ∂P ≤ P s` for every `m`-measurable `s`, which needs
neither integrability nor σ-finiteness of the restriction of `P` to `m`. When those restrictions
are σ-finite, it is the bound `P⁻[X|m] ≤ 1` on Mathlib's conditional expectation
`MeasureTheory.condLExp` of `ℝ≥0∞`-valued variables. Conditional
e-variables are the factors of test supermartingales: the factor of round `n` of a product of
sequential e-variables, of a bet or of a portfolio is a conditional e-variable given the past
`ℱ n` [GdHK24, Definition 1; RW, Proposition 7.20].

A known factor can be pulled out: `∫⁻ Y * X ∂P ≤ ∫⁻ Y ∂P` for every `m`-measurable `Y`, through
`MeasureTheory.lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le`. Hence a portfolio
`∑ i, w i * E i` of conditional e-variables with `m`-measurable weights summing to at most `1` is
a conditional e-variable.

A known parameter can be plugged in: for a family `F b` of conditional e-variables given `m`,
lower semicontinuous in `b`, and an `m`-measurable `θ`, the function `ω ↦ F (θ ω) ω` is a
conditional e-variable given `m`. The bound is assumed for one parameter at a time, outside a null
set that may depend on it, and no regular conditional law is needed: this is how a bet with a
parameter chosen from the past, such as `exp (θ X - ψ θ)`, is read off the bets at fixed parameters,
on any measurable space.

The conditional e-variables given `m` are the measurable functions with mean at most `1` under the
conditional laws `P[|s]` of the members given the `m`-measurable sets, so they are the e-variables
of one null, the set of these laws: this is
`ProbabilityTheory.isCondEVar_iff_isEVar_condNull` in `LMLExplore.EValues.CondEVariable.Null`.
An e-variable that is independent of `m` is a conditional e-variable given `m`.

For factors `X k`, `k ∈ s`, indexed by a finite set of a linear order, each a conditional
e-variable given a σ-algebra `m k` for which the earlier factors are measurable, the expectation of
the product is at most the mass of the measure: the factors are sequential e-variables, and their
partial products a test supermartingale.

## Main definitions

* `ProbabilityTheory.IsCondEVar X m S`: `X` is a conditional e-variable given `m` for `S`.
* `ProbabilityTheory.IsExactCondEVar X m S`: `X` is an exact conditional e-variable,
  `∫⁻ ω in s, X ω ∂P = P s` for every `m`-measurable `s`.

## Main statements

* `ProbabilityTheory.isCondEVar_iff_withDensity_trim_le`: `X` is a conditional e-variable exactly
  when the restriction of `P.withDensity X` to `m` is at most that of `P`.
* `ProbabilityTheory.isCondEVar_iff_forall_lintegral_cond_le`: `X` is a conditional e-variable
  exactly when it is measurable with mean at most `1` under every conditional law `P[|s]`.
* `ProbabilityTheory.isCondEVar_iff_condLExp_le`,
  `ProbabilityTheory.isExactCondEVar_iff_condLExp_eq`: for σ-finite restrictions to `m`, the
  bounds `P⁻[X|m] ≤ 1` and `P⁻[X|m] = 1` on the conditional expectation.
* `ProbabilityTheory.isCondEVar_ofReal_iff_condExp_le`: the same bound on Mathlib's conditional
  expectation `P[Z|m]` of real functions, for `ENNReal.ofReal ∘ Z` with `Z` integrable and
  nonnegative, again for σ-finite restrictions to `m`.
* `ProbabilityTheory.isCondEVar_ofReal_of_condExp_le`: for `Z` measurable, integrable and almost
  surely nonnegative under a finite measure `P`, the bound `P[Z|m] ≤ 1` makes `ENNReal.ofReal ∘ Z`
  a conditional e-variable given `m` for `{P}`.
* `ProbabilityTheory.IsEVar.isCondEVar_of_indep`: an e-variable independent of `m` is a conditional
  e-variable given `m`.
* `ProbabilityTheory.IsEVar.isCondEVar_of_forall_measure_eq_zero_or_one`: an e-variable for a set
  of measures is a conditional e-variable given a σ-algebra whose events have measure `0` or `1`
  under every measure of the set.
* `ProbabilityTheory.IsCondEVar.setLIntegral_mul_le`: an `m`-measurable factor can be pulled out.
* `ProbabilityTheory.isCondEVar_sum_mul`, `ProbabilityTheory.isExactCondEVar_sum_mul`:
  portfolios of conditional e-variables.
* `ProbabilityTheory.IsCondEVar.ofReal_exp_mul`: if `exp Z` is a conditional e-variable given `m`,
  so is `exp (w Z)` for an `m`-measurable `w` with values in `[0, 1]`.
* `ProbabilityTheory.isCondEVar_liminf`: the `liminf` of a sequence of conditional e-variables is
  a conditional e-variable.
* `ProbabilityTheory.isCondEVar_apply_of_countable_range`,
  `ProbabilityTheory.isCondEVar_apply_of_lowerSemicontinuousOn`: a family of conditional
  e-variables at an `m`-measurable parameter, with countably many values or for a family that is
  lower semicontinuous in the parameter.
* `ProbabilityTheory.lintegral_finsetProd_le_of_isCondEVar`,
  `ProbabilityTheory.lintegral_finsetProd_eq_of_isExactCondEVar`: the expectation of a product of
  sequential (exact) conditional e-variables over a finite set of a linear order is at most (equal
  to) the mass; `ProbabilityTheory.lintegral_prod_le_of_isCondEVar` and
  `ProbabilityTheory.lintegral_prod_eq_of_isExactCondEVar` for a finite linear order.

## Implementation notes

`ProbabilityTheory.IsEVar.isCondEVar_of_indep` and the products over a finite set are adapted from
`Vovk2021EValues/ForLMLExplore/Probability/Martingale/CondEVariable.lean` in
`RemyDegenne/Vovk2021EValues` at commit `7edfe3191ce5e7bf5c83cc3b565adda73084a0f8`.
`ProbabilityTheory.IsEVar.isCondEVar_of_forall_measure_eq_zero_or_one` is adapted from
`EValuesResearch/Results/ErrorExponent.lean` in `RemyDegenne/evalues_research` at commit `6db2ef6`.

## References

* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614.
* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {Ω ι : Type*} {m m' mΩ : MeasurableSpace Ω} {S T : Set (Measure Ω)} {P : Measure Ω}
  {X Y : Ω → ℝ≥0∞} {s : Set Ω}

/-- `X` is a conditional e-variable given the σ-algebra `m` for the set of measures `S`: it is
measurable, and its conditional expectation given `m` is at most `1` under every `P ∈ S`, in the
form `∫⁻ ω in s, X ω ∂P ≤ P s` for every `m`-measurable `s`. -/
structure IsCondEVar (X : Ω → ℝ≥0∞) (m : MeasurableSpace Ω) (S : Set (@Measure Ω mΩ)) :
    Prop where
  measurable : Measurable[mΩ] X
  setLIntegral_le : ∀ P ∈ S, ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P ≤ P s

/-- `X` is an exact conditional e-variable given the σ-algebra `m` for the set of measures `S`: it
is measurable, and its conditional expectation given `m` is `1` under every `P ∈ S`, in the form
`∫⁻ ω in s, X ω ∂P = P s` for every `m`-measurable `s`. -/
structure IsExactCondEVar (X : Ω → ℝ≥0∞) (m : MeasurableSpace Ω) (S : Set (@Measure Ω mΩ)) :
    Prop where
  measurable : Measurable[mΩ] X
  setLIntegral_eq : ∀ P ∈ S, ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P = P s

/-- An exact conditional e-variable is a conditional e-variable. -/
theorem IsExactCondEVar.isCondEVar (hX : IsExactCondEVar X m S) : IsCondEVar X m S :=
  ⟨hX.measurable, fun P hP s hs ↦ (hX.setLIntegral_eq P hP s hs).le⟩

/-- The constant `1` is an exact conditional e-variable given every σ-algebra. -/
@[simp]
theorem isExactCondEVar_one : IsExactCondEVar 1 m S :=
  ⟨measurable_const, fun _ _ _ _ ↦ by simp⟩

/-- The constant `1` is a conditional e-variable given every σ-algebra. -/
@[simp]
theorem isCondEVar_one : IsCondEVar 1 m S :=
  isExactCondEVar_one.isCondEVar

/-! ### Monotonicity and congruence -/

namespace IsCondEVar

/-- A conditional e-variable for `T` is one for every subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hX : IsCondEVar X m T) : IsCondEVar X m S :=
  ⟨hX.measurable, fun P hP ↦ hX.setLIntegral_le P (hST hP)⟩

/-- A conditional e-variable given `m` is one given every coarser σ-algebra. -/
theorem of_le (hm : m' ≤ m) (hX : IsCondEVar X m S) : IsCondEVar X m' S :=
  ⟨hX.measurable, fun P hP s hs ↦ hX.setLIntegral_le P hP s (hm s hs)⟩

/-- A measurable function quasi-surely below a conditional e-variable is a conditional
e-variable. -/
theorem mono_ae (hY : IsCondEVar Y m S) (hX : Measurable[mΩ] X) (hXY : X ≤ᶠ[quasiSure S] Y) :
    IsCondEVar X m S :=
  ⟨hX, fun P hP s hs ↦ (lintegral_mono_ae (ae_restrict_of_ae
    (ae_of_eventually_quasiSure hXY hP))).trans (hY.setLIntegral_le P hP s hs)⟩

/-- A measurable function quasi-surely equal to a conditional e-variable is a conditional
e-variable. -/
theorem congr (hX : IsCondEVar X m S) (hY : Measurable Y) (hXY : X =ᶠ[quasiSure S] Y) :
    IsCondEVar Y m S :=
  hX.mono_ae hY hXY.symm.le

end IsCondEVar

namespace IsExactCondEVar

/-- An exact conditional e-variable for `T` is one for every subset of `T`. -/
theorem anti_set (hST : S ⊆ T) (hX : IsExactCondEVar X m T) : IsExactCondEVar X m S :=
  ⟨hX.measurable, fun P hP ↦ hX.setLIntegral_eq P (hST hP)⟩

/-- An exact conditional e-variable given `m` is one given every coarser σ-algebra. -/
theorem of_le (hm : m' ≤ m) (hX : IsExactCondEVar X m S) : IsExactCondEVar X m' S :=
  ⟨hX.measurable, fun P hP s hs ↦ hX.setLIntegral_eq P hP s (hm s hs)⟩

/-- A measurable function quasi-surely equal to an exact conditional e-variable is an exact
conditional e-variable. -/
theorem congr (hX : IsExactCondEVar X m S) (hY : Measurable Y) (hXY : X =ᶠ[quasiSure S] Y) :
    IsExactCondEVar Y m S :=
  ⟨hY, fun P hP s hs ↦
    (lintegral_congr_ae (ae_restrict_of_ae (ae_of_eventually_quasiSure hXY hP))).symm.trans
      (hX.setLIntegral_eq P hP s hs)⟩

end IsExactCondEVar

/-! ### Characterizations -/

/-- `X` is a conditional e-variable given a sub-σ-algebra `m` exactly when it is measurable and,
for every `P ∈ S`, the restriction of `P.withDensity X` to `m` is at most that of `P`. -/
theorem isCondEVar_iff_withDensity_trim_le (hm : m ≤ mΩ) :
    IsCondEVar X m S ↔ Measurable X ∧ ∀ P ∈ S, (P.withDensity X).trim hm ≤ P.trim hm := by
  have h (P : Measure Ω) : (P.withDensity X).trim hm ≤ P.trim hm ↔
      ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P ≤ P s := by
    simpa using withDensity_trim_le_withDensity_trim_iff (μ := P) (f := X) (g := 1) hm
  simp_rw [h]
  exact ⟨fun hX ↦ ⟨hX.measurable, hX.setLIntegral_le⟩, fun hX ↦ ⟨hX.1, hX.2⟩⟩

/-- `X` is an exact conditional e-variable given a sub-σ-algebra `m` exactly when it is
measurable and, for every `P ∈ S`, the restrictions of `P.withDensity X` and of `P` to `m` are
equal. -/
theorem isExactCondEVar_iff_withDensity_trim_eq (hm : m ≤ mΩ) :
    IsExactCondEVar X m S ↔ Measurable X ∧ ∀ P ∈ S, (P.withDensity X).trim hm = P.trim hm := by
  have h (P : Measure Ω) : (P.withDensity X).trim hm = P.trim hm ↔
      ∀ s, MeasurableSet[m] s → ∫⁻ ω in s, X ω ∂P = P s := by
    simpa using withDensity_trim_eq_withDensity_trim_iff (μ := P) (f := X) (g := 1) hm
  simp_rw [h]
  exact ⟨fun hX ↦ ⟨hX.measurable, hX.setLIntegral_eq⟩, fun hX ↦ ⟨hX.1, hX.2⟩⟩

/-- When the restrictions to a sub-σ-algebra `m` of the members of `S` are σ-finite, `X` is a
conditional e-variable given `m` exactly when it is measurable and its conditional expectation
`P⁻[X|m]` is almost surely at most `1` under every `P ∈ S`. -/
theorem isCondEVar_iff_condLExp_le (hm : m ≤ mΩ) (hS : ∀ P ∈ S, SigmaFinite (P.trim hm)) :
    IsCondEVar X m S ↔ Measurable X ∧ ∀ P ∈ S, P⁻[X|m] ≤ᵐ[P] 1 := by
  have h1 : Measurable[m] (1 : Ω → ℝ≥0∞) := @measurable_const _ _ _ m 1
  refine ⟨fun hX ↦ ⟨hX.measurable, fun P hP ↦ ?_⟩, fun hX ↦ ⟨hX.1, fun P hP s hs ↦ ?_⟩⟩ <;>
    have := hS P hP
  · rw [condLExp_ae_le_iff_forall_setLIntegral_le hm h1]
    simpa using hX.setLIntegral_le P hP
  · simpa using (condLExp_ae_le_iff_forall_setLIntegral_le hm h1).1 (hX.2 P hP) s hs

/-- When the restrictions to a sub-σ-algebra `m` of the members of `S` are σ-finite, `X` is an
exact conditional e-variable given `m` exactly when it is measurable and its conditional
expectation `P⁻[X|m]` is almost surely `1` under every `P ∈ S`. -/
theorem isExactCondEVar_iff_condLExp_eq (hm : m ≤ mΩ) (hS : ∀ P ∈ S, SigmaFinite (P.trim hm)) :
    IsExactCondEVar X m S ↔ Measurable X ∧ ∀ P ∈ S, P⁻[X|m] =ᵐ[P] 1 := by
  refine ⟨fun hX ↦ ⟨hX.measurable, fun P hP ↦ ?_⟩, fun hX ↦ ⟨hX.1, fun P hP s hs ↦ ?_⟩⟩ <;>
    have := hS P hP
  · exact (ae_eq_condLExp hm P X (Y := 1) (by fun_prop) fun s hs ↦ by
      simpa using (hX.setLIntegral_eq P hP s hs).symm).symm
  · rw [← setLIntegral_condLExp hm P X hs, lintegral_congr_ae (ae_restrict_of_ae (hX.2 P hP))]
    simp

/-- For measures with σ-finite restrictions to `m` under which a real function `Z` is integrable
and almost surely nonnegative, `ENNReal.ofReal ∘ Z` is a conditional e-variable given `m` exactly
when it is measurable and Mathlib's conditional expectation `P[Z|m]` of real functions is almost
surely at most `1` under every `P ∈ S`. -/
theorem isCondEVar_ofReal_iff_condExp_le (hm : m ≤ mΩ) (hS : ∀ P ∈ S, SigmaFinite (P.trim hm))
    {Z : Ω → ℝ} (hZ : ∀ P ∈ S, Integrable Z P) (hZ0 : ∀ P ∈ S, 0 ≤ᵐ[P] Z) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (Z ω)) m S ↔
      Measurable (fun ω ↦ ENNReal.ofReal (Z ω)) ∧ ∀ P ∈ S, P[Z|m] ≤ᵐ[P] 1 := by
  rw [isCondEVar_iff_condLExp_le hm hS]
  refine and_congr_right fun _ ↦ forall₂_congr fun P hP ↦ Filter.eventually_congr ?_
  -- the two conditional expectations agree, and `ENNReal.ofReal x ≤ 1 ↔ x ≤ 1`
  filter_upwards [condLExp_ofReal m (hZ P hP) (hZ0 P hP)] with ω hω
  simp [hω]

/-- Under a finite measure `P`, if a measurable real function `Z` is integrable, almost surely
nonnegative and `P[Z|m] ≤ 1` almost surely, then `ENNReal.ofReal ∘ Z` is a conditional e-variable
given `m` under `P`. -/
theorem isCondEVar_ofReal_of_condExp_le [IsFiniteMeasure P] (hm : m ≤ mΩ) {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ : Integrable Z P) (hZ0 : 0 ≤ᵐ[P] Z) (hle : P[Z | m] ≤ᵐ[P] 1) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (Z ω)) m {P} :=
  (isCondEVar_ofReal_iff_condExp_le hm (by rintro _ rfl; infer_instance) (by rintro _ rfl; exact hZ)
    (by rintro _ rfl; exact hZ0)).2 ⟨hZm.ennreal_ofReal, by rintro _ rfl; exact hle⟩

/-- A conditional e-variable given any σ-algebra is an e-variable for a null of measures of mass
at most one. -/
theorem IsCondEVar.isEVar (hS : ∀ P ∈ S, P univ ≤ 1) (hX : IsCondEVar X m S) :
    IsEVar X S :=
  ⟨hX.measurable, fun P hP ↦ by
    simpa using (hX.setLIntegral_le P hP univ MeasurableSet.univ).trans (hS P hP)⟩

/-- An e-variable for `S` that is independent of a sub-σ-algebra `m` under every member of `S` is
a conditional e-variable given `m`. -/
theorem IsEVar.isCondEVar_of_indep (hm : m ≤ mΩ) (hX : IsEVar X S)
    (hind : ∀ P ∈ S, Indep (MeasurableSpace.comap X inferInstance) m P) : IsCondEVar X m S := by
  refine ⟨hX.measurable, fun P hP s hs ↦ ?_⟩
  -- by independence, `∫⁻ ω in s, X ω ∂P = P s * ∫⁻ ω, X ω ∂P`
  rw [(hind P hP).symm.setLIntegral_eq_mul (f := fun x ↦ x) hm hX.measurable.aemeasurable hs
    aemeasurable_id']
  exact mul_le_of_le_one_right' (hX.lintegral_le_one hP)

/-- An e-variable for a set `S` of measures is a conditional e-variable given a σ-algebra whose
events all have measure `0` or `1` under every measure of `S`. -/
theorem IsEVar.isCondEVar_of_forall_measure_eq_zero_or_one (hX : IsEVar X S)
    (hm : ∀ P ∈ S, ∀ s, MeasurableSet[m] s → P s = 0 ∨ P s = 1) : IsCondEVar X m S := by
  refine ⟨hX.measurable, fun P hP s hs ↦ ?_⟩
  rcases hm P hP s hs with h | h
  · simp [Measure.restrict_eq_zero.2 h]
  · exact (setLIntegral_le_lintegral s X).trans ((hX.lintegral_le_one hP).trans_eq h.symm)

/-- `X` is a conditional e-variable given `m` for `S` exactly when it is measurable with mean at
most `1` under the conditional law `P[|s]` of every `P ∈ S` given every `m`-measurable set `s`
with `P s ≠ 0`. -/
theorem isCondEVar_iff_forall_lintegral_cond_le :
    IsCondEVar X m S ↔ Measurable X ∧
      ∀ P ∈ S, ∀ s, MeasurableSet[m] s → P s ≠ 0 → ∫⁻ ω, X ω ∂P[|s] ≤ 1 := by
  refine ⟨fun hX ↦ ⟨hX.measurable, fun P hP s hs _ ↦ ?_⟩, fun hX ↦ ⟨hX.1, fun P hP s hs ↦ ?_⟩⟩
  · rw [lintegral_cond]
    calc (P s)⁻¹ * ∫⁻ ω in s, X ω ∂P ≤ (P s)⁻¹ * P s := by
          gcongr
          exact hX.setLIntegral_le P hP s hs
      _ ≤ 1 := ENNReal.inv_mul_le_one _
  · rcases eq_or_ne (P s) 0 with hPs | hPs
    · simp [Measure.restrict_eq_zero.2 hPs]
    rcases eq_or_ne (P s) ∞ with hPs_top | hPs_top
    · simp [hPs_top]
    simpa using (lintegral_cond_le_iff hPs_top).1 (hX.2 P hP s hs hPs)

/-! ### Pulling out a known factor -/

/-- A factor `Y` that is measurable for a sub-σ-algebra `m` can be pulled out of the conditional
expectation of a conditional e-variable given `m`: `∫⁻ Y * X ∂P ≤ ∫⁻ Y ∂P`. -/
theorem IsCondEVar.lintegral_mul_le (hm : m ≤ mΩ) (hX : IsCondEVar X m S) (hP : P ∈ S)
    (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * X ω ∂P ≤ ∫⁻ ω, Y ω ∂P := by
  simpa using lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (g := 1) hm
    hX.measurable.aemeasurable aemeasurable_const hY
    fun s hs ↦ by simpa using hX.setLIntegral_le P hP s hs

/-- A factor `Y` that is measurable for a sub-σ-algebra `m` can be pulled out of the conditional
expectation of an exact conditional e-variable given `m`: `∫⁻ Y * X ∂P = ∫⁻ Y ∂P`. -/
theorem IsExactCondEVar.lintegral_mul_eq (hm : m ≤ mΩ) (hX : IsExactCondEVar X m S)
    (hP : P ∈ S) (hY : Measurable[m] Y) :
    ∫⁻ ω, Y ω * X ω ∂P = ∫⁻ ω, Y ω ∂P := by
  simpa using lintegral_mul_eq_lintegral_mul_of_forall_setLIntegral_eq (g := 1) hm
    hX.measurable.aemeasurable aemeasurable_const
    (fun s hs ↦ by simpa using hX.setLIntegral_eq P hP s hs) hY

/-- The set-integral form of `IsCondEVar.lintegral_mul_le`: for `m`-measurable `Y` and `s`,
`∫⁻ ω in s, Y ω * X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P`. -/
theorem IsCondEVar.setLIntegral_mul_le (hm : m ≤ mΩ) (hX : IsCondEVar X m S) (hP : P ∈ S)
    (hY : Measurable[m] Y) (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, Y ω * X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P := by
  rw [← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs)]
  simp_rw [indicator_mul_left]
  exact hX.lintegral_mul_le hm hP (hY.indicator hs)

/-- The set-integral form of `IsExactCondEVar.lintegral_mul_eq`: for `m`-measurable `Y` and `s`,
`∫⁻ ω in s, Y ω * X ω ∂P = ∫⁻ ω in s, Y ω ∂P`. -/
theorem IsExactCondEVar.setLIntegral_mul_eq (hm : m ≤ mΩ) (hX : IsExactCondEVar X m S)
    (hP : P ∈ S) (hY : Measurable[m] Y) (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, Y ω * X ω ∂P = ∫⁻ ω in s, Y ω ∂P := by
  rw [← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs)]
  simp_rw [indicator_mul_left]
  exact hX.lintegral_mul_eq hm hP (hY.indicator hs)

/-! ### Portfolios -/

/-- A portfolio of conditional e-variables given a sub-σ-algebra `m`, with `m`-measurable weights
`w ω i` summing to at most `1`, is a conditional e-variable given `m`. -/
theorem isCondEVar_sum_mul [Fintype ι] (hm : m ≤ mΩ) {E : ι → Ω → ℝ≥0∞} {w : Ω → ι → ℝ≥0∞}
    (hE : ∀ i, IsCondEVar (E i) m S) (hw : ∀ i, Measurable[m] (fun ω ↦ w ω i))
    (hw_sum : ∀ ω, ∑ i, w ω i ≤ 1) :
    IsCondEVar (fun ω ↦ ∑ i, w ω i * E i ω) m S := by
  have hwm (i : ι) : Measurable (fun ω ↦ w ω i) := (hw i).mono hm le_rfl
  refine ⟨Finset.measurable_fun_sum _ fun i _ ↦ (hwm i).mul (hE i).measurable,
    fun P hP s hs ↦ ?_⟩
  rw [lintegral_finsetSum (f := fun i ω ↦ w ω i * E i ω) _
    fun i _ ↦ (hwm i).mul (hE i).measurable]
  calc ∑ i, ∫⁻ ω in s, w ω i * E i ω ∂P
      ≤ ∑ i, ∫⁻ ω in s, w ω i ∂P :=
        Finset.sum_le_sum fun i _ ↦ (hE i).setLIntegral_mul_le hm hP (hw i) hs
    _ = ∫⁻ ω in s, ∑ i, w ω i ∂P := 
        (lintegral_finsetSum (f := fun i ω ↦ w ω i) _ fun i _ ↦ hwm i).symm
    _ ≤ ∫⁻ _ in s, 1 ∂P := lintegral_mono hw_sum
    _ = P s := by simp

/-- If the exponential of `Z` is a conditional e-variable given a sub-σ-algebra `m`, then so is the
exponential of `w Z` for every `m`-measurable `w` with values in `[0, 1]`. -/
theorem IsCondEVar.ofReal_exp_mul (hm : m ≤ mΩ) {Z w : Ω → ℝ}
    (hZ : IsCondEVar (fun ω ↦ ENNReal.ofReal (Real.exp (Z ω))) m S) (hw : Measurable[m] w)
    (hw01 : ∀ ω, w ω ∈ Icc 0 1) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (Real.exp (w ω * Z ω))) m S := by
  have hZm : Measurable Z := by
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hZ.measurable.ennreal_toReal.log
  -- the portfolio with weight `w` on the bet `exp Z` and `1 - w` on the constant bet `1`
  have h := isCondEVar_sum_mul (S := S) hm
    (E := fun (i : Bool) ω ↦ bif i then ENNReal.ofReal (Real.exp (Z ω)) else 1)
    (w := fun ω i ↦ ENNReal.ofReal (bif i then w ω else 1 - w ω))
    (Bool.forall_bool.2 ⟨isCondEVar_one, hZ⟩)
    (Bool.forall_bool.2 ⟨(hw.const_sub 1).ennreal_ofReal, hw.ennreal_ofReal⟩)
    fun ω ↦ by simp [← ENNReal.ofReal_add (hw01 ω).1 (sub_nonneg.2 (hw01 ω).2)]
  refine h.mono_ae ((hw.mono hm le_rfl).mul hZm).exp.ennreal_ofReal (.of_forall fun ω ↦ ?_)
  -- `exp (w Z) ≤ w exp Z + (1 - w)`
  have hexp := Real.exp_mul_le_one_sub_add_mul_exp (hw01 ω) (Z ω)
  rw [mul_comm, add_comm] at hexp
  simpa [← ENNReal.ofReal_mul (hw01 ω).1, ← ENNReal.ofReal_add
    (mul_nonneg (hw01 ω).1 (Real.exp_pos (Z ω)).le) (sub_nonneg.2 (hw01 ω).2)]
    using ENNReal.ofReal_le_ofReal hexp

/-- A portfolio of exact conditional e-variables given a sub-σ-algebra `m`, with `m`-measurable
weights `w ω i` summing to `1`, is an exact conditional e-variable given `m`. -/
theorem isExactCondEVar_sum_mul [Fintype ι] (hm : m ≤ mΩ) {E : ι → Ω → ℝ≥0∞}
    {w : Ω → ι → ℝ≥0∞} (hE : ∀ i, IsExactCondEVar (E i) m S)
    (hw : ∀ i, Measurable[m] (fun ω ↦ w ω i)) (hw_sum : ∀ ω, ∑ i, w ω i = 1) :
    IsExactCondEVar (fun ω ↦ ∑ i, w ω i * E i ω) m S := by
  have hwm (i : ι) : Measurable (fun ω ↦ w ω i) := (hw i).mono hm le_rfl
  refine ⟨Finset.measurable_fun_sum _ fun i _ ↦ (hwm i).mul (hE i).measurable,
    fun P hP s hs ↦ ?_⟩
  rw [lintegral_finsetSum (f := fun i ω ↦ w ω i * E i ω) _
    fun i _ ↦ (hwm i).mul (hE i).measurable]
  calc ∑ i, ∫⁻ ω in s, w ω i * E i ω ∂P
      = ∑ i, ∫⁻ ω in s, w ω i ∂P :=
        Finset.sum_congr rfl fun i _ ↦ (hE i).setLIntegral_mul_eq hm hP (hw i) hs
    _ = ∫⁻ ω in s, ∑ i, w ω i ∂P := 
        (lintegral_finsetSum (f := fun i ω ↦ w ω i) _ fun i _ ↦ hwm i).symm
    _ = P s := by simp [hw_sum]

/-! ### Known parameters -/

/-- The `liminf` of a sequence of conditional e-variables given `m` for `S` is a conditional
e-variable. -/
theorem isCondEVar_liminf {X : ℕ → Ω → ℝ≥0∞} (hX : ∀ n, IsCondEVar (X n) m S) :
    IsCondEVar (fun ω ↦ liminf (X · ω) atTop) m S :=
  ⟨.liminf fun n ↦ (hX n).measurable, fun P hP s hs ↦
    (lintegral_liminf_le fun n ↦ (hX n).measurable).trans
      (liminf_le_of_frequently_le' (.of_forall fun n ↦ (hX n).setLIntegral_le P hP s hs))⟩

/-- **Conditional e-variables at a known parameter with countably many values.** If `F b` is a
conditional e-variable given a sub-σ-algebra `m` for every `b ∈ Λ`, and `θ` is `m`-measurable with
countably many values, all in `Λ`, then `ω ↦ F (θ ω) ω` is a conditional e-variable given `m`. -/
theorem isCondEVar_apply_of_countable_range {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] (hm : m ≤ mΩ) {Λ : Set β} {F : β → Ω → ℝ≥0∞}
    (hF : ∀ b ∈ Λ, IsCondEVar (F b) m S) {θ : Ω → β} (hθ : Measurable[m] θ)
    (hθΛ : ∀ ω, θ ω ∈ Λ) (hθc : (range θ).Countable) :
    IsCondEVar (fun ω ↦ F (θ ω) ω) m S := by
  have : Countable (range θ) := hθc.to_subtype
  have hFθ (c : range θ) : IsCondEVar (F c) m S := by
    obtain ⟨_, ω, rfl⟩ := c
    exact hF _ (hθΛ ω)
  have hF_meas : Measurable fun p : range θ × Ω ↦ F p.1 p.2 :=
    measurable_from_prod_countable_right fun c ↦ (hFθ c).measurable
  refine ⟨hF_meas.comp (((hθ.mono hm le_rfl).subtype_mk (h := mem_range_self)).prodMk
    measurable_id), fun P hP s hs ↦ ?_⟩
  -- split `s` along the values of `θ`: the event `{θ = c}` is `m`-measurable, and the function is
  -- `F c` there
  set A : range θ → Set Ω := fun c ↦ s ∩ θ ⁻¹' {(c : β)}
  have hA (c : range θ) : MeasurableSet[m] (A c) := hs.inter (hθ (measurableSet_singleton _))
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun c d hcd ↦
    Set.disjoint_left.2 fun ω h₁ h₂ ↦ hcd (Subtype.ext (h₁.2.symm.trans h₂.2))
  have hsA : s = ⋃ c, A c := by
    ext ω
    simp [A]
  rw [hsA, lintegral_iUnion (fun c ↦ hm _ (hA c)) hdisj,
    measure_iUnion hdisj fun c ↦ hm _ (hA c)]
  refine tsum_le_tsum fun c ↦ ?_
  rw [setLIntegral_congr_fun (g := F c) (hm _ (hA c)) fun ω hω ↦ congrArg (F · ω) hω.2]
  exact (hFθ c).setLIntegral_le P hP _ (hA c)

/-- **Conditional e-variables at a known parameter.** Let `F b` be a conditional e-variable given a
sub-σ-algebra `m` for every `b` in a separable set `Λ`, with `b ↦ F b ω` lower semicontinuous on `Λ`
for every `ω`. If `θ` is `m`-measurable with values in `Λ` and `ω ↦ F (θ ω) ω` is measurable, then
`ω ↦ F (θ ω) ω` is a conditional e-variable given `m`. -/
theorem isCondEVar_apply_of_lowerSemicontinuousOn {β : Type*} [EMetricSpace β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (hm : m ≤ mΩ) {Λ : Set β} [TopologicalSpace.SeparableSpace Λ]
    {F : β → Ω → ℝ≥0∞} (hF : ∀ b ∈ Λ, IsCondEVar (F b) m S)
    (hF_lsc : ∀ ω, LowerSemicontinuousOn (F · ω) Λ) {θ : Ω → β} (hθ : Measurable[m] θ)
    (hθΛ : ∀ ω, θ ω ∈ Λ) (hFθ : Measurable fun ω ↦ F (θ ω) ω) :
    IsCondEVar (fun ω ↦ F (θ ω) ω) m S := by
  -- `θ` is the limit of `m`-measurable parameters with finitely many values in `Λ`; by lower
  -- semicontinuity, `F (θ ω) ω` is at most the `liminf` of the values at these parameters
  obtain ⟨θn, hθn_meas, hθn_fin, hθn_Λ, hθn_lim⟩ := hθ.exists_seq_finite_range_tendsto hθΛ
  refine (isCondEVar_liminf fun n ↦ isCondEVar_apply_of_countable_range hm hF (hθn_meas n)
    (hθn_Λ n) (hθn_fin n).countable).mono_ae hFθ (.of_forall fun ω ↦ ?_)
  have htend : Tendsto (θn · ω) atTop (𝓝[Λ] (θ ω)) :=
    tendsto_nhdsWithin_iff.2 ⟨hθn_lim ω, .of_forall fun n ↦ hθn_Λ n ω⟩
  exact (lowerSemicontinuousWithinAt_iff_le_liminf.1 (hF_lsc ω _ (hθΛ ω))).trans
    (liminf_le_liminf_of_le htend)

/-! ### Finite products -/

/-- **Products of sequential conditional e-variables over a finite set.** For `X k`, `k ∈ s`, with
`s` a finite set of a linear order, a conditional e-variable given `m k` such that every earlier
factor `X j`, `j < k` in `s`, is `m k`-measurable, the expectation of the product `∏ k ∈ s, X k`
under each member of the null is at most its mass. -/
theorem lintegral_finsetProd_le_of_isCondEVar [LinearOrder ι] {s : Finset ι}
    {m : ι → MeasurableSpace Ω} (hm : ∀ k ∈ s, m k ≤ mΩ) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ k ∈ s, IsCondEVar (X k) (m k) S)
    (hXm : ∀ j ∈ s, ∀ k ∈ s, j < k → Measurable[m k] (X j)) (hP : P ∈ S) :
    ∫⁻ ω, ∏ k ∈ s, X k ω ∂P ≤ P univ := by
  -- induction on `s`, the largest index last: the product of the others is known before it
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : s ⊆ insert a s := Finset.subset_insert a s
    have ha' : a ∈ insert a s := Finset.mem_insert_self a s
    simp_rw [Finset.prod_insert fun h ↦ lt_irrefl a (ha a h), mul_comm (X a _)]
    exact ((hX a ha').lintegral_mul_le (hm a ha') hP (Finset.measurable_prod _
      fun j hj ↦ hXm j (has hj) a ha' (ha j hj))).trans (ih (fun k hk ↦ hm k (has hk))
        (fun k hk ↦ hX k (has hk)) fun j hj k hk ↦ hXm j (has hj) k (has hk))

/-- **Products of sequential exact conditional e-variables over a finite set.** For `X k`,
`k ∈ s`, with `s` a finite set of a linear order, an exact conditional e-variable given `m k` such
that every earlier factor `X j`, `j < k` in `s`, is `m k`-measurable, the expectation of the
product `∏ k ∈ s, X k` under each member of the null is its mass. -/
theorem lintegral_finsetProd_eq_of_isExactCondEVar [LinearOrder ι] {s : Finset ι}
    {m : ι → MeasurableSpace Ω} (hm : ∀ k ∈ s, m k ≤ mΩ) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ k ∈ s, IsExactCondEVar (X k) (m k) S)
    (hXm : ∀ j ∈ s, ∀ k ∈ s, j < k → Measurable[m k] (X j)) (hP : P ∈ S) :
    ∫⁻ ω, ∏ k ∈ s, X k ω ∂P = P univ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : s ⊆ insert a s := Finset.subset_insert a s
    have ha' : a ∈ insert a s := Finset.mem_insert_self a s
    simp_rw [Finset.prod_insert fun h ↦ lt_irrefl a (ha a h), mul_comm (X a _)]
    exact ((hX a ha').lintegral_mul_eq (hm a ha') hP (Finset.measurable_prod _
      fun j hj ↦ hXm j (has hj) a ha' (ha j hj))).trans (ih (fun k hk ↦ hm k (has hk))
        (fun k hk ↦ hX k (has hk)) fun j hj k hk ↦ hXm j (has hj) k (has hk))

/-- **Products of sequential conditional e-variables.** For `X k`, `k` in a finite linear order, a
conditional e-variable given `m k` such that every earlier factor `X j`, `j < k`, is
`m k`-measurable, the expectation of the product `∏ k, X k` under each member of the null is at
most its mass. -/
theorem lintegral_prod_le_of_isCondEVar [Fintype ι] [LinearOrder ι] {m : ι → MeasurableSpace Ω}
    (hm : ∀ k, m k ≤ mΩ) {X : ι → Ω → ℝ≥0∞} (hX : ∀ k, IsCondEVar (X k) (m k) S)
    (hXm : ∀ j k, j < k → Measurable[m k] (X j)) (hP : P ∈ S) :
    ∫⁻ ω, ∏ k, X k ω ∂P ≤ P univ :=
  lintegral_finsetProd_le_of_isCondEVar (fun k _ ↦ hm k) (fun k _ ↦ hX k)
    (fun j _ k _ ↦ hXm j k) hP

/-- **Products of sequential exact conditional e-variables.** For `X k`, `k` in a finite linear
order, an exact conditional e-variable given `m k` such that every earlier factor `X j`, `j < k`,
is `m k`-measurable, the expectation of the product `∏ k, X k` under each member of the null is its
mass. -/
theorem lintegral_prod_eq_of_isExactCondEVar [Fintype ι] [LinearOrder ι]
    {m : ι → MeasurableSpace Ω} (hm : ∀ k, m k ≤ mΩ) {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ k, IsExactCondEVar (X k) (m k) S) (hXm : ∀ j k, j < k → Measurable[m k] (X j))
    (hP : P ∈ S) :
    ∫⁻ ω, ∏ k, X k ω ∂P = P univ :=
  lintegral_finsetProd_eq_of_isExactCondEVar (fun k _ ↦ hm k) (fun k _ ↦ hX k)
    (fun j _ k _ ↦ hXm j k) hP

end ProbabilityTheory
