/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.CondEVariable
public import LMLExplore.Probability.Moments.MGF.Bound

/-!
# Conditionally sub-`ψ` variables on any measurable space

Let `X` be a real random variable, `m` a σ-algebra, `ψ : ℝ → ℝ` a function and `Λ ⊆ ℝ` a set of
parameters. `X` is *conditionally sub-`ψ`* on `Λ` given `m` (`LMLExplore.IsCondSubPsi`) if each bet
`exp (t * X - ψ t)` at a fixed parameter `t ∈ Λ` is a conditional e-variable given `m`
(`ProbabilityTheory.IsCondEVar`). This is the bound of the conditional moment generating function of
`X` by `exp ψ` on `Λ`, one parameter at a time and in the set-integral form, so that it is
meaningful on any measurable space. `LMLExplore.HasCondMGFBound` is the bound of the moment
generating functions of the regular conditional laws of `X` given `m`, on a standard Borel space.

For a measurable `X`, being conditionally sub-`ψ` is the unconditional bound
`LMLExplore.HasMGFBound` under `μ[|s]` for all the `m`-measurable `s` with `μ s ≠ 0`, so that the
unconditional bounds (domination by a Bernoulli law, Hoeffding's lemma) give the conditional ones.

## Main definitions

* `LMLExplore.IsCondSubPsi m X ψ Λ μ`: under `μ`, the bets `exp (t * X - ψ t)`, `t ∈ Λ`, are
  conditional e-variables given `m`.

## Main statements

* `LMLExplore.isCondSubPsi_iff_forall_hasMGFBound_cond`: for a measurable `X`, the conditional bound
  is the unconditional one under `μ[|s]` for every `m`-measurable `s` with `μ s ≠ 0`.
* `LMLExplore.IsCondSubPsi.mono`, `LMLExplore.IsCondSubPsi.neg`,
  `LMLExplore.IsCondSubPsi.neg_Ici_of_Iic`: monotonicity in `Λ` and `ψ`, and negation.
* `LMLExplore.HasMGFBound.isCondSubPsi_of_indep`: for a measurable variable independent of `m`, the
  unconditional bound gives the conditional one.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Pointwise

namespace LMLExplore

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {ψ ψ' : ℝ → ℝ}
  {Λ Λ' : Set ℝ}

variable (m) in
/-- A real random variable `X` is *conditionally sub-`ψ`* on the set of parameters `Λ` given the
σ-algebra `m`, under the measure `μ`, if each bet `exp (t * X - ψ t)`, `t ∈ Λ`, is a conditional
e-variable given `m`: it is measurable, and its integral over every `m`-measurable set `s` is at
most `μ s`. This is the bound of the conditional moment generating function of `X` given `m` by
`exp ψ` on `Λ`, one parameter at a time and in the set-integral form, on any measurable space.
`LMLExplore.HasCondMGFBound` is the stronger bound of the moment generating functions of the
regular conditional laws, on a standard Borel space. -/
def IsCondSubPsi (X : Ω → ℝ) (ψ : ℝ → ℝ) (Λ : Set ℝ) (μ : Measure Ω) : Prop :=
  ∀ t ∈ Λ, IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (t * X ω - ψ t))) m {μ}

/-- The defining property of `IsCondSubPsi`: the bets `exp (t * X - ψ t)`, `t ∈ Λ`, are conditional
e-variables given `m`. -/
theorem isCondSubPsi_iff :
    IsCondSubPsi m X ψ Λ μ ↔
      ∀ t ∈ Λ, IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (t * X ω - ψ t))) m {μ} :=
  (Iff.rfl)

/-- **The conditional bound is the bound under the conditional laws given the known events.** Under
every measure `μ`, a measurable `X` is conditionally sub-`ψ` on `Λ` given `m` exactly when, under
`μ[|s]` for every `m`-measurable set `s` with `μ s ≠ 0`, its moment generating function is bounded
by `exp ψ` on `Λ`. -/
theorem isCondSubPsi_iff_forall_hasMGFBound_cond (hX : Measurable X) :
    IsCondSubPsi m X ψ Λ μ ↔ ∀ s, MeasurableSet[m] s → μ s ≠ 0 → HasMGFBound X ψ Λ μ[|s] := by
  have hXm (t : ℝ) : Measurable fun ω ↦ ENNReal.ofReal (exp (t * X ω - ψ t)) := by fun_prop
  simp only [isCondSubPsi_iff, isCondEVar_iff_forall_lintegral_cond_le, hXm, true_and,
    Set.mem_singleton_iff, forall_eq, hasMGFBound_iff_lintegral_exp_mul_sub_le_one hX.aemeasurable]
  exact ⟨fun h s hs hs0 t ht ↦ h t ht s hs hs0, fun h t ht s hs hs0 ↦ h s hs hs0 t ht⟩

namespace IsCondSubPsi

/-- The conditional bound is monotone: it holds on a smaller set of parameters, for a larger
`ψ`. -/
theorem mono (h : IsCondSubPsi m X ψ Λ μ) (hΛ : Λ' ⊆ Λ) (hψ : ∀ t ∈ Λ', ψ t ≤ ψ' t) :
    IsCondSubPsi m X ψ' Λ' μ := by
  refine isCondSubPsi_iff.2 fun t ht ↦ ?_
  have ht' := isCondSubPsi_iff.1 h t (hΛ ht)
  -- the bet for `ψ'` is the bet for `ψ` multiplied by the constant `exp (ψ t - ψ' t) ≤ 1`
  have h_eq : (fun ω ↦ ENNReal.ofReal (exp (t * X ω - ψ' t))) = fun ω ↦
      ENNReal.ofReal (exp (t * X ω - ψ t)) * ENNReal.ofReal (exp (ψ t - ψ' t)) := by
    ext ω
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, sub_add_sub_cancel]
  have hm : Measurable fun ω ↦ ENNReal.ofReal (exp (t * X ω - ψ' t)) := by
    rw [h_eq]
    exact ht'.measurable.mul_const _
  refine ht'.mono_ae hm (.of_forall fun ω ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (sub_le_sub_left (hψ t ht) _))

/-- If `X` is conditionally sub-`ψ` on `Λ`, then `-X` is conditionally sub-`(ψ ∘ Neg.neg)` on
`-Λ`. -/
theorem neg (h : IsCondSubPsi m X ψ Λ μ) : IsCondSubPsi m (-X) (fun t ↦ ψ (-t)) (-Λ) μ :=
  isCondSubPsi_iff.2 fun t ht ↦ by simpa using isCondSubPsi_iff.1 h (-t) (Set.mem_neg.1 ht)

/-- A conditional bound of `X` by the cumulant generating function of `Y` on the nonpositive
parameters is a bound of `-X` by that of `-Y` on the nonnegative parameters: the deviations of `X`
below the mean of `Y` are those of `-X` above the mean of `-Y`. -/
theorem neg_Ici_of_Iic {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} {Y : Ω' → ℝ}
    (h : IsCondSubPsi m X (cgf Y Q) (Set.Iic 0 ∩ integrableExpSet Y Q) μ) :
    IsCondSubPsi m (-X) (cgf (-Y) Q) (Set.Ici 0 ∩ integrableExpSet (-Y) Q) μ := by
  refine h.neg.mono (fun t ⟨ht0, ht⟩ ↦ ⟨neg_nonpos.2 ht0, ?_⟩) fun t _ ↦ cgf_neg.ge
  simpa [integrableExpSet] using ht

end IsCondSubPsi

/-- **Independence gives the conditional bound.** If `X` is measurable, independent of the
sub-σ-algebra `m`, and its moment generating function is bounded by `exp ψ` on `Λ`, then `X` is
conditionally sub-`ψ` on `Λ` given `m`. -/
theorem HasMGFBound.isCondSubPsi_of_indep (h : HasMGFBound X ψ Λ μ) (hX : Measurable X)
    (hm : m ≤ mΩ) (h_indep : Indep (MeasurableSpace.comap X inferInstance) m μ) :
    IsCondSubPsi m X ψ Λ μ := by
  refine isCondSubPsi_iff.2 fun t ht ↦ IsEVar.isCondEVar_of_indep hm
    ⟨by fun_prop, by simpa using
      (hasMGFBound_iff_lintegral_exp_mul_sub_le_one hX.aemeasurable).1 h t ht⟩ ?_
  rintro _ rfl
  -- the bet is a measurable function of `X`
  have hf : Measurable fun x ↦ ENNReal.ofReal (exp (t * x - ψ t)) := by fun_prop
  exact indep_of_indep_of_le_left h_indep (hf.comp (comap_measurable X)).comap_le

end LMLExplore
