/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Martingale.Ville.Basic
public import LMLExplore.Probability.Moments.MGF.Bound

/-!
# Conditionally sub-`ψ` variables and their exponential supermartingales

Let `ℱ` be a filtration and `X` a real process with `X n` `ℱ (n + 1)`-measurable. For a process of
weights `w` adapted to `ℱ` (so that `w n` is known when `X n` is drawn), a parameter `t` and a
function `ψ`, the *bets* `exp (t * w n * X n - ψ (t * w n))` have a parameter `t * w n` chosen
from the past. On any measurable space, if under every member of a set of measures each bet is a
conditional e-variable given `ℱ n`, the process
`exp (t * ∑ k < n, w k * X k - ∑ k < n, ψ (t * w k))`
is an `ℝ≥0∞`-valued supermartingale under each of them: it is the wealth of the gambler who
reinvests everything in these bets (`ProbabilityTheory.isENNSupermartingale_exp_sum`). This is the
set-integral form of the exponential supermartingale of [HRMS20, §2.1], with no regularity of the
conditional laws.

There are two forms of the bound of the conditional moment generating function of a variable `X` by
`exp ψ` on a set of parameters `Λ`, given a σ-algebra `m`.

* `X` is *conditionally sub-`ψ`* on `Λ` (`LMLExplore.IsCondSubPsi`) if each bet `exp (t * X - ψ t)`
  at a fixed parameter `t ∈ Λ` is a conditional e-variable given `m`. This is meaningful on any
  measurable space, and for a measurable `X` it is the unconditional bound
  `LMLExplore.HasMGFBound` under `μ[|s]` for all the `m`-measurable `s` with `μ s ≠ 0`, so that the
  unconditional bounds (domination by a Bernoulli law, Hoeffding's lemma) give the conditional ones.
* On a standard Borel space, `LMLExplore.HasCondMGFBound` bounds the moment generating functions of
  the regular conditional laws of `X` given `m`, for all the parameters of `Λ` at once. It makes
  every bet at an `m`-measurable parameter with values in `Λ` a conditional e-variable, so it
  implies the first form.

Under the second form given each `ℱ n`, with `t * w n ∈ Λ`, the process above is a real nonnegative
supermartingale with initial value `1`, and Ville's inequality gives
`P(∃ n, x ≤ t * ∑ k < n, w k * X k - ∑ k < n, ψ (t * w k)) ≤ exp (-x)`.
With `ψ t = c t ^ 2 / 2` on `ℝ` the process is the exponential supermartingale of conditionally
sub-Gaussian increments, which `LMLExplore.supermartingale_exp_sum_mul_of_isCondSubgaussian` gives
on any measurable space.

The first form is enough for weights in `[0, 1]` multiplying the exponents of the bets: for bets
`exp (Z n)`, `P(∃ n, x ≤ ∑ k < n, w k * Z k) ≤ exp (-x)`. With `Z n = t * X n - ψ t` and weights in
`{0, 1}`, for instance the indicators `𝟙{A k = a}` that an arm `a` is pulled, the exponent is
`t S n - N n ψ t` for the sum `S n` of the selected variables and their number `N n`: these are the
time-uniform Chernoff bounds of the observations of one arm along a run of any sampling rule, with
`ψ` the cumulant generating function of a law dominating them.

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
* `LMLExplore.HasCondMGFBound.isCondSubPsi`: on a standard Borel space, the bound for the regular
  conditional laws of a measurable variable gives the set-integral form.
* `LMLExplore.isENNSupermartingale_exp_mul_sum_sub_sum`: on any measurable space, the exponential
  process of bets that are conditional e-variables is an `ℝ≥0∞`-valued supermartingale.
* `LMLExplore.HasCondMGFBound.isCondEVar_exp_mul_sub`: a conditional bound on the moment
  generating function makes the bet `exp (s * X - ψ s)` at a known parameter `s` a conditional
  e-variable.
* `LMLExplore.supermartingale_exp_mul_sum_sub_sum_of_hasCondMGFBound`: the exponential
  supermartingale under a conditional bound on the moment generating function.
* `LMLExplore.measure_exists_le_mul_sum_sub_sum_of_hasCondMGFBound`: its time-uniform bound
  `P(∃ n, x ≤ t * ∑ k < n, w k * X k - ∑ k < n, ψ (t * w k)) ≤ exp (-x)`.
* `LMLExplore.measure_exists_le_sum_mul_of_isCondEVar`: on any measurable space, for bets
  `exp (Z n)` that are conditional e-variables and adapted weights in `[0, 1]`,
  `P(∃ n, x ≤ ∑ k < n, w k * Z k) ≤ exp (-x)`.

## References

* [HRMS20] S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform Chernoff bounds via
  nonnegative supermartingales*, Probability Surveys 17 (2020), 257–317, Section 2 (the
  exponential process of a sub-`ψ` process is a supermartingale) and Lemma 1 (Ville's inequality).
* The exponential supermartingale under a conditional bound on the moment generating function
  generalizes the sub-Gaussian case adapted from the formalization in the LMLPapers project
  (`LMLPapers/LeanMachineLearning/ForMathlib/Probability/Martingale/SubgaussianSum.lean`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal Pointwise

namespace LMLExplore

/-! ### Conditional bounds in set-integral form -/

section IsCondSubPsi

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

end IsCondSubPsi

/-! ### Exponential supermartingales -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X w : ℕ → Ω → ℝ} {ψ : ℝ → ℝ} {Λ : Set ℝ} {t : ℝ}

/-- **Exponential supermartingale of weighted conditional bets.** On any measurable space, let
`X n` be `ℱ (n + 1)`-measurable, the weights `w` adapted and `ψ (t * w n)` `ℱ n`-measurable. If,
under every member of a set of measures `𝒩`, each bet `exp (t * w n * X n - ψ (t * w n))` is a
conditional e-variable given `ℱ n`, then
`n ↦ exp (t * ∑ k < n, w k * X k - ∑ k < n, ψ (t * w k))` is an `ℝ≥0∞`-valued supermartingale under
every member of `𝒩`. -/
theorem isENNSupermartingale_exp_mul_sum_sub_sum {𝒩 : Set (Measure Ω)}
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hw : Adapted ℱ w)
    (hψw : ∀ n, Measurable[ℱ n] fun ω ↦ ψ (t * w n ω))
    (h : ∀ n, IsCondEVar
      (fun ω ↦ ENNReal.ofReal (exp (t * w n ω * X n ω - ψ (t * w n ω)))) (ℱ n) 𝒩) :
    IsENNSupermartingale (fun n ω ↦ ENNReal.ofReal (exp (t * ∑ k ∈ range n, w k ω * X k ω
      - ∑ k ∈ range n, ψ (t * w k ω)))) ℱ 𝒩 := by
  have hZ (n : ℕ) : Measurable[ℱ (n + 1)] fun ω ↦ t * w n ω * X n ω - ψ (t * w n ω) :=
    (((hw.measurable_le (by omega)).const_mul t).mul (hX n)).sub
      ((hψw n).mono (ℱ.mono (by omega)) le_rfl)
  simpa only [sum_sub_distrib, mul_sum, mul_assoc] using isENNSupermartingale_exp_sum hZ h

/-- **Conditional bounds on the moment generating function give conditional bets.** If `X` is
measurable with moment generating function conditionally bounded by `exp ψ` on `Λ` given `m`,
then for every `m`-measurable parameter `s` with values in `Λ` almost surely and `ψ ∘ s`
`m`-measurable, the bet `exp (s * X - ψ s)` is a conditional e-variable given `m`. -/
theorem HasCondMGFBound.isCondEVar_exp_mul_sub [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} {hm : m ≤ mΩ} {X : Ω → ℝ} (h : HasCondMGFBound m hm X ψ Λ μ)
    (hX : Measurable[mΩ] X) {s : Ω → ℝ} (hs : Measurable[m] s) (hsΛ : ∀ᵐ ω ∂μ, s ω ∈ Λ)
    (hψs : Measurable[m] fun ω ↦ ψ (s ω)) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (s ω * X ω - ψ (s ω)))) m {μ} := by
  refine ⟨((hs.mono hm le_rfl).mul hX).sub (hψs.mono hm le_rfl) |>.exp.ennreal_ofReal, ?_⟩
  rintro _ rfl A hA
  -- with `g = 𝟙_A exp (-ψ ∘ s)`, the conditional bound reads `∫⁻ g exp (s X) ≤ ∫⁻ g exp (ψ ∘ s)`
  set g : Ω → ℝ≥0∞ := A.indicator fun ω ↦ ENNReal.ofReal (exp (-ψ (s ω)))
  have hl (ω : Ω) : A.indicator (fun ω ↦ ENNReal.ofReal (exp (s ω * X ω - ψ (s ω)))) ω =
      g ω * ENNReal.ofReal (exp (s ω * X ω)) := by
    by_cases hω : ω ∈ A <;>
      simp [g, hω, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, sub_eq_neg_add]
  have hr (ω : Ω) : g ω * ENNReal.ofReal (exp (ψ (s ω))) = A.indicator 1 ω := by
    by_cases hω : ω ∈ A <;> simp [g, hω, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  rw [← lintegral_indicator (hm _ hA)]
  simp_rw [hl]
  refine (h.lintegral_mul_exp_le hX hs hsΛ (g := g)
    (hψs.neg.exp.ennreal_ofReal.indicator hA)).trans_eq ?_
  simp_rw [hr]
  exact lintegral_indicator_one (hm _ hA)

/-- **Bounds under the conditional laws give the set-integral form.** A measurable `X` with moment
generating function conditionally bounded by `exp ψ` on `Λ` given `m`, on a standard Borel space, is
conditionally sub-`ψ` on `Λ` given `m`. -/
theorem HasCondMGFBound.isCondSubPsi [StandardBorelSpace Ω] [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} {hm : m ≤ mΩ} {X : Ω → ℝ} (h : HasCondMGFBound m hm X ψ Λ μ)
    (hX : Measurable[mΩ] X) : IsCondSubPsi m X ψ Λ μ :=
  isCondSubPsi_iff.2 fun _ ht ↦
    h.isCondEVar_exp_mul_sub hX measurable_const (ae_of_all _ fun _ ↦ ht) measurable_const

/-- **Exponential supermartingale.** If `X n` is `ℱ (n + 1)`-measurable with moment generating
function conditionally bounded by `exp ψ` on `Λ` given `ℱ n`, the weights `w` are adapted, and
`t * w n ∈ Λ` almost surely with `ψ (t * w n)` `ℱ n`-measurable, then
`n ↦ exp (t * ∑ k < n, w k * X k - ∑ k < n, ψ (t * w k))` is a supermartingale. -/
theorem supermartingale_exp_mul_sum_sub_sum_of_hasCondMGFBound [StandardBorelSpace Ω]
    [IsFiniteMeasure μ] (hX : ∀ n, Measurable[ℱ (n + 1)] (X n))
    (hψ : ∀ n, HasCondMGFBound (ℱ n) (ℱ.le n) (X n) ψ Λ μ) (hw : Adapted ℱ w)
    (htw : ∀ n, ∀ᵐ ω ∂μ, t * w n ω ∈ Λ) (hψw : ∀ n, Measurable[ℱ n] fun ω ↦ ψ (t * w n ω)) :
    Supermartingale (fun n ω ↦ exp (t * ∑ k ∈ range n, w k ω * X k ω
      - ∑ k ∈ range n, ψ (t * w k ω))) ℱ μ := by
  have h := (isENNSupermartingale_exp_mul_sum_sub_sum hX hw hψw fun n ↦
    (hψ n).isCondEVar_exp_mul_sub ((hX n).mono (ℱ.le _) le_rfl) ((hw n).const_mul t) (htw n)
      (hψw n)).supermartingale_toReal (Set.mem_singleton μ) (by simp)
  simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using h

/-- **Time-uniform Chernoff bound.** Under the hypotheses of
`supermartingale_exp_mul_sum_sub_sum_of_hasCondMGFBound`, for every `x : ℝ`, the probability that
`x ≤ t * ∑ k < n, w k * X k - ∑ k < n, ψ (t * w k)` for some `n` is at most `exp (-x)`. -/
theorem measure_exists_le_mul_sum_sub_sum_of_hasCondMGFBound [StandardBorelSpace Ω]
    [IsProbabilityMeasure μ]
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n))
    (hψ : ∀ n, HasCondMGFBound (ℱ n) (ℱ.le n) (X n) ψ Λ μ) (hw : Adapted ℱ w)
    (htw : ∀ n, ∀ᵐ ω ∂μ, t * w n ω ∈ Λ) (hψw : ∀ n, Measurable[ℱ n] fun ω ↦ ψ (t * w n ω))
    (x : ℝ) :
    μ {ω | ∃ n, x ≤ t * ∑ k ∈ range n, w k ω * X k ω - ∑ k ∈ range n, ψ (t * w k ω)}
      ≤ ENNReal.ofReal (exp (-x)) := by
  have h := (supermartingale_exp_mul_sum_sub_sum_of_hasCondMGFBound hX hψ hw htw
    hψw).measure_exists_le_le (fun n ↦ ae_of_all _ fun ω ↦ (exp_pos _).le) (exp_pos x)
  simpa [← exp_neg] using h

/-- **Time-uniform Chernoff bound of weighted conditional bets.** Let each `Z n` be
`ℱ (n + 1)`-measurable such that the bet `exp (Z n)` is a conditional e-variable given `ℱ n`, and
let the weights `w` be adapted with values in `[0, 1]`. Then for every `x : ℝ`, the probability that
`x ≤ ∑ k < n, w k * Z k` for some `n` is at most `exp (-x)`. -/
theorem measure_exists_le_sum_mul_of_isCondEVar [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, Measurable[ℱ (n + 1)] (Z n))
    (h : ∀ n, IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (Z n ω))) (ℱ n) {μ})
    (hw : Adapted ℱ w) (hw01 : ∀ n ω, w n ω ∈ Set.Icc 0 1) (x : ℝ) :
    μ {ω | ∃ n, x ≤ ∑ k ∈ range n, w k ω * Z k ω} ≤ ENNReal.ofReal (exp (-x)) := by
  have h := (supermartingale_exp_sum_of_isCondEVar
    (fun n ↦ (hw.measurable_le (by omega)).mul (hZ n))
    fun n ↦ (h n).ofReal_exp_mul (ℱ.le n) (hw n) (hw01 n)).measure_exists_le_le
      (fun n ↦ ae_of_all _ fun ω ↦ (exp_pos _).le) (exp_pos x)
  simpa [← exp_neg] using h

end LMLExplore
