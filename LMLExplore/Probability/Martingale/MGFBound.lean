/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Martingale.Ville.Basic
public import LMLExplore.Probability.Moments.MGF.Conditional
import LMLExplore.Probability.Martingale.ExactVille

/-!
# Exponential supermartingales of conditionally sub-`ψ` variables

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
  measurable space.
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

For the bets of the rounds that follow a time `u`, on an event `F` known at time `u`, the bound is
proportional to the measure of `F`:
`μ(F ∩ {∃ n, x ≤ ∑ k < n, Z (u + k)}) ≤ exp (-x) μ(F)`. As `F` is arbitrary, this is a bound on the
conditional probability given the past of `u`.

## Main statements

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
* `LMLExplore.measure_inter_exists_le_sum_le_of_isCondEVar`: on any measurable space and under any
  measure, for bets `exp (Z n)` that are conditional e-variables for `n ≥ u`, and `F` in `ℱ u`,
  `μ(F ∩ {∃ n, x ≤ ∑ k < n, Z (u + k)}) ≤ exp (-x) μ(F)`.
* `LMLExplore.measure_exists_le_sum_mul_of_isCondEVar`: on any measurable space, for bets
  `exp (Z n)` that are conditional e-variables and adapted weights in `[0, 1]`,
  `P(∃ n, x ≤ ∑ k < n, w k * Z k) ≤ exp (-x)`.

## Implementation notes

The bound after a time `u` generalizes, from the runs of a bandit to any filtration, a statement
adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/BanditMaximal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`.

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
open scoped ENNReal

namespace LMLExplore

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

/-- **Maximal inequality for conditional bets after a time `u`, on an event of the past.** Under any
measure `μ`, let each `Z n` with `n ≥ u` be `ℱ (n + 1)`-measurable such that the bet `exp (Z n)` is
a conditional e-variable given `ℱ n`. Then for every event `F` of `ℱ u` and every `x : ℝ`,
`μ(F ∩ {∃ n, x ≤ ∑ k < n, Z (u + k)}) ≤ exp (-x) μ(F)`. -/
theorem measure_inter_exists_le_sum_le_of_isCondEVar {Z : ℕ → Ω → ℝ} {u : ℕ}
    (hZ : ∀ n ≥ u, Measurable[ℱ (n + 1)] (Z n))
    (h : ∀ n ≥ u, IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (Z n ω))) (ℱ n) {μ}) {F : Set Ω}
    (hF : MeasurableSet[ℱ u] F) (x : ℝ) :
    μ (F ∩ {ω | ∃ n, x ≤ ∑ k ∈ range n, Z (u + k) ω}) ≤ ENNReal.ofReal (exp (-x)) * μ F := by
  -- the exponentials of the sums after `u` are a supermartingale for the filtration `k ↦ ℱ (u + k)`
  have hM := isENNSupermartingale_exp_sum (S := {μ}) (Z := fun k ↦ Z (u + k))
    (ℱ := ℱ.comp (monotone_id.const_add u))
    (fun k ↦ by simpa [add_assoc] using hZ (u + k) (Nat.le_add_right u k))
    fun k ↦ by simpa using h (u + k) (Nat.le_add_right u k)
  -- the extended Ville inequality at the level `exp x`, from the time `0` of this filtration
  have hville := hM.measure_inter_exists_le_le (m := 0) (Set.mem_singleton μ)
    (ENNReal.ofReal_pos.2 (exp_pos x)).ne' ENNReal.ofReal_ne_top (s := F) (by simpa using hF)
  simp only [ge_iff_le, zero_le, true_and, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,
    exp_le_exp] at hville
  refine hville.trans ?_
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos (exp_pos x), ← exp_neg]
  gcongr
  rw [← setLIntegral_one]
  exact lintegral_mono fun ω ↦ by simp

/-- **Time-uniform Chernoff bound of weighted conditional bets.** Let each `Z n` be
`ℱ (n + 1)`-measurable such that the bet `exp (Z n)` is a conditional e-variable given `ℱ n`, and
let the weights `w` be adapted with values in `[0, 1]`. Then for every `x : ℝ`, the probability that
`x ≤ ∑ k < n, w k * Z k` for some `n` is at most `exp (-x)`. -/
theorem measure_exists_le_sum_mul_of_isCondEVar [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, Measurable[ℱ (n + 1)] (Z n))
    (h : ∀ n, IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (Z n ω))) (ℱ n) {μ})
    (hw : Adapted ℱ w) (hw01 : ∀ n ω, w n ω ∈ Set.Icc 0 1) (x : ℝ) :
    μ {ω | ∃ n, x ≤ ∑ k ∈ range n, w k ω * Z k ω} ≤ ENNReal.ofReal (exp (-x)) := by
  simpa using measure_inter_exists_le_sum_le_of_isCondEVar (u := 0) (Z := fun n ω ↦ w n ω * Z n ω)
    (fun n _ ↦ (hw.measurable_le (by omega)).mul (hZ n))
    (fun n _ ↦ (h n).ofReal_exp_mul (ℱ.le n) (hw n) (hw01 n)) .univ x

end LMLExplore
