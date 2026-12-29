/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Martingale.Ville.Basic
public import LMLExplore.Probability.Moments.MGF.Conditional
public import LMLExplore.Probability.Process.BernsteinIncrements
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
conditional probability given the past of `u`. For variables that are conditionally sub-`ψ` with
`ψ t = V t ^ 2 / 2` on the parameters `t` with `b |t| ≤ 1`, that is conditionally sub-exponential
with the parameters `(V, b)`, the choice of `t` gives Bernstein's maximal inequality: a process
with such increments has increments with Bernstein tails given the past
(`LMLExplore.HasBernsteinIncrements`).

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
* `LMLExplore.measure_inter_exists_le_sum_le_of_isCondSubPsi_of_mem`: on any measurable space and
  under any measure, for `X n` conditionally sub-`ψ` on `Λ` for `n ≥ u`, `F` in `ℱ u` and `t ∈ Λ`
  with `0 ≤ t` and `0 ≤ ψ t`,
  `μ(F ∩ {∃ n ≤ N, ε ≤ ∑ k < n, X (u + k)}) ≤ exp (-(t ε - N ψ t)) μ(F)`.
* `LMLExplore.measure_inter_exists_le_sum_le_of_isCondSubPsi`: on any measurable space and under any
  measure, for `X n` conditionally sub-exponential with the parameters `(V, b)` for `n ≥ u`, `F` in
  `ℱ u` and `ε ≥ 0`,
  `μ(F ∩ {∃ n ≤ N, ε ≤ ∑ k < n, X (u + k)}) ≤ exp (-min (ε ^ 2 / N) ε / (2 max V b)) μ(F)`.
* `LMLExplore.hasBernsteinIncrements_of_isCondSubPsi`: a real process whose increments
  `M (n + 1) - M n` are `ℱ (n + 1)`-measurable and conditionally sub-exponential with the parameters
  `(V, b)` given `ℱ n` has increments with Bernstein tails given the past, with the constants `2`
  and `1 / (2 max V b)`.
* `LMLExplore.measure_exists_le_sum_mul_of_isCondEVar`: on any measurable space, for bets
  `exp (Z n)` that are conditional e-variables and adapted weights in `[0, 1]`,
  `P(∃ n, x ≤ ∑ k < n, w k * Z k) ≤ exp (-x)`.

## Implementation notes

The bound after a time `u` generalizes, from the runs of a bandit to any filtration, a statement
adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/BanditMaximal.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. Bernstein's maximal inequality is adapted in the
same way from `EValuesResearch/Results/SecondOrderIdentification/ExpFamilyNoise.lean`.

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
  {ℱ : Filtration ℕ mΩ} {X w : ℕ → Ω → ℝ} {ψ : ℝ → ℝ} {Λ : Set ℝ} {t V b : ℝ}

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
  have hville := hM.measure_inter_exists_le_le_div_mul (m := 0) (C := 1) (Set.mem_singleton μ)
    (ENNReal.ofReal_pos.2 (exp_pos x)).ne' ENNReal.ofReal_ne_top (s := F) (by simpa using hF)
    (by simp)
  simpa only [ge_iff_le, zero_le, true_and, ENNReal.ofReal_le_ofReal_iff (exp_pos _).le,
    exp_le_exp, one_div, ← ENNReal.ofReal_inv_of_pos (exp_pos x), ← exp_neg] using hville

/-- **Maximal inequality for conditionally sub-`ψ` variables at a fixed parameter, after a time `u`,
on an event of the past.** Under any measure `μ`, let each `X n` with `n ≥ u` be
`ℱ (n + 1)`-measurable and conditionally sub-`ψ` on `Λ` given `ℱ n`, and let `t ∈ Λ` with `0 ≤ t`
and `0 ≤ ψ t`. Then for every event `F` of `ℱ u`, every `ε : ℝ` and every number `N` of variables,
`μ(F ∩ {∃ n ≤ N, ε ≤ ∑ k < n, X (u + k)}) ≤ exp (-(t ε - N ψ t)) μ(F)`. -/
theorem measure_inter_exists_le_sum_le_of_isCondSubPsi_of_mem {u : ℕ}
    (hX : ∀ n ≥ u, Measurable[ℱ (n + 1)] (X n)) (h : ∀ n ≥ u, IsCondSubPsi (ℱ n) (X n) ψ Λ μ)
    (htΛ : t ∈ Λ) (ht : 0 ≤ t) (hψ : 0 ≤ ψ t) {F : Set Ω} (hF : MeasurableSet[ℱ u] F) (ε : ℝ)
    (N : ℕ) :
    μ (F ∩ {ω | ∃ n ≤ N, ε ≤ ∑ k ∈ range n, X (u + k) ω}) ≤
      ENNReal.ofReal (exp (-(t * ε - N * ψ t))) * μ F := by
  refine (measure_mono (Set.inter_subset_inter_right F ?_)).trans <|
    measure_inter_exists_le_sum_le_of_isCondEVar
      (fun n hn ↦ ((hX n hn).const_mul t).sub_const (ψ t))
      (fun n hn ↦ isCondSubPsi_iff.1 (h n hn) t htΛ) hF (t * ε - N * ψ t)
  rintro ω ⟨n, hn, hω⟩
  refine ⟨n, ?_⟩
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  gcongr

/-- **Bernstein's maximal inequality for conditionally sub-exponential variables, after a time `u`,
on an event of the past.** Under any measure `μ`, let each `X n` with `n ≥ u` be
`ℱ (n + 1)`-measurable and conditionally sub-`ψ` given `ℱ n`, for `ψ t = V t ^ 2 / 2` on the
parameters `t` with `b |t| ≤ 1`. Then for every event `F` of `ℱ u`, every `ε ≥ 0` and every number
`N` of variables,
`μ(F ∩ {∃ n ≤ N, ε ≤ ∑ k < n, X (u + k)}) ≤ exp (-min (ε ^ 2 / N) ε / (2 max V b)) μ(F)`. The
constant `max V b` need not be positive: otherwise the bound is at least `μ(F)`. -/
theorem measure_inter_exists_le_sum_le_of_isCondSubPsi {u : ℕ}
    (hX : ∀ n ≥ u, Measurable[ℱ (n + 1)] (X n))
    (h : ∀ n ≥ u, IsCondSubPsi (ℱ n) (X n) (fun t ↦ V * t ^ 2 / 2) {t | b * |t| ≤ 1} μ)
    {F : Set Ω} (hF : MeasurableSet[ℱ u] F) {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) :
    μ (F ∩ {ω | ∃ n ≤ N, ε ≤ ∑ k ∈ range n, X (u + k) ω}) ≤
      ENNReal.ofReal (exp (-((2 * max V b)⁻¹ * min (ε ^ 2 / N) ε))) * μ F := by
  set K := max V b with hK
  rcases le_or_gt K 0 with hK0 | hK0
  · -- the bound is at least `μ F`
    refine (measure_mono Set.inter_subset_left).trans (le_mul_of_one_le_left' ?_)
    rw [ENNReal.one_le_ofReal, one_le_exp_iff, neg_nonneg]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 (by linarith)) (by positivity)
  -- the exponential inequality at the parameter `t = min (ε / N) 1 / K`, with `V` replaced by `K`
  set m := min (ε / N) 1
  have hm0 : 0 ≤ m := by positivity
  have hmN : m * N ≤ ε := by
    rcases N.eq_zero_or_pos with rfl | hN
    · simpa using hε
    · exact (le_div_iff₀ (Nat.cast_pos.2 hN)).1 (min_le_left _ _)
  have hmε : min (ε ^ 2 / N) ε = m * ε := by
    rw [min_mul_of_nonneg _ _ hε]
    congr 1 <;> ring
  have ht : b * |m / K| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hm0 hK0.le), mul_div_assoc', div_le_one hK0]
    exact (mul_le_mul (le_max_right V b) (min_le_right _ _) hm0 hK0.le).trans_eq (mul_one K)
  have hsub (n : ℕ) (hn : n ≥ u) :
      IsCondSubPsi (ℱ n) (X n) (fun t ↦ K * t ^ 2 / 2) {t | b * |t| ≤ 1} μ :=
    (h n hn).mono subset_rfl fun t _ ↦ by gcongr; exact le_max_left V b
  refine (measure_inter_exists_le_sum_le_of_isCondSubPsi_of_mem hX hsub (Set.mem_ofPred_eq.mpr ht)
    (by positivity) (by positivity) hF ε N).trans ?_
  gcongr ENNReal.ofReal (exp (-?_)) * _
  calc (2 * K)⁻¹ * min (ε ^ 2 / N) ε
  _ = m / K * ε - (2 * K)⁻¹ * (m * ε) := by
    rw [hmε]
    field_simp
    ring
  _ ≤ m / K * ε - (2 * K)⁻¹ * (m * (m * N)) := by gcongr
  _ = m / K * ε - N * (K * (m / K) ^ 2 / 2) := by field_simp

/-- **Conditionally sub-exponential increments have Bernstein tails given the past.** If the
increments `M (n + 1) - M n` of a real process are `ℱ (n + 1)`-measurable and conditionally sub-`ψ`
given `ℱ n`, for `ψ t = V t ^ 2 / 2` on the parameters `t` with `b |t| ≤ 1`, then the increments of
`M` have Bernstein tails given the past (`HasBernsteinIncrements`), with the constants `2` and
`1 / (2 max V b)`. For `b = 0` the increments are conditionally sub-Gaussian. -/
theorem hasBernsteinIncrements_of_isCondSubPsi {M : ℕ → Ω → ℝ}
    (hM : ∀ n, Measurable[ℱ (n + 1)] fun ω ↦ M (n + 1) ω - M n ω)
    (h : ∀ n, IsCondSubPsi (ℱ n) (fun ω ↦ M (n + 1) ω - M n ω) (fun t ↦ V * t ^ 2 / 2)
      {t | b * |t| ≤ 1} μ) :
    HasBernsteinIncrements ℱ M 2 (2 * max V b)⁻¹ μ := by
  refine hasBernsteinIncrements_iff.2 fun u N F hF ε hε ↦ ?_
  have hsum (n : ℕ) (ω : Ω) :
      ∑ k ∈ range n, (M (u + k + 1) ω - M (u + k) ω) = M (u + n) ω - M u ω :=
    sum_range_sub (fun k ↦ M (u + k) ω) n
  -- the maximal inequality for the increments and for their opposites
  have h₁ := measure_inter_exists_le_sum_le_of_isCondSubPsi (fun n _ ↦ hM n) (fun n _ ↦ h n) hF hε N
  have h₂ := measure_inter_exists_le_sum_le_of_isCondSubPsi (V := V) (b := b)
    (fun n _ ↦ (hM n).neg) (fun n _ ↦ by simpa [Set.neg_ofPred] using (h n).neg) hF hε N
  simp only [Pi.neg_apply, sum_neg_distrib, hsum] at h₁ h₂
  calc μ (F ∩ {ω | ∃ n ≤ N, ε ≤ ‖M (u + n) ω - M u ω‖})
  _ ≤ μ (F ∩ {ω | ∃ n ≤ N, ε ≤ M (u + n) ω - M u ω} ∪
      F ∩ {ω | ∃ n ≤ N, ε ≤ -(M (u + n) ω - M u ω)}) := by
    refine measure_mono fun ω ⟨hωF, n, hn, hω⟩ ↦ ?_
    exact (le_abs.1 (hω.trans_eq (Real.norm_eq_abs _))).imp (⟨hωF, n, hn, ·⟩) (⟨hωF, n, hn, ·⟩)
  _ ≤ _ := (measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by
    rw [← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc]))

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
