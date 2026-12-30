/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.ChangeOfMeasure
public import LMLExplore.SequentialLearning.StoppedNoise
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.Identification.SampleComplexity
import LMLExplore.InformationTheory.KullbackLeibler.Variational
import LMLExplore.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.SequentialLearning.SumRewards
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Pi

/-!
# A variational lower bound for identification, with a term `(K / 2) log b`

The transportation lemma bounds the expected numbers of pulls `E_κ[N_c(τ)]` of an identification
algorithm by comparing the probabilities of one event `E` on two bandits `κ` and `κ'` with `K` arms.
If `E` has probability at least `1 - exp (-b)` on `κ` and at most `exp (-b)` on `κ'`, it gives
`∑ c, E_κ[N_c(τ)] KL(κ c ‖ κ' c) ≥ b - O(1)`. The lower bounds of second order for `δ`-correct
algorithms, with `b = log (1 / δ)`, need an additional term of order `log b` [EVR26, Note 67]. This
file proves the inequality from which it comes.

The Donsker–Varadhan inequality `KL(P ‖ P') ≥ ∫ f dP - ∫ (exp f - 1) dP'` between the laws of the
stopped history and the output is applied to `f = b 𝟙_E + G_μ - m`, for a number `m` and the
*estimation test* `G_μ` (`estimationTest`), which measures how well the empirical means of the
stopped history estimate the vector `μ` of the means of `κ`. With the numbers of pulls `N_c` and the
sums of rewards `S_c`, and for a constant `ρ`, it is `(K / 2) log b - ∑ c, |S_c - N_c μ_c| / √b` if
every arm was pulled at least `ρ b` times, and `0` otherwise. For sub-Gaussian rewards, the
expectation of `G_μ` on `κ` is at least `(K / 2) log b - O(1)` once the arms are pulled `ρ b` times
with probability `1 - O(1 / log b)` and the expected numbers of pulls are of order `b`. This gives

`b + (K / 2) log b - K (K + 2) - m`
`  ≤ ∑ c, E_κ[N_c(τ)] (KL(κ c ‖ κ' c) + v_c / (2 b)) + exp (-m) ∫ exp (b 𝟙_E + G_μ) dP'`.

The bandit `κ'` is arbitrary, and the last integral depends on `κ` through `μ` only. Whatever the
data, the integral of `exp G_μ` over `μ ∈ ℝ^K` is at most `(2 / ρ) ^ K` if every arm was pulled at
least `ρ b` times: an estimate at the scale `1 / √b` is good for few vectors of means. So if
`P'(E) ≤ exp (-b)`, the average of the last integral over a law `π` of `μ` with density at most `B`
is at most `2 (1 + B (2 / ρ) ^ K)`, and `m = log B + O(1)` makes the last term bounded on average.

## Main definitions

* `LMLExplore.Identification.estimationTest ρ b μ x`: the estimation test of the vector of means
  `μ` on the history `x`.

## Main statements

* `LMLExplore.Identification.measurable_indicator_add_estimationTest`: the joint measurability of
  the test `b 𝟙_E + G_μ` in `μ` and in the history and the output.
* `LMLExplore.Identification.lintegral_exp_estimationTest_le`: for `ρ, b > 0`, a measure `π` on the
  vectors of means of mass at most `1` and density at most `B`, and every history,
  `∫⁻ exp G_μ dπ(μ) ≤ 1 + B (2 / ρ) ^ K`.
* `LMLExplore.Identification.lintegral_lintegral_exp_indicator_add_estimationTest_le`: for such `ρ`,
  `b` and `π`, a measure `P'` of mass at most `1` on the histories and the outputs, and a measurable
  event `E` with `P'(E) ≤ exp (-b)`,
  `∫⁻ ∫⁻ exp (b 𝟙_E + G_μ) dP' dπ(μ) ≤ 2 (1 + B (2 / ρ) ^ K)`.
* `LMLExplore.Identification.ofReal_le_sum_mul_add_lintegral_exp_estimationTest`: the variational
  lower bound above, for `b ≥ 1`, an algorithm that stops almost surely on a bandit `κ` whose arms
  are `v_c`-sub-Gaussian around `μ_c`, any bandit `κ'`, any real `m`, and a measurable event `E`
  with `P_κ(E) ≥ 1 - exp (-b)` and `P_κ(E, N_c(τ) < ρ b) ≤ exp (-b / 4)` for every arm `c`.

## Implementation notes

This file adapts the main step of the lower bound in
`EValuesResearch/Results/SecondOrderIdentification/VariationalBound.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which is about Gaussian arms of variance one and
a `δ`-correct algorithm for the best arm. There the test is
`(K / 2) log b - ∑ c, (S_c - N_c μ_c) ^ 2 / (2 b)`. Its expectation requires the second moment of
the noise at a stopping time. The absolute values used here only need the exponential moments of
`SequentialLearning/StoppedNoise.lean`, and the bound of the integral over `μ` is the same up to
the constant. The hypotheses on `E` are stated for one event, without a task: for a `δ`-correct
algorithm with `δ = exp (-b)`, `E` is the event that it stops and gives the correct answer of `κ`,
which has probability at most `δ` on every bandit `κ'` for which this answer is wrong. They are
verified for the best arm of Gaussian arms in
`Identification/Task/BestArm/VariationalLowerBound.lean`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive
  proportions beat the optimal proportions*, Theorem 8.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Finset

open scoped ENNReal NNReal

namespace LMLExplore.Identification

/-! ### The estimation test -/

section EstimationTest

variable {𝓞 α 𝓓 : Type*} {m𝓞 : MeasurableSpace 𝓞} {mα : MeasurableSpace α}
  {m𝓓 : MeasurableSpace 𝓓} [Fintype α] [DecidableEq α] {ρ b : ℝ} {μ : α → ℝ}
  {x : Σ n : ℕ, Hist 𝓞 α ℝ n}

/-- The *estimation test* of the vector of means `μ` on a history with `K` arms, at the scale `b`:
`(K / 2) log b - ∑ c, |S_c - N_c μ_c| / √b` if every arm `c` was pulled `N_c ≥ ρ b` times, with sum
of rewards `S_c`, and `0` otherwise. It is large when the empirical means `S_c / N_c` are close to
`μ` at the scale `1 / √b`. -/
noncomputable def estimationTest (ρ b : ℝ) (μ : α → ℝ) (x : Σ n : ℕ, Hist 𝓞 α ℝ n) : ℝ :=
  {x : Σ n : ℕ, Hist 𝓞 α ℝ n | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}.indicator
    (fun x ↦ Fintype.card α * (Real.log b / 2) -
      ∑ c, |sumRewards' x.1 x.2 c - pullCount' x.1 x.2 c * μ c| / √b) x

omit m𝓞 mα in
/-- The value of the estimation test on a history in which every arm was pulled at least `ρ b`
times. -/
lemma estimationTest_of_forall_le (h : ∀ c, ρ * b ≤ pullCount' x.1 x.2 c) :
    estimationTest ρ b μ x = Fintype.card α * (Real.log b / 2) -
      ∑ c, |sumRewards' x.1 x.2 c - pullCount' x.1 x.2 c * μ c| / √b :=
  Set.indicator_of_mem (s := {x : Σ n : ℕ, Hist 𝓞 α ℝ n | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}) h _

omit m𝓞 mα in
/-- The estimation test vanishes on a history in which some arm was pulled less than `ρ b`
times. -/
lemma estimationTest_of_not_forall_le (h : ¬ ∀ c, ρ * b ≤ pullCount' x.1 x.2 c) :
    estimationTest ρ b μ x = 0 :=
  Set.indicator_of_notMem
    (s := {x : Σ n : ℕ, Hist 𝓞 α ℝ n | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}) h _

omit m𝓞 mα in
/-- For `b ≥ 1` and `K` arms, the estimation test is at most `(K / 2) log b`. -/
lemma estimationTest_le (hb : 1 ≤ b) :
    estimationTest ρ b μ x ≤ Fintype.card α * (Real.log b / 2) := by
  by_cases h : ∀ c, ρ * b ≤ pullCount' x.1 x.2 c
  · rw [estimationTest_of_forall_le h]
    exact sub_le_self _ (sum_nonneg fun c _ ↦ by positivity)
  · rw [estimationTest_of_not_forall_le h]
    have := Real.log_nonneg hb
    positivity

omit m𝓞 mα in
/-- For `ρ, b > 0`, on a history in which every arm was pulled at least `ρ b` times, the exponential
of the estimation test is the product over the arms of `√b exp (-(N_c / √b) |S_c / N_c - μ_c|)`. -/
lemma exp_estimationTest_of_forall_le (hρ : 0 < ρ) (hb : 0 < b)
    (h : ∀ c, ρ * b ≤ pullCount' x.1 x.2 c) :
    Real.exp (estimationTest ρ b μ x) = ∏ c, √b * Real.exp (-(pullCount' x.1 x.2 c / √b *
      |sumRewards' x.1 x.2 c / pullCount' x.1 x.2 c - μ c|)) := by
  have hN (c : α) : 0 < (pullCount' x.1 x.2 c : ℝ) := (mul_pos hρ hb).trans_le (h c)
  have hlog : Real.exp (Fintype.card α * (Real.log b / 2)) = √b ^ Fintype.card α := by
    rw [Real.exp_natCast_mul, Real.exp_half, Real.exp_log hb]
  rw [estimationTest_of_forall_le h, sub_eq_add_neg, Real.exp_add, hlog]
  rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]
  simp only [prod_const, card_univ]
  congr 3
  refine sum_congr rfl fun c _ ↦ ?_
  have hS : sumRewards' x.1 x.2 c - pullCount' x.1 x.2 c * μ c =
      pullCount' x.1 x.2 c * (sumRewards' x.1 x.2 c / pullCount' x.1 x.2 c - μ c) := by
    field_simp [(hN c).ne']
  rw [hS, abs_mul, abs_of_pos (hN c), div_mul_eq_mul_div]

omit [Fintype α] in
/-- The noise term `|S_c - N_c μ_c| / √b` of the arm `c` is jointly measurable in the vector of
means and the history. -/
private lemma measurable_abs_sumRewards'_sub_div_sqrt [MeasurableSingletonClass α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {f : Ω → α → ℝ} {g : Ω → Σ n : ℕ, Hist 𝓞 α ℝ n} (hf : Measurable f)
    (hg : Measurable g) (c : α) : Measurable fun ω ↦
      |sumRewards' (g ω).1 (g ω).2 c - pullCount' (g ω).1 (g ω).2 c * f ω c| / √b := by
  have h1 : Measurable fun ω ↦ sumRewards' (g ω).1 (g ω).2 c :=
    (measurable_sigma_sumRewards' c).comp hg
  have h2 : Measurable fun ω ↦ pullCount' (g ω).1 (g ω).2 c :=
    (measurable_sigma_pullCount' c).comp hg
  fun_prop

/-- The estimation test is jointly measurable in the vector of means and the history. -/
@[fun_prop]
lemma _root_.Measurable.estimationTest [MeasurableSingletonClass α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {f : Ω → α → ℝ} {g : Ω → Σ n : ℕ, Hist 𝓞 α ℝ n} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun ω ↦ estimationTest ρ b (f ω) (g ω) := by
  exact ((measurable_const.sub (Finset.measurable_sum _ fun c _ ↦
    measurable_abs_sumRewards'_sub_div_sqrt hf hg c)).indicator
      (hg (measurableSet_forall_le_pullCount' (ρ * b))) :)

/-- For a measurable event `E` of the histories and the outputs, the test `b 𝟙_E + G_μ` of the
variational lower bound, with `G_μ` the estimation test of `μ`, is jointly measurable in the vector
of means `μ` and in the history and the output. -/
lemma measurable_indicator_add_estimationTest [MeasurableSingletonClass α]
    {E : Set ((Σ n : ℕ, Hist 𝓞 α ℝ n) × 𝓓)} (hE : MeasurableSet E) :
    Measurable fun q : (α → ℝ) × (Σ n : ℕ, Hist 𝓞 α ℝ n) × 𝓓 ↦
      E.indicator (fun _ ↦ b) q.2 + estimationTest ρ b q.1 q.2.1 := by
  have hEm : Measurable (E.indicator fun _ ↦ b) := measurable_const.indicator hE
  fun_prop

/-! ### The average of the exponential of the test over the means -/

variable {B : ℝ≥0∞} {π : Measure (α → ℝ)}

omit m𝓞 mα in
/-- **The exponential of the estimation test averaged over the means.** Let `π` be a measure on
the vectors of means of `K` arms, of mass at most `1` and with density at most `B` with respect to
the volume, and let `ρ, b > 0`. For every history,
`∫⁻ exp (estimationTest ρ b μ x) dπ(μ) ≤ 1 + B (2 / ρ) ^ K`. The bound does not depend on `b`. -/
theorem lintegral_exp_estimationTest_le (hρ : 0 < ρ) (hb : 0 < b) (hπ : π Set.univ ≤ 1)
    (hπB : π ≤ B • volume) (x : Σ n : ℕ, Hist 𝓞 α ℝ n) :
    ∫⁻ μ, ENNReal.ofReal (Real.exp (estimationTest ρ b μ x)) ∂π ≤
      1 + B * ENNReal.ofReal (2 / ρ) ^ Fintype.card α := by
  by_cases h : ∀ c, ρ * b ≤ pullCount' x.1 x.2 c
  swap
  · simp_rw [estimationTest_of_not_forall_le h]
    simpa using hπ.trans le_self_add
  have hs : 0 < √b := Real.sqrt_pos.2 hb
  have hN (c : α) : 0 < (pullCount' x.1 x.2 c : ℝ) := (mul_pos hρ hb).trans_le (h c)
  refine le_trans ?_ le_add_self
  calc ∫⁻ μ, ENNReal.ofReal (Real.exp (estimationTest ρ b μ x)) ∂π
  _ ≤ B * ∫⁻ μ : α → ℝ, ENNReal.ofReal (Real.exp (estimationTest ρ b μ x)) := by
      rw [← smul_eq_mul, ← lintegral_smul_measure]
      exact lintegral_mono' hπB le_rfl
  _ = B * ∏ c, ENNReal.ofReal (2 * √b / (pullCount' x.1 x.2 c / √b)) := by
      -- the volume is a product, and each factor is the integral of a two-sided exponential
      simp_rw [exp_estimationTest_of_forall_le hρ hb h,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ mul_nonneg hs.le (Real.exp_pos _).le]
      rw [volume_pi, TauCeti.lintegral_fintype_prod_eq_prod (fun _ : α ↦ (volume : Measure ℝ))
        (f := fun c m ↦ ENNReal.ofReal (√b * Real.exp (-(pullCount' x.1 x.2 c / √b *
          |sumRewards' x.1 x.2 c / pullCount' x.1 x.2 c - m|)))) (fun c ↦ by fun_prop)]
      congr 1
      refine prod_congr rfl fun c _ ↦ ?_
      rw [lintegral_sub_left_eq_self (μ := volume) (fun y ↦ ENNReal.ofReal
        (√b * Real.exp (-(pullCount' x.1 x.2 c / √b * |y|))))]
      exact TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs (div_pos (hN c) hs) _
  _ ≤ B * ∏ _ : α, ENNReal.ofReal (2 / ρ) := by
      refine mul_le_mul_right (Finset.prod_le_prod fun c _ ↦ ENNReal.ofReal_le_ofReal ?_) _
      rw [div_div_eq_mul_div, mul_assoc, Real.mul_self_sqrt hb.le, div_le_div_iff₀ (hN c) hρ]
      linarith [h c]
  _ = B * ENNReal.ofReal (2 / ρ) ^ Fintype.card α := by rw [prod_const, card_univ]

/-- **The integral of the variational lower bound averaged over the means.** Let `π` be a measure on
the vectors of means of `K` arms, of mass at most `1` and with density at most `B` with respect to
the volume, and let `ρ, b > 0`. Let `P` be a measure of mass at most `1` on the pairs of a history
and an output, for example their law for an identification algorithm in some environment, and let
`E` be a measurable event with `P(E) ≤ exp (-b)`. Then
`∫⁻ ∫⁻ exp (b 𝟙_E + estimationTest ρ b μ) dP dπ(μ) ≤ 2 (1 + B (2 / ρ) ^ K)`. -/
theorem lintegral_lintegral_exp_indicator_add_estimationTest_le [MeasurableSingletonClass α]
    (hρ : 0 < ρ) (hb : 0 < b) (hπ : π Set.univ ≤ 1) (hπB : π ≤ B • volume)
    {P : Measure ((Σ n : ℕ, Hist 𝓞 α ℝ n) × 𝓓)} (hP : P Set.univ ≤ 1)
    {E : Set ((Σ n : ℕ, Hist 𝓞 α ℝ n) × 𝓓)} (hE : MeasurableSet E)
    (hPE : P E ≤ ENNReal.ofReal (Real.exp (-b))) :
    ∫⁻ μ, ∫⁻ p, ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ b) p + estimationTest ρ b μ p.1))
        ∂P ∂π ≤ 2 * (1 + B * ENNReal.ofReal (2 / ρ) ^ Fintype.card α) := by
  have : IsFiniteMeasure π := ⟨hπ.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure P := ⟨hP.trans_lt ENNReal.one_lt_top⟩
  have hEm : Measurable (E.indicator fun _ ↦ b) := measurable_const.indicator hE
  have hE2 : ∫⁻ p, ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ b) p)) ∂P ≤ 2 := by
    calc ∫⁻ p, ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ b) p)) ∂P
    _ = ENNReal.ofReal (Real.exp b) * P E + P Eᶜ := by
        simp [lintegral_comp_indicator_const (fun y ↦ ENNReal.ofReal (Real.exp y)) b hE]
    _ ≤ ENNReal.ofReal (Real.exp b) * ENNReal.ofReal (Real.exp (-b)) + 1 := by
        gcongr
        exact (measure_mono (Set.subset_univ _)).trans hP
    _ = 2 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos b).le, ← Real.exp_add]
        simp [one_add_one_eq_two]
  rw [lintegral_lintegral_swap (f := fun μ (p : (Σ n : ℕ, Hist 𝓞 α ℝ n) × 𝓓) ↦
    ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ b) p + estimationTest ρ b μ p.1)))
    (measurable_indicator_add_estimationTest hE).exp.ennreal_ofReal.aemeasurable]
  calc ∫⁻ p, ∫⁻ μ, ENNReal.ofReal
        (Real.exp (E.indicator (fun _ ↦ b) p + estimationTest ρ b μ p.1)) ∂π ∂P
  _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ b) p)) *
        (1 + B * ENNReal.ofReal (2 / ρ) ^ Fintype.card α) ∂P := by
      refine lintegral_mono fun p ↦ ?_
      simp_rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact lintegral_exp_estimationTest_le hρ hb hπ hπB p.1
  _ ≤ 2 * (1 + B * ENNReal.ofReal (2 / ρ) ^ Fintype.card α) := by
      rw [lintegral_mul_const _ hEm.exp.ennreal_ofReal]
      gcongr

/-! ### The expectation of the test -/

omit m𝓞 mα in
/-- For `K` arms, the estimation test is at least
`(K / 2) log b - ∑ c, |S_c - N_c μ_c| / √b`, minus `(K / 2) log b` if some arm was pulled less than
`ρ b` times. -/
private lemma sub_indicator_sub_sum_le_estimationTest (x : Σ n : ℕ, Hist 𝓞 α ℝ n) :
    Fintype.card α * (Real.log b / 2) - {x : Σ n : ℕ, Hist 𝓞 α ℝ n |
        ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}ᶜ.indicator
          (fun _ ↦ Fintype.card α * (Real.log b / 2)) x -
      ∑ c, |sumRewards' x.1 x.2 c - pullCount' x.1 x.2 c * μ c| / √b ≤ estimationTest ρ b μ x := by
  by_cases h : ∀ c, ρ * b ≤ pullCount' x.1 x.2 c
  · rw [estimationTest_of_forall_le h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), sub_zero]
  · rw [estimationTest_of_not_forall_le h, Set.indicator_of_mem h, sub_self, zero_sub]
    exact neg_nonpos.2 (sum_nonneg fun c _ ↦ by positivity)

omit [Fintype α] in
/-- The noise term `|S_c - N_c μ_c| / √b` of the arm `c` on a random history is integrable if it has
a finite mean. -/
private lemma integrable_abs_sumRewards'_sub_div_sqrt [MeasurableSingletonClass α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : Ω → Σ n : ℕ, Hist 𝓞 α ℝ n} (hH : Measurable H)
    {c : α} (hS : ∫⁻ ω, ENNReal.ofReal
      (|sumRewards' (H ω).1 (H ω).2 c - pullCount' (H ω).1 (H ω).2 c * μ c| / √b) ∂P ≠ ∞) :
    Integrable (fun ω ↦
      |sumRewards' (H ω).1 (H ω).2 c - pullCount' (H ω).1 (H ω).2 c * μ c| / √b) P :=
  (lintegral_ofReal_ne_top_iff_integrable
    (measurable_abs_sumRewards'_sub_div_sqrt measurable_const hH c).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by positivity)).1 hS

/-- The estimation test of `μ` on a random history with numbers of pulls `N_c` and sums of rewards
`S_c` is integrable if `|S_c - N_c μ_c| / √b` has a finite mean for every arm `c`. -/
lemma integrable_estimationTest [MeasurableSingletonClass α] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → Σ n : ℕ, Hist 𝓞 α ℝ n} (hH : Measurable H)
    (hS : ∀ c, ∫⁻ ω, ENNReal.ofReal
      (|sumRewards' (H ω).1 (H ω).2 c - pullCount' (H ω).1 (H ω).2 c * μ c| / √b) ∂P ≠ ∞) :
    Integrable (fun ω ↦ estimationTest ρ b μ (H ω)) P :=
  -- by definition, the test is an indicator function composed with `H`
  (((integrable_const _).sub (integrable_finsetSum _ fun c _ ↦
    integrable_abs_sumRewards'_sub_div_sqrt hH (hS c))).indicator
      (hH (measurableSet_forall_le_pullCount' (ρ * b))) :)

/-- **The expectation of the estimation test.** Let `H` be a random history with `K` arms on a
probability space, with numbers of pulls `N_c` and sums of rewards `S_c`, and let `b ≥ 1`. Suppose
that some arm was pulled less than `ρ b` times with probability at most `(K + 1) exp (-b / 4)`, and
that `E[|S_c - N_c μ_c| / √b] ≤ 1 + R c` with `R c < ∞` for every arm `c`. Then the estimation test
of `μ` on `H` has expectation at least `(K / 2) log b - K (K + 2) - ∑ c, R c`. -/
theorem le_integral_estimationTest [MeasurableSingletonClass α] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Σ n : ℕ, Hist 𝓞 α ℝ n} (hH : Measurable H) (hb : 1 ≤ b)
    (hN : P.real (H ⁻¹' {x | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}ᶜ) ≤
      (Fintype.card α + 1) * Real.exp (-b / 4)) {R : α → ℝ≥0∞} (hR : ∀ c, R c ≠ ∞)
    (hS : ∀ c, ∫⁻ ω, ENNReal.ofReal
      (|sumRewards' (H ω).1 (H ω).2 c - pullCount' (H ω).1 (H ω).2 c * μ c| / √b) ∂P ≤ 1 + R c) :
    Fintype.card α * (Real.log b / 2) - Fintype.card α * (Fintype.card α + 2) -
      ∑ c, (R c).toReal ≤ ∫ ω, estimationTest ρ b μ (H ω) ∂P := by
  set K := (Fintype.card α : ℝ)
  set L := K * (Real.log b / 2) with hL
  set C := H ⁻¹' {x : Σ n : ℕ, Hist 𝓞 α ℝ n | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}ᶜ
  set Y : α → Ω → ℝ :=
    fun c ω ↦ |sumRewards' (H ω).1 (H ω).2 c - pullCount' (H ω).1 (H ω).2 c * μ c| / √b
  have hC : MeasurableSet C := hH (measurableSet_forall_le_pullCount' _).compl
  -- Step 1: the noise terms are integrable, with integrals at most `1 + R c`
  have hRtop (c : α) : 1 + R c ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hR c⟩
  have hYi (c : α) : Integrable (Y c) P :=
    integrable_abs_sumRewards'_sub_div_sqrt hH (ne_top_of_le_ne_top (hRtop c) (hS c))
  have hYle (c : α) : ∫ ω, Y c ω ∂P ≤ 1 + (R c).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ by positivity)
        (hYi c).aestronglyMeasurable,
      ← ENNReal.toReal_one, ← ENNReal.toReal_add ENNReal.one_ne_top (hR c)]
    exact ENNReal.toReal_mono (hRtop c) (hS c)
  -- Step 2: the test is at least `L - L 𝟙_C - ∑ c, Y c`
  have hLC : Integrable (fun ω ↦ L - C.indicator (fun _ ↦ L) ω) P :=
    (integrable_const L).sub ((integrable_const L).indicator hC)
  have hsum : Integrable (fun ω ↦ ∑ c, Y c ω) P := integrable_finsetSum _ fun c _ ↦ hYi c
  have hlow (ω : Ω) : L - C.indicator (fun _ ↦ L) ω - ∑ c, Y c ω ≤ estimationTest ρ b μ (H ω) :=
    sub_indicator_sub_sum_le_estimationTest (H ω)
  refine le_trans ?_ (integral_mono (hLC.sub hsum) (integrable_estimationTest hH fun c ↦
    ne_top_of_le_ne_top (hRtop c) (hS c)) hlow)
  -- Step 3: the integral of the lower bound
  have h1 : P.real C * L ≤ K * (K + 1) := by
    have hbe := Real.log_mul_exp_neg_mul_le (zero_le_one.trans hb) (by norm_num : (0 : ℝ) < 1 / 4)
    rw [show -(1 / 4 * b) = -b / 4 by ring] at hbe
    calc P.real C * L
    _ ≤ (K + 1) * Real.exp (-b / 4) * L := by
        have := Real.log_nonneg hb
        gcongr
    _ = K * (K + 1) * (Real.log b * Real.exp (-b / 4) / 2) := by rw [hL]; ring
    _ ≤ K * (K + 1) :=
        mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_neg_one_lt_half])
  have h2 : ∑ c, ∫ ω, Y c ω ∂P ≤ K + ∑ c, (R c).toReal := by
    refine (sum_le_sum fun c _ ↦ hYle c).trans_eq ?_
    simp [sum_add_distrib, K]
  calc K * (Real.log b / 2) - K * (K + 2) - ∑ c, (R c).toReal
  _ ≤ L - P.real C * L - ∑ c, ∫ ω, Y c ω ∂P := by linarith
  _ = ∫ ω, L - C.indicator (fun _ ↦ L) ω - ∑ c, Y c ω ∂P := by
      rw [integral_sub hLC hsum, integral_finsetSum _ fun c _ ↦ hYi c,
        integral_sub (integrable_const L) ((integrable_const L).indicator hC),
        integral_indicator_const _ hC]
      simp

omit m𝓞 mα in
/-- Let `H` be a random history with `K` arms on a probability space, with numbers of pulls `N_c`.
Let `b ≥ 0`, and let `E` be a measurable event with `P(E) ≥ 1 - exp (-b)` and
`P(E, N_c < ρ b) ≤ exp (-b / 4)` for every arm `c`. Then some arm was pulled less than `ρ b` times
with probability at most `(K + 1) exp (-b / 4)`. -/
private lemma measureReal_preimage_compl_forall_le_pullCount'_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Σ n : ℕ, Hist 𝓞 α ℝ n} (hb : 0 ≤ b)
    {E : Set Ω} (hE : MeasurableSet E) (hPE : 1 - Real.exp (-b) ≤ P.real E)
    (hN : ∀ c, P.real {ω ∈ E | (pullCount' (H ω).1 (H ω).2 c : ℝ) < ρ * b} ≤ Real.exp (-b / 4)) :
    P.real (H ⁻¹' {x | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}ᶜ) ≤
      (Fintype.card α + 1) * Real.exp (-b / 4) := by
  have hsub : H ⁻¹' {x : Σ n : ℕ, Hist 𝓞 α ℝ n | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}ᶜ ⊆
      Eᶜ ∪ ⋃ c, {ω ∈ E | (pullCount' (H ω).1 (H ω).2 c : ℝ) < ρ * b} := by
    intro ω hω
    obtain ⟨c, hc⟩ := not_forall.1 hω
    by_cases hωE : ω ∈ E
    · exact .inr (Set.mem_iUnion.2 ⟨c, hωE, not_le.1 hc⟩)
    · exact .inl hωE
  have hEc : P.real Eᶜ ≤ Real.exp (-b / 4) := by
    have : Real.exp (-b) ≤ Real.exp (-b / 4) := Real.exp_le_exp.2 (by linarith)
    rw [probReal_compl_eq_one_sub hE]
    linarith
  calc P.real (H ⁻¹' {x | ∀ c, ρ * b ≤ pullCount' x.1 x.2 c}ᶜ)
  _ ≤ P.real Eᶜ + ∑ c, P.real {ω ∈ E | (pullCount' (H ω).1 (H ω).2 c : ℝ) < ρ * b} :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add_right (measureReal_iUnion_fintype_le _) _))
  _ ≤ Real.exp (-b / 4) + ∑ _ : α, Real.exp (-b / 4) :=
      add_le_add hEc (sum_le_sum fun c _ ↦ hN c)
  _ = (Fintype.card α + 1) * Real.exp (-b / 4) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      ring

end EstimationTest

/-! ### The lower bound -/

section LowerBound

variable {α 𝓓 : Type*} {mα : MeasurableSpace α} {m𝓓 : MeasurableSpace 𝓓} [Fintype α]
  [DecidableEq α] [MeasurableSingletonClass α] {ρ b : ℝ} {μ : α → ℝ} {v : α → ℝ≥0}
  {κ : Kernel α ℝ} [IsMarkovKernel κ] {A : IdentAlg Unit α ℝ 𝓓}
  {E : Set ((Σ n : ℕ, Hist Unit α ℝ n) × 𝓓)}

/-- **Variational lower bound with an estimation test** [EVR26, Note 67, proof of Theorem 8]. Let
`A` be an identification algorithm that stops almost surely, at a time `τ`, on a bandit `κ` with
`K` arms, the arm `c` being `v c`-sub-Gaussian around `μ c`. Let `b ≥ 1`, and let `E` be a
measurable event of the stopped history and the output with `P_κ(E) ≥ 1 - exp (-b)` and
`P_κ(E, N_c(τ) < ρ b) ≤ exp (-b / 4)` for every arm `c`, where `N_c(τ)` is the number of pulls of
`c`. Then, for every bandit `κ'` and every real `m`,
`b + (K / 2) log b - K (K + 2) - m` is at most
`∑ c, E_κ[N_c(τ)] (KL(κ c ‖ κ' c) + v c / (2 b))` plus `exp (-m)` times the expectation on `κ'` of
`exp (b 𝟙_E + G)`, with `G` the estimation test of `μ` on the stopped history.

For a law of `μ` with bounded density, the average of the last expectation is bounded by
`lintegral_lintegral_exp_indicator_add_estimationTest_le` when `P_κ'(E) ≤ exp (-b)`. -/
theorem ofReal_le_sum_mul_add_lintegral_exp_estimationTest
    (hκ : ∀ c, HasSubgaussianMGF (fun y ↦ y - μ c) (v c) (κ c))
    (hA : StopsAS A (Environment.bandit κ)) (hb : 1 ≤ b) (hE : MeasurableSet E)
    (hPE : 1 - Real.exp (-b) ≤ (histOutputMeasure A (Environment.bandit κ)).real E)
    (hN : ∀ c, (histOutputMeasure A (Environment.bandit κ)).real
      {p ∈ E | (pullCount' p.1.1 p.1.2 c : ℝ) < ρ * b} ≤ Real.exp (-b / 4))
    (κ' : Kernel α ℝ) [IsMarkovKernel κ'] (m : ℝ) :
    ENNReal.ofReal (b + Fintype.card α * (Real.log b / 2) -
        Fintype.card α * (Fintype.card α + 2) - m) ≤
      ∑ c, (∫⁻ ω, (pullCount IT.action c
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
          ∂(trajMeasure A.alg (Environment.bandit κ))) *
            (klDiv (κ c) (κ' c) + ENNReal.ofReal (v c / (2 * b))) +
      ENNReal.ofReal (Real.exp (-m)) *
        ∫⁻ p, ENNReal.ofReal (Real.exp (E.indicator (fun _ ↦ b) p + estimationTest ρ b μ p.1))
          ∂histOutputMeasure A (Environment.bandit κ') := by
  set P := histOutputMeasure A (Environment.bandit κ)
  set P' := histOutputMeasure A (Environment.bandit κ')
  set N : α → ℝ≥0∞ := fun c ↦ ∫⁻ ω, (pullCount IT.action c
    (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
      ∂(trajMeasure A.alg (Environment.bandit κ))
  set R : α → ℝ≥0∞ := fun c ↦ N c * ENNReal.ofReal (v c / (2 * b))
  have hsplit : ∑ c, N c * (klDiv (κ c) (κ' c) + ENNReal.ofReal (v c / (2 * b))) =
      ∑ c, N c * klDiv (κ c) (κ' c) + ∑ c, R c := by
    simp only [R, mul_add, sum_add_distrib]
  rw [hsplit]
  by_cases hR : ∑ c, R c = ∞
  · simp [hR]
  have hR' (c : α) : R c ≠ ∞ := ENNReal.sum_ne_top.1 hR c (mem_univ c)
  -- Step 1: the expectation of the estimation test on `κ`
  have hS (c : α) : ∫⁻ p, ENNReal.ofReal
      (|sumRewards' p.1.1 p.1.2 c - pullCount' p.1.1 p.1.2 c * μ c| / √b) ∂P ≤ 1 + R c := by
    have h := setLIntegral_stoppedHistMeasure_abs_sumRewards'_sub_div_le (alg := A.alg) (hκ c)
      A.measurableSet_stopSet (Real.sqrt_pos.2 (zero_lt_one.trans_le hb))
    rw [Measure.restrict_eq_self_of_ae_mem (stopsAS_iff.1 hA), Real.sq_sqrt (zero_le_one.trans hb),
      ← hA.lintegral_pullCount_eq_lintegral_pullCount', mul_comm (ENNReal.ofReal _)] at h
    rwa [← fst_histOutputMeasure, Measure.fst, lintegral_map (by fun_prop) measurable_fst] at h
  have hGi : Integrable (fun p ↦ estimationTest ρ b μ p.1) P :=
    integrable_estimationTest measurable_fst fun c ↦
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hR' c⟩) (hS c)
  have hG := le_integral_estimationTest measurable_fst hb
    (measureReal_preimage_compl_forall_le_pullCount'_le (zero_le_one.trans hb) hE hPE hN) hR' hS
  -- Step 2: the linearized Donsker–Varadhan inequality
  have hEi : Integrable (E.indicator fun _ ↦ b) P := (integrable_const b).indicator hE
  have hbE : b - 1 ≤ P.real E * b := by
    nlinarith [Real.mul_exp_neg_le_exp_neg_one b, Real.exp_neg_one_lt_half]
  have hDV := ofReal_integral_add_sub_le_klDiv_add_mul_lintegral_exp (ν := P') (hEi.add hGi)
    ((measurable_const.indicator hE).add
      (measurable_const.estimationTest measurable_fst)).aemeasurable m
  simp only [Pi.add_apply] at hDV
  rw [integral_add hEi hGi, integral_indicator_const _ hE, probReal_univ, probReal_univ] at hDV
  calc _
  _ ≤ ENNReal.ofReal ((P.real E • b + ∫ p, estimationTest ρ b μ p.1 ∂P + 1 - m * 1) +
        ∑ c, (R c).toReal) := by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [smul_eq_mul]
      linarith
  _ ≤ klDiv P P' + ENNReal.ofReal (Real.exp (-m)) * ∫⁻ p, ENNReal.ofReal
        (Real.exp (E.indicator (fun _ ↦ b) p + estimationTest ρ b μ p.1)) ∂P' + ∑ c, R c := by
      refine ENNReal.ofReal_add_le.trans (add_le_add hDV ?_)
      rw [← ENNReal.toReal_sum fun c _ ↦ hR' c]
      exact ENNReal.ofReal_toReal_le
  _ ≤ _ := by
      rw [add_right_comm]
      gcongr
      exact klDiv_histOutputMeasure_le A κ κ' hA

end LowerBound

end LMLExplore.Identification
