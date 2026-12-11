/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.EValues.Null.Polar
public import LMLExplore.EValues.SubGaussian.Null
public import LMLExplore.EValues.TestSupermartingale.SequentialNull
public import LMLExplore.Probability.Martingale.ExactVille
public import LMLExplore.Probability.Martingale.Freedman
public import LMLExplore.Probability.Martingale.Hoeffding
public import LMLExplore.Probability.Martingale.KLChernoff
public import LMLExplore.Probability.Martingale.MGFBound
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import LMLExplore.MeasureTheory.Constructions.BorelSpace.Order
import LMLExplore.MeasureTheory.Function.SimpleFunc.Dense
import LMLExplore.Analysis.SpecialFunctions.Log.ERealExp
import LMLExplore.Data.EReal.Basic

/-!
# Sub-ψ processes and the line-crossing inequality

Let `ψ : ℝ → ℝ` and a set of parameters `Λ ⊆ ℝ`. A pair of real processes `(S, V)` is
*`l₀`-sub-ψ* on `Λ` [HRMS20, Definition 1] when, for every `t ∈ Λ`, the exponential process
`exp (t S n - ψ t V n)` is dominated at all times by a nonnegative supermartingale `L` with
`L 0 ≤ l₀`. Here `S` is a sum of increments, `V` an *intrinsic time* that measures their
accumulated variance, and `ψ` plays the role of a cumulant generating function. The definition is
stated for a null `𝒩`, under each of its members, with `ℝ≥0∞`-valued supermartingales
(`ProbabilityTheory.IsENNSupermartingale`) and no integrability condition.

The basic instance is a null of conditional bets. For observations `X k`, the exponentials
`x ↦ exp (t x - ψ t)`, `t ∈ Λ` (`ProbabilityTheory.subPsiBets ψ Λ`), are the bets of the laws whose
cumulant generating function is at most `ψ` on `Λ`, and under every member of the null
`condEVarNull (subPsiBets ψ Λ) X ℱ` of laws under which each of them, at the next observation, is
a conditional e-variable given the past, the process `exp (t ∑ k < n, X k - n ψ t)` is a test
supermartingale. So the partial sums, with the intrinsic time `n`, are `1`-sub-ψ for that null.
The parameter may also be chosen from the past: under every member of the null, the bet
`exp (θ x - ψ θ)` at an `ℱ k`-measurable parameter `θ` with values in `Λ` is a conditional
e-variable given `ℱ k` when `θ` has countably many values, or when `ψ` is upper semicontinuous on
`Λ`. For an upper semicontinuous `ψ` and adapted weights `w` with `t w k ∈ Λ`, the process
`exp (t ∑ k < n, w k X k - ∑ k < n, ψ (t w k))` is then a test supermartingale for the null, on any
measurable space. The laws with a conditional bound on the moment generating function
(LMLExplore's `HasCondMGFBound`) are members of the null. So are, for the matching `ψ` [HRMS20,
Fact 1], the laws with conditionally `c`-sub-Gaussian observations (`ψ t = c t ^ 2 / 2`), with
observations in `[a, b]` of conditional mean `m`, centred at `m` (Hoeffding,
`ψ t = (b - a) ^ 2 t ^ 2 / 8`),
and with observations in `[0, 1]` of conditional mean at most `q`, for `t ≥ 0`, or at least `q`, for
`t ≤ 0` (Bernoulli, `ψ t = log (1 - q + q exp t)`). The one-sided conditionally `σ2`-sub-Gaussian
null is the case `ψ t = σ2 t ^ 2 / 2`, `Λ = [0, ∞)`: for measurable observations, it is the
sequential null of the one-sided `σ2`-sub-Gaussian null, the set of probability measures under which
every observation has a conditional distribution given the past in that null almost surely. Under a
fixed finite measure `μ` (the null `{μ}`), Freedman's exponential supermartingale makes the partial
sums of supermartingale differences, square integrable and bounded above by some `b > 0`,
sub-Poisson, `ψ t = (exp (t b) - 1 - t b) / b ^ 2`, with the sum of the conditional second moments
as intrinsic time. For the composite null of the laws whose conditional second moments are below a
predictable bound `v`, the partial sums are sub-Poisson with the intrinsic time `∑ k < n, v k`,
which does not depend on the law.

Ville's inequality applied to the supermartingales `L` gives the bounds of [HRMS20, Theorem 1(a)],
conditionally on `ℱ 0`: for a nonnegative intrinsic time, the probability that `S` ever crosses
the line `a + b V` is at most `l₀ exp (-a t)` for every `t ∈ Λ`, `t ≥ 0`, with `ψ t ≤ b t`, hence at
most `l₀ exp (-a D b)`, with the *decay transform*
`D b = sup {t ∈ Λ | 0 < t, ψ t ≤ b t}` (`ProbabilityTheory.decayTransform`), in `ℝ≥0∞`, `0` for
the empty set. For the sub-Gaussian `ψ`, `D b = 2 b`, which gives the classical bound
`exp (-2 a b)` on the probability that a conditionally sub-Gaussian random walk ever crosses the
line `a + b n`.

## Main definitions

* `ProbabilityTheory.subPsiBets ψ Λ`: the exponentials `x ↦ exp (t x - ψ t)`, `t ∈ Λ`.
* `ProbabilityTheory.IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩`: `(S, V)` is an `l₀`-sub-ψ process on `Λ`
  for the filtration `ℱ` under every member of `𝒩`.
* `ProbabilityTheory.decayTransform ψ Λ b`: the decay transform.

## Main statements

* `ProbabilityTheory.mem_condEVarNull_subPsiBets_iff`: membership in the null of the sub-ψ bets,
  in the set-integral form.
* `ProbabilityTheory.isTestSupermartingale_exp_sum_condEVarNull`: the exponential process
  `exp (t ∑ k < n, X k - n ψ t)` is a test supermartingale for the null of the sub-ψ bets.
* `ProbabilityTheory.mem_condEVarNull_subPsiBets_of_hasCondMGFBound`: a law with conditional
  moment generating functions bounded by `exp ψ` on `Λ` belongs to that null.
* `ProbabilityTheory.mem_condEVarNull_subPsiBets_of_hasCondSubgaussianMGF`,
  `ProbabilityTheory.mem_condEVarNull_subPsiBets_of_mem_Icc`,
  `ProbabilityTheory.mem_condEVarNull_subPsiBets_log_of_condExp_le`,
  `ProbabilityTheory.mem_condEVarNull_subPsiBets_log_of_le_condExp`: the sub-Gaussian, Hoeffding
  and Bernoulli members of the null.
* `ProbabilityTheory.isCondEVar_exp_mul_sub_condEVarNull_of_countable`,
  `ProbabilityTheory.isCondEVar_exp_mul_sub_condEVarNull`: under that null, the bets at a
  predictable parameter with countably many values, or with an upper semicontinuous `ψ`, are
  conditional e-variables.
* `ProbabilityTheory.isTestSupermartingale_exp_mul_sum_sub_sum_condEVarNull`: the exponential
  process `exp (t ∑ k < n, w k X k - ∑ k < n, ψ (t w k))` with predictable weights is a test
  supermartingale for that null.
* `ProbabilityTheory.oneSidedSubgaussianNull_eq_polarNull_inter`: the one-sided `σ2`-sub-Gaussian
  null is the set of probability measures under which every sub-Gaussian bet has mean at most `1`.
* `ProbabilityTheory.sequentialNull_oneSidedSubgaussianNull_eq_condEVarNull`: for measurable
  observations, the sequential null of the one-sided `σ2`-sub-Gaussian null is the null of the
  sub-Gaussian bets.
* `ProbabilityTheory.isSubPsiProcess_sum_condEVarNull`,
  `ProbabilityTheory.isSubPsiProcess_sum_sum_condExp_sq`: the partial sums are sub-ψ for the null
  of the sub-ψ bets, and sub-Poisson with Freedman's intrinsic time.
* `ProbabilityTheory.isCondEVar_exp_mul_sub_mul_of_condExp_sq_le`,
  `ProbabilityTheory.isSubPsiProcess_sum_sum_of_condExp_sq_le`: Freedman's bets with a
  predictable bound on the conditional second moment are conditional e-variables, and the partial
  sums are sub-Poisson with that bound as intrinsic time, for a composite null.
* `ProbabilityTheory.IsSubPsiProcess.isEProcess`: `l₀⁻¹ exp (t S - ψ t V)` is an e-process.
* `ProbabilityTheory.IsSubPsiProcess.measure_inter_exists_le_mul_sub_mul_le`: Ville's inequality
  for the exponential process, conditionally on `ℱ 0`.
* `ProbabilityTheory.IsSubPsiProcess.measure_exists_exists_le_mul_sub_mul_le`: the union bound
  over countably many parameters, `P(∃ n i, r i ≤ t i S n - ψ (t i) V n) ≤ l₀ ∑ i, exp (-r i)`.
* `ProbabilityTheory.IsSubPsiProcess.measure_exists_mem_and_le_le`: a boundary above, at each
  intrinsic time of a set `A`, one of countably many lines is crossed in `A` with probability at
  most `l₀ ∑ i, exp (-r i)`.
* `ProbabilityTheory.IsSubPsiProcess.measure_inter_exists_add_mul_le_le`,
  `ProbabilityTheory.IsSubPsiProcess.measure_exists_add_mul_le_le`: **the line-crossing
  inequality** [HRMS20, Theorem 1(a)], `P(∃ n, a + b V n ≤ S n) ≤ l₀ exp (-a D b)`.
* `ProbabilityTheory.measure_exists_add_mul_le_sum_le_of_mem_condEVarNull_subPsiBets`: the
  line-crossing inequality `exp (-2 a b)` for the null of the bets `exp (t x - t ^ 2 / 2)`, `t ≥ 0`,
  the one-sided conditionally `1`-sub-Gaussian null.

## Implementation notes

[HRMS20] also asks `S 0 = V 0 = 0`, `V ≥ 0`, `l₀ ≥ 1` and the adaptedness of `S` and `V`. The
definition here carries only the domination, and each statement assumes what it uses: the
line-crossing inequalities a nonnegative intrinsic time, their form with the decay transform
`1 ≤ l₀ < ∞` and, conditionally on `ℱ 0`, a conditioning set of finite measure, and the e-processes
adapted processes and a null of measures of mass at most `1`.

## References

* [HRMS20] S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform Chernoff bounds via
  nonnegative supermartingales*, Probab. Surveys 17 (2020), 257–317, arXiv:1808.03204.
* [Fre75] D. A. Freedman, *On tail probabilities for martingales*, Ann. Probab. 3 (1975), 100–118.
-/

public section

open MeasureTheory Set Finset Real Filter Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {𝒩 𝒩' : Set (Measure Ω)}
  {P : Measure Ω} {S V X : ℕ → Ω → ℝ} {ψ : ℝ → ℝ} {Λ Λ' : Set ℝ} {l₀ l₁ : ℝ≥0∞} {t a b : ℝ}
  {s : Set Ω}

/-! ### The sub-ψ bets -/

/-- The **sub-ψ bets** on the line, for a function `ψ` and a set `Λ` of parameters: the
exponentials `x ↦ exp (t x - ψ t)` for `t ∈ Λ`. A law has all of them as e-variables exactly when
its moment generating function is at most `exp ψ` on `Λ`. -/
noncomputable def subPsiBets (ψ : ℝ → ℝ) (Λ : Set ℝ) : Set (ℝ → ℝ≥0∞) :=
  (fun t x ↦ ENNReal.ofReal (exp (t * x - ψ t))) '' Λ

/-- Membership in the sub-ψ bets. -/
theorem mem_subPsiBets_iff {e : ℝ → ℝ≥0∞} :
    e ∈ subPsiBets ψ Λ ↔ ∃ t ∈ Λ, (fun x ↦ ENNReal.ofReal (exp (t * x - ψ t))) = e :=
  Iff.rfl

/-- The exponential of a parameter of `Λ` is a sub-ψ bet. -/
theorem exp_mem_subPsiBets (ht : t ∈ Λ) :
    (fun x ↦ ENNReal.ofReal (exp (t * x - ψ t))) ∈ subPsiBets ψ Λ :=
  ⟨t, ht, rfl⟩

/-- The sub-ψ bets grow with the set of parameters. -/
@[gcongr]
theorem subPsiBets_mono (h : Λ ⊆ Λ') : subPsiBets ψ Λ ⊆ subPsiBets ψ Λ' :=
  image_mono h

/-- **Membership in the null of the sub-ψ bets.** For measurable observations, a measure belongs to
the null of the sub-ψ bets exactly when it is a probability measure under which, for every round
`k`, every `t ∈ Λ` and every `ℱ k`-measurable set `s`,
`∫⁻ ω in s, exp (t X k ω - ψ t) ∂P ≤ P s`. -/
theorem mem_condEVarNull_subPsiBets_iff (hX : ∀ k, Measurable (X k)) :
    P ∈ condEVarNull (subPsiBets ψ Λ) X ℱ ↔ IsProbabilityMeasure P ∧ ∀ k, ∀ t ∈ Λ, ∀ s,
      MeasurableSet[ℱ k] s → ∫⁻ ω in s, ENNReal.ofReal (exp (t * X k ω - ψ t)) ∂P ≤ P s := by
  rw [mem_condEVarNull_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k t ht ↦ ?_, fun h k e he ↦ ?_⟩
  · exact (h k _ (exp_mem_subPsiBets ht)).setLIntegral_le P (mem_singleton P)
  · obtain ⟨t, ht, rfl⟩ := he
    refine ⟨(((hX k).const_mul t).sub_const _).exp.ennreal_ofReal, ?_⟩
    rintro _ rfl
    exact h k t ht

/-- **The exponential supermartingale of the sub-ψ null** [HRMS20, §2.1]. If each observation
`X k` is `ℱ (k + 1)`-measurable, then for every `t ∈ Λ` the process
`exp (t ∑ k < n, X k - n ψ t)` is a test supermartingale for the null of the laws under which
every sub-ψ bet at the next observation is a conditional e-variable given the past. -/
theorem isTestSupermartingale_exp_sum_condEVarNull (hX : ∀ k, Measurable[ℱ (k + 1)] (X k))
    (ht : t ∈ Λ) :
    IsTestSupermartingale
      (fun n ω ↦ ENNReal.ofReal (exp (t * ∑ k ∈ range n, X k ω - n * ψ t))) ℱ
      (condEVarNull (subPsiBets ψ Λ) X ℱ) := by
  have h := isTestSupermartingale_prod_condEVarNull
    (e := fun _ x ↦ ENNReal.ofReal (exp (t * x - ψ t))) hX (fun _ ↦ exp_mem_subPsiBets ht)
    fun _ ↦ by fun_prop
  convert h using 3 with n ω
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum, sum_sub_distrib,
    mul_sum, sum_const, card_range, nsmul_eq_mul]

/-- **Conditional bounds on the moment generating function give members of the sub-ψ null.** A
probability measure under which every observation `X k` has, given `ℱ k`, a moment generating
function bounded by `exp ψ` on `Λ` belongs to the null of the sub-ψ bets. -/
theorem mem_condEVarNull_subPsiBets_of_hasCondMGFBound [StandardBorelSpace Ω]
    [IsProbabilityMeasure P] (hX : ∀ k, Measurable (X k))
    (hψ : ∀ k, LMLExplore.HasCondMGFBound (ℱ k) (ℱ.le k) (X k) ψ Λ P) :
    P ∈ condEVarNull (subPsiBets ψ Λ) X ℱ := by
  refine mem_condEVarNull_iff.2 ⟨inferInstance, fun k e he ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := he
  exact (hψ k).isCondEVar_exp_mul_sub (hX k) measurable_const (ae_of_all _ fun _ ↦ ht)
    measurable_const

/-! ### Sub-Gaussian, Hoeffding and Bernoulli members of the null -/

/-- **Sub-Gaussian laws are members of the null of the sub-Gaussian bets** [HRMS20, Fact 1].
A probability measure under which every measurable observation `X k` is conditionally
`c`-sub-Gaussian given `ℱ k` belongs to the null of the bets `exp (t x - c t ^ 2 / 2)`, `t ∈ ℝ`. -/
theorem mem_condEVarNull_subPsiBets_of_hasCondSubgaussianMGF [StandardBorelSpace Ω]
    [IsProbabilityMeasure P] {c : ℝ≥0} (hX : ∀ k, Measurable (X k))
    (h : ∀ k, HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (X k) c P) :
    P ∈ condEVarNull (subPsiBets (fun t ↦ c * t ^ 2 / 2) univ) X ℱ :=
  mem_condEVarNull_subPsiBets_of_hasCondMGFBound hX fun k ↦
    LMLExplore.hasCondMGFBound_iff_hasCondSubgaussianMGF.2 (h k)

/-- **Bounded observations are members of the null of the Hoeffding bets** [HRMS20, Fact 1].
A probability measure under which every measurable observation `X k` has values in `[a, b]` and
conditional mean `m` given `ℱ k` belongs to the null of the bets
`exp (t (x - m) - (b - a) ^ 2 t ^ 2 / 8)`, `t ∈ ℝ`, on the observations. This is the conditional
Hoeffding lemma. -/
theorem mem_condEVarNull_subPsiBets_of_mem_Icc [StandardBorelSpace Ω] [IsProbabilityMeasure P]
    {m : ℝ} (hX : ∀ k, Measurable (X k)) (hab : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Icc a b)
    (hm : ∀ k, P[X k | ℱ k] =ᵐ[P] fun _ ↦ m) :
    P ∈ condEVarNull (subPsiBets (fun t ↦ (b - a) ^ 2 * t ^ 2 / 8) univ)
      (fun k ω ↦ X k ω - m) ℱ := by
  refine mem_condEVarNull_subPsiBets_of_hasCondMGFBound (fun k ↦ (hX k).sub_const m) fun k ↦ ?_
  -- the conditional Hoeffding lemma, with the conditional mean replaced by `m`
  have h := LMLExplore.hasCondSubgaussianMGF_of_mem_Icc (ℱ.le k) (hX k).aemeasurable (hab k)
  have h' : HasCondSubgaussianMGF (ℱ k) (ℱ.le k) (fun ω ↦ X k ω - m) ((‖b - a‖₊ / 2) ^ 2) P := by
    refine Kernel.HasSubgaussianMGF.congr h ?_
    rw [condExpKernel_comp_trim]
    filter_upwards [hm k] with ω hω
    simp [hω]
  refine (LMLExplore.hasCondMGFBound_iff_hasCondSubgaussianMGF.2 h').mono subset_rfl
    fun t _ ↦ le_of_eq ?_
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
    div_pow, sq_abs]
  ring

/-- **Observations in `[0, 1]` with conditional mean at most `q` are members of the null of the
Bernoulli bets** [HRMS20, Fact 1]. A probability measure under which every measurable
observation `X k` has values in `[0, 1]` and conditional mean at most `q` given `ℱ k` belongs to
the null of the bets `exp (t x - log (1 - q + q exp t))`, `t ≥ 0`, on the observations. -/
theorem mem_condEVarNull_subPsiBets_log_of_condExp_le [StandardBorelSpace Ω]
    [IsProbabilityMeasure P] {q : I} (hX : ∀ k, Measurable (X k))
    (h01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc 0 1) (hq : ∀ k, P[X k | ℱ k] ≤ᵐ[P] fun _ ↦ (q : ℝ)) :
    P ∈ condEVarNull (subPsiBets (fun t ↦ log (1 - q + q * exp t)) (Ici 0)) X ℱ :=
  mem_condEVarNull_subPsiBets_of_hasCondMGFBound hX fun k ↦
    (LMLExplore.hasCondMGFBound_Ici_cgf_bernoulliMeasure (hm := ℱ.le k) (hX k) (h01 k)
      (hq k)).mono subset_rfl fun t _ ↦ (TauCeti.Probability.cgf_id_bernoulliMeasure q t).le

/-- **Observations in `[0, 1]` with conditional mean at least `q` are members of the null of the
Bernoulli bets** [HRMS20, Fact 1]. A probability measure under which every measurable
observation `X k` has values in `[0, 1]` and conditional mean at least `q` given `ℱ k` belongs to
the null of the bets `exp (t x - log (1 - q + q exp t))`, `t ≤ 0`, on the observations. -/
theorem mem_condEVarNull_subPsiBets_log_of_le_condExp [StandardBorelSpace Ω]
    [IsProbabilityMeasure P] {q : I} (hX : ∀ k, Measurable (X k))
    (h01 : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ Set.Icc 0 1) (hq : ∀ k, (fun _ ↦ (q : ℝ)) ≤ᵐ[P] P[X k | ℱ k]) :
    P ∈ condEVarNull (subPsiBets (fun t ↦ log (1 - q + q * exp t)) (Iic 0)) X ℱ :=
  mem_condEVarNull_subPsiBets_of_hasCondMGFBound hX fun k ↦
    (LMLExplore.hasCondMGFBound_Iic_cgf_bernoulliMeasure (hm := ℱ.le k) (hX k) (h01 k)
      (hq k)).mono subset_rfl fun t _ ↦ (TauCeti.Probability.cgf_id_bernoulliMeasure q t).le

/-! ### Bets at a predictable parameter -/

/-- **Bets at a predictable parameter with countably many values.** Under every member of the
null of the sub-ψ bets, for an `ℱ k`-measurable parameter `θ` with countably many values, all in
`Λ`, the bet `exp (θ X k - ψ θ)` at the next observation is a conditional e-variable given
`ℱ k`: on each event `{θ = c}`, which is known given `ℱ k`, it is the bet at the parameter `c`. -/
theorem isCondEVar_exp_mul_sub_condEVarNull_of_countable {k : ℕ} {θ : Ω → ℝ}
    (hX : Measurable (X k)) (hθ : Measurable[ℱ k] θ) (hθΛ : ∀ ω, θ ω ∈ Λ)
    (hθc : (range θ).Countable) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (θ ω * X k ω - ψ (θ ω)))) (ℱ k)
      (condEVarNull (subPsiBets ψ Λ) X ℱ) := by
  have : Countable (range θ) := hθc.to_subtype
  have hψθ : Measurable[ℱ k] fun ω ↦ ψ (θ ω) :=
    (Measurable.of_discrete (f := fun c : range θ ↦ ψ c)).comp
      (hθ.subtype_mk (h := mem_range_self))
  refine ⟨(((hθ.mono (ℱ.le k) le_rfl).mul hX).sub (hψθ.mono (ℱ.le k) le_rfl)).exp.ennreal_ofReal,
    fun P hP s hs ↦ ?_⟩
  -- split `s` along the values of `θ`
  set A : range θ → Set Ω := fun c ↦ s ∩ θ ⁻¹' {(c : ℝ)}
  have hA (c : range θ) : MeasurableSet[ℱ k] (A c) := hs.inter (hθ (measurableSet_singleton _))
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun c d hcd ↦
    Set.disjoint_left.2 fun ω h₁ h₂ ↦ hcd (Subtype.ext (h₁.2.symm.trans h₂.2))
  have hsA : s = ⋃ c, A c := by
    ext ω
    exact ⟨fun h ↦ mem_iUnion.2 ⟨⟨θ ω, mem_range_self ω⟩, h, rfl⟩,
      fun h ↦ (mem_iUnion.1 h).choose_spec.1⟩
  rw [hsA, lintegral_iUnion (fun c ↦ ℱ.le k _ (hA c)) hdisj,
    measure_iUnion hdisj fun c ↦ ℱ.le k _ (hA c)]
  refine tsum_le_tsum fun c ↦ ?_
  obtain ⟨ω₀, hω₀⟩ := c.property
  rw [setLIntegral_congr_fun (ℱ.le k _ (hA c)) fun ω hω ↦ by rw [show θ ω = c from hω.2]]
  exact (isCondEVar_comp_condEVarNull (exp_mem_subPsiBets (hω₀ ▸ hθΛ ω₀)) (by fun_prop))
    |>.setLIntegral_le P hP _ (hA c)

/-- **Bets at a predictable parameter.** Let `ψ` be upper semicontinuous on `Λ`. Under every
member of the null of the sub-ψ bets, for an `ℱ k`-measurable parameter `θ` with values in `Λ`,
the bet `exp (θ X k - ψ θ)` at the next observation is a conditional e-variable given `ℱ k`. -/
theorem isCondEVar_exp_mul_sub_condEVarNull {k : ℕ} {θ : Ω → ℝ}
    (hψ : UpperSemicontinuousOn ψ Λ) (hX : Measurable (X k)) (hθ : Measurable[ℱ k] θ)
    (hθΛ : ∀ ω, θ ω ∈ Λ) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (θ ω * X k ω - ψ (θ ω)))) (ℱ k)
      (condEVarNull (subPsiBets ψ Λ) X ℱ) := by
  have hψθ : Measurable[ℱ k] fun ω ↦ ψ (θ ω) := hψ.measurable_comp hθ hθΛ
  -- `θ` is the limit of `ℱ k`-measurable parameters `θn n` with finitely many values in `Λ`; by
  -- the semicontinuity of `ψ`, the bet at `θ` is at most the `liminf` of the bets at `θn n`, which
  -- are conditional e-variables, and Fatou's lemma concludes
  obtain ⟨θn, hθn_meas, hθn_fin, hθn_Λ, hθn_lim⟩ : ∃ θn : ℕ → Ω → ℝ,
      (∀ n, Measurable[ℱ k] (θn n)) ∧ (∀ n, (range (θn n)).Finite) ∧ (∀ n ω, θn n ω ∈ Λ) ∧
      ∀ ω, Tendsto (fun n ↦ θn n ω) atTop (𝓝 (θ ω)) :=
    hθ.exists_seq_finite_range_tendsto hθΛ
  have hθn (n : ℕ) := isCondEVar_exp_mul_sub_condEVarNull_of_countable (ψ := ψ) (ℱ := ℱ) hX
    (hθn_meas n) (hθn_Λ n) (hθn_fin n).countable
  refine ⟨(((hθ.mono (ℱ.le k) le_rfl).mul hX).sub (hψθ.mono (ℱ.le k) le_rfl)).exp.ennreal_ofReal,
    fun P hP s hs ↦ ?_⟩
  -- the bet at `θ` is below the `liminf` of the bets at the approximations
  have hle (ω : Ω) : ENNReal.ofReal (exp (θ ω * X k ω - ψ (θ ω))) ≤
      liminf (fun n ↦ ENNReal.ofReal (exp (θn n ω * X k ω - ψ (θn n ω)))) atTop := by
    have h₁ : LowerSemicontinuousWithinAt (fun u ↦ u * X k ω) Λ (θ ω) :=
      (continuous_id.mul continuous_const).continuousAt.continuousWithinAt
        |>.lowerSemicontinuousWithinAt
    have h₂ : LowerSemicontinuousWithinAt (fun u ↦ -ψ u) Λ (θ ω) :=
      continuous_neg.continuousAt.comp_upperSemicontinuousWithinAt_antitone (hψ _ (hθΛ ω))
        fun _ _ h ↦ neg_le_neg h
    have h := h₁.add h₂
    simp_rw [← sub_eq_add_neg] at h
    have hlsc : LowerSemicontinuousWithinAt (fun u ↦ ENNReal.ofReal (exp (u * X k ω - ψ u))) Λ
        (θ ω) :=
      (ENNReal.continuous_ofReal.comp continuous_exp).continuousAt.comp_lowerSemicontinuousWithinAt
        h fun _ _ h ↦ ENNReal.ofReal_le_ofReal (exp_le_exp.2 h)
    have htend : Tendsto (fun n ↦ θn n ω) atTop (𝓝[Λ] (θ ω)) :=
      tendsto_nhdsWithin_iff.2 ⟨hθn_lim ω, Eventually.of_forall fun n ↦ hθn_Λ n ω⟩
    exact le_of_forall_lt_imp_le_of_dense fun y hy ↦
      le_liminf_of_le (h := (htend.eventually (hlsc y hy)).mono fun _ hn ↦ hn.le)
  calc ∫⁻ ω in s, ENNReal.ofReal (exp (θ ω * X k ω - ψ (θ ω))) ∂P
      ≤ ∫⁻ ω in s, liminf (fun n ↦ ENNReal.ofReal (exp (θn n ω * X k ω - ψ (θn n ω)))) atTop ∂P :=
        lintegral_mono hle
    _ ≤ liminf (fun n ↦ ∫⁻ ω in s, ENNReal.ofReal (exp (θn n ω * X k ω - ψ (θn n ω))) ∂P) atTop :=
        lintegral_liminf_le fun n ↦ (hθn n).measurable
    _ ≤ P s := liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
        (hθn n).setLIntegral_le P hP s hs)

/-- **The exponential supermartingale of the sub-ψ null with predictable weights**
[HRMS20, §2.1]. Let `ψ` be upper semicontinuous on `Λ`, each observation `X k`
`ℱ (k + 1)`-measurable and the weights `w` adapted, with `t * w k ∈ Λ`. The process
`exp (t ∑ k < n, w k X k - ∑ k < n, ψ (t w k))` is a test supermartingale for the null of the laws
under which every sub-ψ bet at the next observation is a conditional e-variable given the past. -/
theorem isTestSupermartingale_exp_mul_sum_sub_sum_condEVarNull (hψ : UpperSemicontinuousOn ψ Λ)
    (hX : ∀ k, Measurable[ℱ (k + 1)] (X k)) {w : ℕ → Ω → ℝ} (hw : Adapted ℱ w)
    (htw : ∀ k ω, t * w k ω ∈ Λ) :
    IsTestSupermartingale (fun n ω ↦ ENNReal.ofReal (exp (t * ∑ k ∈ range n, w k ω * X k ω
      - ∑ k ∈ range n, ψ (t * w k ω)))) ℱ (condEVarNull (subPsiBets ψ Λ) X ℱ) := by
  refine ⟨LMLExplore.isENNSupermartingale_exp_mul_sum_sub_sum hX hw (fun k ↦ ?_) fun k ↦ ?_,
    fun P hP ↦ ?_⟩
  · exact hψ.measurable_comp ((hw k).const_mul t) (htw k)
  · exact isCondEVar_exp_mul_sub_condEVarNull hψ ((hX k).mono (ℱ.le _) le_rfl)
      ((hw k).const_mul t) (htw k)
  · have := isProbabilityMeasure_of_mem_condEVarNull hP
    simp

/-- **The one-sided sub-Gaussian null is a sub-ψ null**: it is the set of probability measures
under which every sub-Gaussian bet `x ↦ exp (t x - σ2 t ^ 2 / 2)`, `t ≥ 0`, has mean at most `1`. -/
theorem oneSidedSubgaussianNull_eq_polarNull_inter (σ2 : ℝ≥0) :
    oneSidedSubgaussianNull σ2 =
      polarNull (subPsiBets (fun t ↦ σ2 * t ^ 2 / 2) (Ici 0)) ∩ {μ | IsProbabilityMeasure μ} := by
  ext μ
  rw [mem_oneSidedSubgaussianNull_iff, mem_inter_iff, mem_polarNull_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun e he ↦ ?_, h.1⟩, fun h ↦ ⟨h.2, fun l hl ↦ h.1 _ (exp_mem_subPsiBets hl)⟩⟩
  obtain ⟨l, hl, rfl⟩ := he
  exact h.2 l hl

/-- **The sequential null of the one-sided sub-Gaussian null is a null of conditional bets.** For
measurable real observations, the probability measures under which, at every round, the observation
has a conditional distribution given the past that lies in the one-sided `σ2`-sub-Gaussian null
almost surely are exactly the members of the null of the sub-Gaussian bets
`x ↦ exp (t x - σ2 t ^ 2 / 2)`, `t ≥ 0`. -/
theorem sequentialNull_oneSidedSubgaussianNull_eq_condEVarNull (σ2 : ℝ≥0)
    (hX : ∀ k, Measurable (X k)) :
    sequentialNull (fun _ _ ↦ oneSidedSubgaussianNull σ2) X ℱ =
      condEVarNull (subPsiBets (fun t ↦ σ2 * t ^ 2 / 2) (Ici 0)) X ℱ := by
  have hg (t : ℝ) : Measurable fun x : ℝ ↦ ENNReal.ofReal (exp (t * x - σ2 * t ^ 2 / 2)) := by
    fun_prop
  refine Subset.antisymm (sequentialNull_subset_condEVarNull hX fun e he _ _ ↦ ?_) fun P hP ↦ ?_
  · -- every sub-Gaussian bet is an e-variable for the one-sided sub-Gaussian null
    obtain ⟨t, ht, rfl⟩ := he
    exact (isEVar_polarNull (hg t) (exp_mem_subPsiBets ht)).anti_set
      ((oneSidedSubgaussianNull_eq_polarNull_inter σ2).trans_subset inter_subset_left)
  have := isProbabilityMeasure_of_mem_condEVarNull hP
  refine mem_sequentialNull_iff.2 ⟨this, fun k ↦ ?_⟩
  -- a conditional distribution of `X k` given `ℱ k`; the bound holds almost surely at each
  -- nonnegative rational, and at every `t ≥ 0` by Fatou's lemma
  obtain ⟨κ, _, hκ⟩ := exists_isMarkovKernel_hasCondDistrib_id P (ℱ.le k) (hX k).aemeasurable
  refine ⟨κ, hκ, ?_⟩
  have hm := ℱ.le k
  have hae (t : ℝ) (ht : 0 ≤ t) :
      ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (exp (t * x - σ2 * t ^ 2 / 2)) ∂(κ ω) ≤ 1 := by
    refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (μ := P.trim hm) (hg t).lintegral_kernel fun s hs _ ↦ ?_)
    rw [setLIntegral_trim hm (hg t).lintegral_kernel hs, setLIntegral_const, one_mul,
      trim_measurableSet_eq hm hs]
    rw [← hκ.hasCondLaw.setLIntegral_comp hm
      (g := fun _ x ↦ ENNReal.ofReal (exp (t * x - σ2 * t ^ 2 / 2)))
      ((hg t).comp measurable_snd) hs]
    exact ((mem_condEVarNull_subPsiBets_iff hX).1 hP).2 k t ht s hs
  have hq : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ (q : ℝ) →
      ∫⁻ x, ENNReal.ofReal (exp (q * x - σ2 * q ^ 2 / 2)) ∂(κ ω) ≤ 1 :=
    ae_all_iff.2 fun q ↦ by
      by_cases hq : 0 ≤ (q : ℝ)
      · exact (hae q hq).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hq
  filter_upwards [hq] with ω hω using mem_oneSidedSubgaussianNull_of_forall_rat hω

/-! ### Sub-ψ processes -/

/-- `(S, V)` is an **`l₀`-sub-ψ process** on the parameters `Λ`, for the filtration `ℱ`, under
every member of the null `𝒩` [HRMS20, Definition 1]: for every `P ∈ 𝒩` and every `t ∈ Λ`, some
`ℝ≥0∞`-valued supermartingale `L` for `P` has `L 0 ≤ l₀` almost surely and dominates
`exp (t S n - ψ t V n)` almost surely at every time `n`. The supermartingale may depend on the
member of the null. -/
def IsSubPsiProcess (S V : ℕ → Ω → ℝ) (ψ : ℝ → ℝ) (Λ : Set ℝ) (l₀ : ℝ≥0∞)
    (ℱ : Filtration ℕ mΩ) (𝒩 : Set (Measure Ω)) : Prop :=
  ∀ P ∈ 𝒩, ∀ t ∈ Λ, ∃ L : ℕ → Ω → ℝ≥0∞, IsENNSupermartingale L ℱ {P} ∧
    (∀ᵐ ω ∂P, L 0 ω ≤ l₀) ∧ ∀ n, (fun ω ↦ ENNReal.ofReal (exp (t * S n ω - ψ t * V n ω))) ≤ᵐ[P] L n

/-- The defining property of a sub-ψ process. -/
theorem isSubPsiProcess_iff :
    IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩 ↔ ∀ P ∈ 𝒩, ∀ t ∈ Λ, ∃ L : ℕ → Ω → ℝ≥0∞,
      IsENNSupermartingale L ℱ {P} ∧ (∀ᵐ ω ∂P, L 0 ω ≤ l₀) ∧
        ∀ n, (fun ω ↦ ENNReal.ofReal (exp (t * S n ω - ψ t * V n ω))) ≤ᵐ[P] L n :=
  Iff.rfl

/-- A process is sub-ψ under every member of a null exactly when it is sub-ψ under each of them. -/
theorem isSubPsiProcess_iff_forall_singleton :
    IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩 ↔ ∀ P ∈ 𝒩, IsSubPsiProcess S V ψ Λ l₀ ℱ {P} :=
  ⟨fun h P hP _ hQ ↦ (mem_singleton_iff.1 hQ) ▸ h P hP, fun h P hP ↦ h P hP P (mem_singleton P)⟩

namespace IsSubPsiProcess

/-- A sub-ψ process under every member of `𝒩'` is one under every member of a subset of `𝒩'`. -/
theorem anti_set (h𝒩 : 𝒩 ⊆ 𝒩') (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩') :
    IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩 :=
  fun P hP ↦ h P (h𝒩 hP)

/-- A sub-ψ process on `Λ` is sub-ψ on every subset of `Λ`. -/
theorem mono_param (hΛ : Λ' ⊆ Λ) (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩) :
    IsSubPsiProcess S V ψ Λ' l₀ ℱ 𝒩 :=
  fun P hP t ht ↦ h P hP t (hΛ ht)

/-- An `l₀`-sub-ψ process is `l₁`-sub-ψ for every `l₁ ≥ l₀`. -/
theorem mono_initial (hl : l₀ ≤ l₁) (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩) :
    IsSubPsiProcess S V ψ Λ l₁ ℱ 𝒩 := fun P hP t ht ↦ by
  obtain ⟨L, hL, hL0, hdom⟩ := h P hP t ht
  exact ⟨L, hL, hL0.mono fun _ hω ↦ hω.trans hl, hdom⟩

/-- **Sub-ψ processes give e-processes.** For a null of measures of mass at most `1` and adapted
`S` and `V`, the exponential process `l₀⁻¹ exp (t S n - ψ t V n)` of an `l₀`-sub-ψ process is an
e-process for every `t ∈ Λ`. -/
theorem isEProcess (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩)
    (h𝒩 : ∀ P ∈ 𝒩, P univ ≤ 1) (hS : ∀ n, Measurable[ℱ n] (S n))
    (hV : ∀ n, Measurable[ℱ n] (V n)) (ht : t ∈ Λ) :
    IsEProcess (fun n ω ↦ l₀⁻¹ * ENNReal.ofReal (exp (t * S n ω - ψ t * V n ω))) ℱ 𝒩 := by
  refine .of_forall_exists_isTestSupermartingale (fun n ↦ ?_) fun P hP ↦ ?_
  · exact measurable_const.mul (((hS n).const_mul t).sub ((hV n).const_mul _)).exp.ennreal_ofReal
  obtain ⟨L, hL, hL0, hdom⟩ := h P hP t ht
  -- under `P`, the process is dominated by the test supermartingale `l₀⁻¹ L`
  refine ⟨fun n ω ↦ l₀⁻¹ * L n ω, ⟨hL.const_mul l₀⁻¹, fun Q hQ ↦ ?_⟩,
    fun n ↦ (hdom n).mono fun ω hω ↦ mul_le_mul_right hω _⟩
  rw [mem_singleton_iff.1 hQ, lintegral_const_mul _ (hL.measurable 0)]
  calc l₀⁻¹ * ∫⁻ ω, L 0 ω ∂P ≤ l₀⁻¹ * ∫⁻ _, l₀ ∂P := mul_le_mul_right (lintegral_mono_ae hL0) _
    _ ≤ 1 := by
      rw [lintegral_const, ← mul_assoc]
      exact mul_le_one' (ENNReal.inv_mul_le_one l₀) (h𝒩 P hP)

/-- **Ville's inequality for a sub-ψ process** [HRMS20, §2.3], conditionally on `ℱ 0`: for every
`t ∈ Λ`, every real `c` and every `ℱ 0`-measurable set `s`, the probability that `s` holds and
`c ≤ t S n - ψ t V n` at some time `n` is at most `l₀ exp (-c) P s`. -/
theorem measure_inter_exists_le_mul_sub_mul_le (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩)
    (hP : P ∈ 𝒩) (ht : t ∈ Λ) (c : ℝ) (hs : MeasurableSet[ℱ 0] s) :
    P (s ∩ {ω | ∃ n, c ≤ t * S n ω - ψ t * V n ω}) ≤ l₀ * ENNReal.ofReal (exp (-c)) * P s := by
  obtain ⟨L, hL, hL0, hdom⟩ := h P hP t ht
  have hC0 : ENNReal.ofReal (exp c) ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos c)).ne'
  calc P (s ∩ {ω | ∃ n, c ≤ t * S n ω - ψ t * V n ω})
      ≤ P (s ∩ {ω | ∃ n ≥ 0, ENNReal.ofReal (exp c) ≤ L n ω}) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_all_iff.2 hdom] with ω hω hmem
        obtain ⟨hωs, n, hn⟩ := hmem
        exact ⟨hωs, n, Nat.zero_le n, (ENNReal.ofReal_le_ofReal (exp_le_exp.2 hn)).trans (hω n)⟩
    _ ≤ (∫⁻ ω in s, min (L 0 ω) (ENNReal.ofReal (exp c)) ∂P) / ENNReal.ofReal (exp c) :=
        hL.measure_inter_exists_le_le (mem_singleton P) hC0 ENNReal.ofReal_ne_top hs
    _ ≤ (∫⁻ _ in s, l₀ ∂P) / ENNReal.ofReal (exp c) := by
        gcongr ?_ / _
        exact lintegral_mono_ae ((ae_restrict_of_ae hL0).mono fun ω hω ↦ (min_le_left _ _).trans hω)
    _ = l₀ * ENNReal.ofReal (exp (-c)) * P s := by
        rw [setLIntegral_const, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (exp_pos c), ← exp_neg,
          mul_right_comm]

/-- **The union bound over countably many parameters.** For a probability measure `P` of the null,
an `l₀`-sub-ψ process, parameters `t i ∈ Λ` and real levels `r i`, the probability that
`r i ≤ t i S n - ψ (t i) V n` at some time `n` for some `i` is at most `l₀ ∑ i, exp (-r i)`. -/
theorem measure_exists_exists_le_mul_sub_mul_le {ι : Type*} [Countable ι]
    (hS : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩) (hP : P ∈ 𝒩) [IsProbabilityMeasure P] {t r : ι → ℝ}
    (ht : ∀ i, t i ∈ Λ) :
    P {ω | ∃ n i, r i ≤ t i * S n ω - ψ (t i) * V n ω} ≤
      l₀ * ∑' i, ENNReal.ofReal (exp (-r i)) := by
  have hU : {ω | ∃ n i, r i ≤ t i * S n ω - ψ (t i) * V n ω} =
      ⋃ i, {ω | ∃ n, r i ≤ t i * S n ω - ψ (t i) * V n ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    exact exists_comm
  rw [hU, ← ENNReal.tsum_mul_left]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun i ↦ ?_)
  simpa using hS.measure_inter_exists_le_mul_sub_mul_le hP (ht i) (r i) MeasurableSet.univ

/-- **Crossing a boundary above countably many lines.** For a probability measure `P` of the null
and an `l₀`-sub-ψ process, let `u` be a boundary that lies, at every intrinsic time `v` of a set
`A`, above one of the lines `v ↦ (r i + ψ (t i) v) / t i`, with `t i ∈ Λ` positive. Then the
probability that `S n ≥ u (V n)` at some time `n` with `V n ∈ A` is at most
`l₀ ∑ i, exp (-r i)`. -/
theorem measure_exists_mem_and_le_le {ι : Type*} [Countable ι]
    (hS : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩) (hP : P ∈ 𝒩) [IsProbabilityMeasure P] {t r : ι → ℝ}
    (ht : ∀ i, t i ∈ Λ) (ht0 : ∀ i, 0 < t i) {A : Set ℝ} {u : ℝ → ℝ}
    (hu : ∀ v ∈ A, ∃ i, (r i + ψ (t i) * v) / t i ≤ u v) :
    P {ω | ∃ n, V n ω ∈ A ∧ u (V n ω) ≤ S n ω} ≤ l₀ * ∑' i, ENNReal.ofReal (exp (-r i)) := by
  refine (measure_mono fun ω hω ↦ ?_).trans (hS.measure_exists_exists_le_mul_sub_mul_le hP ht)
  obtain ⟨n, hA, hle⟩ := hω
  obtain ⟨i, hi⟩ := hu _ hA
  refine ⟨n, i, ?_⟩
  have := (div_le_iff₀' (ht0 i)).1 (hi.trans hle)
  linarith

/-- **The line-crossing inequality at one parameter** [HRMS20, proof of Theorem 1(a)],
conditionally on `ℱ 0`. For a nonnegative intrinsic time `V` and a parameter `t ≥ 0` of `Λ` with
`ψ t ≤ b t`, the probability that `s` holds and `S` crosses the line `a + b V` at some time is at
most `l₀ exp (-a t) P s`. -/
theorem measure_inter_exists_add_mul_le_le_of_mem (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩)
    (hP : P ∈ 𝒩) (hV : ∀ n, 0 ≤ᵐ[P] V n) (ht : t ∈ Λ) (ht0 : 0 ≤ t) (hψ : ψ t ≤ b * t) (a : ℝ)
    (hs : MeasurableSet[ℱ 0] s) :
    P (s ∩ {ω | ∃ n, a + b * V n ω ≤ S n ω}) ≤ l₀ * ENNReal.ofReal (exp (-(a * t))) * P s := by
  refine (measure_mono_ae ?_).trans (h.measure_inter_exists_le_mul_sub_mul_le hP ht (a * t) hs)
  filter_upwards [ae_all_iff.2 hV] with ω hω hmem
  obtain ⟨hωs, n, hn⟩ := hmem
  refine ⟨hωs, n, ?_⟩
  -- `t S n ≥ t (a + b V n) = a t + (b t) V n ≥ a t + ψ t V n`
  have h₁ := mul_le_mul_of_nonneg_left hn ht0
  have h₂ := mul_le_mul_of_nonneg_right hψ (hω n)
  nlinarith

end IsSubPsiProcess

/-! ### The decay transform and the line-crossing inequality -/

/-- The **decay transform** of `ψ` on `Λ` [HRMS20, §2.2]: `D b = sup {t ∈ Λ | 0 < t, ψ t ≤ b t}`,
valued in `ℝ≥0∞`, with `D b = 0` when no such `t` exists. It gives the exponential decay rate, in
the intercept `a`, of the line-crossing bound `l₀ exp (-a D b)` on the probability that a sub-ψ
process crosses the line `a + b V`. -/
noncomputable def decayTransform (ψ : ℝ → ℝ) (Λ : Set ℝ) (b : ℝ) : ℝ≥0∞ :=
  sSup (ENNReal.ofReal '' {t | t ∈ Λ ∧ 0 < t ∧ ψ t ≤ b * t})

theorem decayTransform_def (ψ : ℝ → ℝ) (Λ : Set ℝ) (b : ℝ) :
    decayTransform ψ Λ b = sSup (ENNReal.ofReal '' {t | t ∈ Λ ∧ 0 < t ∧ ψ t ≤ b * t}) :=
  (rfl)

/-- Every positive parameter of `Λ` with `ψ t ≤ b t` is at most the decay transform at `b`. -/
theorem ofReal_le_decayTransform (ht : t ∈ Λ) (ht0 : 0 < t) (hψ : ψ t ≤ b * t) :
    ENNReal.ofReal t ≤ decayTransform ψ Λ b :=
  le_sSup ⟨t, ⟨ht, ht0, hψ⟩, rfl⟩

/-- The decay transform at `b` is at most `x` exactly when every positive parameter `t ∈ Λ` with
`ψ t ≤ b t` is. -/
theorem decayTransform_le_iff {x : ℝ≥0∞} :
    decayTransform ψ Λ b ≤ x ↔ ∀ t ∈ Λ, 0 < t → ψ t ≤ b * t → ENNReal.ofReal t ≤ x := by
  simp only [decayTransform_def, sSup_le_iff, forall_mem_image, mem_ofPred_eq, and_imp]

/-- The decay transform grows with the slope. -/
@[gcongr]
theorem decayTransform_le_decayTransform {b' : ℝ} (hbb' : b ≤ b') :
    decayTransform ψ Λ b ≤ decayTransform ψ Λ b' :=
  decayTransform_le_iff.2 fun _ ht ht0 hψ ↦
    ofReal_le_decayTransform ht ht0 (hψ.trans (mul_le_mul_of_nonneg_right hbb' ht0.le))

/-- The decay transform is monotone in the slope. -/
theorem monotone_decayTransform : Monotone (decayTransform ψ Λ) := fun _ _ ↦
  decayTransform_le_decayTransform

/-- The decay transform grows with the set of parameters. -/
@[gcongr]
theorem decayTransform_mono (hΛ : Λ ⊆ Λ') : decayTransform ψ Λ b ≤ decayTransform ψ Λ' b :=
  decayTransform_le_iff.2 fun _ ht ht0 hψ ↦ ofReal_le_decayTransform (hΛ ht) ht0 hψ

/-- The decay transform is unchanged by lowering the slope from `b` to `c ≤ b`, as long as every
positive parameter `t ∈ Λ` with `ψ t ≤ b t` still has `ψ t ≤ c t`. For a `ψ` with
`ψ t ≤ b_max t` for all positive `t ∈ Λ`, this gives `D (min b b_max) = D b` [HRMS20, §2.3]. -/
theorem decayTransform_eq_of_forall_le_mul {c : ℝ} (hcb : c ≤ b)
    (hc : ∀ t ∈ Λ, 0 < t → ψ t ≤ b * t → ψ t ≤ c * t) :
    decayTransform ψ Λ c = decayTransform ψ Λ b :=
  le_antisymm (decayTransform_le_decayTransform hcb) <|
    decayTransform_le_iff.2 fun t ht ht0 hψ ↦ ofReal_le_decayTransform ht ht0 (hc t ht ht0 hψ)

/-- The decay transform of the sub-Gaussian `ψ t = t ^ 2 / 2` on `[0, ∞)` is `2 b`. -/
theorem decayTransform_sq_div_two (b : ℝ) :
    decayTransform (fun t ↦ t ^ 2 / 2) (Ici 0) b = ENNReal.ofReal (2 * b) := by
  refine le_antisymm (decayTransform_le_iff.2 fun t _ ht0 hψ ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · nlinarith
  · rcases le_or_gt b 0 with hb | hb
    · simp [ENNReal.ofReal_of_nonpos (by linarith : 2 * b ≤ 0)]
    · exact ofReal_le_decayTransform (mem_Ici.2 (by linarith)) (by linarith) (by nlinarith)

namespace IsSubPsiProcess

/-- **The line-crossing inequality** [HRMS20, Theorem 1(a)], conditionally on `ℱ 0`. For an
`l₀`-sub-ψ process with `1 ≤ l₀ < ∞` and a nonnegative intrinsic time `V`, every intercept
`a ≥ 0`, every slope `b` and every `ℱ 0`-measurable set `s` of finite measure, the probability that
`s` holds and `S` crosses the line `a + b V` at some time is at most `l₀ exp (-a D b) P s`, with
`D` the decay transform and `exp (-∞) = 0`. -/
theorem measure_inter_exists_add_mul_le_le (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩) (hP : P ∈ 𝒩)
    (hV : ∀ n, 0 ≤ᵐ[P] V n) (hl₀ : 1 ≤ l₀) (hl₀' : l₀ ≠ ∞) (ha : 0 ≤ a) (b : ℝ)
    (hs : MeasurableSet[ℱ 0] s) (hPs : P s ≠ ∞) :
    P (s ∩ {ω | ∃ n, a + b * V n ω ≤ S n ω}) ≤
      l₀ * EReal.exp (-(a * decayTransform ψ Λ b)) * P s := by
  set A := {t | t ∈ Λ ∧ 0 < t ∧ ψ t ≤ b * t} with hA_def
  rcases A.eq_empty_or_nonempty with hA | hA
  · -- no parameter qualifies: `D b = 0` and the bound is `l₀ P s ≥ P s`
    have hD : decayTransform ψ Λ b = 0 := by
      rw [decayTransform_def, ← hA_def, hA, image_empty]
      simp
    rw [hD, EReal.coe_ennreal_zero, mul_zero, neg_zero, EReal.exp_zero, mul_one]
    exact (measure_mono Set.inter_subset_left).trans (le_mul_of_one_le_left zero_le hl₀)
  -- `g x = l₀ exp (-a x) P s` is antitone and continuous on `ℝ≥0∞`, so it maps the supremum
  -- `D b` to the infimum of the bounds `l₀ exp (-a t) P s` at the parameters `t`
  set g : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ l₀ * EReal.exp (-((ENNReal.ofReal a * x : ℝ≥0∞) : EReal)) * P s
  have hg_anti : Antitone g := fun x y hxy ↦ by
    have : ((ENNReal.ofReal a * x : ℝ≥0∞) : EReal) ≤ ((ENNReal.ofReal a * y : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.2 (mul_le_mul_right hxy _)
    exact mul_le_mul_left (mul_le_mul_right (EReal.exp_monotone (EReal.neg_le_neg_iff.2 this)) _)
      _
  have hg_cont : Continuous g :=
    (ENNReal.continuous_mul_const hPs).comp ((ENNReal.continuous_const_mul hl₀').comp
      (EReal.expHomeomorph.continuous.comp (continuous_neg.comp (continuous_coe_ennreal_ereal.comp
        (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top)))))
  have hgD : l₀ * EReal.exp (-(a * decayTransform ψ Λ b)) * P s = g (decayTransform ψ Λ b) := by
    simp only [g, EReal.coe_ennreal_ofReal_mul ha]
  rw [hgD, decayTransform_def,
    hg_anti.map_csSup_of_continuousAt hg_cont.continuousAt (hA.image _) (OrderTop.bddAbove _)]
  refine le_csInf ((hA.image _).image _) ?_
  rintro _ ⟨_, ⟨t, ⟨htΛ, ht0, hψ⟩, rfl⟩, rfl⟩
  refine (h.measure_inter_exists_add_mul_le_le_of_mem hP hV htΛ ht0.le hψ a hs).trans_eq ?_
  simp only [g, ← ENNReal.ofReal_mul ha, EReal.exp_neg_coe_ennreal_ofReal (mul_nonneg ha ht0.le)]

/-- **The line-crossing inequality** [HRMS20, Theorem 1(a)]. Under every probability measure `P`
of the null, for an `l₀`-sub-ψ process with `1 ≤ l₀ < ∞` and a nonnegative intrinsic time `V`,
every intercept `a ≥ 0` and every slope `b`, the probability that `S` ever crosses the line
`a + b V` is at most `l₀ exp (-a D b)`, with `D` the decay transform and `exp (-∞) = 0`. -/
theorem measure_exists_add_mul_le_le (h : IsSubPsiProcess S V ψ Λ l₀ ℱ 𝒩) (hP : P ∈ 𝒩)
    [IsProbabilityMeasure P] (hV : ∀ n, 0 ≤ᵐ[P] V n) (hl₀ : 1 ≤ l₀) (hl₀' : l₀ ≠ ∞) (ha : 0 ≤ a)
    (b : ℝ) :
    P {ω | ∃ n, a + b * V n ω ≤ S n ω} ≤ l₀ * EReal.exp (-(a * decayTransform ψ Λ b)) := by
  simpa using h.measure_inter_exists_add_mul_le_le hP hV hl₀ hl₀' ha b MeasurableSet.univ
    (measure_ne_top P univ)

end IsSubPsiProcess

/-! ### Instances -/

/-- **The partial sums are sub-ψ for the null of the sub-ψ bets.** If each observation `X k` is
`ℱ (k + 1)`-measurable, then the partial sums `∑ k < n, X k`, with the intrinsic time `n`, are a
`1`-sub-ψ process on `Λ` under every member of the null of the sub-ψ bets: the exponential
process is itself a test supermartingale. -/
theorem isSubPsiProcess_sum_condEVarNull (hX : ∀ k, Measurable[ℱ (k + 1)] (X k)) :
    IsSubPsiProcess (fun n ω ↦ ∑ k ∈ range n, X k ω) (fun n _ ↦ n) ψ Λ 1 ℱ
      (condEVarNull (subPsiBets ψ Λ) X ℱ) := fun P hP t ht ↦
  ⟨_, ((isTestSupermartingale_exp_sum_condEVarNull hX ht).anti_set
      (singleton_subset_iff.2 hP)).toIsENNSupermartingale,
    ae_of_all _ fun _ ↦ by simp, fun n ↦ ae_of_all _ fun _ ↦ by simp [mul_comm]⟩

/-- **Freedman's sums are sub-Poisson** [Fre75; HRMS20, Fact 1(c)]. Let `X n` be
`ℱ (n + 1)`-measurable, with `X n ^ 2` integrable, `E[X n | ℱ n] ≤ 0` and `X n ≤ b` almost surely,
with `b > 0`: supermartingale differences bounded above. The partial sums `∑ k < n, X k`, with
the intrinsic time `∑ k < n, E[X k ^ 2 | ℱ k]`, are a `1`-sub-ψ process on `[0, ∞)` for
`ψ t = (exp (t b) - 1 - t b) / b ^ 2`. -/
theorem isSubPsiProcess_sum_sum_condExp_sq {μ : Measure Ω} [IsFiniteMeasure μ] (hb : 0 < b)
    (hX : ∀ n, Measurable[ℱ (n + 1)] (X n)) (hX2 : ∀ n, Integrable (fun ω ↦ X n ω ^ 2) μ)
    (h_mean : ∀ n, μ[X n | ℱ n] ≤ᵐ[μ] 0) (h_bdd : ∀ n, ∀ᵐ ω ∂μ, X n ω ≤ b) :
    IsSubPsiProcess (fun n ω ↦ ∑ k ∈ range n, X k ω)
      (fun n ω ↦ ∑ k ∈ range n, μ[fun ω ↦ X k ω ^ 2 | ℱ k] ω)
      (fun t ↦ (exp (t * b) - 1 - t * b) / b ^ 2) (Ici 0) 1 ℱ {μ} := by
  rintro _ rfl t ht
  exact ⟨_, (LMLExplore.supermartingale_exp_mul_sum_sub_mul_sum_condExp_sq hb (mem_Ici.1 ht) le_rfl
      hX hX2 h_mean h_bdd).isENNSupermartingale_ofReal fun n ↦ ae_of_all _ fun _ ↦ (exp_pos _).le,
    ae_of_all _ fun _ ↦ by simp, fun n ↦ ae_of_all _ fun _ ↦ le_rfl⟩

/-- **Freedman's bet is a conditional e-variable** [Fre75; HRMS20, Fact 1(c)]. Let `Y` be
measurable with `Y ^ 2` integrable, `Y ≤ b` almost surely with `b > 0` and `E[Y | m] ≤ 0`, and let
`w` be an `m`-measurable bound on the conditional second moment `E[Y ^ 2 | m]`. For `t ≥ 0`, the
bet `exp (t Y - ψ_b t w)`, with `ψ_b t = (exp (t b) - 1 - t b) / b ^ 2`, is a conditional e-variable
given `m` under the finite measure `P`. -/
theorem isCondEVar_exp_mul_sub_mul_of_condExp_sq_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [IsFiniteMeasure P] {Y w : Ω → ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hY : Measurable[mΩ] Y) (hw : Measurable[m] w) (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P)
    (h_bdd : ∀ᵐ ω ∂P, Y ω ≤ b) (h_mean : P[Y | m] ≤ᵐ[P] 0)
    (h_var : P[fun ω ↦ Y ω ^ 2 | m] ≤ᵐ[P] w) :
    IsCondEVar (fun ω ↦ ENNReal.ofReal (exp (t * Y ω - (exp (t * b) - 1 - t * b) / b ^ 2 * w ω)))
      m {P} := by
  set c := (exp (t * b) - 1 - t * b) / b ^ 2 with hc_def
  have hc0 : 0 ≤ c := exp_sub_one_sub_id_div_sq_nonneg (t * b) b
  -- the bet with the conditional second moment in place of `w` has conditional mean at most `1`
  have hZ : IsCondEVar
      (fun ω ↦ ENNReal.ofReal (exp (t * Y ω - c * P[fun ω ↦ Y ω ^ 2 | m] ω))) m {P} := by
    refine (isCondEVar_ofReal_iff_condExp_le hm
      (fun _ hQ ↦ by rw [mem_singleton_iff.1 hQ]; infer_instance)
      (fun _ hQ ↦ by
        rw [mem_singleton_iff.1 hQ]
        exact LMLExplore.integrable_exp_mul_sub_mul_condExp_sq hm ht hc0 hY.aestronglyMeasurable
          h_bdd)
      fun _ _ ↦ .of_forall fun _ ↦ (exp_pos _).le).2 ⟨?_, fun _ hQ ↦ ?_⟩
    · exact ((hY.const_mul t).sub
        ((stronglyMeasurable_condExp.measurable.mono hm le_rfl).const_mul c)).exp.ennreal_ofReal
    · rw [mem_singleton_iff.1 hQ]
      exact LMLExplore.condExp_exp_mul_sub_mul_condExp_sq_le_one hm hb ht le_rfl
        hY.aestronglyMeasurable hY2 h_mean h_bdd
  -- a larger bound `w` makes a smaller bet
  refine hZ.mono_ae (((hY.const_mul t).sub ((hw.mono hm le_rfl).const_mul c)).exp.ennreal_ofReal)
    ?_
  rw [quasiSure_singleton]
  filter_upwards [h_var] with ω hω
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith))

/-- **Freedman's sums are sub-Poisson for a null** [Fre75; HRMS20, Fact 1(c)]. Let each observation
`X k` be `ℱ (k + 1)`-measurable and `v k` be `ℱ k`-measurable, and let `b > 0`. Under every
probability measure under which the observations `X k` have integrable squares, are at most `b`,
have nonpositive conditional mean and conditional second moment at most `v k` given `ℱ k`, the
sums `∑ k < n, X k` with the intrinsic time `∑ k < n, v k` are a `1`-sub-ψ process on `[0, ∞)`
for `ψ t = (exp (t b) - 1 - t b) / b ^ 2`. Unlike
`ProbabilityTheory.isSubPsiProcess_sum_sum_condExp_sq`, the intrinsic time does not depend on the
law, which makes the statement possible for a composite null. -/
theorem isSubPsiProcess_sum_sum_of_condExp_sq_le {v : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable[ℱ (k + 1)] (X k)) (hv : ∀ k, Measurable[ℱ k] (v k)) (hb : 0 < b) :
    IsSubPsiProcess (fun n ω ↦ ∑ k ∈ range n, X k ω) (fun n ω ↦ ∑ k ∈ range n, v k ω)
      (fun t ↦ (exp (t * b) - 1 - t * b) / b ^ 2) (Ici 0) 1 ℱ
      {P | IsProbabilityMeasure P ∧ ∀ k, Integrable (fun ω ↦ X k ω ^ 2) P ∧
        (∀ᵐ ω ∂P, X k ω ≤ b) ∧ P[X k | ℱ k] ≤ᵐ[P] 0 ∧
        P[fun ω ↦ X k ω ^ 2 | ℱ k] ≤ᵐ[P] v k} := by
  rw [isSubPsiProcess_iff]
  rintro P ⟨hP, hPX⟩ t ht
  set c := (exp (t * b) - 1 - t * b) / b ^ 2
  -- the product of Freedman's bets is a test supermartingale under `P`
  have hL := isTestSupermartingale_prod (S := {P})
    (E := fun k ω ↦ ENNReal.ofReal (exp (t * X k ω - c * v k ω)))
    (fun _ hQ ↦ by rw [mem_singleton_iff.1 hQ, measure_univ])
    (fun k ↦ (((hX k).const_mul t).sub (((hv k).mono (ℱ.mono k.le_succ) le_rfl).const_mul
      c)).exp.ennreal_ofReal)
    fun k ↦ isCondEVar_exp_mul_sub_mul_of_condExp_sq_le (ℱ.le k) hb (mem_Ici.1 ht)
      ((hX k).mono (ℱ.le _) le_rfl) (hv k) (hPX k).1 (hPX k).2.1 (hPX k).2.2.1 (hPX k).2.2.2
  refine ⟨_, hL.toIsENNSupermartingale, .of_forall fun _ ↦ by simp, fun n ↦ .of_forall
    fun ω ↦ le_of_eq ?_⟩
  -- the exponential of the sum is the product of the exponentials
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum]
  simp only [mul_sum, ← sum_sub_distrib]

/-- **The line-crossing inequality for the one-sided conditionally sub-Gaussian null**
[HRMS20, Theorem 1(a)]. Let each observation `X k` be `ℱ (k + 1)`-measurable. Under every member
of the null of the bets `x ↦ exp (t x - t ^ 2 / 2)`, `t ≥ 0`, for an intercept `a ≥ 0` and every
slope `b`, the probability that the random walk `∑ k < n, X k` ever crosses the line `a + b n` is
at most `exp (-2 a b)`. -/
theorem measure_exists_add_mul_le_sum_le_of_mem_condEVarNull_subPsiBets
    (hX : ∀ k, Measurable[ℱ (k + 1)] (X k))
    (hP : P ∈ condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) X ℱ) (ha : 0 ≤ a) (b : ℝ) :
    P {ω | ∃ n : ℕ, a + b * n ≤ ∑ k ∈ range n, X k ω} ≤ ENNReal.ofReal (exp (-(2 * a * b))) := by
  have := isProbabilityMeasure_of_mem_condEVarNull hP
  rcases lt_or_ge b 0 with hb | hb
  · -- for a negative slope the bound is at least `1`
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  have hsub := isSubPsiProcess_sum_condEVarNull (ψ := fun t ↦ t ^ 2 / 2) (Λ := Ici 0) hX
  have h := hsub.measure_exists_add_mul_le_le hP (fun n ↦ ae_of_all _ fun _ ↦ Nat.cast_nonneg n)
    le_rfl ENNReal.one_ne_top ha b
  rw [decayTransform_sq_div_two, one_mul, ← EReal.coe_ennreal_ofReal_mul ha,
    ← ENNReal.ofReal_mul ha, EReal.exp_neg_coe_ennreal_ofReal (by positivity)] at h
  convert h using 3
  ring

end ProbabilityTheory
