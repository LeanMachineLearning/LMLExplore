/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.ConstraintNull.Basic
public import LMLExplore.EValues.EProcess.FinitaryEnvelope
public import LMLExplore.EValues.SubGaussian.Null
public import LMLExplore.EValues.SubPsi
public import LMLExplore.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import LMLExplore.Analysis.SpecialFunctions.Exp
import LMLExplore.LinearAlgebra.Pi
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import LMLExplore.MeasureTheory.Measure.FiniteMeasure
import LMLExplore.MeasureTheory.Measure.Weighted
import LMLExplore.Topology.Instances.EReal.Lemmas
import LMLExplore.Topology.Order.Compact
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Domination of e-processes for the one-sided conditionally sub-Gaussian null by predictable
products of mixtures of exponentials

The one-sided conditionally `1`-sub-Gaussian null on `ℕ → ℝ` is the set of probability measures
under which, for every `k` and every `l ≥ 0`,
`E[exp (l X_k - l ^ 2 / 2) | X_0, …, X_{k - 1}] ≤ 1`, stated through set integrals over the sets
measurable for the observations before `k` (time `k` of `MeasureTheory.Filtration.piLT`). It is
the null of conditional bets
`condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k) Filtration.piLT` of the
sub-ψ bets `exp (l x - l ^ 2 / 2)`, `l ≥ 0`, for the coordinates (`LMLExplore.EValues.SubPsi`),
and the sequential null of infinitely many conditional constraints `exp (l x - l ^ 2 / 2) - 1`,
`l ≥ 0`: the sequential null of the one-sided `1`-sub-Gaussian null
`ProbabilityTheory.oneSidedSubgaussianNull 1`
(`ProbabilityTheory.sequentialNull_oneSidedSubgaussianNull_eq_condEVarNull`).

Every e-process for this null and the filtration `Filtration.piLT`, at whose time `n` the `n`
observations `ω_0, …, ω_{n - 1}` have been made, is dominated, at every time `n` and on every path
`ω`, by a product `∏ k < n, ∫ exp (l ω_k - l ^ 2 / 2) ∂π_k(l)` of mixtures of the
exponentials, whose mixing measures `π k` on `[0, ∞)` have mass at most `1` and depend only on the
observations before `k` [EVR26, Note 12, Theorem 4]. This is the sequential form of the
domination of e-variables for the one-sided sub-Gaussian null by mixtures of exponentials
[LRR26, Theorem 4.3], for the question of [Cle26b] and [LRR26, §10] on sequential complete
classes for infinitely many constraints. No measurability of the mixing measures in the past
observations is asserted, so the dominating product need not be a measurable process.

The domination holds for every process that only depends at time `n` on the observations before
`n`, with no measurability, whose mean at every bounded stopping time is at most `1` under every
finitely supported member of the null.

## Main statements

* `ProbabilityTheory.exists_le_lintegral_exp_of_forall_lintegral_le_one`: one step, the
  domination of every function whose mean is at most `1` under the finitely supported members of
  `oneSidedSubgaussianNull 1` by a mixture of exponentials [LRR26, Theorem 4.3].
* `ProbabilityTheory.exists_le_prod_lintegral_exp_of_forall_lintegral_le_one`: the domination of
  every process that is valid at bounded stopping times under the finitely supported members of
  the null.
* `ProbabilityTheory.IsEProcess.exists_le_prod_lintegral_exp`: the domination of every e-process
  for the null.

## Implementation notes

The statements and proofs are adapted from `EValuesResearch/Results/SubGaussianCompleteClass.lean`
and `EValuesResearch/Results/SubGaussianCompleteClassAux.lean` (commit `dd4072f`) in the paper
project `RemyDegenne/evalues_research`, which formalizes [EVR26, Note 12, Theorem 4].

*One step.* A function `f : ℝ → ℝ≥0∞` whose mean is at most `1` under every finitely supported
probability measure `μ` with `∫ exp (l x - l ^ 2 / 2) ∂μ ≤ 1` for `l ≥ 0` is dominated by a
mixture of the exponentials with a mixing measure of mass at most `1`. On a finite set of points,
a separating functional otherwise gives a finitely supported measure of mass below `1` with
exponential means below `1` under which `f` has mean above `1`; shrinking it slightly and adding
a far negative atom turns it into a probability measure of the one-step null. The mixing measures
of mass at most `1` on the compact space `EReal` form a compact set
(`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`), and the finite intersection property
gives one mixing measure for all points.

*Induction.* The passage from one step to a sequence of observations is the general theorem
`ProbabilityTheory.exists_le_prod_of_forall_lintegral_le_one`
(`LMLExplore.EValues.EProcess.FinitaryEnvelope`), for the family of the mixtures of exponentials
indexed by the mixing measures of mass at most `1`. It uses the validity of the process under the
laws of finite trees of finitely supported one-sided sub-Gaussian laws, continued here by zeros so
that they are carried by finitely many paths.

## References

* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 34 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents.
* [LRR26] M. Larsson, A. Ramdas and J. Ruf, *Testing hypotheses generated by constraints*, Math.
  Oper. Res. (2026), arXiv:2504.02974v5.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ProbabilityTheory

/-- The completion step: a finitely supported measure with exponential means below `1` becomes a
probability measure with exponential means at most `1` after a slight shrinking and the addition
of a far negative atom. -/
private lemma exists_completion {ι : Type*} (s : Finset ι) {w y : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : ∀ l : ℝ, 0 ≤ l → ∑ i ∈ s, w i * Real.exp (l * y i - l ^ 2 / 2) < 1) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ z : ℝ, ∀ l : ℝ, 0 ≤ l → ∑ i ∈ s, (1 - η) * w i * Real.exp (l * y i - l ^ 2 / 2) +
      (1 - (1 - η) * ∑ i ∈ s, w i) * Real.exp (l * z - l ^ 2 / 2) ≤ 1 := by
  set S := ∑ i ∈ s, w i with hSdef
  have hS1 : S < 1 := by simpa using hW 0 le_rfl
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hw i
  set s₁ := (1 - η) * S with hs₁def
  set m := 1 - s₁ with hmdef
  have hs₁ : 0 ≤ s₁ := mul_nonneg (by linarith) hS0
  have hs₁1 : s₁ ≤ 1 - η := by nlinarith
  set a := ∑ i ∈ s, |y i| with hadef
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hya : ∀ i ∈ s, y i ≤ a := fun i hi ↦
    (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) hi)
  set l₁ := Real.log (1 + m / 2) / (a + 1) with hl₁def
  have hl₁ : 0 < l₁ := div_pos (Real.log_pos (by linarith)) (by linarith)
  set c := min η (1 / 2) with hcdef
  have hc0 : 0 < c := lt_min hη0 (by norm_num)
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  have hcη : c ≤ η := min_le_left _ _
  set z := Real.log c / l₁ with hzdef
  have hz : l₁ * z = Real.log c := by rw [hzdef]; field_simp
  have hz0 : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hc0.le (by linarith)) hl₁.le
  have hexpz : Real.exp (l₁ * z) = c := by rw [hz, Real.exp_log hc0]
  have hexpa : Real.exp (l₁ * a) ≤ 1 + m / 2 := by
    calc Real.exp (l₁ * a) ≤ Real.exp (l₁ * (a + 1)) := Real.exp_le_exp.2 (by nlinarith)
      _ = 1 + m / 2 := by
          rw [show l₁ * (a + 1) = Real.log (1 + m / 2) by rw [hl₁def]; field_simp]
          exact Real.exp_log (by linarith)
  refine ⟨z, fun l hl ↦ ?_⟩
  have hsum : ∑ i ∈ s, (1 - η) * w i * Real.exp (l * y i - l ^ 2 / 2) =
      (1 - η) * ∑ i ∈ s, w i * Real.exp (l * y i - l ^ 2 / 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  have hez := Real.exp_pos (l * z - l ^ 2 / 2)
  rcases le_total l₁ l with h | h
  · -- for large `l`, the far negative atom contributes at most `η`
    have h1 := hW l hl
    have h2 : Real.exp (l * z - l ^ 2 / 2) ≤ c :=
      calc Real.exp (l * z - l ^ 2 / 2) ≤ Real.exp (l₁ * z) := Real.exp_le_exp.2 (by nlinarith)
        _ = c := hexpz
    have e1 : (1 - η) * ∑ i ∈ s, w i * Real.exp (l * y i - l ^ 2 / 2) ≤ (1 - η) * 1 :=
      mul_le_mul_of_nonneg_left h1.le (by linarith)
    have e2 : m * Real.exp (l * z - l ^ 2 / 2) ≤ 1 * η :=
      (mul_le_mul_of_nonneg_right (by linarith : m ≤ 1) hez.le).trans
        (by rw [one_mul, one_mul]; linarith)
    linarith
  · -- for small `l`, the bound is convex in `l` and holds at `0` and at `l₁`
    set θ := l / l₁ with hθdef
    have hθ0 : 0 ≤ θ := div_nonneg hl hl₁.le
    have hθ1 : θ ≤ 1 := div_le_one_of_le₀ h hl₁.le
    have hconv : ∀ b : ℝ, Real.exp (l * b) ≤ θ * Real.exp (l₁ * b) + (1 - θ) := by
      intro b
      have := convexOn_exp.2 (Set.mem_univ (l₁ * b)) (Set.mem_univ 0) hθ0
        (by linarith : 0 ≤ 1 - θ) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
      convert this using 2
      rw [hθdef]
      field_simp
    have hfirst : ∑ i ∈ s, w i * Real.exp (l * y i - l ^ 2 / 2) ≤ S * Real.exp (l * a) := by
      rw [hSdef, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      gcongr
      · exact hw i
      · nlinarith [hya i hi]
    have hsecond : Real.exp (l * z - l ^ 2 / 2) ≤ Real.exp (l * z) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hz' := hconv z
    rw [hexpz] at hz'
    have f1 : (1 - η) * ∑ i ∈ s, w i * Real.exp (l * y i - l ^ 2 / 2) ≤ s₁ * Real.exp (l * a) := by
      rw [hs₁def, mul_assoc]
      exact mul_le_mul_of_nonneg_left hfirst (by linarith)
    have f2 : m * Real.exp (l * z - l ^ 2 / 2) ≤ m * Real.exp (l * z) :=
      mul_le_mul_of_nonneg_left hsecond (by linarith)
    have g1 : Real.exp (l * a) ≤ θ * (1 + m / 2) + (1 - θ) := (hconv a).trans (by nlinarith)
    have g2 : Real.exp (l * z) ≤ θ * (1 / 2) + (1 - θ) := hz'.trans (by nlinarith)
    have f3 := mul_le_mul_of_nonneg_left g1 hs₁
    have f4 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ m)
    have key : s₁ * (θ * (1 + m / 2) + (1 - θ)) + m * (θ * (1 / 2) + (1 - θ)) =
        1 + θ * m * (s₁ - 1) / 2 := by rw [hmdef]; ring
    have : θ * m * (s₁ - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hθ0 (by linarith)) (by linarith)
    linarith

/-- The completion step as a finitely supported member of the one-step null: a finitely
supported measure with exponential means below `1`, shrunk by `1 - η` and completed by a far
negative atom, is a one-sided `1`-sub-Gaussian probability law. -/
private lemma exists_mem_oneSidedSubgaussianNull_of_lt_one {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∀ k, 0 ≤ w k) (y : α → ℝ)
    (hW : ∀ l : ℝ, 0 ≤ l → ∑ k, w k * Real.exp (l * y k - l ^ 2 / 2) < 1) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) :
    ∃ z : ℝ, (∑ k, ENNReal.ofReal ((1 - η) * w k) • Measure.dirac (y k) +
        ENNReal.ofReal (1 - (1 - η) * ∑ k, w k) • Measure.dirac z) ∈ oneSidedSubgaussianNull 1 ∧
      (∑ k, ENNReal.ofReal ((1 - η) * w k) • Measure.dirac (y k) +
        ENNReal.ofReal (1 - (1 - η) * ∑ k, w k) • Measure.dirac z)
          (↑(insert z (Finset.univ.image y)))ᶜ = 0 := by
  obtain ⟨z, hz⟩ := exists_completion Finset.univ hw hW hη0 hη1
  have hS1 : ∑ k, w k < 1 := by simpa using hW 0 le_rfl
  set m := 1 - (1 - η) * ∑ k, w k with hmdef
  have hm0 : 0 ≤ m := by nlinarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hw k]
  have hcw : ∀ k, 0 ≤ (1 - η) * w k := fun k ↦ mul_nonneg (by linarith) (hw k)
  have hsum : ∑ k, (1 - η) * w k = 1 - m := by rw [hmdef, ← Finset.mul_sum]; ring
  have hΦ : ∀ f ∈ range fun l : Ici (0 : ℝ) ↦ fun x ↦ Real.exp (l * x - l ^ 2 / 2) - 1,
      Measurable f := by
    rintro _ ⟨l, rfl⟩
    fun_prop
  -- the completed measure, indexed by `Option α` with the far negative atom at `none`
  have hw' : ∀ k : Option α, 0 ≤ k.elim m fun k ↦ (1 - η) * w k := fun k ↦ by
    cases k
    exacts [hm0, hcw _]
  have hP : ∑ k, ENNReal.ofReal ((1 - η) * w k) • Measure.dirac (y k) +
      ENNReal.ofReal m • Measure.dirac z = ∑ k : Option α,
        ENNReal.ofReal (k.elim m fun k ↦ (1 - η) * w k) • Measure.dirac (k.elim z y) := by
    rw [Fintype.sum_option, add_comm]
    rfl
  refine ⟨z, ?_, by simp⟩
  rw [hP, oneSidedSubgaussianNull_one_eq]
  rw [sum_smul_dirac_mem_constraintNull_iff hΦ hw', Fintype.sum_option]
  refine ⟨by simp only [Option.elim_none, Option.elim_some, hsum]; ring, ?_⟩
  rintro _ ⟨⟨l, hl⟩, rfl⟩
  have := hz l hl
  rw [Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  linarith

/-- Every point is charged by a finitely supported one-sided `1`-sub-Gaussian probability law: a
small mass at the point, completed by a far negative atom. -/
private lemma exists_mem_oneSidedSubgaussianNull_measure_singleton_pos (y : ℝ) :
    ∃ μ ∈ oneSidedSubgaussianNull 1, (∃ S : Finset ℝ, μ (↑S)ᶜ = 0) ∧ 0 < μ {y} := by
  set w : ℝ := Real.exp (-(y ^ 2 / 2)) / 2 with hw
  have hw0 : 0 < w := by positivity
  have hW : ∀ l : ℝ, 0 ≤ l → ∑ _k : Unit, w * Real.exp (l * y - l ^ 2 / 2) < 1 := by
    intro l _
    have h : Real.exp (l * y - l ^ 2 / 2) ≤ Real.exp (y ^ 2 / 2) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg (l - y)])
    have h' : w * Real.exp (y ^ 2 / 2) = 1 / 2 := by
      rw [hw, div_mul_eq_mul_div, ← Real.exp_add]; simp
    simp only [Finset.univ_unique, Finset.sum_singleton]
    nlinarith
  obtain ⟨z, hP, hS⟩ := exists_mem_oneSidedSubgaussianNull_of_lt_one (w := fun _ : Unit ↦ w)
    (fun _ ↦ hw0.le) (fun _ ↦ y) hW (η := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨_, hP, ⟨_, hS⟩, ?_⟩
  rw [add_apply]
  refine lt_of_lt_of_le ?_ le_self_add
  simp only [Finset.univ_unique, Finset.sum_singleton, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton y), smul_eq_mul, mul_one]
  exact ENNReal.ofReal_pos.2 (by positivity)

/-! ### One-step domination by a mixture of exponentials -/

/-- The exponential kernel on the extended line: `exp (l x - l ^ 2 / 2)` at a real `l ≥ 0`, `1` at
a real `l ≤ 0` and at `⊥`, and `0` at `⊤`. -/
private noncomputable def expKernel (l : EReal) (x : ℝ) : ℝ :=
  if l = ⊤ then 0 else Real.exp (max l.toReal 0 * x - max l.toReal 0 ^ 2 / 2)

/-- The exponential kernel is nonnegative. -/
private lemma expKernel_nonneg (l : EReal) (x : ℝ) : 0 ≤ expKernel l x := by
  unfold expKernel; split_ifs <;> positivity

/-- The exponential kernel at a real parameter `t ≥ 0`. -/
private lemma expKernel_coe_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    expKernel t x = Real.exp (t * x - t ^ 2 / 2) := by
  simp [expKernel, max_eq_left ht]

/-- The exponential kernel is continuous in its parameter on the extended line. -/
private lemma continuous_expKernel (x : ℝ) : Continuous fun l ↦ expKernel l x := by
  have hc : Continuous fun t : ℝ ↦ expKernel t x := by
    simp only [expKernel, EReal.coe_ne_top, ↓reduceIte, EReal.toReal_coe]
    fun_prop
  refine EReal.continuous_of_continuous_coe_of_tendsto hc ?_ ?_
  · simp only [expKernel, ↓reduceIte]
    refine (Real.tendsto_exp_atBot.comp (Real.tendsto_mul_sub_sq_div_two_atTop x)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [max_eq_left ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    simp [expKernel, max_eq_right ht]

/-- The exponential kernel at `x`, as a bounded continuous function of its parameter. -/
private noncomputable def expBCF (x : ℝ) : EReal →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun l ↦ expKernel l x, continuous_expKernel x⟩

/-- Each section of the exponential kernel is integrable against a finite measure. -/
private lemma integrable_expKernel (π : FiniteMeasure EReal) (x : ℝ) :
    Integrable (fun l ↦ expKernel l x) (π : Measure EReal) :=
  (expBCF x).integrable _

/-- The exponential kernel is at most the exponential at the positive part of its parameter, with
`⊤` sent to `0`. -/
private lemma expKernel_le (l : EReal) (x : ℝ) :
    expKernel l x ≤ Real.exp ((l.toReal.toNNReal : ℝ) * x - (l.toReal.toNNReal : ℝ) ^ 2 / 2) := by
  unfold expKernel
  split_ifs
  · positivity
  · simp [Real.coe_toNNReal']

/-- The vector `(∫ e (l, y) ∂π(l))_{y ∈ F}` of a mixing measure `π`. -/
private noncomputable def expVec (F : Finset ℝ) (π : FiniteMeasure EReal) : F → ℝ :=
  fun y ↦ ∫ l, expKernel l y ∂(π : Measure EReal)

/-- The vector of a mixing measure depends continuously on it. -/
private lemma continuous_expVec (F : Finset ℝ) : Continuous (expVec F) :=
  continuous_pi fun y ↦ FiniteMeasure.continuous_integral_boundedContinuousFunction (expBCF y)

/-- The vector of a nonnegative combination of mixing measures. -/
private lemma expVec_add_smul (F : Finset ℝ) (π₁ π₂ : FiniteMeasure EReal) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    expVec F (a.toNNReal • π₁ + b.toNNReal • π₂) = a • expVec F π₁ + b • expVec F π₂ := by
  funext y
  simp only [expVec, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [integral_add_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  · simp only [NNReal.smul_def, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, smul_eq_mul]
  · exact (integrable_expKernel π₁ y).smul_measure_nnreal
  · exact (integrable_expKernel π₂ y).smul_measure_nnreal

/-- The vector of a Dirac mass at a real `t ≥ 0`. -/
private lemma expVec_dirac (F : Finset ℝ) {t : ℝ} (ht : 0 ≤ t) :
    expVec F ⟨Measure.dirac (t : EReal), inferInstance⟩ =
      fun y : F ↦ Real.exp (t * y - t ^ 2 / 2) := by
  funext y; simp [expVec, integral_dirac, expKernel_coe_of_nonneg ht]

/-- The vectors dominated by the vector of a mixing measure of mass at most `1` form a closed set,
as the projection of a closed set along the compact space of such mixing measures. -/
private lemma isClosed_setOf_le_expVec (F : Finset ℝ) :
    IsClosed {v : F → ℝ | ∃ π : FiniteMeasure EReal, π.mass ≤ 1 ∧ v ≤ expVec F π} := by
  have hT : CompactSpace {π : FiniteMeasure EReal // π.mass ≤ 1} :=
    isCompact_iff_compactSpace.1 (isCompact_setOfPred_finiteMeasure_le_of_compactSpace EReal 1)
  have heq : {v : F → ℝ | ∃ π : FiniteMeasure EReal, π.mass ≤ 1 ∧ v ≤ expVec F π} =
      {v : F → ℝ | ∃ π : {π : FiniteMeasure EReal // π.mass ≤ 1}, v ≤ expVec F π.val} := by
    ext v
    exact ⟨fun ⟨π, hπ1, hπ⟩ ↦ ⟨⟨π, hπ1⟩, hπ⟩, fun ⟨π, hπ⟩ ↦ ⟨π.val, π.property, hπ⟩⟩
  rw [heq]
  exact LMLExplore.isClosed_setOf_exists_le ((continuous_expVec F).comp continuous_subtypeVal)
    fun _ ↦ ⟨univ, isCompact_univ, fun _ _ _ _ ↦ mem_univ _⟩

/-- The vectors dominated by the vector of a mixing measure of mass at most `1` form a convex
set. -/
private lemma convex_setOf_le_expVec (F : Finset ℝ) :
    Convex ℝ {v : F → ℝ | ∃ π : FiniteMeasure EReal, π.mass ≤ 1 ∧ v ≤ expVec F π} := by
  rintro v₁ ⟨π₁, hπ₁, h₁⟩ v₂ ⟨π₂, hπ₂, h₂⟩ a b ha hb hab
  refine ⟨a.toNNReal • π₁ + b.toNNReal • π₂, ?_, ?_⟩
  · rw [FiniteMeasure.mass_add, FiniteMeasure.mass_smul, FiniteMeasure.mass_smul, smul_eq_mul,
      smul_eq_mul]
    calc a.toNNReal * π₁.mass + b.toNNReal * π₂.mass ≤ a.toNNReal * 1 + b.toNNReal * 1 := by
          gcongr
      _ = 1 := by rw [mul_one, mul_one, ← Real.toNNReal_add ha hb, hab, Real.toNNReal_one]
  · rw [expVec_add_smul F π₁ π₂ ha hb]
    exact add_le_add (smul_le_smul_of_nonneg_left h₁ ha) (smul_le_smul_of_nonneg_left h₂ hb)

/-- The completion step on a finite set of points: a function whose mean is at most `1` under
every finitely supported one-sided `1`-sub-Gaussian law has mean at most `1` under every
nonnegative weighting `w` of the points whose exponential means are all below `1`. Otherwise, for
`η := (S - 1) / (2 S)` with `S` the mean of `f`, completing `(1 - η) w` into a member of the
one-step null gives a law under which `f` has mean at least `(1 - η) S > 1`. -/
private lemma not_one_lt_sum_mul_toReal_of_forall_lintegral_le_one {f : ℝ → ℝ≥0∞}
    (hf : ∀ μ ∈ oneSidedSubgaussianNull 1, ∀ S : Finset ℝ, μ (↑S)ᶜ = 0 → ∫⁻ x, f x ∂μ ≤ 1)
    (hfin : ∀ x, f x ≠ ⊤) {F : Finset ℝ} {w : F → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : ∀ l : ℝ, 0 ≤ l → ∑ i : F, w i * Real.exp (l * i - l ^ 2 / 2) < 1) :
    ¬ 1 < ∑ i : F, w i * (f i).toReal := by
  set Sf := ∑ i : F, w i * (f i).toReal with hSfdef
  intro hSf
  set η := (Sf - 1) / (2 * Sf) with hηdef
  have hη0 : 0 < η := div_pos (by linarith) (by linarith)
  have hη1 : η < 1 := by rw [hηdef, div_lt_one (by linarith)]; linarith
  have hηS : 1 < (1 - η) * Sf := by
    have : (1 - η) * Sf = (Sf + 1) / 2 := by rw [hηdef]; field_simp; ring
    rw [this]; linarith
  obtain ⟨z, hPmem, hPsupp⟩ :=
    exists_mem_oneSidedSubgaussianNull_of_lt_one hw (fun i : F ↦ (i : ℝ)) hW hη0 hη1
  have hfP := hf _ hPmem _ hPsupp
  have hcw : ∀ i, 0 ≤ (1 - η) * w i := fun i ↦ mul_nonneg (by linarith) (hw i)
  have hlow : ENNReal.ofReal ((1 - η) * Sf) ≤ ∫⁻ x, f x ∂(∑ i : F,
      ENNReal.ofReal ((1 - η) * w i) • Measure.dirac (i : ℝ) +
      ENNReal.ofReal (1 - (1 - η) * ∑ i : F, w i) • Measure.dirac z) := by
    rw [lintegral_add_measure, LMLExplore.lintegral_sum_smul_dirac]
    refine le_trans ?_ le_self_add
    rw [hSfdef, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (by linarith) (mul_nonneg (hw i) ENNReal.toReal_nonneg)]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← mul_assoc, ENNReal.ofReal_mul (hcw i), ENNReal.ofReal_toReal (hfin i)]
  have := hlow.trans hfP
  rw [ENNReal.ofReal_le_one] at this
  linarith

/-- One-step domination on a finite set of points: a function whose mean is at most `1` under
every finitely supported one-sided `1`-sub-Gaussian law is dominated there by a mixture of
exponentials with a mixing measure of mass at most `1`. Otherwise a separating functional gives a
finitely supported measure with exponential means below `1` under which the function has mean
above `1`, and the completion step makes it a member of the one-step null. -/
private lemma exists_le_expVec {f : ℝ → ℝ≥0∞}
    (hf : ∀ μ ∈ oneSidedSubgaussianNull 1, ∀ S : Finset ℝ, μ (↑S)ᶜ = 0 → ∫⁻ x, f x ∂μ ≤ 1)
    (hfin : ∀ x, f x ≠ ⊤) (F : Finset ℝ) :
    ∃ π : FiniteMeasure EReal, π.mass ≤ 1 ∧ (fun y : F ↦ (f y).toReal) ≤ expVec F π := by
  set C : Set (F → ℝ) := {v | ∃ π : FiniteMeasure EReal, π.mass ≤ 1 ∧ v ≤ expVec F π}
  -- the goal is, by definition of `C`, that the vector of the values of `f` lies in `C`
  change (fun y : F ↦ (f y).toReal) ∈ C
  by_contra hv₀
  obtain ⟨φ, u, hφ, hu⟩ := geometric_hahn_banach_closed_point (s := C)
    (convex_setOf_le_expVec F) (isClosed_setOf_le_expVec F) hv₀
  have hle0 : ∀ v : F → ℝ, v ≤ 0 → v ∈ C := fun v hv ↦
    ⟨0, by simp, fun y ↦ (hv y).trans (by simp [expVec])⟩
  have hu0 : 0 < u := by simpa using hφ 0 (hle0 0 le_rfl)
  set q : F → ℝ := fun i ↦ φ (fun j ↦ if i = j then 1 else 0) with hq
  have hφsum : ∀ v, φ v = ∑ i : F, v i * q i := fun v ↦ by
    simpa [smul_eq_mul] using LinearMap.pi_apply_eq_sum_univ (φ : (F → ℝ) →ₗ[ℝ] ℝ) v
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ by
    have hi : (fun j ↦ if i = j then (1 : ℝ) else 0) = Pi.single i 1 :=
      funext fun j ↦ by simp only [Pi.single_apply, @eq_comm _ j i]
    rw [hq]
    dsimp only
    rw [hi]
    exact LinearMap.apply_single_nonneg_of_forall_nonpos_lt (φ : (F → ℝ) →ₗ[ℝ] ℝ)
      (fun v hv ↦ hφ v (hle0 v hv)) i
  have hexp : ∀ l : ℝ, 0 ≤ l → ∑ i : F, Real.exp (l * i - l ^ 2 / 2) * q i < u := by
    intro l hl
    have := hφ _ ⟨⟨Measure.dirac (l : EReal), inferInstance⟩, by simp [FiniteMeasure.mass],
      le_of_eq (expVec_dirac F hl).symm⟩
    rwa [hφsum] at this
  have hpos : u < ∑ i : F, (f i).toReal * q i := by rw [← hφsum]; exact hu
  -- the separating functional, divided by `u`, is a measure with exponential means below `1`
  -- under which `f` has mean above `1`, which the completion step rules out
  refine not_one_lt_sum_mul_toReal_of_forall_lintegral_le_one hf hfin
    (w := fun i ↦ q i / u) (fun i ↦ div_nonneg (hq0 i) hu0.le) (fun l hl ↦ ?_) ?_
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_comm (q _)]
    exact (div_lt_one hu0).2 (hexp l hl)
  · simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, mul_comm (q _)]
    exact (one_lt_div hu0).2 hpos

/-- **One-step domination** for the one-sided `1`-sub-Gaussian null: a function `f : ℝ → ℝ≥0∞`,
measurable or not, whose mean is at most `1` under every finitely supported member of
`oneSidedSubgaussianNull 1` is dominated at every point `x` by a mixture
`∫ exp (l x - l ^ 2 / 2) ∂π(l)` of the exponentials, for a mixing measure `π` on `[0, ∞)` of mass
at most `1`. This is the one-sided `1`-sub-Gaussian case of [LRR26, Theorem 4.3], with validity
required only under the finitely supported laws. -/
theorem exists_le_lintegral_exp_of_forall_lintegral_le_one {f : ℝ → ℝ≥0∞}
    (hf : ∀ μ ∈ oneSidedSubgaussianNull 1, (∃ S : Finset ℝ, μ (↑S)ᶜ = 0) → ∫⁻ x, f x ∂μ ≤ 1) :
    ∃ π : Measure ℝ≥0, π univ ≤ 1 ∧ ∀ x, f x ≤
      ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * x - (l : ℝ) ^ 2 / 2)) ∂π := by
  replace hf : ∀ μ ∈ oneSidedSubgaussianNull 1, ∀ S : Finset ℝ, μ (↑S)ᶜ = 0 →
      ∫⁻ x, f x ∂μ ≤ 1 := fun μ hμ S hS ↦ hf μ hμ ⟨S, hS⟩
  have hfin : ∀ x, f x ≠ ⊤ := by
    intro x
    obtain ⟨μ, hμ, ⟨S, hS⟩, hpos⟩ := exists_mem_oneSidedSubgaussianNull_measure_singleton_pos x
    have h : f x * μ {x} ≤ 1 := (mul_measure_singleton_le_lintegral f x).trans (hf μ hμ S hS)
    intro htop
    rw [htop, ENNReal.top_mul hpos.ne'] at h
    exact absurd h (by simp)
  have hK := isCompact_setOfPred_finiteMeasure_le_of_compactSpace EReal 1
  set t : ℝ → Set (FiniteMeasure EReal) := fun x ↦
    {π | (f x).toReal ≤ ∫ l, expKernel l x ∂(π : Measure EReal)}
  have ht : ∀ x, IsClosed (t x) := fun x ↦ isClosed_le continuous_const
    (FiniteMeasure.continuous_integral_boundedContinuousFunction (expBCF x))
  have hfip : ∀ u : Finset ℝ,
      ({π : FiniteMeasure EReal | π.mass ≤ 1} ∩ ⋂ i ∈ u, t i).Nonempty := by
    intro u
    obtain ⟨π, hπ1, hπ⟩ := exists_le_expVec hf hfin u
    exact ⟨π, hπ1, Set.mem_iInter₂.2 fun x hx ↦ hπ ⟨x, hx⟩⟩
  obtain ⟨π, hπK, hπt⟩ := hK.inter_iInter_nonempty t ht hfip
  set g : EReal → ℝ≥0 := fun l ↦ l.toReal.toNNReal with hgdef
  have hg : Measurable g := measurable_real_toNNReal.comp measurable_ereal_toReal
  refine ⟨(π : Measure EReal).map g, ?_, fun x ↦ ?_⟩
  · rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ,
      ← FiniteMeasure.ennreal_mass]
    exact_mod_cast hπK
  · rw [lintegral_map (by fun_prop) hg]
    calc f x = ENNReal.ofReal (f x).toReal := (ENNReal.ofReal_toReal (hfin x)).symm
      _ ≤ ENNReal.ofReal (∫ l, expKernel l x ∂(π : Measure EReal)) :=
          ENNReal.ofReal_le_ofReal (Set.mem_iInter.1 hπt x)
      _ = ∫⁻ l, ENNReal.ofReal (expKernel l x) ∂(π : Measure EReal) :=
          ofReal_integral_eq_lintegral_ofReal (integrable_expKernel π x)
            (ae_of_all _ fun l ↦ expKernel_nonneg l x)
      _ ≤ _ := lintegral_mono fun l ↦ ENNReal.ofReal_le_ofReal (expKernel_le l x)

/-! ### Domination of e-processes -/

/-- A mixture of the exponentials with a mixing measure of mass at most `1` is finite. -/
private lemma lintegral_exp_ne_top {π : Measure ℝ≥0} (hπ : π univ ≤ 1) (y : ℝ) :
    ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * y - (l : ℝ) ^ 2 / 2)) ∂π ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal (Real.exp (y ^ 2 / 2)) ∂π) ?_
    (lintegral_mono fun l ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hπ)
  · nlinarith [sq_nonneg ((l : ℝ) - y)]

/-- **Domination by predictable products of mixtures** [EVR26, Note 12, Theorem 4]. Let `E` be a
process on `ℕ → ℝ` that only depends at time `n` on the `n` observations before `n`, with no
measurability, and whose mean at every bounded stopping time of `Filtration.piLT` is at most `1`
under every finitely supported member of the one-sided conditionally `1`-sub-Gaussian null. Then
`E` is dominated, at every time `n` and on every path `ω`, by
`∏ k < n, ∫ exp (l ω_k - l ^ 2 / 2) ∂π_k(l)`, for mixing measures `π k ω` on `[0, ∞)` of mass at
most `1` that depend only on the observations before `k`. No measurability of `π k` in the past
observations is asserted. -/
theorem exists_le_prod_lintegral_exp_of_forall_lintegral_le_one {E : ℕ → (ℕ → ℝ) → ℝ≥0∞}
    (hadapt : ∀ n, DependsOn (E n) (Iio n))
    (hE : ∀ Q ∈ condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k)
        Filtration.piLT, (∃ T : Finset (ℕ → ℝ), Q (↑T)ᶜ = 0) →
      ∀ τ : (ℕ → ℝ) → WithTop ℕ, IsStoppingTime Filtration.piLT τ →
        ∀ N : ℕ, (∀ ω, τ ω ≤ N) → ∫⁻ ω, stoppedValue E τ ω ∂Q ≤ 1) :
    ∃ π : ℕ → (ℕ → ℝ) → Measure ℝ≥0, (∀ n ω, π n ω univ ≤ 1) ∧
      (∀ n, DependsOn (π n) (Iio n)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n,
        ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * ω k - (l : ℝ) ^ 2 / 2)) ∂π k ω := by
  -- the one-step domination, with finitely supported laws written as sums of Dirac masses
  have hF (f : ℝ → ℝ≥0∞) (hf : ∀ (s : Finset ℝ) (p : ℝ → ℝ≥0∞),
      ∑ y ∈ s, p y • Measure.dirac y ∈ oneSidedSubgaussianNull 1 → ∑ y ∈ s, p y * f y ≤ 1) :
      ∃ π : {π : Measure ℝ≥0 // π univ ≤ 1},
        f ≤ fun x ↦ ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * x - (l : ℝ) ^ 2 / 2)) ∂π.val := by
    obtain ⟨π, hπ1, hπ⟩ := exists_le_lintegral_exp_of_forall_lintegral_le_one (f := f)
      fun μ hμ ⟨S, hS⟩ ↦ by
        rw [lintegral_eq_sum_of_measure_compl_eq_zero hS]
        simp_rw [mul_comm (f _)]
        refine hf S (fun y ↦ μ {y}) ?_
        rwa [← Measure.ae_mem_finset_iff.1 (mem_ae_iff.2 hS)]
    exact ⟨⟨π, hπ1⟩, hπ⟩
  obtain ⟨π, hπ, hle⟩ := exists_le_prod_of_forall_lintegral_le_one (ν := Measure.dirac 0)
    (fun π ↦ lintegral_exp_ne_top π.property) hF hadapt fun ω Q hQ τ hτ N hτN ↦ by
      -- the trees are continued by zeros, so that they are carried by finitely many paths
      refine hE Q ?_ hQ.exists_measure_compl_finset_eq_zero τ hτ N hτN
      have hmem := hQ.mem_sequentialNull
        (fun _ ↦ isProbabilityMeasure_of_mem_oneSidedSubgaussianNull)
        (subgaussianNull_subset_oneSidedSubgaussianNull 1 (dirac_zero_mem_subgaussianNull 1))
      simpa [sequentialNull_oneSidedSubgaussianNull_eq_condEVarNull 1 measurable_pi_apply]
        using hmem
  exact ⟨fun n ω ↦ (π n ω).val, fun n ω ↦ (π n ω).property,
    fun n ω ω' h ↦ congrArg Subtype.val (hπ n h), hle⟩

/-- **Domination of e-processes by predictable products of mixtures** [EVR26, Note 12,
Theorem 4]. Every e-process for the one-sided conditionally `1`-sub-Gaussian null and the
filtration `Filtration.piLT` is dominated, at every time `n` and on every path `ω`, by
`∏ k < n, ∫ exp (l ω_k - l ^ 2 / 2) ∂π_k(l)`, for mixing measures `π k ω` on `[0, ∞)` of mass at
most `1` that depend only on the observations before `k`. -/
theorem IsEProcess.exists_le_prod_lintegral_exp {E : ℕ → (ℕ → ℝ) → ℝ≥0∞}
    (hE : IsEProcess E Filtration.piLT
      (condEVarNull (subPsiBets (fun t ↦ t ^ 2 / 2) (Ici 0)) (fun k ω ↦ ω k) Filtration.piLT)) :
    ∃ π : ℕ → (ℕ → ℝ) → Measure ℝ≥0, (∀ n ω, π n ω univ ≤ 1) ∧
      (∀ n, DependsOn (π n) (Iio n)) ∧
      ∀ n ω, E n ω ≤ ∏ k ∈ Finset.range n,
        ∫⁻ l, ENNReal.ofReal (Real.exp ((l : ℝ) * ω k - (l : ℝ) ^ 2 / 2)) ∂π k ω :=
  exists_le_prod_lintegral_exp_of_forall_lintegral_le_one (fun n ↦ (hE.adapted n).dependsOn_of_piLT)
    fun _ hQ _ _ hτ _ hτN ↦ (hE.isEVar_stoppedValue_of_le hτ hτN).lintegral_le_one hQ

end ProbabilityTheory
