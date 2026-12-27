/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LMLExplore.SequentialLearning.Algorithm
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Stopping
import LMLExplore.MeasureTheory.Function.L2Space.Basic
import LMLExplore.MeasureTheory.Integral.RandomSum
import LMLExplore.Probability.Martingale.L2Convergence
import LMLExplore.Probability.Martingale.StoppedSum
import LMLExplore.Probability.Process.Stopping
import LMLExplore.SequentialLearning.Bandit.Feedback
import LMLExplore.SequentialLearning.Wald

/-!
# The noise of a bandit run: mean and second moment at a stopping time

Along a run of any algorithm against the stochastic bandit `ν`, under a finite measure, let `f a` be
a function of the feedback of the arm `a`, with values in a real Hilbert space, centered under
`ν a`. The sum `∑ t < τ, f (A t, Y t)` over the rounds before an almost surely finite stopping time
`τ` of `filtrationAction` is the noise of the run. The actions depend on the past feedbacks, but
this dependence does not appear in the first two moments of the noise. It has mean zero, and for
countably many arms its second moment is `∑ a, E[N_a(τ)] E_{ν a}[‖f a‖²]`, where `N_a(τ)` is the
number of rounds before `τ` at which the arm `a` is played. This is *Wald's second identity* for a
bandit run. The stopping time need not be bounded: it is enough that this sum is finite, for
instance that the functions `f a` are square integrable and `E[τ] < ∞` when there are finitely many
arms. These moments control the noise of a run in the second-order analysis of identification
[EVR26, Note 67].

## Main statements

* `Learning.IsAlgEnvSeq.memLp_two_sum_range_stoppingTime_bandit`,
  `Learning.IsAlgEnvSeq.integral_sum_range_stoppingTime_eq_zero_bandit`,
  `Learning.IsAlgEnvSeq.lintegral_enorm_sq_sum_range_stoppingTime_bandit`: for any measurable space
  of arms, if the expected sum over the rounds `t < τ` of the second moments of `f (A t, ·)` under
  `ν (A t)` is finite, the noise is square integrable, has mean zero, and this sum is its second
  moment.
* `Learning.IsAlgEnvSeq.lintegral_enorm_sq_sum_range_stoppingTime_eq_tsum_bandit`: for countably
  many arms, the second moment is `∑' a, E[N_a(τ)] E_{ν a}[‖f a‖²]`.
* `Learning.lintegral_sum_range_enorm_sq_ne_top_bandit`: for finitely many arms, square integrable
  functions `f a` and `E[τ] < ∞`, the expected sum of the second moments is finite, so that the
  statements above apply.
* `Learning.IsAlgEnvSeq.integral_norm_sq_sum_range_stoppingTime_eq_sum_bandit`,
  `Learning.IsAlgEnvSeq.integral_sq_sum_range_stoppingTime_eq_sum_bandit`: for finitely many arms,
  square integrable functions `f a` and `E[τ] < ∞`, the second moment as a real number, which is
  `∑ a, E[N_a(τ)] Var(f a)` for real functions `f a`.
* `Learning.IsAlgEnvSeq.measure_exists_le_enorm_sum_range_le_bandit`: *Kolmogorov's maximal
  inequality* for the noise. If the second moments of the functions `f a` are at most `v`, the
  probability that the norm of the noise is at least `x` after some number `m ≤ n` of rounds is at
  most `n v / x ^ 2`. The number `m` can be the time at which any stopping rule stops.

## Implementation notes

The moments of the noise are those of a sum of martingale increments up to a stopping time,
`MeasureTheory.IsStoppingTime.lintegral_enorm_sq_sum_range_of_condExp_eq_zero`. For infinitely many
arms and `E[τ] < ∞`, a common bound on the second moments of the functions `f a` is enough for the
expected sum of the second moments to be finite: this is
`MeasureTheory.lintegral_sum_range_toNat_le_mul`.

For a run in the bandit with seeds, the maximal inequality applies to the run without seeds given by
`Learning.IsAlgEnvSeq.exists_bandit_of_seededBandit`.

Adapted from `EValuesResearch/ForLMLExplore/SequentialLearning/BanditCentralLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the functions are real, the stopping time
is bounded and the second moment is bounded from above. The maximal inequality strengthens a bound
in `EValuesResearch/ForLMLExplore/SequentialLearning/Environments/SeededBandit/Step.lean` of the
same repository, for the noise at the time at which a stopping rule stops.

## References

* A. Wald, *On cumulative sums of random variables*, Ann. Math. Statist. 15 (1944).
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 67, *The second order of best-arm identification: adaptive proportions
  beat the optimal proportions*.
-/

public section

open MeasureTheory ProbabilityTheory Finset LMLExplore

open scoped ENNReal

namespace Learning

variable {𝓐 𝓨 Ω E : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {alg : Algorithm Unit 𝓐 𝓨} {ν : Kernel 𝓐 𝓨}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → 𝓐} {Y : ℕ → Ω → 𝓨} {τ : Ω → WithTop ℕ}
  [NormedAddCommGroup E] {f : 𝓐 × 𝓨 → E}

/-- **Finitely many arms and a stopping time of finite mean.** For finitely many arms, if `f (a, ·)`
is square integrable under `ν a` for every arm `a` and `E[τ] < ∞`, then the expected sum over the
rounds `t < τ` of the second moments of `f (A t, ·)` under `ν (A t)` is finite. -/
lemma lintegral_sum_range_enorm_sq_ne_top_bandit [Finite 𝓐] (A : ℕ → Ω → 𝓐)
    (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ∞)
    (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a)) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), ∫⁻ y, ‖f (A t ω, y)‖ₑ ^ 2 ∂(ν (A t ω)) ∂P ≠ ∞ := by
  -- a common bound on the second moments of the finitely many arms
  obtain ⟨C, hC⟩ := (Set.finite_range fun a ↦ (∫⁻ y, ‖f (a, y)‖ₑ ^ 2 ∂(ν a)).toNNReal).bddAbove
  have hC' (a : 𝓐) : ∫⁻ y, ‖f (a, y)‖ₑ ^ 2 ∂(ν a) ≤ C := by
    rw [← ENNReal.coe_toNNReal (hf2 a).lintegral_enorm_sq_ne_top]
    exact_mod_cast hC (Set.mem_range_self a)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hτ_int)
    (lintegral_sum_range_toNat_le_mul (ae_of_all _ fun ω t ↦ hC' (A t ω)) τ)

variable [IsMarkovKernel ν]

/-- The function `f (A t, Y t)` of round `t` is known when the action of round `t + 1` is chosen. -/
private lemma IsAlgEnvSeq.aestronglyMeasurable_comp_action_feedback_succ
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (hf : StronglyMeasurable f) (t : ℕ) :
    AEStronglyMeasurable[h.filtrationAction (t + 1)] (fun ω ↦ f (A t ω, Y t ω)) P :=
  (hf.comp_measurable
    (h.measurable_action_feedback_filtrationAction_of_lt t.lt_succ_self)).aestronglyMeasurable

variable [IsFiniteMeasure P]

/-- The expected sum of the conditional second moments of the `f (A t, Y t)` before `τ`, in terms of
the laws of the arms played. -/
private lemma IsAlgEnvSeq.lintegral_sum_range_condLExp_enorm_sq_bandit
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (hf : StronglyMeasurable f) :
    ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)),
        P⁻[fun ω ↦ ‖f (A t ω, Y t ω)‖ₑ ^ 2 | h.filtrationAction t] ω ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), ∫⁻ y, ‖f (A t ω, y)‖ₑ ^ 2 ∂(ν (A t ω)) ∂P := by
  have hce := ae_all_iff.2 fun t ↦
    h.condLExp_comp_action_feedback_bandit t (hf.eNorm.pow_const 2)
  exact lintegral_congr_ae (hce.mono fun ω hω ↦ sum_congr rfl fun t _ ↦ hω t)

section Hilbert

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On the event `{t < τ}`, the noise of round `t` is centered given the past and the action. -/
private lemma IsAlgEnvSeq.condExp_indicator_natCast_lt_eq_zero_bandit
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hf : StronglyMeasurable f) (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)),
      ∫⁻ y, ‖f (A t ω, y)‖ₑ ^ 2 ∂(ν (A t ω)) ∂P ≠ ∞) (t : ℕ) :
    P[{ω | (t : WithTop ℕ) < τ ω}.indicator (fun ω ↦ f (A t ω, Y t ω)) | h.filtrationAction t]
      =ᵐ[P] 0 := by
  have hL2 := hτ.memLp_two_indicator_natCast_lt hτ_top
    (h.aestronglyMeasurable_comp_action_feedback_succ hf)
    ((h.lintegral_sum_range_condLExp_enorm_sq_bandit hf).trans_ne hfin) t
  refine (h.condExp_indicator_comp_action_feedback_bandit (hτ.measurableSet_natCast_lt t) hf
    (hL2.integrable one_le_two)).trans (.of_forall fun ω ↦ ?_)
  simp [h0]

/-- **The noise of a bandit run at a stopping time is square integrable.** Along a run against the
stochastic bandit `ν`, under a finite measure, let `f`, with values in a real Hilbert space, be
strongly measurable, with `f (a, ·)` centered under `ν a` for every arm `a`, and let `τ` be an
almost surely finite stopping time of `h.filtrationAction`. If the expected sum over the rounds
`t < τ` of the second moments of `f (A t, ·)` under `ν (A t)` is finite, then
`∑ t < τ, f (A t, Y t)` is square integrable. -/
theorem IsAlgEnvSeq.memLp_two_sum_range_stoppingTime_bandit
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hf : StronglyMeasurable f) (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)),
      ∫⁻ y, ‖f (A t ω, y)‖ₑ ^ 2 ∂(ν (A t ω)) ∂P ≠ ∞) :
    MemLp (fun ω ↦ ∑ t ∈ range (ENat.toNat (τ ω)), f (A t ω, Y t ω)) 2 P :=
  hτ.memLp_two_sum_range_of_condExp_eq_zero hτ_top
    (h.aestronglyMeasurable_comp_action_feedback_succ hf)
    (h.condExp_indicator_natCast_lt_eq_zero_bandit hτ hτ_top hf h0 hfin)
    ((h.lintegral_sum_range_condLExp_enorm_sq_bandit hf).trans_ne hfin)

/-- **The noise of a bandit run at a stopping time has mean zero.** Along a run against the
stochastic bandit `ν`, under a finite measure, let `f`, with values in a real Hilbert space, be
strongly measurable, with `f (a, ·)` centered under `ν a` for every arm `a`, and let `τ` be an
almost surely finite stopping time of `h.filtrationAction`. If the expected sum over the rounds
`t < τ` of the second moments of `f (A t, ·)` under `ν (A t)` is finite, then
`E[∑ t < τ, f (A t, Y t)] = 0`. -/
theorem IsAlgEnvSeq.integral_sum_range_stoppingTime_eq_zero_bandit
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hf : StronglyMeasurable f) (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)),
      ∫⁻ y, ‖f (A t ω, y)‖ₑ ^ 2 ∂(ν (A t ω)) ∂P ≠ ∞) :
    ∫ ω, ∑ t ∈ range (ENat.toNat (τ ω)), f (A t ω, Y t ω) ∂P = 0 :=
  hτ.integral_sum_range_eq_zero_of_condExp_eq_zero hτ_top
    (h.aestronglyMeasurable_comp_action_feedback_succ hf)
    (h.condExp_indicator_natCast_lt_eq_zero_bandit hτ hτ_top hf h0 hfin)
    ((h.lintegral_sum_range_condLExp_enorm_sq_bandit hf).trans_ne hfin)

/-- **Wald's second identity for a bandit run.** Along a run against the stochastic bandit `ν`,
under a finite measure, let `f`, with values in a real Hilbert space, be strongly measurable, with
`f (a, ·)` centered under `ν a` for every arm `a`, and let `τ` be an almost surely finite stopping
time of `h.filtrationAction`. If the expected sum over the rounds `t < τ` of the second moments of
`f (A t, ·)` under `ν (A t)` is finite, it is the second moment of `∑ t < τ, f (A t, Y t)`. -/
theorem IsAlgEnvSeq.lintegral_enorm_sq_sum_range_stoppingTime_bandit
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hf : StronglyMeasurable f) (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0)
    (hfin : ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)),
      ∫⁻ y, ‖f (A t ω, y)‖ₑ ^ 2 ∂(ν (A t ω)) ∂P ≠ ∞) :
    ∫⁻ ω, ‖∑ t ∈ range (ENat.toNat (τ ω)), f (A t ω, Y t ω)‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∑ t ∈ range (ENat.toNat (τ ω)), ∫⁻ y, ‖f (A t ω, y)‖ₑ ^ 2 ∂(ν (A t ω)) ∂P := by
  have hsum := h.lintegral_sum_range_condLExp_enorm_sq_bandit (τ := τ) hf
  rw [← hsum]
  exact hτ.lintegral_enorm_sq_sum_range_of_condExp_eq_zero hτ_top
    (h.aestronglyMeasurable_comp_action_feedback_succ hf)
    (h.condExp_indicator_natCast_lt_eq_zero_bandit hτ hτ_top hf h0 hfin) (hsum.trans_ne hfin)

/-- **Wald's second identity for a bandit run with countably many arms.** Along a run against the
stochastic bandit `ν` with countably many arms, under a finite measure, let `f`, with values in a
real Hilbert space, be strongly measurable, with `f (a, ·)` centered under `ν a` for every arm `a`,
and let `τ` be an almost surely finite stopping time of `h.filtrationAction`. If
`∑' a, E[N_a(τ)] E_{ν a}[‖f (a, ·)‖ ^ 2]` is finite, where `N_a(τ)` is the number of rounds before
`τ` at which the arm `a` is played, it is the second moment of `∑ t < τ, f (A t, Y t)`. -/
theorem IsAlgEnvSeq.lintegral_enorm_sq_sum_range_stoppingTime_eq_tsum_bandit [Countable 𝓐]
    [MeasurableSingletonClass 𝓐] [DecidableEq 𝓐]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (hf : StronglyMeasurable f) (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0)
    (hfin : ∑' a, (∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P) *
      ∫⁻ y, ‖f (a, y)‖ₑ ^ 2 ∂(ν a) ≠ ∞) :
    ∫⁻ ω, ‖∑ t ∈ range (ENat.toNat (τ ω)), f (A t ω, Y t ω)‖ₑ ^ 2 ∂P =
      ∑' a, (∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P) *
        ∫⁻ y, ‖f (a, y)‖ₑ ^ 2 ∂(ν a) := by
  have hsum := tsum_lintegral_pullCount_mul (P := P) h.measurable_action
    hτ.measurable_toNat fun a ↦ ∫⁻ y, ‖f (a, y)‖ₑ ^ 2 ∂(ν a)
  exact (h.lintegral_enorm_sq_sum_range_stoppingTime_bandit hτ hτ_top hf h0
    (hsum.symm.trans_ne hfin)).trans hsum.symm

/-- **Wald's second identity for a bandit run with finitely many arms.** Along a run against the
stochastic bandit `ν` with finitely many arms, under a finite measure, let `f`, with values in a
real Hilbert space, be strongly measurable, with `f (a, ·)` square integrable and centered under
`ν a` for every arm `a`, and let `τ` be a stopping time of `h.filtrationAction` with `E[τ] < ∞`.
Then `E[‖∑ t < τ, f (A t, Y t)‖ ^ 2] = ∑ a, E[N_a(τ)] E_{ν a}[‖f (a, ·)‖ ^ 2]`, where `N_a(τ)` is
the number of rounds before `τ` at which the arm `a` is played. -/
theorem IsAlgEnvSeq.integral_norm_sq_sum_range_stoppingTime_eq_sum_bandit [Fintype 𝓐]
    [MeasurableSingletonClass 𝓐] [DecidableEq 𝓐]
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ∞)
    (hf : StronglyMeasurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) :
    ∫ ω, ‖∑ t ∈ range (ENat.toNat (τ ω)), f (A t ω, Y t ω)‖ ^ 2 ∂P =
      ∑ a, (∫ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ) ∂P) *
        ∫ y, ‖f (a, y)‖ ^ 2 ∂(ν a) := by
  have hτ_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    ae_ne_top_of_lintegral_toENNReal_ne_top hτ.measurable'.aemeasurable hτ_int
  have hfin := lintegral_sum_range_enorm_sq_ne_top_bandit A hτ_int hf2
  have hN (a : 𝓐) : ∫⁻ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) ∂P ≠ ∞ :=
    ne_top_of_le_ne_top hτ_int (lintegral_mono fun ω ↦ natCast_pullCount_toNat_le a (τ ω) ω)
  have hNm (a : 𝓐) : Measurable fun ω ↦ (pullCount A a (ENat.toNat (τ ω)) ω : ℝ≥0∞) :=
    measurable_from_nat.comp (measurable_pullCount_comp h.measurable_action hτ.measurable_toNat a)
  refine (h.memLp_two_sum_range_stoppingTime_bandit hτ hτ_top hf h0
    hfin).aestronglyMeasurable.integral_norm_sq_eq_toReal_lintegral_enorm_sq.trans ?_
  rw [h.lintegral_enorm_sq_sum_range_stoppingTime_bandit hτ hτ_top hf h0 hfin,
    ← sum_lintegral_pullCount_mul (P := P) h.measurable_action hτ.measurable_toNat
      fun a ↦ ∫⁻ y, ‖f (a, y)‖ₑ ^ 2 ∂(ν a),
    ENNReal.toReal_sum fun a _ ↦
      ENNReal.mul_ne_top (hN a) (hf2 a).lintegral_enorm_sq_ne_top]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul,
    ← (hf2 a).aestronglyMeasurable.integral_norm_sq_eq_toReal_lintegral_enorm_sq,
    ← integral_toReal (hNm a).aemeasurable (by simp)]
  simp

/-- **Kolmogorov's maximal inequality for the noise of a bandit run.** Along a run against the
stochastic bandit `ν`, under a finite measure `P`, let `f`, with values in a real Hilbert space, be
strongly measurable, with `f (a, ·)` centered under `ν a` and of second moment at most `v`, for
every arm `a`. For `x ≠ 0`, the measure of the event that the norm of `∑ t < m, f (A t, Y t)` is at
least `x` for some `m ≤ n` is at most `n v / x ^ 2`, times the mass of `P`. -/
theorem IsAlgEnvSeq.measure_exists_le_enorm_sum_range_le_bandit
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P) (hf : StronglyMeasurable f)
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) {v : ℝ≥0∞}
    (hv : ∀ a, ∫⁻ y, ‖f (a, y)‖ₑ ^ 2 ∂(ν a) ≤ v) (n : ℕ) {x : ℝ≥0∞} (hx : x ≠ 0) :
    P {ω | ∃ m ≤ n, x ≤ ‖∑ t ∈ range m, f (A t ω, Y t ω)‖ₑ} ≤ n * v * P Set.univ / x ^ 2 := by
  refine (measure_exists_le_enorm_sum_range_le_of_condExp_eq_zero
    (h.aestronglyMeasurable_comp_action_feedback_succ hf) (fun t ↦ ?_) n hx).trans ?_
  · -- the noise of round `t` is centered given the past and the action
    by_cases hint : Integrable (fun ω ↦ f (A t ω, Y t ω)) P
    · exact (h.condExp_comp_action_feedback_bandit t hf hint).trans
        (.of_forall fun ω ↦ by simp [h0])
    · exact .of_eq (condExp_of_not_integrable hint)
  · gcongr
    -- its second moment is at most `v`, times the mass of `P`
    have h1 (t : ℕ) : ∫⁻ ω, ‖f (A t ω, Y t ω)‖ₑ ^ 2 ∂P ≤ v * P Set.univ := by
      rw [← lintegral_condLExp (h.filtrationAction.le t), lintegral_congr_ae
        (h.condLExp_comp_action_feedback_bandit t (hf.eNorm.pow_const 2)), ← lintegral_const]
      exact lintegral_mono fun ω ↦ hv (A t ω)
    exact (sum_le_card_nsmul _ _ _ fun t _ ↦ h1 t).trans_eq (by simp [mul_assoc])

end Hilbert

/-- **Wald's second identity for real functions and finitely many arms.** Along a run against the
stochastic bandit `ν` with finitely many arms, under a finite measure, let `f` be a real measurable
function with `f (a, ·)` square integrable and centered under `ν a` for every arm `a`, and let `τ`
be a stopping time of `h.filtrationAction` with `E[τ] < ∞`. Then
`E[(∑ t < τ, f (A t, Y t)) ^ 2] = ∑ a, E[N_a(τ)] Var(f (a, ·))`, where `N_a(τ)` is the number of
rounds before `τ` at which the arm `a` is played. -/
theorem IsAlgEnvSeq.integral_sq_sum_range_stoppingTime_eq_sum_bandit [Fintype 𝓐]
    [MeasurableSingletonClass 𝓐] [DecidableEq 𝓐] {f : 𝓐 × 𝓨 → ℝ}
    (h : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hτ : IsStoppingTime h.filtrationAction τ) (hτ_int : ∫⁻ ω, ENat.toENNReal (τ ω) ∂P ≠ ∞)
    (hf : Measurable f) (hf2 : ∀ a, MemLp (fun y ↦ f (a, y)) 2 (ν a))
    (h0 : ∀ a, ∫ y, f (a, y) ∂(ν a) = 0) :
    ∫ ω, (∑ t ∈ range (ENat.toNat (τ ω)), f (A t ω, Y t ω)) ^ 2 ∂P =
      ∑ a, (∫ ω, (pullCount A a (ENat.toNat (τ ω)) ω : ℝ) ∂P) * Var[fun y ↦ f (a, y); ν a] := by
  simp_rw [variance_of_integral_eq_zero (hf2 _).aemeasurable (h0 _)]
  simpa only [Real.norm_eq_abs, sq_abs] using
    h.integral_norm_sq_sum_range_stoppingTime_eq_sum_bandit hτ hτ_int hf.stronglyMeasurable hf2 h0

end Learning
