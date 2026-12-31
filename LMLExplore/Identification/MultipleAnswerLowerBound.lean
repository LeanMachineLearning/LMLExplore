/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.SampleComplexity
public import LMLExplore.Identification.Task.CorrectnessOnStop
public import LMLExplore.Identification.Task.Minimax
public import LMLExplore.SequentialLearning.HistoryDensity
public import LMLExplore.SequentialLearning.WeakLaw
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.Geometry.Convex.ConvexSpace.Defs
import LMLExplore.MeasureTheory.Integral.Scheffe

/-!
# The lower bound of identification with several correct answers

Let `θ` be an admissible model of an identification task with finitely many correct answers. For
every family of algorithms `A δ` that are `δ`-correct when they stop,
`liminf_{δ → 0} E_θ[τ_δ] / log (1 / δ) ≥ T*(θ)`, where
`T*(θ)⁻¹ = max_{i ∈ i*(θ)} D(θ, ¬i)` [DK19, Theorem 1]. When `θ` has a single correct answer this
is the lower bound of Garivier and Kaufmann
(`IdentTask.IsDeltaCorrect.charTime_mul_ofReal_log_le_expectedStoppingTime` in
`Identification/LowerBound.lean`), which follows from the transportation lemma: the algorithm
answers `i` with probability at least `1 - δ` at `θ` and at most `δ` at every alternative to `i`.
With several correct answers the algorithm may split its probability among them, and a bound on
the expected stopping time from the divergence of the laws of the stopped history loses a factor
of the number of answers. Degenne and Koolen replace it by a bound in probability: the algorithm
cannot stop before `T = (1 - η) T*(θ) log (1 / δ)` with any answer `i`, except with a probability
tending to `0`.

The alternatives to a correct answer `i` are combined into a mixture. By the minimax theorem
(`IdentTask.exists_forall_sum_klDiv_lt_of_answerValue_lt`), for every `d > D(θ, ¬i)` there is a
finitely supported distribution `q` on the alternatives to `i` with
`E_{λ ∼ q}[KL(ν_a(θ), ν_a(λ))] < d` for every arm `a`. Whatever the arms it pulls, the weighted
log-likelihood ratio `Λ_n = ∑_{t < n} E_{λ ∼ q}[log (dν_{A_t}(θ) / dν_{A_t}(λ))(Y_t)]` then grows at
most like `d n`, up to deviations which are `o(n)` uniformly over the algorithms by the weak law of
large numbers along bandit runs
(`LMLExplore.eventually_measure_exists_le_mul_lt_sum_sub_integral_le`).
The change of measure towards the mixture
(`Learning.setLIntegral_stoppedHistMeasure_bandit_le`) bounds the probability that the algorithm
stops by `T` with the answer `i` by `e^γ δ + P_θ(∃ n ≤ T, Λ_n > γ)`: the first term is the error
of the algorithm on the alternatives, which do not have `i` as a correct answer. For
`γ = (d + ε) T` and `T ≈ c log (1 / δ)` with `c (d + ε) < 1`, both terms tend to `0`. Summing
over the correct answers, `A δ` stops by `T` with probability tending to `0`, and
`E_θ[τ_δ] ≥ T (1 - P_θ(τ_δ ≤ T))`.

The bound in probability says more than the bound on the expected stopping time. It is uniform over
the algorithms that are `δ`-correct when they stop, and if `T*(θ) < ∞` and the expected stopping
time has the optimal first order `T*(θ) log (1 / δ)`, it implies that `τ_δ / log (1 / δ)` converges
to `T*(θ)` in mean: the stopping time concentrates around its expectation.

Degenne and Koolen assume sub-Gaussian arms, under which the log-likelihood ratios of exponential
families concentrate by the Hoeffding–Azuma inequality. Here the arm laws are arbitrary: the weak
law only needs the integrability of the log-likelihood ratios, which follows from the finiteness of
the relative entropies to the alternatives in the support of `q`.

## Main statements

* `IdentTask.IsDeltaCorrectOnStop.histOutputMeasure_le_add`: for an algorithm `δ`-correct when it
  stops and a finitely supported distribution `q` on the alternatives to `i`, with
  `ν_a(θ) ≪ ν_a(λ)` for every arm `a` and every `λ` in the support of `q`, the probability of
  stopping by `T` with the answer `i` is at most `e^γ δ` plus the probability that the weighted
  log-likelihood ratio exceeds `γ` before `T` [DK19, Proposition 18, Lemma 19].
* `IdentTask.klDiv_ne_top_of_sum_lt`, `IdentTask.sum_sum_mul_llr_le_add`: if
  `E_{λ ∼ q}[KL(ν_a(θ), ν_a(λ))] < d` on every arm, the models of the support of `q` are at finite
  divergence from `θ`, and the weighted log-likelihood ratio after `n` rounds is at most `d n` plus
  centred sums.
* `IdentTask.eventually_measure_exists_le_lt_sum_sum_mul_llr_le`: then, uniformly over the
  algorithms, the weighted log-likelihood ratio exceeds `(d + ε) T` before `T` with probability
  tending to `0`.
* `IdentTask.IsDeltaCorrectOnStop.histOutputMeasure_le_add_sum`: for an algorithm `δ`-correct when
  it stops, the probability of stopping by `T` is at most `δ` plus the sum over the correct answers
  `i` of the probability of stopping by `T` with the answer `i`.
* `IdentTask.eventually_forall_histOutputMeasure_stop_le_le_of_finite`: for every `c < T*(θ)`, the
  probability of stopping by `c log (1 / δ)` tends to `0` as `δ → 0`, uniformly over the algorithms
  that are `δ`-correct when they stop.
* `IdentTask.eventually_mul_ofReal_log_le_expectedStoppingTime_of_finite`: **the lower bound with
  several correct answers** [DK19, Theorem 1]: for algorithms `δ`-correct when they stop and every
  `c < T*(θ)`, `c log (1 / δ) ≤ E_θ[τ_δ]` for all small enough `δ`.
* `IdentTask.tendsto_expectedStoppingTime_div_log_of_finite`: asymptotic optimality from a matching
  upper bound, for models with finitely many correct answers.
* `IdentTask.tendsto_integral_abs_stoppingTime_div_log_sub_of_finite`: if moreover `T*(θ) < ∞`,
  under such an upper bound `τ_δ / log (1 / δ)` converges to `T*(θ)` in mean.

## Implementation notes

The convergence of the stopping time in mean is adapted from
`EValuesResearch/Results/SecondOrderIdentification/DualWeightsLimit.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where it is a step of the proof of a
second-order lower bound, for square-integrable log-likelihood ratios and a single correct answer.

## References

* [DK19] R. Degenne and W. M. Koolen, *Pure exploration with multiple correct answers*,
  NeurIPS 2019, Theorem 1, and supplementary material, Appendix C, Proposition 18 and Lemma 19.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Finset Filter Topology Convexity

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {α Θ ℐ 𝓨 : Type*} [Fintype α] {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} {mℐ : MeasurableSpace ℐ}

namespace IdentTask

variable [MeasurableSingletonClass ℐ] {task : IdentTask α Θ ℐ 𝓨} {A : IdentAlg Unit α 𝓨 ℐ}
  {θ : Θ} {i : ℐ} {δ : ℝ}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- The probability that `A` stops after at most `T` rounds with the answer `i` is the integral,
under the law of the stopped history, of the probability of `i` under the output rule, on the
stopped histories of at most `T` rounds of the stopping rule. -/
private lemma histOutputMeasure_stop_le_eq (env : Environment Unit α 𝓨) (T : ℕ) :
    histOutputMeasure A env {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T ∧ p.2 = i} =
      ∫⁻ x in A.stopSet, {x : Σ n : ℕ, Hist Unit α 𝓨 n | x.1 ≤ T}.indicator
        (fun x ↦ A.output x {i}) x ∂stoppedHistMeasure A.alg env A.stopSet := by
  have hE : MeasurableSet
      {p : (Σ n : ℕ, Hist Unit α 𝓨 n) × ℐ | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T ∧ p.2 = i} :=
    (measurable_fst A.measurableSet_stopSet).inter <|
      (measurable_fst (measurableSet_sigma_fst_le T)).inter
        (measurable_snd (measurableSet_singleton i))
  rw [histOutputMeasure_eq_setLIntegral hE fun p hp ↦ hp.1]
  refine setLIntegral_congr_fun A.measurableSet_stopSet fun x hx ↦ ?_
  by_cases hT : x.1 ≤ T <;> simp [hx, hT]

omit [Fintype α] [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] in
/-- Along the canonical run, the event that the stopped history has at most `T` rounds and a
weighted sum `Λ` of a function `g` of its rounds above `γ` is the event that for some `n ≤ T` the
algorithm stops after `n` rounds with `∑_{t < n} g(A_t, Y_t) > γ`. -/
private lemma stoppedHistMeasure_le_measure_exists (env : Environment Unit α 𝓨) {g : α → 𝓨 → ℝ}
    (hg : Measurable (Function.uncurry g)) (T : ℕ) (γ : ℝ) :
    stoppedHistMeasure A.alg env A.stopSet (A.stopSet ∩ {x | γ < ∑ t, g (x.2 t).action
      (x.2 t).feedback} ∩ {x | x.1 ≤ T}) ≤
      trajMeasure A.alg env
        {ω | ∃ n ≤ T, γ < ∑ t ∈ range n, g (IT.action t ω) (IT.feedback t ω)} := by
  have hseq := IT.isAlgEnvSeq_trajMeasure A.alg env
  have hΛ : Measurable fun x : Σ n : ℕ, Hist Unit α 𝓨 n ↦ ∑ t, g (x.2 t).action (x.2 t).feedback :=
    measurable_sigma_sum_round hg
  have hB : MeasurableSet (A.stopSet ∩ {x : Σ n : ℕ, Hist Unit α 𝓨 n |
      γ < ∑ t, g (x.2 t).action (x.2 t).feedback} ∩ {x | x.1 ≤ T}) :=
    (A.measurableSet_stopSet.inter (measurableSet_lt measurable_const hΛ)).inter
      (measurableSet_sigma_fst_le T)
  rw [← (hseq.hasLaw_stoppedValue_sigmaHistory A.measurableSet_stopSet).map_eq,
    ← IdentAlg.stoppingTime_def, ← IdentAlg.stoppedHist_def,
    Measure.map_apply (A.measurable_stoppedHist hseq.measurable_obs hseq.measurable_action
      hseq.measurable_feedback) hB]
  refine measure_mono fun ω ⟨⟨hS, hγ⟩, hT⟩ ↦ ?_
  -- the algorithm stops after `n = τ ω` rounds, and the stopped history is the `n`-round history
  have hne := IdentAlg.stoppedHist_mem_stopSet_iff.1 hS
  refine ⟨ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω),
    ENat.toNat_le_of_le_natCast (IdentAlg.stoppedHist_mem_stopSet_and_fst_le_iff.1 ⟨hS, hT⟩), ?_⟩
  rw [Set.mem_ofPred_eq, IdentAlg.sum_stoppedHist_eq_sum_range hne
    fun r ↦ g r.action r.feedback] at hγ
  simpa using hγ

omit [Fintype α] in
/-- **The probability of stopping early with a correct answer** [DK19, Proposition 18, Lemma 19].
Let `A` be `δ`-correct when it stops and let `q` be a finitely supported distribution on the
alternatives to the answer `i`, with `ν_a(θ) ≪ ν_a(λ)` for every `λ` in its support. For every
horizon `T` and every `γ`, the probability that `A` stops at `θ` after at most `T` rounds with the
answer `i` is at most `e^γ δ` plus the probability that the weighted log-likelihood ratio
`∑_{t < n} E_{λ ∼ q}[log (dν_{A_t}(θ) / dν_{A_t}(λ))(Y_t)]` exceeds `γ` for some `n ≤ T`. -/
theorem IsDeltaCorrectOnStop.histOutputMeasure_le_add [Countable α]
    (hA : task.IsDeltaCorrectOnStop A δ) {q : StdSimplex ℝ Θ}
    (hq : ↑q.weights.support ⊆ task.alt i)
    (hac : ∀ θ' ∈ q.weights.support, ∀ a, task.ν θ a ≪ task.ν θ' a) (T : ℕ) (γ : ℝ) :
    histOutputMeasure A (Environment.bandit (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T ∧ p.2 = i} ≤
      ENNReal.ofReal (Real.exp γ) * ENNReal.ofReal δ +
        trajMeasure A.alg (Environment.bandit (task.ν θ)) {ω | ∃ n ≤ T, γ < ∑ t ∈ range n,
          ∑ θ' ∈ q.weights.support, q.weights θ' *
            llr (task.ν θ (IT.action t ω)) (task.ν θ' (IT.action t ω)) (IT.feedback t ω)} := by
  set L := {x : Σ n : ℕ, Hist Unit α 𝓨 n | x.1 ≤ T} with hL_def
  have hL : MeasurableSet L := measurableSet_sigma_fst_le T
  set φ := L.indicator fun x ↦ A.output x {i} with hφ_def
  have hφ : Measurable φ :=
    (A.output.measurable_coe (measurableSet_singleton i)).indicator hL
  -- the weighted log-likelihood ratio of one observation
  set g : α → 𝓨 → ℝ := fun a y ↦ ∑ θ' ∈ q.weights.support, q.weights θ' *
    llr (task.ν θ a) (task.ν θ' a) y with hg
  have hgm : Measurable (Function.uncurry g) :=
    measurable_sum_mul_llr (task.ν θ) task.ν q.weights.support q.weights
  rw [histOutputMeasure_stop_le_eq]
  refine (Learning.setLIntegral_stoppedHistMeasure_bandit_le (fun θ' _ ↦ q.nonneg θ')
    q.sum_support_weights_eq_one (fun θ' ↦ task.ν θ') hac A.measurableSet_stopSet hφ γ).trans
    (add_le_add ?_ ?_)
  · -- at the alternatives, the algorithm stops with the answer `i` with probability at most `δ`
    gcongr
    calc ∑ θ' ∈ q.weights.support, ENNReal.ofReal (q.weights θ') *
          ∫⁻ x in A.stopSet, φ x ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ'))
            A.stopSet
    _ ≤ ∑ θ' ∈ q.weights.support, ENNReal.ofReal (q.weights θ') * ENNReal.ofReal δ := by
        refine Finset.sum_le_sum fun θ' hθ' ↦ ?_
        gcongr
        have h_alt := hq hθ'
        rw [hφ_def, ← histOutputMeasure_stop_le_eq]
        have h_le := hA.measureReal_histOutputMeasure_le h_alt
        refine (measure_mono (s := {p : (Σ n : ℕ, Hist Unit α 𝓨 n) × ℐ |
          p.1 ∈ A.stopSet ∧ p.1.1 ≤ T ∧ p.2 = i}) (t := {p | p.1 ∈ A.stopSet ∧ p.2 = i})
          fun p hp ↦ ⟨hp.1, hp.2.2⟩).trans ?_
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
          (measureReal_nonneg.trans h_le)).2 h_le
    _ = ENNReal.ofReal δ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun θ' _ ↦ q.nonneg θ',
          q.sum_support_weights_eq_one, ENNReal.ofReal_one, one_mul]
  · -- the remaining event is the deviation of the log-likelihood ratio before `T`
    calc ∫⁻ x in A.stopSet ∩ {x | γ < ∑ t, ∑ θ' ∈ q.weights.support, q.weights θ' *
          llr (task.ν θ (x.2 t).action) (task.ν θ' (x.2 t).action) (x.2 t).feedback}, φ x
          ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet
    _ ≤ ∫⁻ x in A.stopSet ∩ {x | γ < ∑ t, g (x.2 t).action (x.2 t).feedback}, L.indicator 1 x
          ∂stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet :=
        lintegral_mono fun x ↦ Set.indicator_le_indicator prob_le_one
    _ = stoppedHistMeasure A.alg (Environment.bandit (task.ν θ)) A.stopSet
          (A.stopSet ∩ {x | γ < ∑ t, g (x.2 t).action (x.2 t).feedback} ∩ L) := by
        rw [lintegral_indicator_one hL, Measure.restrict_apply hL, Set.inter_comm L]
    _ ≤ _ := stoppedHistMeasure_le_measure_exists _ hgm T γ

omit [Fintype α] [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] in
/-- **The probability of stopping early.** Let `A` be `δ`-correct when it stops and let the
admissible model `θ` have finitely many correct answers. The probability that `A` stops at `θ` after
at most `T` rounds is at most `δ` plus the sum over the correct answers `i` of the probability that
it stops after at most `T` rounds with the answer `i`. -/
theorem IsDeltaCorrectOnStop.histOutputMeasure_le_add_sum (hA : task.IsDeltaCorrectOnStop A δ)
    (hθ : θ ∈ task.M) (hfin : (task.correct θ).Finite) (T : ℕ) :
    histOutputMeasure A (Environment.bandit (task.ν θ)) {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T} ≤
      ENNReal.ofReal δ + ∑ i ∈ hfin.toFinset, histOutputMeasure A
        (Environment.bandit (task.ν θ)) {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T ∧ p.2 = i} := by
  have h_bad := isDeltaCorrectOnStop_iff.1 hA θ hθ
  have h_sub : {p : (Σ n : ℕ, Hist Unit α 𝓨 n) × ℐ | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T} ⊆
      {p | p.1 ∈ A.stopSet ∧ p.2 ∉ task.correct θ} ∪
        ⋃ i ∈ hfin.toFinset, {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ T ∧ p.2 = i} := by
    rintro p ⟨hS, hT⟩
    by_cases hc : p.2 ∈ task.correct θ
    · exact Or.inr (Set.mem_biUnion (hfin.mem_toFinset.2 hc) ⟨hS, hT, rfl⟩)
    · exact Or.inl ⟨hS, hc⟩
  refine (measure_mono h_sub).trans ((measure_union_le _ _).trans (add_le_add ?_
    (measure_biUnion_finset_le _ _)))
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (measureReal_nonneg.trans h_bad)).2 h_bad

omit [Fintype α] [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] in
/-- If a finitely supported distribution `q` of models has `E_{λ ∼ q}[KL(ν_a(θ), ν_a(λ))] < d` on
the arm `a`, every model of its support is at finite divergence from `θ` on the arm `a`. -/
lemma klDiv_ne_top_of_sum_lt {q : StdSimplex ℝ Θ} {a : α} {d : ℝ≥0}
    (hqd : ∑ θ' ∈ q.weights.support, ENNReal.ofReal (q.weights θ') *
      klDiv (task.ν θ a) (task.ν θ' a) < d) {θ' : Θ} (hθ' : θ' ∈ q.weights.support) :
    klDiv (task.ν θ a) (task.ν θ' a) ≠ ∞ := by
  have hpos : 0 < q.weights θ' := (q.nonneg θ').lt_of_ne' (Finsupp.mem_support_iff.1 hθ')
  have h_le := (Finset.single_le_sum (f := fun θ' ↦ ENNReal.ofReal (q.weights θ') *
    klDiv (task.ν θ a) (task.ν θ' a)) (fun _ _ ↦ bot_le) hθ').trans_lt hqd
  intro h_top
  rw [h_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne'] at h_le
  exact (not_top_lt h_le).elim

omit [Fintype α] [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] in
/-- If a finitely supported distribution `q` of models has `E_{λ ∼ q}[KL(ν_a(θ), ν_a(λ))] < d` on
the arm `a`, the mean under `ν_a(θ)` of the weighted log-likelihood ratio
`y ↦ E_{λ ∼ q}[log (dν_a(θ) / dν_a(λ))(y)]` is at most `d`. -/
private lemma integral_sum_mul_llr_le_of_sum_lt {q : StdSimplex ℝ Θ} {a : α} {d : ℝ≥0}
    (hqd : ∑ θ' ∈ q.weights.support, ENNReal.ofReal (q.weights θ') *
      klDiv (task.ν θ a) (task.ν θ' a) < d) :
    ∫ y, ∑ θ' ∈ q.weights.support, q.weights θ' * llr (task.ν θ a) (task.ν θ' a) y
      ∂task.ν θ a ≤ d := by
  have hkl (θ' : Θ) (hθ' : θ' ∈ q.weights.support) := klDiv_ne_top_of_sum_lt hqd hθ'
  rw [integral_finsetSum _ fun θ' hθ' ↦ ((klDiv_ne_top_iff.1 (hkl θ' hθ')).2).const_mul _]
  -- the means of the log-likelihood ratios are the relative entropies
  have h_eq : ∑ θ' ∈ q.weights.support, ∫ y, q.weights θ' * llr (task.ν θ a) (task.ν θ' a) y
      ∂task.ν θ a = (∑ θ' ∈ q.weights.support, ENNReal.ofReal (q.weights θ') *
        klDiv (task.ν θ a) (task.ν θ' a)).toReal := by
    rw [ENNReal.toReal_sum fun θ' hθ' ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl θ' hθ')]
    refine Finset.sum_congr rfl fun θ' hθ' ↦ ?_
    rw [integral_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (q.nonneg θ'),
      toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.1 (hkl θ' hθ')).1 (by simp)]
  rw [h_eq]
  exact ENNReal.toReal_le_coe_of_le_coe hqd.le

omit [Fintype α] [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] in
/-- If a finitely supported distribution `q` of models has `E_{λ ∼ q}[KL(ν_a(θ), ν_a(λ))] < d` on
every arm `a`, then along every sequence of arms `x` and observations `y`, the weighted
log-likelihood ratio `∑_{t < n} E_{λ ∼ q}[log (dν_{x_t}(θ) / dν_{x_t}(λ))(y_t)]` is at most `d n`
plus the sum of the deviations of its terms from their means under `ν_{x_t}(θ)`. -/
lemma sum_sum_mul_llr_le_add {q : StdSimplex ℝ Θ} {d : ℝ≥0}
    (hqd : ∀ a, ∑ θ' ∈ q.weights.support, ENNReal.ofReal (q.weights θ') *
      klDiv (task.ν θ a) (task.ν θ' a) < d) (x : ℕ → α) (y : ℕ → 𝓨) (n : ℕ) :
    ∑ t ∈ range n, ∑ θ' ∈ q.weights.support, q.weights θ' *
        llr (task.ν θ (x t)) (task.ν θ' (x t)) (y t) ≤
      d * n + ∑ t ∈ range n, (∑ θ' ∈ q.weights.support, q.weights θ' *
          llr (task.ν θ (x t)) (task.ν θ' (x t)) (y t) -
        ∫ y', ∑ θ' ∈ q.weights.support, q.weights θ' *
          llr (task.ν θ (x t)) (task.ν θ' (x t)) y' ∂task.ν θ (x t)) := by
  have hm : ∑ t ∈ range n, ∫ y', ∑ θ' ∈ q.weights.support, q.weights θ' *
      llr (task.ν θ (x t)) (task.ν θ' (x t)) y' ∂task.ν θ (x t) ≤ d * n :=
    calc _ ≤ ∑ t ∈ range n, (d : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ integral_sum_mul_llr_le_of_sum_lt (hqd (x t))
    _ = d * n := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_sub_distrib]
  linarith

omit [Fintype α] [MeasurableSingletonClass ℐ] in
/-- **The log-likelihood ratio towards a mixture grows at most linearly.** If a finitely supported
distribution `q` of models has `E_{λ ∼ q}[KL(ν_a(θ), ν_a(λ))] < d` on every arm `a`, then for every
`ε > 0` and `η > 0`, for all large enough horizons `T`, along every run of every algorithm against
the bandit of `θ`, the probability that the weighted log-likelihood ratio
`∑_{t < n} E_{λ ∼ q}[log (dν_{A_t}(θ) / dν_{A_t}(λ))(Y_t)]` exceeds `(d + ε) T` for some `n ≤ T` is
at most `η`. -/
theorem eventually_measure_exists_le_lt_sum_sum_mul_llr_le [Finite α] {q : StdSimplex ℝ Θ}
    {d : ℝ≥0}
    (hqd : ∀ a, ∑ θ' ∈ q.weights.support, ENNReal.ofReal (q.weights θ') *
      klDiv (task.ν θ a) (task.ν θ' a) < d) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {alg : Algorithm Unit α 𝓨} {O : ℕ → Ω → Unit} {X : ℕ → Ω → α}
      {Y : ℕ → Ω → 𝓨}, IsAlgEnvSeq O X Y alg (Environment.bandit (task.ν θ)) P →
        P {ω | ∃ n ≤ T, (d + ε) * T < ∑ t ∈ range n, ∑ θ' ∈ q.weights.support,
          q.weights θ' * llr (task.ν θ (X t ω)) (task.ν θ' (X t ω)) (Y t ω)} ≤
          ENNReal.ofReal η := by
  -- the weighted log-likelihood ratio of an observation
  set z : α → 𝓨 → ℝ := fun a y ↦ ∑ θ' ∈ q.weights.support, q.weights θ' *
    llr (task.ν θ a) (task.ν θ' a) y with hz
  have hzm : Measurable (Function.uncurry z) :=
    measurable_sum_mul_llr (task.ν θ) task.ν q.weights.support q.weights
  have hzint (a : α) : Integrable (z a) (task.ν θ a) :=
    integrable_finsetSum _ fun θ' hθ' ↦
      ((klDiv_ne_top_iff.1 (klDiv_ne_top_of_sum_lt (hqd a) hθ')).2).const_mul _
  -- the weak law bounds the deviations of `z` from its means
  filter_upwards [eventually_measure_exists_le_mul_lt_sum_sub_integral_le hzm hzint hε hη]
    with T hT
  intro Ω _ P _ alg O X Y h
  refine le_trans (measure_mono ?_) (hT h)
  rintro ω ⟨n, hnT, hn⟩
  refine ⟨n, hnT, ?_⟩
  have hle := sum_sum_mul_llr_le_add hqd (fun t ↦ X t ω) (fun t ↦ Y t ω) n
  have hnT' : (d : ℝ) * n ≤ d * T := by gcongr
  simp only [hz]
  linarith

/-- At a correct answer `i` of `θ` and for `d > D(θ)`, the probability that an algorithm stops after
at most `⌈c log (1 / δ)⌉` rounds with the answer `i` tends to `0` as `δ → 0`, uniformly over the
algorithms that are `δ`-correct when they stop, whenever `c d < 1`. -/
private lemma eventually_histOutputMeasure_le_of_mem_correct [Nonempty α]
    (hi : i ∈ task.correct θ) {d : ℝ≥0} (hd : task.gameValue θ < d) {c ε η : ℝ} (hc : 0 < c)
    (hε : 0 < ε) (hη : 0 < η) (hcd : c * (d + ε) < 1) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ A : IdentAlg Unit α 𝓨 ℐ, task.IsDeltaCorrectOnStop A δ →
      histOutputMeasure A (Environment.bandit (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c * Real.log (1 / δ)⌉₊ ∧ p.2 = i} ≤
          ENNReal.ofReal η := by
  -- a mixture `q` of alternatives to `i` at which every arm has divergence less than `d`
  rw [gameValue_def] at hd
  obtain ⟨q, hq, hqd⟩ := task.exists_forall_sum_klDiv_lt_of_answerValue_lt
    ((le_iSup₂ (f := fun i (_ : i ∈ task.correct θ) ↦ task.answerValue θ i) i hi).trans_lt hd)
  simp only [Finsupp.sum] at hqd
  have hac (θ' : Θ) (hθ' : θ' ∈ q.weights.support) (a : α) : task.ν θ a ≪ task.ν θ' a :=
    (klDiv_ne_top_iff.1 (klDiv_ne_top_of_sum_lt (hqd a) hθ')).1
  -- the horizon `T δ = ⌈c log (1 / δ)⌉` tends to `∞`
  have hL := Real.tendsto_log_one_div_nhdsGT_zero
  have hT : Tendsto (fun δ : ℝ ↦ ⌈c * Real.log (1 / δ)⌉₊) (𝓝[>] 0) atTop :=
    tendsto_nat_ceil_atTop.comp (hL.const_mul_atTop hc)
  -- `e^{(d + ε) T δ} δ ≤ e^{d + ε} δ^{1 - c (d + ε)}` tends to `0`
  have h_exp : Tendsto (fun δ : ℝ ↦ Real.exp (d + ε) *
      Real.exp (-((1 - c * (d + ε)) * Real.log (1 / δ)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hL.const_mul_atTop (by linarith)))).const_mul (Real.exp (d + ε))
  filter_upwards [hT.eventually (eventually_measure_exists_le_lt_sum_sum_mul_llr_le hqd
    hε (half_pos hη)), h_exp.eventually (gt_mem_nhds (half_pos hη)),
    Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hwl hδe hδ A hAδ
  set T := ⌈c * Real.log (1 / δ)⌉₊ with hT_def
  have hLδ : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  have hTle : (T : ℝ) ≤ c * Real.log (1 / δ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  refine (hAδ.histOutputMeasure_le_add hq hac T ((d + ε) * T)).trans ?_
  rw [show η = η / 2 + η / 2 by ring, ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]
  refine add_le_add ?_ ?_
  · -- the error at the alternatives, inflated by `e^γ`
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hδe.le)
    have hδ_eq : δ = Real.exp (-Real.log (1 / δ)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ.1]
    calc Real.exp ((d + ε) * T) * δ = Real.exp ((d + ε) * T - Real.log (1 / δ)) := by
          conv_lhs => rw [hδ_eq]
          rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp ((d + ε) * (c * Real.log (1 / δ) + 1) - Real.log (1 / δ)) := by
          gcongr
    _ = _ := by
          rw [← Real.exp_add]
          congr 1
          ring
  · -- the deviation of the log-likelihood ratio, controlled by the weak law
    exact hwl (IT.isAlgEnvSeq_trajMeasure A.alg (Environment.bandit (task.ν θ)))

omit [MeasurableSingletonClass α] [MeasurableSingletonClass ℐ] in
/-- For `0 < c < T*(θ)`, there are `d > D(θ)` and `ε > 0` with `c (d + ε) < 1`. -/
private lemma exists_gameValue_lt_and_mul_add_lt_one {c : ℝ≥0} (hc : c < task.charTime θ)
    (hc0 : (0 : ℝ) < c) :
    ∃ d : ℝ≥0, task.gameValue θ < d ∧ ∃ ε : ℝ, 0 < ε ∧ (c : ℝ) * (d + ε) < 1 := by
  have hgame : task.gameValue θ < (c : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.lt_inv_iff_lt_inv, ← charTime_def]
    exact hc
  obtain ⟨d, hd, hdc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hgame
  have hcd : (c : ℝ) * d < 1 := by
    rw [← ENNReal.coe_inv (by exact_mod_cast hc0.ne'), ENNReal.coe_lt_coe] at hdc
    have : (d : ℝ) < (c : ℝ)⁻¹ := by exact_mod_cast hdc
    calc (c : ℝ) * d < c * (c : ℝ)⁻¹ := mul_lt_mul_of_pos_left this hc0
    _ = 1 := mul_inv_cancel₀ hc0.ne'
  refine ⟨d, hd, (1 - c * d) / (2 * c), div_pos (by linarith) (by positivity), ?_⟩
  rw [mul_add, mul_div_assoc', mul_comm (2 : ℝ), ← div_div, mul_div_cancel_left₀ _ hc0.ne']
  linarith

/-- **A `δ`-correct algorithm does not stop early** [DK19, proof of Theorem 1]. Let `θ` be an
admissible model with finitely many correct answers and let `c < T*(θ)`. The probability at `θ` of
stopping after at most `⌈c log (1 / δ)⌉` rounds tends to `0` as `δ → 0`, uniformly over the
algorithms that are `δ`-correct when they stop: for every `η ≠ 0`, it is at most `η` for all these
algorithms when `δ` is small enough. The arms may have any laws on any measurable space. -/
theorem eventually_forall_histOutputMeasure_stop_le_le_of_finite [Nonempty α] (hθ : θ ∈ task.M)
    (hfin : (task.correct θ).Finite) {c : ℝ≥0} (hc : c < task.charTime θ) {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ A : IdentAlg Unit α 𝓨 ℐ, task.IsDeltaCorrectOnStop A δ →
      histOutputMeasure A (Environment.bandit (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c * Real.log (1 / δ)⌉₊} ≤ η := by
  -- choose `c < c' < T*(θ)`, then `D(θ) < d` and `ε > 0` with `c' (d + ε) < 1`
  obtain ⟨c', hcc', hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hcc'_real : (c : ℝ) < c' := mod_cast ENNReal.coe_lt_coe.1 hcc'
  have hc'0 : (0 : ℝ) < c' := c.coe_nonneg.trans_lt hcc'_real
  obtain ⟨d, hd, ε, hε, hc'dε⟩ := exists_gameValue_lt_and_mul_add_lt_one hc' hc'0
  -- the bound `δ + N κ`, with `N` the number of correct answers, is at most `η` for a small `κ`
  set N := hfin.toFinset.card
  obtain ⟨κ, hκ, hκ0 : 0 < κ⟩ : ∃ κ : ℝ, ENNReal.ofReal (κ + N * κ) < η ∧ 0 < κ := by
    have hlim : Tendsto (fun κ : ℝ ↦ ENNReal.ofReal (κ + N * κ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.tendsto_ofReal ((by fun_prop : Continuous fun κ : ℝ ↦ κ + N * κ).tendsto
        0)).mono_left nhdsWithin_le_nhds
    exact ((hlim.eventually_lt_const hη.bot_lt).and self_mem_nhdsWithin).exists
  filter_upwards [(Filter.eventually_all_finset hfin.toFinset).2 fun i hi ↦
      eventually_histOutputMeasure_le_of_mem_correct (hfin.mem_toFinset.1 hi) hd hc'0 hε hκ0 hc'dε,
    Ioo_mem_nhdsGT (lt_min one_pos hκ0)] with δ hδi hδ A hAδ
  have hLδ : 0 < Real.log (1 / δ) :=
    Real.log_pos (one_lt_one_div hδ.1 (hδ.2.trans_le (min_le_left _ _)))
  calc histOutputMeasure A (Environment.bandit (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c * Real.log (1 / δ)⌉₊}
  _ ≤ histOutputMeasure A (Environment.bandit (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c' * Real.log (1 / δ)⌉₊} := by
      refine measure_mono fun p hp ↦ ⟨hp.1, hp.2.trans ?_⟩
      gcongr
  _ ≤ ENNReal.ofReal δ + ∑ i ∈ hfin.toFinset, histOutputMeasure A (Environment.bandit (task.ν θ))
        {p | p.1 ∈ A.stopSet ∧ p.1.1 ≤ ⌈c' * Real.log (1 / δ)⌉₊ ∧ p.2 = i} :=
      hAδ.histOutputMeasure_le_add_sum hθ hfin _
  _ ≤ ENNReal.ofReal κ + ∑ i ∈ hfin.toFinset, ENNReal.ofReal κ := by
      gcongr with i hi
      · exact (hδ.2.trans_le (min_le_right _ _)).le
      · exact hδi i hi A hAδ
  _ = ENNReal.ofReal (κ + N * κ) := by
      rw [sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add hκ0.le (by positivity)]
  _ ≤ η := hκ.le

/-- **The lower bound with several correct answers** [DK19, Theorem 1]. Let `A δ` be `δ`-correct
when it stops for all small enough `δ`, and let `θ` be an admissible model with finitely many
correct answers. Then for every `c < T*(θ)`, `c log (1 / δ) ≤ E_θ[τ_δ]` for all small enough `δ`:
`liminf_{δ → 0} E_θ[τ_δ] / log (1 / δ) ≥ T*(θ)`, where `T*(θ)⁻¹ = max_{i ∈ i*(θ)} D(θ, ¬i)`. The
arms may have any laws on any measurable space. -/
theorem eventually_mul_ofReal_log_le_expectedStoppingTime_of_finite [Nonempty α]
    {A : ℝ → IdentAlg Unit α 𝓨 ℐ} (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ)
    (hθ : θ ∈ task.M) (hfin : (task.correct θ).Finite) {c : ℝ≥0} (hc : c < task.charTime θ) :
    ∀ᶠ δ in 𝓝[>] 0, c * ENNReal.ofReal (Real.log (1 / δ)) ≤
      expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) := by
  -- choose `c < c' < T*(θ)`; the target probability of stopping early is `κ = 1 - c / c'`
  obtain ⟨c', hcc', hc'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hcc'_real : (c : ℝ) < c' := mod_cast ENNReal.coe_lt_coe.1 hcc'
  have hc'0 : (0 : ℝ) < c' := c.coe_nonneg.trans_lt hcc'_real
  set κ : ℝ := 1 - c / c' with hκ
  have hκ0 : 0 < κ := by
    rw [hκ, sub_pos, div_lt_one hc'0]
    exact hcc'_real
  filter_upwards [eventually_forall_histOutputMeasure_stop_le_le_of_finite hθ hfin hc'
    (ENNReal.ofReal_pos.2 hκ0).ne', hA, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ h_stop hAδ hδ
  replace h_stop := h_stop (A δ) hAδ
  set T := ⌈(c' : ℝ) * Real.log (1 / δ)⌉₊ with hT_def
  have hLδ : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ.1 hδ.2)
  -- hence `E_θ[τ_δ] ≥ (T + 1) (1 - κ) ≥ c' log (1 / δ) · c / c'`
  calc (c : ℝ≥0∞) * ENNReal.ofReal (Real.log (1 / δ))
  _ = ENNReal.ofReal ((c' : ℝ) * Real.log (1 / δ)) * ENNReal.ofReal (c / c') := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul c.coe_nonneg]
      congr 1
      field_simp
  _ ≤ ((T : ℝ≥0∞) + 1) * (1 - ENNReal.ofReal κ) := by
      gcongr
      · rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_le_ofReal (Nat.le_ceil _)).trans le_self_add
      · rw [hκ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  _ ≤ ((T : ℝ≥0∞) + 1) * (1 - histOutputMeasure (A δ) (Environment.bandit (task.ν θ))
        {p | p.1 ∈ (A δ).stopSet ∧ p.1.1 ≤ T}) := by
      gcongr
  _ ≤ _ := mul_one_sub_le_expectedStoppingTime _ _ T

/-- **Asymptotic optimality from a matching upper bound, with several correct answers.** Let
`A δ` be `δ`-correct when it stops for all small enough `δ` and let `θ` be an admissible model with
finitely many correct answers. If for every `c > T*(θ)`, `E_θ[τ_δ] ≤ c log (1 / δ)` for all small
enough `δ`, then `E_θ[τ_δ] / log (1 / δ) → T*(θ)` as `δ → 0`: by the lower bound
`eventually_mul_ofReal_log_le_expectedStoppingTime_of_finite`, the family `A` has the optimal sample
complexity. -/
theorem tendsto_expectedStoppingTime_div_log_of_finite [Nonempty α]
    {A : ℝ → IdentAlg Unit α 𝓨 ℐ} (hA : ∀ᶠ δ in 𝓝[>] 0, task.IsDeltaCorrectOnStop (A δ) δ)
    (hθ : θ ∈ task.M) (hfin : (task.correct θ).Finite)
    (h_upper : ∀ c : ℝ≥0, task.charTime θ < c → ∀ᶠ δ in 𝓝[>] 0,
      expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) ≤
        c * ENNReal.ofReal (Real.log (1 / δ))) :
    Tendsto (fun δ ↦ expectedStoppingTime (A δ) (Environment.bandit (task.ν θ)) /
      ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) (𝓝 (task.charTime θ)) :=
  tendsto_expectedStoppingTime_div_log_of_forall_eventually
    (fun _ hc ↦ eventually_mul_ofReal_log_le_expectedStoppingTime_of_finite hA hθ hfin hc) h_upper

/-- **The stopping time of an asymptotically optimal family converges in mean.** Let `θ` be an
admissible model with finitely many correct answers and `T*(θ) < ∞`. Along a filter, let `δ i → 0⁺`
and let `A i` be, eventually, `δ i`-correct when it stops. If for every `c > T*(θ)`, eventually
`E_θ[τ_i] ≤ c log (1 / δ i)`, then `τ_i / log (1 / δ i)` converges to `T*(θ)` in mean along any runs
of the sampling rules at `θ`: `E_θ|τ_i / log (1 / δ i) - T*(θ)| → 0`. -/
theorem tendsto_integral_abs_stoppingTime_div_log_sub_of_finite [Nonempty α] {I : Type*}
    {l : Filter I} {δ : I → ℝ} (hδ : Tendsto δ l (𝓝[>] 0)) {A : I → IdentAlg Unit α 𝓨 ℐ}
    (hA : ∀ᶠ i in l, task.IsDeltaCorrectOnStop (A i) (δ i)) (hθ : θ ∈ task.M)
    (hfin : (task.correct θ).Finite) (hT : task.charTime θ ≠ ∞)
    (h_upper : ∀ c : ℝ≥0, task.charTime θ < c → ∀ᶠ i in l,
      expectedStoppingTime (A i) (Environment.bandit (task.ν θ)) ≤
        c * ENNReal.ofReal (Real.log (1 / δ i)))
    {Ω : I → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {O : ∀ i, ℕ → Ω i → Unit} {X : ∀ i, ℕ → Ω i → α}
    {Y : ∀ i, ℕ → Ω i → 𝓨}
    (h : ∀ i, IsAlgEnvSeq (O i) (X i) (Y i) (A i).alg (Environment.bandit (task.ν θ)) (P i)) :
    Tendsto (fun i ↦ ∫ ω, |ENat.toNat ((A i).stoppingTime (O i) (X i) (Y i) ω) /
      Real.log (1 / δ i) - (task.charTime θ).toReal| ∂P i) l (𝓝 0) := by
  have hb : ∀ᶠ i in l, 0 < Real.log (1 / δ i) :=
    (Real.tendsto_log_one_div_nhdsGT_zero.comp hδ).eventually_gt_atTop 0
  have h_ne_top : ∀ᶠ i in l,
      expectedStoppingTime (A i) (Environment.bandit (task.ν θ)) ≠ ∞ := by
    obtain ⟨c, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT.lt_top
    exact (h_upper c hc.1).mono fun i hi ↦ ne_top_of_le_ne_top (by finiteness) hi
  refine tendsto_integral_abs_sub_of_tendsto_measureReal_le ENNReal.toReal_nonneg ?_ ?_
    (fun c hc ↦ ?_) fun c hc ↦ ?_
  · exact h_ne_top.mono fun i hi ↦ (IdentAlg.integrable_toNat_stoppingTime (h i) hi).div_const _
  · filter_upwards [hb] with i hi
    exact .of_forall fun ω ↦ by positivity
  · -- the algorithm does not stop before `c log (1 / δ)`
    rcases lt_or_ge c 0 with hc0 | hc0
    · refine tendsto_const_nhds.congr' (hb.mono fun i hi ↦ ?_)
      have hempty : {ω | ENat.toNat ((A i).stoppingTime (O i) (X i) (Y i) ω) /
          Real.log (1 / δ i) ≤ c} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ (hc0.trans_le (by positivity)).not_ge hω
      simp only [hempty, measureReal_empty]
    lift c to ℝ≥0 using hc0
    have hcT : (c : ℝ≥0∞) < task.charTime θ := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_iff_lt_toReal c.coe_nonneg hT]
    refine (ENNReal.tendsto_toReal_zero_iff fun i ↦ measure_ne_top _ _).2
      (ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_)
    filter_upwards [hb, h_ne_top, hA, hδ.eventually
      (eventually_forall_histOutputMeasure_stop_le_le_of_finite hθ hfin hcT hη.ne')]
      with i hbi hi hAi h_stop
    refine (measure_mono_ae ?_).trans ((IdentAlg.measure_stoppingTime_le_eq_histOutputMeasure
      (h i) _).trans_le (h_stop (A i) hAi))
    filter_upwards [(StopsAS.of_expectedStoppingTime_ne_top hi).ae_stoppingTime_ne_top (h i)]
      with ω hω hωc
    obtain ⟨n, hn⟩ := WithTop.exists_eq_natCast_of_ne_top hω
    have hnc : (n : ℝ) / Real.log (1 / δ i) ≤ c := by simpa [hn] using hωc
    have hn_le : n ≤ ⌈c * Real.log (1 / δ i)⌉₊ :=
      Nat.cast_le.1 (((div_le_iff₀ hbi).1 hnc).trans (Nat.le_ceil _))
    exact hn.trans_le (Nat.cast_le.2 hn_le)
  · lift c to ℝ≥0 using ENNReal.toReal_nonneg.trans hc.le
    have hcT : task.charTime θ < c := by
      rwa [← ENNReal.ofReal_coe_nnreal, ENNReal.lt_ofReal_iff_toReal_lt hT]
    filter_upwards [hb, h_ne_top, h_upper c hcT] with i hbi hi hci
    rw [integral_div, IdentAlg.integral_toNat_stoppingTime_eq_toReal_expectedStoppingTime (h i) hi,
      div_le_iff₀ hbi]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hci.trans_eq ?_)
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

end IdentTask

end LMLExplore.Identification
