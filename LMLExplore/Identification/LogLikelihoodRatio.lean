/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Task.CorrectnessOnStop
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import LMLExplore.Analysis.SpecialFunctions.Log.Basic
import LMLExplore.Data.ENat.Basic
import LMLExplore.SequentialLearning.HistoryDensity

/-!
# The log-likelihood ratios at the stopping time of an identification algorithm

Run an identification algorithm against the stochastic bandit `ν`, and let `κ` be another bandit on
the same arms, with `ν a ≪ κ a` for every arm `a`. The log-likelihood ratio of `ν` to `κ` at the
stopping time `τ` is `Λ_τ = ∑_{t < τ} log (dν(X_t) / dκ(X_t))(Y_t)`, for the arms `X_t` and the
observations `Y_t`. If the algorithm stops with an output in a set `s` with a small probability at
`κ`, it can only do so at `ν` when `Λ_τ` is large: for every `γ`, the change of measure at the
stopping time gives
`P_ν(τ < ∞, output ∈ s, Λ_τ ≤ γ) ≤ e^γ P_κ(τ < ∞, output ∈ s)`.

For a `δ`-correct algorithm, a model `θ` and finitely many models `λ_j`, `j ∈ J`, that have no
correct answer in common with `θ`, we take for `s` the set of the correct answers of `θ`. Then,
except with probability `δ (1 + |J| e^γ)`, if the algorithm stops then all the log-likelihood ratios
of `θ` to the models `λ_j` are larger than `γ`. With `γ = log (1 / δ) - 2 log log (1 / δ)`, the
probability of the exception is `O(1 / log² (1 / δ))`: up to a term which is negligible in front of
`√(log (1 / δ))`, the algorithm waits until all the log-likelihood ratios exceed `log (1 / δ)`. This
is what `δ`-correctness imposes on the stopping time in the lower bounds on the second-order term of
`E_θ[τ_δ]` as `δ → 0`.

The bounds are stated for two bandits `ν`, `κ`, or a finite family `κ j`, and for a measurable set
`s` of outputs. They only ask that the algorithm stops with an output in `s` with a small
probability at `κ j`. A `δ`-correct algorithm has this property at the alternatives to an answer,
and at their limits when the densities of the arms converge.

## Main statements

* `LMLExplore.Identification.histOutputMeasure_sum_llr_le_le_exp_mul`: the change of measure for one
  bandit `κ`, under the joint law of the stopped history and the output.
* `LMLExplore.Identification.measureReal_exists_sum_llr_le_le_add`: along any run of the sampling
  rule at `ν`, the probability that the algorithm stops and that the log-likelihood ratio of `ν` to
  some `κ j` is at most `γ` at the stopping time is at most
  `P_ν(τ < ∞, output ∉ s) + e^γ ∑_j P_{κ j}(τ < ∞, output ∈ s)`.
* `LMLExplore.Identification.IdentTask.IsDeltaCorrectOnStop.measureReal_exists_sum_llr_le_le`: on an
  identification task, this probability is at most `δ (1 + |J| e^γ)` for an algorithm `δ`-correct
  when it stops and models `λ_j` that have no correct answer in common with `θ`.
* `LMLExplore.Identification.tendsto_log_mul_measureReal_exists_sum_llr_le`: for risks `δ i → 0`
  and thresholds `γ i` with `log (1 / δ i) - log log (1 / δ i) - γ i → ∞`, this probability is
  `o(1 / log (1 / δ i))`.

## Implementation notes

The log-likelihood ratios are Mathlib's real functions `llr (ν a) (κ a)`. The bounds need
`ν a ≪ κ a`: an algorithm can recognize `ν` without any error from an observation in a set of
measure zero for `κ a`, while the values of `llr (ν a) (κ a)` on such a set are arbitrary and need
not be large. Nothing is asked of the absolute continuity of `κ a` with respect to `ν a`.

The events exclude the runs that do not stop: `δ`-correctness on stopping says nothing about them.

The statements are adapted from
`EValuesResearch/Results/SecondOrderIdentification/DualWeightsStopping.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where they are stated for a function of the
rounds that behaves as a log-likelihood ratio, and where the probability of an incorrect answer at
`θ` is counted once for each alternative.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 67 and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory ProbabilityTheory Learning Finset Filter
open scoped ENNReal Topology

namespace LMLExplore.Identification

variable {α 𝓨 𝓓 : Type*} [Countable α] {mα : MeasurableSpace α} [MeasurableSingletonClass α]
  {m𝓨 : MeasurableSpace 𝓨} {m𝓓 : MeasurableSpace 𝓓} {A : IdentAlg Unit α 𝓨 𝓓}
  {ν : Kernel α 𝓨} [IsMarkovKernel ν]

/-- **Change of measure at the stopping time.** Let `ν` and `κ` be two stochastic bandits with
`ν a ≪ κ a` for every arm `a`, and let `s` be a measurable set of outputs. For every `γ`, the
probability at `ν` that the algorithm `A` stops with an output in `s` and with a log-likelihood
ratio `∑_{t < τ} log (dν(X_t) / dκ(X_t))(Y_t)` at most `γ` is at most `e^γ` times the probability at
`κ` that it stops with an output in `s`. -/
theorem histOutputMeasure_sum_llr_le_le_exp_mul {κ : Kernel α 𝓨} [IsMarkovKernel κ]
    (hac : ∀ a, ν a ≪ κ a) {s : Set 𝓓} (hs : MeasurableSet s) (γ : ℝ) :
    histOutputMeasure A (Environment.bandit ν) {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s ∧
        ∑ t, llr (ν (p.1.2 t).action) (κ (p.1.2 t).action) (p.1.2 t).feedback ≤ γ} ≤
      ENNReal.ofReal (Real.exp γ) *
        histOutputMeasure A (Environment.bandit κ) {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s} := by
  set Λ : (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ := fun x ↦
    ∑ t, llr (ν (x.2 t).action) (κ (x.2 t).action) (x.2 t).feedback with hΛ
  have hΛm : Measurable Λ := measurable_sigma_sum_llr ν κ
  have hE : MeasurableSet {x | Λ x ≤ γ} := measurableSet_le hΛm measurable_const
  -- the two events are products
  have h_left : {p : (Σ n : ℕ, Hist Unit α 𝓨 n) × 𝓓 |
      p.1 ∈ A.stopSet ∧ p.2 ∈ s ∧ Λ p.1 ≤ γ} = (A.stopSet ∩ {x | Λ x ≤ γ}) ×ˢ s := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff]
    tauto
  have h_right : {p : (Σ n : ℕ, Hist Unit α 𝓨 n) × 𝓓 | p.1 ∈ A.stopSet ∧ p.2 ∈ s} =
      A.stopSet ×ˢ s := by
    ext p
    simp
  rw [h_left, h_right, histOutputMeasure_def, histOutputMeasure_def,
    Measure.compProd_apply_prod (A.measurableSet_stopSet.inter hE) hs,
    Measure.compProd_apply_prod A.measurableSet_stopSet hs]
  -- the change of measure for `φ x = 𝟙{Λ x ≤ γ} A.output x s`, which vanishes where `Λ > γ`
  have h := setLIntegral_stoppedHistMeasure_bandit_le (alg := A.alg) (s := {()})
    (w := fun _ ↦ 1) (by simp) (by simp) (fun _ : Unit ↦ κ) (fun _ _ ↦ hac) A.measurableSet_stopSet
    ((A.output.measurable_coe hs).indicator hE) γ
  simp only [sum_singleton, ENNReal.ofReal_one, one_mul] at h
  have h_zero : ∫⁻ x in A.stopSet ∩ {x | γ < Λ x}, {x | Λ x ≤ γ}.indicator (A.output · s) x
      ∂stoppedHistMeasure A.alg (Environment.bandit ν) A.stopSet = 0 := by
    refine setLIntegral_eq_zero (A.measurableSet_stopSet.inter
      (measurableSet_lt measurable_const hΛm)) fun x ⟨_, hx⟩ ↦ Set.indicator_of_notMem ?_ _
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact not_le.2 hx
  rw [h_zero, add_zero, setLIntegral_indicator hE, Set.inter_comm] at h
  exact h.trans (by gcongr; exact Set.indicator_le_self _ _ _)

/-- **The log-likelihood ratios at the stopping time are large**, a consequence of the change of
measure of [EVR26, Note 67, Lemma 2]. Let `ν` and `κ j`, for `j` in a finite type, be stochastic
bandits with `ν a ≪ κ j a` for every arm `a`, and let `s` be a measurable set of outputs. Along any
run of the sampling rule of `A` at `ν`, the probability that `A` stops and that, for some `j`, the
log-likelihood ratio `∑_{t < τ} log (dν(X_t) / dκ_j(X_t))(Y_t)` is at most `γ`, is at most the
probability at `ν` that `A` stops with an output outside `s`, plus `e^γ` times the sum over `j` of
the probabilities at `κ j` that it stops with an output in `s`. -/
theorem measureReal_exists_sum_llr_le_le_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O X Y A.alg (Environment.bandit ν) P) {ι : Type*} [Fintype ι]
    {κ : ι → Kernel α 𝓨} [∀ j, IsMarkovKernel (κ j)] (hac : ∀ j a, ν a ≪ κ j a) {s : Set 𝓓}
    (hs : MeasurableSet s) (γ : ℝ) :
    P.real {ω | A.stoppingTime O X Y ω ≠ ⊤ ∧
        ∃ j, ∑ t ∈ range (ENat.toNat (A.stoppingTime O X Y ω)),
          llr (ν (X t ω)) (κ j (X t ω)) (Y t ω) ≤ γ} ≤
      (histOutputMeasure A (Environment.bandit ν)).real {p | p.1 ∈ A.stopSet ∧ p.2 ∉ s} +
        Real.exp γ * ∑ j, (histOutputMeasure A (Environment.bandit (κ j))).real
          {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s} := by
  set Λ : ι → (Σ n : ℕ, Hist Unit α 𝓨 n) → ℝ := fun j x ↦
    ∑ t, llr (ν (x.2 t).action) (κ j (x.2 t).action) (x.2 t).feedback with hΛ
  have hB : MeasurableSet {x | x ∈ A.stopSet ∧ ∃ j, Λ j x ≤ γ} := by
    rw [Set.ofPred_and, Set.ofPred_exists]
    exact A.measurableSet_stopSet.inter (.iUnion fun j ↦
      measurableSet_le (measurable_sigma_sum_llr ν (κ j)) measurable_const)
  -- the event, in terms of the law of the stopped history and of the output
  have h_law : P.real {ω | A.stoppingTime O X Y ω ≠ ⊤ ∧
      ∃ j, ∑ t ∈ range (ENat.toNat (A.stoppingTime O X Y ω)),
        llr (ν (X t ω)) (κ j (X t ω)) (Y t ω) ≤ γ} =
      (histOutputMeasure A (Environment.bandit ν)).real
        {p | p.1 ∈ A.stopSet ∧ ∃ j, Λ j p.1 ≤ γ} := by
    calc _ = P.real {ω | A.stoppedHist O X Y ω ∈ A.stopSet ∧
          ∃ j, Λ j (A.stoppedHist O X Y ω) ≤ γ} := by
          congr 1 with ω
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, IdentAlg.stoppedHist_mem_stopSet_iff]
          refine and_congr_right fun hω ↦ exists_congr fun j ↦ ?_
          simp [hΛ, IdentAlg.sum_stoppedHist_eq_sum_range hω
            fun r ↦ llr (ν r.action) (κ j r.action) r.feedback]
    _ = _ := by
          rw [measureReal_def, IdentAlg.measure_stoppedHist_eq_histOutputMeasure
            (p := fun x ↦ x ∈ A.stopSet ∧ ∃ j, Λ j x ≤ γ) h hB, ← measureReal_def]
  rw [h_law]
  have h_sub : {p : (Σ n : ℕ, Hist Unit α 𝓨 n) × 𝓓 | p.1 ∈ A.stopSet ∧ ∃ j, Λ j p.1 ≤ γ} ⊆
      {p | p.1 ∈ A.stopSet ∧ p.2 ∉ s} ∪
        ⋃ j, {p | p.1 ∈ A.stopSet ∧ p.2 ∈ s ∧ Λ j p.1 ≤ γ} := by
    rintro p ⟨hp, j, hj⟩
    by_cases hps : p.2 ∈ s
    · exact Or.inr (Set.mem_iUnion.2 ⟨j, hp, hps, hj⟩)
    · exact Or.inl ⟨hp, hps⟩
  refine (measureReal_mono h_sub).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  rw [mul_sum]
  refine (measureReal_iUnion_fintype_le _).trans (sum_le_sum fun j _ ↦ ?_)
  refine (ENNReal.toReal_mono (by finiteness)
    (histOutputMeasure_sum_llr_le_le_exp_mul (hac j) hs γ)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos γ).le, measureReal_def]

/-- **What `δ`-correctness imposes at the stopping time**, as in the proof of
[EVR26, Note 67, Lemma 3]. Let `A` be `δ`-correct when it stops on an identification task, and let
`θ` be an admissible model with a measurable set of correct answers. Let `lam j`, for `j` in a
finite type `ι`, be admissible models that have no correct answer in common with `θ`, such as
alternatives to the only correct answer of `θ`, with `ν_a(θ) ≪ ν_a(lam j)` for every arm `a`. Along
any run of the sampling rule of `A` at `θ`, the probability that `A` stops and that, for some `j`,
the log-likelihood ratio of `θ` to `lam j` is at most `γ` at the stopping time, is at most
`δ (1 + |ι| e^γ)`. -/
theorem IdentTask.IsDeltaCorrectOnStop.measureReal_exists_sum_llr_le_le {Θ ℐ : Type*}
    {mℐ : MeasurableSpace ℐ} {task : IdentTask α Θ ℐ 𝓨} {A : IdentAlg Unit α 𝓨 ℐ} {δ : ℝ}
    (hA : task.IsDeltaCorrectOnStop A δ) {θ : Θ} (hθ : θ ∈ task.M)
    (hm : MeasurableSet (task.correct θ)) {ι : Type*} [Fintype ι] {lam : ι → Θ}
    (hlam : ∀ j, lam j ∈ task.M)
    (hdisj : ∀ j, Disjoint (task.correct θ) (task.correct (lam j)))
    (hac : ∀ j a, task.ν θ a ≪ task.ν (lam j) a)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {O : ℕ → Ω → Unit} {X : ℕ → Ω → α} {Y : ℕ → Ω → 𝓨}
    (h : IsAlgEnvSeq O X Y A.alg (Environment.bandit (task.ν θ)) P) (γ : ℝ) :
    P.real {ω | A.stoppingTime O X Y ω ≠ ⊤ ∧
        ∃ j, ∑ t ∈ range (ENat.toNat (A.stoppingTime O X Y ω)),
          llr (task.ν θ (X t ω)) (task.ν (lam j) (X t ω)) (Y t ω) ≤ γ} ≤
      δ * (1 + Fintype.card ι * Real.exp γ) := by
  have h_alt (j : ι) : (histOutputMeasure A (Environment.bandit (task.ν (lam j)))).real
      {p | p.1 ∈ A.stopSet ∧ p.2 ∈ task.correct θ} ≤ δ :=
    (isDeltaCorrectOnStop_iff.1 hA _ (hlam j)).trans' <|
      measureReal_mono fun p hp ↦ ⟨hp.1, (hdisj j).notMem_of_mem_left hp.2⟩
  refine (measureReal_exists_sum_llr_le_le_add h hac hm γ).trans ?_
  calc _ ≤ δ + Real.exp γ * ∑ _j : ι, δ := by
        gcongr with j
        exacts [isDeltaCorrectOnStop_iff.1 hA θ hθ, h_alt j]
  _ = δ * (1 + Fintype.card ι * Real.exp γ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **The log-likelihood ratios at the stopping time are large, as the risk tends to `0`.** Along a
filter, let `δ i → 0⁺` and let `A i` be algorithms that, eventually, stop with an output outside the
measurable set `s` with probability at most `δ i` at the bandit `ν`, and stop with an output in `s`
with probability at most `δ i` at each of finitely many bandits `κ j`, with `ν a ≪ κ j a` for every
arm `a`. If `log (1 / δ i) - log log (1 / δ i) - γ i → ∞`, for example if
`γ i = log (1 / δ i) - 2 log log (1 / δ i)`, then the probability at `ν` that `A i` stops and that,
for some `j`, the log-likelihood ratio of `ν` to `κ j` is at most `γ i` at the stopping time, is
`o(1 / log (1 / δ i))`. -/
theorem tendsto_log_mul_measureReal_exists_sum_llr_le {I : Type*} {l : Filter I} {δ : I → ℝ}
    (hδ : Tendsto δ l (𝓝[>] 0)) {A : I → IdentAlg Unit α 𝓨 𝓓} {ι : Type*} [Finite ι]
    {κ : ι → Kernel α 𝓨} [∀ j, IsMarkovKernel (κ j)] (hac : ∀ j a, ν a ≪ κ j a) {s : Set 𝓓}
    (hs : MeasurableSet s)
    (hν : ∀ᶠ i in l, (histOutputMeasure (A i) (Environment.bandit ν)).real
      {p | p.1 ∈ (A i).stopSet ∧ p.2 ∉ s} ≤ δ i)
    (hκ : ∀ j, ∀ᶠ i in l, (histOutputMeasure (A i) (Environment.bandit (κ j))).real
      {p | p.1 ∈ (A i).stopSet ∧ p.2 ∈ s} ≤ δ i)
    {γ : I → ℝ} (hγ : Tendsto (fun i ↦ Real.log (1 / δ i) - Real.log (Real.log (1 / δ i)) - γ i)
      l atTop)
    {Ω : I → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {O : ∀ i, ℕ → Ω i → Unit} {X : ∀ i, ℕ → Ω i → α}
    {Y : ∀ i, ℕ → Ω i → 𝓨}
    (h : ∀ i, IsAlgEnvSeq (O i) (X i) (Y i) (A i).alg (Environment.bandit ν) (P i)) :
    Tendsto (fun i ↦ Real.log (1 / δ i) *
      (P i).real {ω | (A i).stoppingTime (O i) (X i) (Y i) ω ≠ ⊤ ∧
        ∃ j, ∑ t ∈ range (ENat.toNat ((A i).stoppingTime (O i) (X i) (Y i) ω)),
          llr (ν (X i t ω)) (κ j (X i t ω)) (Y i t ω) ≤ γ i}) l (𝓝 0) := by
  have := Fintype.ofFinite ι
  have hb : Tendsto (fun i ↦ Real.log (1 / δ i)) l atTop :=
    Real.tendsto_log_one_div_nhdsGT_zero.comp hδ
  -- the bound of the probability, multiplied by `b = log (1 / δ)`, tends to `0`
  have h_lim : Tendsto (fun i ↦ Real.log (1 / δ i) * Real.exp (-Real.log (1 / δ i)) +
      Fintype.card ι * Real.exp (-(Real.log (1 / δ i) - Real.log (Real.log (1 / δ i)) - γ i)))
      l (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hb).add
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp hγ).const_mul (Fintype.card ι : ℝ))
  refine squeeze_zero' ?_ ?_ h_lim
  · filter_upwards [hb.eventually_ge_atTop 0] with i hi
    positivity
  filter_upwards [hν, eventually_all.2 hκ, hb.eventually_gt_atTop 0,
    hδ.eventually self_mem_nhdsWithin] with i hνi hκi hbi (hδi : 0 < δ i)
  have h_exp : Real.exp (-Real.log (1 / δ i)) = δ i := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδi]
  have h_exp' : Real.exp (-(Real.log (1 / δ i) - Real.log (Real.log (1 / δ i)) - γ i)) =
      Real.log (1 / δ i) * (Real.exp (-Real.log (1 / δ i)) * Real.exp (γ i)) := by
    rw [show -(Real.log (1 / δ i) - Real.log (Real.log (1 / δ i)) - γ i) =
      Real.log (Real.log (1 / δ i)) + (-Real.log (1 / δ i) + γ i) by ring, Real.exp_add,
      Real.exp_add, Real.exp_log hbi]
  calc _ ≤ Real.log (1 / δ i) * (δ i + Real.exp (γ i) * ∑ _j : ι, δ i) := by
        gcongr
        refine (measureReal_exists_sum_llr_le_le_add (h i) hac hs (γ i)).trans ?_
        gcongr with j
        exact hκi j
  _ = _ := by
        rw [h_exp', h_exp, sum_const, card_univ, nsmul_eq_mul]
        ring

end LMLExplore.Identification
