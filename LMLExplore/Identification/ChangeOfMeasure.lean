/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Correctness.Basic
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import LMLExplore.SequentialLearning.DivergenceDecomposition

/-!
# Change of measure at the stopping time of an identification algorithm

The lower bounds of fixed-confidence identification compare the behaviour of one identification
algorithm on two bandit models through the relative entropy between the laws of what it observes
before stopping and of what it outputs. For an algorithm `A` that stops almost surely on the
stationary bandit with reward kernel `κ`, the *divergence decomposition at the stopping time*
bounds this relative entropy by the expected transportation cost
`∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)`, where `N_a(τ)` is the number of pulls of the arm `a` before
the stopping time `τ`. The output kernel is common to the two models, so it does not increase the
divergence. By the data processing inequality, the same expected cost bounds the binary relative
entropy `d(P_κ(E), P_κ'(E))` of the probabilities of every event `E` of the stopped history and the
output: this *transportation lemma* turns a difference of behaviour of the algorithm on the two
models into a number of samples.

## Main statements

* `LMLExplore.Identification.klDiv_histOutputMeasure_le`: the relative entropy between the joint
  laws of the stopped history and the output under `κ` and `κ'` is at most
  `∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)`.
* `LMLExplore.Identification.klDiv_outputMeasure_le`: the same bound for the laws of the output.
* `LMLExplore.Identification.klBer_measureReal_histOutputMeasure_le`: the transportation lemma
  `d(P_κ(E), P_κ'(E)) ≤ ∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)` for every measurable event `E` of the
  stopped history and the output.
* `LMLExplore.Identification.ofReal_measureReal_outputMeasure_mul_log_one_div_le`: its logarithmic
  form `P_κ(s) log (1 / δ) ≤ ∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a) + log 2` for a set `s` of outputs with
  `P_κ'(s) ≤ δ`.

The bound for the stopped history alone, for any stopping rule, is
`Learning.klDiv_stoppedHistMeasure_le`.

## References

* E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016), Lemma 1.
* A. Garivier, P. Ménard and G. Stoltz, *Explore first, exploit next: the true shape of regret in
  bandit problems*, Math. Oper. Res. 44 (2019), for the proof of the transportation lemma by data
  processing.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning

open scoped ENNReal

namespace LMLExplore.Identification

variable {𝓐 𝓨 𝓓 : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {m𝓓 : MeasurableSpace 𝓓} [Fintype 𝓐] [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐]
  [MeasurableSpace.CountablyGenerated 𝓨]

/-- **Divergence decomposition at the stopping time** of an identification algorithm. If `A` stops
almost surely on the stationary bandit with reward kernel `κ`, then the relative entropy between
the joint laws of its stopped history and its output on the bandits `κ` and `κ'` is at most
`∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)`, where `N_a(τ)` is the number of pulls of `a` before the stopping
time `τ`. -/
theorem klDiv_histOutputMeasure_le (A : IdentAlg Unit 𝓐 𝓨 𝓓) (κ κ' : Kernel 𝓐 𝓨)
    [IsMarkovKernel κ] [IsMarkovKernel κ'] (hA : StopsAS A (Environment.bandit κ)) :
    klDiv (histOutputMeasure A (Environment.bandit κ))
        (histOutputMeasure A (Environment.bandit κ')) ≤
      ∑ a, (∫⁻ ω, (pullCount IT.action a
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω))
        ω : ℝ≥0∞) ∂(trajMeasure A.alg (Environment.bandit κ))) * klDiv (κ a) (κ' a) := by
  rw [histOutputMeasure_def, histOutputMeasure_def, klDiv_compProd_left,
    IdentAlg.stoppingTime_def]
  exact klDiv_stoppedHistMeasure_le A.measurableSet_stopSet
    (hA.ae_stoppingTime_ne_top (IT.isAlgEnvSeq_trajMeasure A.alg (Environment.bandit κ)))

/-- **Divergence decomposition for the output** of an identification algorithm. If `A` stops
almost surely on the stationary bandit with reward kernel `κ`, then the relative entropy between
the laws of its output on the bandits `κ` and `κ'` is at most `∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)`,
where `N_a(τ)` is the number of pulls of `a` before the stopping time `τ`. -/
theorem klDiv_outputMeasure_le (A : IdentAlg Unit 𝓐 𝓨 𝓓) (κ κ' : Kernel 𝓐 𝓨)
    [IsMarkovKernel κ] [IsMarkovKernel κ'] (hA : StopsAS A (Environment.bandit κ)) :
    klDiv (A.outputMeasure (Environment.bandit κ)) (A.outputMeasure (Environment.bandit κ')) ≤
      ∑ a, (∫⁻ ω, (pullCount IT.action a
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω))
        ω : ℝ≥0∞) ∂(trajMeasure A.alg (Environment.bandit κ))) * klDiv (κ a) (κ' a) := by
  rw [← snd_histOutputMeasure, ← snd_histOutputMeasure]
  exact (klDiv_map_le _ _ measurable_snd).trans (klDiv_histOutputMeasure_le A κ κ' hA)

/-- **Transportation lemma** [KCG16, Lemma 1]. If `A` stops almost surely on the stationary bandit
with reward kernel `κ`, then for every measurable event `E` of the stopped history and the output,
the binary relative entropy of the probabilities of `E` on the bandits `κ` and `κ'` is at most
`∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a)`, where `N_a(τ)` is the number of pulls of `a` before the stopping
time `τ`. No absolute continuity is assumed: the inequality holds in `ℝ≥0∞`. -/
theorem klBer_measureReal_histOutputMeasure_le (A : IdentAlg Unit 𝓐 𝓨 𝓓) (κ κ' : Kernel 𝓐 𝓨)
    [IsMarkovKernel κ] [IsMarkovKernel κ'] (hA : StopsAS A (Environment.bandit κ))
    {E : Set ((Σ n : ℕ, Hist Unit 𝓐 𝓨 n) × 𝓓)} (hE : MeasurableSet E) :
    klBer ((histOutputMeasure A (Environment.bandit κ)).real E)
        ((histOutputMeasure A (Environment.bandit κ')).real E) ≤
      ∑ a, (∫⁻ ω, (pullCount IT.action a
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω))
        ω : ℝ≥0∞) ∂(trajMeasure A.alg (Environment.bandit κ))) * klDiv (κ a) (κ' a) :=
  (klBer_measureReal_le_klDiv hE).trans (klDiv_histOutputMeasure_le A κ κ' hA)

/-- **Transportation lemma in logarithmic form**, for an event of the output. If `A` stops almost
surely on the stationary bandit with reward kernel `κ`, and if on the bandit `κ'` its output belongs
to the measurable set `s` with probability at most `δ`, then on `κ` it does so with a probability
`p` such that `p log (1 / δ) ≤ ∑ a, E_κ[N_a(τ)] KL(κ a ‖ κ' a) + log 2`, where `N_a(τ)` is the
number of pulls of `a` before the stopping time `τ`. -/
theorem ofReal_measureReal_outputMeasure_mul_log_one_div_le (A : IdentAlg Unit 𝓐 𝓨 𝓓)
    (κ κ' : Kernel 𝓐 𝓨) [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hA : StopsAS A (Environment.bandit κ)) {s : Set 𝓓} (hs : MeasurableSet s) {δ : ℝ}
    (hδ : (A.outputMeasure (Environment.bandit κ')).real s ≤ δ) :
    ENNReal.ofReal ((A.outputMeasure (Environment.bandit κ)).real s * Real.log (1 / δ)) ≤
      ∑ a, (∫⁻ ω, (pullCount IT.action a
        (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω))
        ω : ℝ≥0∞) ∂(trajMeasure A.alg (Environment.bandit κ))) * klDiv (κ a) (κ' a) +
        ENNReal.ofReal (Real.log 2) := by
  rcases (measureReal_nonneg.trans hδ).eq_or_lt with rfl | hδ0
  · simp
  set p := (A.outputMeasure (Environment.bandit κ)).real s
  set q := (A.outputMeasure (Environment.bandit κ')).real s
  have hq0 : 0 ≤ q := measureReal_nonneg
  -- `log (1 / δ) ≤ log (1 / q)`, where the right-hand side is `∞` for `q = 0`
  have hlog : ENNReal.ofReal (Real.log (1 / δ)) ≤
      (-ENNReal.log (ENNReal.ofReal q)).toENNReal := by
    rcases hq0.eq_or_lt with hq | hq
    · simp [← hq]
    · have hreal : Real.log (1 / δ) ≤ -Real.log q := by
        simpa using Real.log_le_log hq hδ
      simpa [ENNReal.log_ofReal_of_pos hq, ← EReal.coe_neg] using ENNReal.ofReal_le_ofReal hreal
  calc ENNReal.ofReal (p * Real.log (1 / δ))
      = ENNReal.ofReal p * ENNReal.ofReal (Real.log (1 / δ)) :=
        ENNReal.ofReal_mul measureReal_nonneg
    _ ≤ ENNReal.ofReal p * (-ENNReal.log (ENNReal.ofReal q)).toENNReal := by gcongr
    _ ≤ klBer p q + ENNReal.ofReal (Real.log 2) :=
        ofReal_mul_neg_log_le_klBer_add_log_two ⟨measureReal_nonneg, measureReal_le_one⟩
          ⟨hq0, measureReal_le_one⟩
    _ ≤ _ := by
        gcongr
        exact (klBer_measureReal_le_klDiv hs).trans (klDiv_outputMeasure_le A κ κ' hA)

end LMLExplore.Identification
