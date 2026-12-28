/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.Correctness.Basic
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
public import LMLExplore.SequentialLearning.DivergenceDecomposition
public import Mathlib.Probability.Distributions.Gaussian.Real
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import LMLExplore.MeasureTheory.Measure.WithDensity
import LMLExplore.Probability.Distributions.Gaussian.Real
import LMLExplore.SequentialLearning.HistoryDensity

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

Two other comparisons do not involve the relative entropy. They hold for the events on which the
algorithm has stopped, and do not require that it stops almost surely. By Fatou's lemma, an upper
bound on the probability of such an event on a sequence of bandits holds on their limit, in the
sense of the densities of the arms. And if two bandits differ at one arm `c` only, the square of the
probability that the event occurs with at most `r` pulls of `c` on one of them is at most `D ^ r`
times the probability of the event on the other, for a constant `D` that depends on the two laws of
the arm `c`. This gives lower bounds on a number of pulls with high probability, where the
transportation lemma bounds an expected number of pulls.

## Main statements

* `LMLExplore.Identification.histOutputMeasure_bandit_le_liminf`: if the densities of the arms of
  `κ` are at most the lower limits of those of the bandits `κ' i` along a countably generated
  filter, then `P_κ(E) ≤ liminf_i P_{κ' i}(E)` for every event `E` on which the algorithm has
  stopped.
* `LMLExplore.Identification.sq_histOutputMeasure_bandit_pullCount'_le`: if `κ` and `κ₀` differ at
  the arm `c` only and `κ c` has a density `g` with respect to `κ₀ c`, with `∫ g dκ_c ≤ D`, then
  `P_κ(E, N_c(τ) ≤ r) ^ 2 ≤ D ^ r P_κ₀(E)` for every event `E` on which the algorithm has stopped.
* `LMLExplore.Identification.sq_measureReal_histOutputMeasure_pullCount'_le_of_gaussianReal`: the
  case of Gaussian laws `κ c = 𝒩(m, w)` and `κ₀ c = 𝒩(x, w)`, with `w ≠ 0`:
  `P_κ(E, N_c(τ) ≤ r) ^ 2 ≤ exp ((m - x) ^ 2 / w * r) P_κ₀(E)`.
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

## Implementation notes

`histOutputMeasure_bandit_le_liminf` and `sq_histOutputMeasure_bandit_pullCount'_le` generalize two
steps of the lower bound of [EVR26, Note 67], for the best arm of Gaussian arms. The first is
adapted from `EValuesResearch/Results/SecondOrderIdentification/Lemmas.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`; the second replaces the lemma
`measureReal_lt_le` of `VariationalBound.lean` in the same folder.

## References

* E. Kaufmann, O. Cappé and A. Garivier, *On the complexity of best-arm identification in
  multi-armed bandit models*, JMLR 17 (2016), Lemma 1.
* A. Garivier, P. Ménard and G. Stoltz, *Explore first, exploit next: the true shape of regret in
  bandit problems*, Math. Oper. Res. 44 (2019), for the proof of the transportation lemma by data
  processing.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, Note 67 and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning

open scoped ENNReal NNReal

namespace LMLExplore.Identification

variable {𝓐 𝓨 𝓓 : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {m𝓓 : MeasurableSpace 𝓓}

/-! ### Limits of bandits, and an arm that is pulled few times -/

section Density

variable {A : IdentAlg Unit 𝓐 𝓨 𝓓} {κ κ₀ : Kernel 𝓐 𝓨} [IsMarkovKernel κ] [IsMarkovKernel κ₀]
  {E : Set ((Σ n : ℕ, Hist Unit 𝓐 𝓨 n) × 𝓓)}

/-- **An upper bound on the probability of an event extends to the limits of bandits.** Let the
bandits `κ` and `κ' i` have arm laws with densities `g a` and `G i a` with respect to the same laws
`κ₀ a`, such that `g a y ≤ liminf_i G i a y` along a countably generated filter `l`, for every arm
`a` and every reward `y`. Then for every measurable event `E` of the stopped history and the output,
on which the algorithm `A` has stopped, `P_κ(E) ≤ liminf_i P_{κ' i}(E)`. -/
theorem histOutputMeasure_bandit_le_liminf {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {κ' : ι → Kernel 𝓐 𝓨} [∀ i, IsMarkovKernel (κ' i)] {g : 𝓐 → 𝓨 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hκ : ∀ a, κ a = (κ₀ a).withDensity (g a))
    {G : ι → 𝓐 → 𝓨 → ℝ≥0∞} (hG : ∀ i, Measurable (Function.uncurry (G i)))
    (hκ' : ∀ i a, κ' i a = (κ₀ a).withDensity (G i a))
    (hle : ∀ a y, g a y ≤ Filter.liminf (fun i ↦ G i a y) l) (hE : MeasurableSet E)
    (hES : E ⊆ Prod.fst ⁻¹' A.stopSet) :
    histOutputMeasure A (Environment.bandit κ) E ≤
      Filter.liminf (fun i ↦ histOutputMeasure A (Environment.bandit (κ' i)) E) l := by
  simp_rw [histOutputMeasure_eq_setLIntegral hE hES]
  exact setLIntegral_stoppedHistMeasure_bandit_le_liminf hg hκ hG hκ' hle A.measurableSet_stopSet
    (Kernel.measurable_kernel_prodMk_left hE)

/-- **Changing the law of an arm that is pulled few times.** Let the bandits `κ` and `κ₀` differ at
the arm `c` only, where `κ c` has the density `g` with respect to `κ₀ c`, with `∫ g dκ_c ≤ D`. For
every measurable event `E` of the stopped history and the output, on which the algorithm `A` has
stopped, and every real `r`, `P_κ(E, N_c(τ) ≤ r) ^ 2 ≤ D ^ r P_κ₀(E)`, where `N_c(τ)` is the number
of pulls of `c` before the stopping time `τ`. -/
theorem sq_histOutputMeasure_bandit_pullCount'_le [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐]
    {c : 𝓐} (hκ : ∀ a ≠ c, κ a = κ₀ a) {g : 𝓨 → ℝ≥0∞} (hg : Measurable g)
    (hc : κ c = (κ₀ c).withDensity g) {D : ℝ≥0∞} (hD : ∫⁻ y, g y ∂κ c ≤ D)
    (hE : MeasurableSet E) (hES : E ⊆ Prod.fst ⁻¹' A.stopSet) (r : ℝ) :
    histOutputMeasure A (Environment.bandit κ) {p ∈ E | (pullCount' p.1.1 p.1.2 c : ℝ) ≤ r} ^ 2 ≤
      D ^ r * histOutputMeasure A (Environment.bandit κ₀) E := by
  set F := {x : Σ n : ℕ, Hist Unit 𝓐 𝓨 n | (pullCount' x.1 x.2 c : ℝ) ≤ r}
  have hF : MeasurableSet F := measurableSet_le (by fun_prop) measurable_const
  have hEF : {p ∈ E | (pullCount' p.1.1 p.1.2 c : ℝ) ≤ r} = E ∩ Prod.fst ⁻¹' F := rfl
  have hD1 : 1 ≤ D := by
    refine le_trans ?_ hD
    rw [hc]
    refine one_le_lintegral_withDensity_self hg.aemeasurable ?_
    rw [← withDensity_apply_univ, ← hc, measure_univ]
  have hEFm : MeasurableSet (E ∩ Prod.fst ⁻¹' F) := hE.inter (measurable_fst hF)
  rw [hEF, histOutputMeasure_eq_setLIntegral hEFm (Set.inter_subset_left.trans hES),
    histOutputMeasure_eq_setLIntegral hE hES, ← lintegral_const_mul _
      (Kernel.measurable_kernel_prodMk_left hE)]
  refine (sq_setLIntegral_stoppedHistMeasure_bandit_le (ν₀ := κ₀)
    (g := fun a y ↦ if a = c then g y else 1) (D := fun a ↦ if a = c then D else 1)
    (Measurable.ite (measurable_fst (measurableSet_singleton c)) (hg.comp measurable_snd)
      measurable_const) (fun a ↦ ?_) (fun a ↦ ?_) A.measurableSet_stopSet
      (Kernel.measurable_kernel_prodMk_left hEFm)).trans (lintegral_mono fun x ↦ ?_)
  · by_cases ha : a = c
    · simpa [ha] using hc
    · simp [ha, hκ a ha, ← Pi.one_def]
  · by_cases ha : a = c
    · simpa [ha] using hD
    · simp [ha]
  · by_cases hx : x ∈ F
    · -- the product of the second moments is `D` to the power of the number of pulls of `c`
      have hprod : ∏ t, (if (x.2 t).action = c then D else 1) = D ^ (pullCount' x.1 x.2 c : ℝ) := by
        rw [ENNReal.rpow_natCast, pullCount'_eq_sum, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_congr rfl fun t _ ↦ by split_ifs <;> simp
      rw [hprod]
      gcongr
      · exact hx
      · exact (pow_le_of_le_one zero_le prob_le_one two_ne_zero).trans
          (measure_mono (Set.preimage_mono Set.inter_subset_left))
    · simp [hx, Set.preimage_preimage]

end Density

section Gaussian

variable {A : IdentAlg Unit 𝓐 ℝ 𝓓} {κ κ₀ : Kernel 𝓐 ℝ} [IsMarkovKernel κ] [IsMarkovKernel κ₀]

/-- **Changing the mean of a Gaussian arm that is pulled few times.** Let the bandits `κ` and `κ₀`
differ at the arm `c` only, with laws `𝒩(m, w)` and `𝒩(x, w)`, where `w ≠ 0`. For every measurable
event `E` of the stopped history and the output, on which the algorithm `A` has stopped, and every
real `r`, `P_κ(E, N_c(τ) ≤ r) ^ 2 ≤ exp ((m - x) ^ 2 / w * r) P_κ₀(E)`, where `N_c(τ)` is the number
of pulls of `c` before the stopping time `τ`. -/
theorem sq_measureReal_histOutputMeasure_pullCount'_le_of_gaussianReal [DecidableEq 𝓐]
    [MeasurableSingletonClass 𝓐] {c : 𝓐} (hκ : ∀ a ≠ c, κ a = κ₀ a) {m x : ℝ} {w : ℝ≥0}
    (hw : w ≠ 0) (hm : κ c = gaussianReal m w) (hx : κ₀ c = gaussianReal x w)
    {E : Set ((Σ n : ℕ, Hist Unit 𝓐 ℝ n) × 𝓓)} (hE : MeasurableSet E)
    (hES : E ⊆ Prod.fst ⁻¹' A.stopSet) (r : ℝ) :
    (histOutputMeasure A (Environment.bandit κ)).real
        {p ∈ E | (pullCount' p.1.1 p.1.2 c : ℝ) ≤ r} ^ 2 ≤
      Real.exp ((m - x) ^ 2 / w * r) * (histOutputMeasure A (Environment.bandit κ₀)).real E := by
  have key := sq_histOutputMeasure_bandit_pullCount'_le hκ
    (g := fun y ↦ ENNReal.ofReal (Real.exp ((m - x) * (y - (x + m) / 2) / w))) (by fun_prop)
    (by rw [hm, hx, withDensity_ofReal_exp_gaussianReal x m hw])
    (D := ENNReal.ofReal (Real.exp ((m - x) ^ 2 / w)))
    (by rw [hm, lintegral_ofReal_exp_gaussianReal_self]) hE hES r
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at key
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) key
  rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h

end Gaussian

/-! ### The relative entropy at the stopping time -/

variable [Fintype 𝓐] [DecidableEq 𝓐] [MeasurableSingletonClass 𝓐]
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
