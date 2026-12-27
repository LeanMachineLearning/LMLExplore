/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.DivergenceRate.Basic
public import LMLExplore.Probability.Process.WordProb
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral.Countable
import LMLExplore.MeasureTheory.Integral.Lebesgue.Countable
import LMLExplore.Probability.Kernel.Composition.MeasureCompProd

/-!
# The relative entropy rate on a countable alphabet

Let `Q` be a finite measure on the sequences of letters of a countable alphabet `A` with measurable
singletons, and let `κ` be a kernel from `A` to `A`, seen as the matrix `κ x {y}`. The rate
`klRate Q κ` is the supremum over `n` of the conditional relative entropies `klStep Q κ n` of a
letter given the `n + 1` letters before it.

On a countable alphabet, `klStep Q κ n` is the mean of a logarithm of probabilities of words. It is
lower semicontinuous in the matrix `κ` for the convergence of each entry, and so is the rate. Mass
can escape from the rows: the limit of transition matrices can have rows of mass less than one.

## Main statements

The alphabet `A` is countable with measurable singletons and `Q` is a finite measure.

* `ProbabilityTheory.klStep_eq_eintegral_log_wordProb`: for a finite kernel `κ`, `klStep Q κ n` is
  the mean under `Q` of `log (q_{n + 2} / (q_{n + 1} κ(ω_n, ω_{n + 1})))`, for `q_k` the
  probability under `Q` of the first `k` letters of `ω`.
* `ProbabilityTheory.klStep_le_liminf_of_tendsto_measure_singleton`,
  `ProbabilityTheory.klRate_le_liminf_of_tendsto_measure_singleton`: if the entries of the kernels
  `κs i`, whose rows have bounded mass, tend to those of `κ`, then
  `klStep Q κ n ≤ liminf klStep Q (κs i) n` and `klRate Q κ ≤ liminf klRate Q (κs i)`.

## Implementation notes

Adapted from `EValuesResearch/Results/DependentNulls/CountableBasic.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the rows of the matrices have mass at most
one.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 7.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {Q : Measure (ℕ → A)} [IsFiniteMeasure Q] {κ : Kernel A A}

/-- On a countable alphabet with measurable singletons, for a finite measure `Q` and a finite kernel
`κ`, the relative entropy of a letter given the `n + 1` letters before it is the mean under `Q` of
`log (q_{n + 2} / (q_{n + 1} κ(ω_n, ω_{n + 1})))`, for `q_k = wordProb Q k ω` the probability of the
first `k` letters. -/
theorem klStep_eq_eintegral_log_wordProb [IsFiniteKernel κ] (n : ℕ) :
    klStep Q κ n = ∫ᵉ ω, ENNReal.log (wordProb Q (n + 2) ω /
      (wordProb Q (n + 1) ω * κ (ω n) {ω (n + 1)})) ∂Q := by
  have hm : Measurable fun ω : ℕ → A ↦ (initSeg (n + 1) ω, ω (n + 1)) := by fun_prop
  rw [klStep_def, klIntegral_eq_eintegral_log_measure_singleton_div,
    eintegral_map (measurable_of_countable _) hm]
  refine eintegral_congr_ae (.of_forall fun ω ↦ ?_)
  have hω : (fun η : ℕ → A ↦ (initSeg (n + 1) η, η (n + 1))) ⁻¹'
      {(initSeg (n + 1) ω, ω (n + 1))} = {η | ∀ i < n + 2, η i = ω i} := by
    ext η
    simp [funext_iff, Fin.forall_iff, Nat.forall_lt_succ_right (n := n + 1)]
  rw [Measure.compProd_apply_singleton, ← wordProb_eq_map, wordProb_def Q (n + 2),
    Measure.map_apply hm (.singleton _), hω]
  simp

/-- On a countable alphabet with measurable singletons, the relative entropy of a letter given the
`n + 1` letters before it, for a finite measure `Q`, is **lower semicontinuous in the matrix**: if
the entries `κs i x {y}` tend to `κ x {y}` along a filter, for kernels `κs i` whose rows eventually
have mass at most a finite constant `c`, then `klStep Q κ n ≤ liminf klStep Q (κs i) n`. -/
theorem klStep_le_liminf_of_tendsto_measure_singleton {ι : Type*} {l : Filter ι}
    {κs : ι → Kernel A A} {c : ℝ≥0∞} (hc : c ≠ ∞) (hκc : ∀ᶠ i in l, ∀ x, κs i x univ ≤ c)
    (hκ : ∀ x y, Tendsto (fun i ↦ κs i x {y}) l (𝓝 (κ x {y}))) (n : ℕ) :
    klStep Q κ n ≤ liminf (fun i ↦ klStep Q (κs i) n) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have : IsFiniteKernel κ := ⟨c, hc.lt_top, fun x ↦
    (measure_le_liminf_of_tendsto_measure_singleton (hκ x) univ).trans
      (liminf_le_of_frequently_le' (hκc.mono fun i hi ↦ hi x).frequently)⟩
  simp_rw [klStep_def]
  refine klIntegral_le_liminf_of_tendsto_measure_singleton (c := c * Q univ)
    (ENNReal.mul_ne_top hc (measure_ne_top Q _)) (fun _ ↦ tendsto_const_nhds) tendsto_const_nhds
    (hκc.mono fun i hi ↦ ?_) fun p ↦ ?_
  · have : IsFiniteKernel (κs i) := ⟨c, hc.lt_top, hi⟩
    rw [Measure.compProd_apply .univ, ← lintegral_const, ← lintegral_map (f := fun _ ↦ c)
      measurable_const (measurable_initSeg (𝓧 := A) (n + 1))]
    exact lintegral_mono fun w ↦ hi _
  · rw [Measure.compProd_apply_singleton]
    refine (ENNReal.Tendsto.const_mul (hκ _ _) (.inr (measure_ne_top _ _))).congr' ?_
    filter_upwards [hκc] with i hi
    have : IsFiniteKernel (κs i) := ⟨c, hc.lt_top, hi⟩
    rw [Measure.compProd_apply_singleton]
    simp

/-- **The relative entropy rate is lower semicontinuous in the matrix** [EVR26, Note 62, proof of
Theorem 9]. On a countable alphabet with measurable singletons, for a finite measure `Q`, if the
entries `κs i x {y}` tend to `κ x {y}` along a filter, for kernels `κs i` whose rows eventually have
mass at most a finite constant `c`, then `klRate Q κ ≤ liminf klRate Q (κs i)`. -/
theorem klRate_le_liminf_of_tendsto_measure_singleton {ι : Type*} {l : Filter ι}
    {κs : ι → Kernel A A} {c : ℝ≥0∞} (hc : c ≠ ∞) (hκc : ∀ᶠ i in l, ∀ x, κs i x univ ≤ c)
    (hκ : ∀ x y, Tendsto (fun i ↦ κs i x {y}) l (𝓝 (κ x {y}))) :
    klRate Q κ ≤ liminf (fun i ↦ klRate Q (κs i)) l :=
  (klRate_def Q κ).trans_le <| iSup_le fun n ↦
    (klStep_le_liminf_of_tendsto_measure_singleton hc hκc hκ n).trans <|
      liminf_le_liminf <| .of_forall fun i ↦ klStep_le_klRate Q (κs i) n

end ProbabilityTheory
