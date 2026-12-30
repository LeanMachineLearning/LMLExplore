/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.DependentNulls.KernelClosure
public import LMLExplore.EValues.SequenceNull.LogGrowth
public import LMLExplore.InformationTheory.DivergenceRate.TransitionRatio
public import Mathlib.Analysis.Asymptotics.LinearGrowth
import LMLExplore.EValues.EffectiveSet.Basic
import LMLExplore.EValues.Utility.Log

/-!
# The null of the Markov chains of a set of kernels, on a countable alphabet

The observations are the letters of a sequence in a set `A`, with the filtration `Filtration.piLT`,
whose time `n` has seen the first `n` letters. For a set `K` of Markov kernels from `A` to `A`, the
null `markovNull K` is the set of the laws of the Markov chains with a transition kernel in `K`,
with all the initial states. It has the same e-variables as the null with all the initial laws.

Let the alphabet be countable, and let `Q` be a probability measure on the sequences, the
alternative. This file bounds from above the largest expected logarithm under `Q` of an e-variable
of the first letters, `seqLogGrowth Filtration.piLT Q (markovNull K)`. After `n + 1` letters it is
at most `n * klRate Q κ`, for every kernel `κ` of the pointwise closure of `K`. The rows of these
kernels can have a mass less than one: the entries of Markov kernels can converge while a part of
their mass escapes to infinity. The infimum of `klRate Q κ` over the closure can then be smaller
than its infimum over `K`.

## Main definitions

* `ProbabilityTheory.markovNull K`: the laws of the chains of the Markov kernels of `K`, with all
  the initial states.

## Main statements

* `ProbabilityTheory.markovChainLaw_mem_effectiveSet_markovNull`: the chains of the Markov kernels
  of `K` with an initial measure of mass at most `1` are in the effective null.
* `ProbabilityTheory.setLIntegral_mul_inv_transitionRatio_le_of_mem_pointwiseClosure`: for a finite
  measure `Q`, bounds on the integrals of `f / L`, for `L` the likelihood ratio of `Q` to a kernel
  after a fixed or random number of transitions, pass from the kernels of `K` to the finite kernels
  of its pointwise closure.

In the next statements `K` is a set of Markov kernels, `κ` is in its pointwise closure and `Q` is a
probability measure, stationary or not.

* `ProbabilityTheory.IsEVar.lintegral_mul_inv_transitionRatio_le`: an e-variable of the first
  `n + 1` letters divided by the likelihood ratio of `Q` to `κ` after `n` transitions has mean at
  most `1` under `Q`.
* `ProbabilityTheory.seqLogGrowth_markovNull_add_one_le_sum_klStep`,
  `ProbabilityTheory.seqLogGrowth_markovNull_add_one_le_mul_klRate`: the largest expected logarithm
  after `n + 1` letters is at most `∑ k < n, klStep Q κ k`, and at most `n * klRate Q κ`.
* `ProbabilityTheory.linearGrowthSup_seqLogGrowth_markovNull_le`: the largest expected logarithm
  `a n` after `n` letters has `limsup (1/n) a n ≤ ⨅ κ, klRate Q κ`, over the pointwise closure.

## Implementation notes

For a kernel `κ` whose rows have a mass less than one there is no Markov chain, hence no law in the
effective null to compare `Q` with. The inequality for the e-variables is proved for the members of
`K`, with the chain that starts from the law of the first letter under `Q`, and it passes to the
closure by Fatou's lemma, as the likelihood ratio is continuous in the entries of the kernel.

Adapted from `EValuesResearch/Results/DependentNulls/CountableUpper.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where the null is given by a set of matrices.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62, *The rate for Markov, hidden Markov and ergodic nulls*, Section 7.
-/

public section

open Filter LinearGrowth MeasureTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### The null -/

section Null

variable {A : Type*} [MeasurableSpace A] {K K' : Set (Kernel A A)} {κ : Kernel A A}

/-- **The null of the Markov chains of a set of kernels, with all the initial states**: the laws of
the chains whose transition kernel is a Markov kernel of `K` and whose initial state is fixed. The
members of `K` that are not Markov kernels do not contribute. -/
def markovNull (K : Set (Kernel A A)) : Set (Measure (ℕ → A)) :=
  {P | ∃ (κ : Kernel A A) (_ : IsMarkovKernel κ) (x : A),
    κ ∈ K ∧ P = markovChainLaw (Measure.dirac x) κ}

/-- Unfolding lemma for the membership in `markovNull`. -/
lemma mem_markovNull_iff {P : Measure (ℕ → A)} : P ∈ markovNull K ↔
    ∃ (κ : Kernel A A) (_ : IsMarkovKernel κ) (x : A),
      κ ∈ K ∧ P = markovChainLaw (Measure.dirac x) κ := Iff.rfl

/-- The law of the chain of a Markov kernel of `K` started at a state is in the null. -/
lemma markovChainLaw_dirac_mem_markovNull [IsMarkovKernel κ] (hκ : κ ∈ K) (x : A) :
    markovChainLaw (Measure.dirac x) κ ∈ markovNull K := ⟨κ, ‹_›, x, hκ, rfl⟩

/-- The members of the null are probability measures. -/
lemma isProbabilityMeasure_of_mem_markovNull {P : Measure (ℕ → A)} (hP : P ∈ markovNull K) :
    IsProbabilityMeasure P := by
  obtain ⟨κ, _, x, -, rfl⟩ := hP
  infer_instance

/-- The null of the Markov chains is monotone in the set of kernels. -/
@[gcongr]
lemma markovNull_mono (h : K ⊆ K') : markovNull K ⊆ markovNull K' :=
  fun _ ⟨κ, hκ, x, hκK, hP⟩ ↦ ⟨κ, hκ, x, h hκK, hP⟩

/-- With no kernel, the null is empty. -/
@[simp]
lemma markovNull_empty : markovNull (∅ : Set (Kernel A A)) = ∅ := by
  ext P
  simp [mem_markovNull_iff]

/-- **All the initial laws.** The law of the chain of a Markov kernel of `K` with an initial measure
of mass at most `1` is in the effective null: the null with all the initial states and the null with
all the initial laws have the same e-variables. -/
lemma markovChainLaw_mem_effectiveSet_markovNull [IsMarkovKernel κ] (hκ : κ ∈ K) {ν : Measure A}
    (hν : ν univ ≤ 1) : markovChainLaw ν κ ∈ effectiveSet (markovNull K) := by
  rw [Measure.markovChainLaw_eq_comp]
  refine comp_mem_effectiveSet hν (.of_forall fun x ↦ subset_effectiveSet ?_)
  rw [Kernel.markovChainKernel_apply]
  exact markovChainLaw_dirac_mem_markovNull hκ x

end Null

/-! ### Countable alphabets: the kernels of the closure -/

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {Q : Measure (ℕ → A)} {K : Set (Kernel A A)} {κ : Kernel A A} {n : ℕ}

/-- **Fatou's lemma on the pointwise closure of a set of kernels.** Let `Q` be a finite measure on
the sequences of letters of a countable alphabet with measurable singletons, `f ≥ 0` a measurable
function and `σ` a measurable time, for instance a constant. A bound on the integral over a set `s`
of `f / L`, for `L` the likelihood ratio of `Q` to `η` after `σ` transitions, that holds for all the
kernels `η` of a set `K` holds for the finite kernels of the pointwise closure of `K`. -/
theorem setLIntegral_mul_inv_transitionRatio_le_of_mem_pointwiseClosure [IsFiniteMeasure Q]
    [IsFiniteKernel κ] (hκ : κ ∈ Kernel.pointwiseClosure K) {s : Set (ℕ → A)}
    {f : (ℕ → A) → ℝ≥0∞} (hf : Measurable f) {σ : (ℕ → A) → ℕ} (hσ : Measurable σ) {C : ℝ≥0∞}
    (h : ∀ η ∈ K, ∫⁻ ω in s, f ω * (transitionRatio Q η (σ ω) ω)⁻¹ ∂Q ≤ C) :
    ∫⁻ ω in s, f ω * (transitionRatio Q κ (σ ω) ω)⁻¹ ∂Q ≤ C := by
  obtain ⟨κs, hκs, hlim⟩ := Kernel.mem_pointwiseClosure_iff_exists_seq.1 hκ
  have hm (i : ℕ) : Measurable fun ω ↦ f ω * (transitionRatio Q (κs i) (σ ω) ω)⁻¹ :=
    hf.mul (Measurable.comp (g := fun p : ℕ × (ℕ → A) ↦ (transitionRatio Q (κs i) p.1 p.2)⁻¹)
      (measurable_from_prod_countable_right fun n ↦ (measurable_transitionRatio Q (κs i) n).inv)
      (hσ.prodMk measurable_id))
  calc ∫⁻ ω in s, f ω * (transitionRatio Q κ (σ ω) ω)⁻¹ ∂Q
  _ ≤ ∫⁻ ω in s, liminf (fun i ↦ f ω * (transitionRatio Q (κs i) (σ ω) ω)⁻¹) atTop ∂Q := by
    refine lintegral_mono fun ω ↦ ?_
    rcases eq_or_ne (transitionRatio Q κ (σ ω) ω)⁻¹ 0 with h0 | h0
    · simp [h0]
    · exact (ENNReal.Tendsto.const_mul (tendsto_transitionRatio hlim (σ ω) ω).inv
        (.inl h0)).liminf_eq.ge
  _ ≤ liminf (fun i ↦ ∫⁻ ω in s, f ω * (transitionRatio Q (κs i) (σ ω) ω)⁻¹ ∂Q) atTop :=
    lintegral_liminf_le hm
  _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun b hb ↦
    hb.exists.elim fun i hi ↦ hi.trans (h _ (hκs i))

omit [Countable A] [MeasurableSingletonClass A] in
/-- The rows of the Markov kernels have mass at most `1`. -/
private lemma measure_univ_le_one (hK : ∀ η ∈ K, IsMarkovKernel η) (η : Kernel A A) (hη : η ∈ K)
    (x : A) : η x univ ≤ 1 :=
  have := hK η hη
  prob_le_one

/-- The members of the pointwise closure of a set of Markov kernels are finite kernels. -/
private lemma isFiniteKernel_of_forall_isMarkovKernel (hK : ∀ η ∈ K, IsMarkovKernel η)
    (hκ : κ ∈ Kernel.pointwiseClosure K) : IsFiniteKernel κ :=
  Kernel.isFiniteKernel_of_mem_pointwiseClosure (measure_univ_le_one hK) ENNReal.one_ne_top hκ

variable [IsProbabilityMeasure Q]

omit [Countable A] [MeasurableSingletonClass A] in
/-- The chain of a kernel of `K` that starts from the law of the first letter under `Q` is in the
effective null. -/
private lemma markovChainLaw_map_eval_zero_mem_effectiveSet [IsMarkovKernel κ] (hκ : κ ∈ K) :
    markovChainLaw (Q.map fun ω ↦ ω 0) κ ∈ effectiveSet (markovNull K) :=
  markovChainLaw_mem_effectiveSet_markovNull hκ
    ((Measure.map_apply (measurable_pi_apply 0) .univ).trans_le prob_le_one)

/-- **An e-variable against the likelihood ratio.** Let `K` be a set of Markov kernels on a
countable alphabet with measurable singletons, let `E` be an e-variable of the first `n + 1` letters
for the null of the chains of the kernels of `K` with all the initial states, and let `Q` be a
probability measure on the sequences. For every kernel `κ` of the pointwise closure of `K`, the
ratio of `E` to the likelihood ratio of `Q` to `κ` after `n` transitions has mean at most `1` under
`Q`. -/
theorem IsEVar.lintegral_mul_inv_transitionRatio_le (hK : ∀ η ∈ K, IsMarkovKernel η)
    (hκ : κ ∈ Kernel.pointwiseClosure K) {E : (ℕ → A) → ℝ≥0∞} (hE : IsEVar E (markovNull K))
    (hEn : Measurable[Filtration.piLT (X := fun _ : ℕ ↦ A) (n + 1)] E) :
    ∫⁻ ω, E ω * (transitionRatio Q κ n ω)⁻¹ ∂Q ≤ 1 := by
  have := isFiniteKernel_of_forall_isMarkovKernel hK hκ
  rw [← setLIntegral_univ]
  refine setLIntegral_mul_inv_transitionRatio_le_of_mem_pointwiseClosure hκ hE.measurable
    (σ := fun _ ↦ n) measurable_const fun η hη ↦ ?_
  have := hK η hη
  rw [setLIntegral_univ]
  calc ∫⁻ ω, E ω * (transitionRatio Q η n ω)⁻¹ ∂Q
  _ = ∫⁻ ω, E ω * (wordProb (markovChainLaw (Q.map fun ω ↦ ω 0) η) (n + 1) ω /
      wordProb Q (n + 1) ω) ∂Q := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_forall_wordProb_ne_zero Q] with ω hω
    rw [transitionRatio_eq_wordProb_div_markovChainLaw,
      ENNReal.inv_div (.inr (wordProb_ne_top Q _ ω)) (.inr (hω _))]
  _ ≤ ∫⁻ ω, E ω ∂markovChainLaw (Q.map fun ω ↦ ω 0) η := lintegral_mul_wordProb_div_le _ _ hEn
  _ ≤ 1 := (isEVar_effectiveSet_iff.2 hE).lintegral_le_one
    (markovChainLaw_map_eval_zero_mem_effectiveSet hη)

/-! ### Countable alphabets: the upper bound on the expected logarithms -/

/-- **The largest expected logarithm of the first letters.** Let `K` be a set of Markov kernels on a
countable alphabet with measurable singletons. The null is the set of the laws of the chains of the
kernels of `K`, with all the initial states. For every probability measure `Q` on the sequences,
stationary or not, and every kernel `κ` of the pointwise closure of `K`, the largest expected
logarithm under `Q` of an e-variable of the first `n + 1` letters is at most
`∑ k < n, klStep Q κ k`, the sum of the relative entropies of the letters after the first one given
the letters before them. -/
theorem seqLogGrowth_markovNull_add_one_le_sum_klStep (hK : ∀ η ∈ K, IsMarkovKernel η)
    (hκ : κ ∈ Kernel.pointwiseClosure K) (n : ℕ) :
    seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ A)) Q (markovNull K) (n + 1) ≤
      ∑ k ∈ Finset.range n, klStep Q κ k := by
  have := isFiniteKernel_of_forall_isMarkovKernel hK hκ
  rw [← eintegral_log_transitionRatio]
  exact seqLogGrowth_le_iff.2 fun E hE hEn ↦
    eintegral_log_le_eintegral_log_of_lintegral_mul_inv_le_one hE.measurable.aemeasurable
      (by fun_prop) (eintegral_log_transitionRatio_ne_bot Q κ n)
      (hE.lintegral_mul_inv_transitionRatio_le hK hκ hEn)

/-- **The largest expected logarithm and the divergence rate** (one inequality of
[EVR26, Note 62, Theorem 9]). Let `K` be a set of Markov kernels on a countable alphabet with
measurable singletons. The null is the set of the laws of the chains of the kernels of `K`, with all
the initial states. For every probability measure `Q` on the sequences, stationary or not, and every
kernel `κ` of the pointwise closure of `K`, the largest expected logarithm under `Q` of an
e-variable of the first `n + 1` letters is at most `n * klRate Q κ`. -/
theorem seqLogGrowth_markovNull_add_one_le_mul_klRate (hK : ∀ η ∈ K, IsMarkovKernel η)
    (hκ : κ ∈ Kernel.pointwiseClosure K) (n : ℕ) :
    seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ A)) Q (markovNull K) (n + 1) ≤
      n * klRate Q κ := by
  refine (seqLogGrowth_markovNull_add_one_le_sum_klStep hK hκ n).trans ?_
  exact (Finset.sum_le_sum fun k _ ↦ klStep_le_klRate Q κ k).trans_eq (by simp)

/-- **The rate in expectation is at most the smallest divergence rate over the closure** (one
inequality of [EVR26, Note 62, Theorem 9]). Let `K` be a set of Markov kernels on a countable
alphabet with measurable singletons. The null is the set of the laws of the chains of the kernels of
`K`, with all the initial states. For every probability measure `Q` on the sequences, stationary or
not, the largest expected logarithm `a n` under `Q` of an e-variable of the first `n` letters has
`limsup (1/n) a n ≤ ⨅ κ, klRate Q κ`, for `κ` in the pointwise closure of `K`. -/
theorem linearGrowthSup_seqLogGrowth_markovNull_le (hK : ∀ η ∈ K, IsMarkovKernel η) :
    linearGrowthSup (seqLogGrowth (Filtration.piLT (X := fun _ : ℕ ↦ A)) Q (markovNull K)) ≤
      ⨅ κ ∈ Kernel.pointwiseClosure K, klRate Q κ := by
  refine le_iInf₂ fun κ hκ ↦ Eventually.linearGrowthSup_le (.of_forall fun n ↦ ?_)
  rw [mul_comm]
  exact (monotone_seqLogGrowth _ _ _ (Nat.le_succ n)).trans
    (seqLogGrowth_markovNull_add_one_le_mul_klRate hK hκ n)

end ProbabilityTheory
