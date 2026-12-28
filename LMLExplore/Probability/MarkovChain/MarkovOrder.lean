/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.HasCondDistrib
public import LMLExplore.Probability.Process.WordProb
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Shift

import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.Probability.Kernel.IonescuTulcea.Traj
import LMLExplore.Probability.MarkovChain.MarkovProperty
import LMLExplore.Probability.ProductMeasure

/-!
# Markov laws of order `k`

A law `P` of sequences of letters of a measurable space `A` is a *Markov law of order `k`* with
kernel `κ : Kernel (Fin k → A) A` if, for every `n`, the conditional law of the letter `n + k` given
the previous ones is `κ` at the last `k` of them (`ProbabilityTheory.IsMarkovLaw`). The law of the
first `k` letters is free. The orders `0` and `1` are the i.i.d. sequences and the Markov chains.

For a Markov kernel, every law of the first `k` letters is that of exactly one Markov law of
order `k`, on any measurable space `A`. A Markov law of order `k` is one of every larger order, and
its words of length `k` are a Markov chain, whose transition kernel `κ.wordKernel` draws a letter
from `κ` at the current word, adds it at the end of the word and removes the first letter. On a
finite alphabet `A` this chain has a finite space of states, so that the results on finite Markov
chains apply to the Markov laws of every order. If the singletons of `A` are measurable, the
probability of a word is that of its first `k` letters times the product of the transition
probabilities.

The word of length `k` at time `t` of a sequence `ω`, that is `(ω t, …, ω (t + k - 1))`, is written
`initSeg k ((shift A)^[t] ω)`.

## Main definitions

* `ProbabilityTheory.lastLetters n k w`: the last `k` letters of a word `w` of length `n + k`.
* `ProbabilityTheory.IsMarkovLaw k κ P`: `P` is a Markov law of order `k` with kernel `κ`.
* `ProbabilityTheory.nextWord w a`: the word `w` without its first letter, followed by `a`.
* `ProbabilityTheory.Kernel.wordKernel κ`: the transition kernel of the words of length `k`.

## Main statements

* `ProbabilityTheory.existsUnique_isMarkovLaw`: for a Markov kernel `κ` and a finite measure `μ` on
  the words of length `k`, there is exactly one Markov law of order `k` with kernel `κ` for which
  the first `k` letters have law `μ`.
* `ProbabilityTheory.IsMarkovLaw.add_left`: a Markov law of order `k` is one of order `j + k`.
* `ProbabilityTheory.isMarkovLaw_zero_iff`: for a Markov kernel, the probability measures that are
  Markov laws of order `0` are the laws of the i.i.d. sequences.
* `ProbabilityTheory.isMarkovLaw_one_iff`: for a Markov kernel, the finite Markov laws of order `1`
  are Tau Ceti's laws `TauCeti.Probability.markovChainLaw` of the Markov chains.
* `ProbabilityTheory.IsMarkovLaw.wordProb_add`: for an s-finite measure and an s-finite kernel, if
  the singletons of `A` are measurable, the probability of a word of `n + k` letters is that of its
  first `k` letters times the product of `n` transition probabilities.
* `ProbabilityTheory.IsMarkovLaw.neg_log_wordProb_add`: the logarithm of this formula, for a finite
  measure and a Markov kernel, with the logarithms of the transition probabilities in `[-∞, 0]`.
* `ProbabilityTheory.IsMarkovLaw.hasLaw_initSeg_shift_iterate`: for a finite measure and a Markov
  kernel, the words of length `k` of a Markov law of order `k` are a Markov chain.

## Implementation notes

The definition and the statements are adapted from
`EValuesResearch/ForLMLExplore/Probability/MarkovChain/MarkovOrder.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. Existence and uniqueness are proved there with
an auxiliary sequence whose first term is a word. Here they come from the general statement of
`LMLExplore/Probability/Kernel/IonescuTulcea/Traj.lean`. The lemma
`IsMarkovLaw.neg_log_wordProb_add` is adapted from
`EValuesResearch/ForLMLExplore/InformationTheory/MarkovCrossEntropy.lean` of that project, at the
same commit.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

variable {A : Type*} {k : ℕ}

/-! ### The last letters of a word -/

/-- The last `k` letters of a word of length `n + k`. -/
def lastLetters (n k : ℕ) (w : Fin (n + k) → A) : Fin k → A := fun i ↦ w (Fin.natAdd n i)

/-- The letter `i` among the last `k` letters of a word of length `n + k` is its letter `n + i`. -/
@[simp]
lemma lastLetters_apply (n k : ℕ) (w : Fin (n + k) → A) (i : Fin k) :
    lastLetters n k w i = w (Fin.natAdd n i) := (rfl)

/-- The last `k` letters among the first `n + k` letters of a sequence are the first `k` letters of
the sequence shifted by `n`. -/
@[simp]
lemma lastLetters_initSeg (n k : ℕ) (ω : ℕ → A) :
    lastLetters n k (initSeg (n + k) ω) = initSeg k ((shift A)^[n] ω) := by
  ext i
  simp only [lastLetters_apply, initSeg_apply, shift_iterate_apply, Fin.val_natAdd]
  congr 1
  omega

variable [MeasurableSpace A]

/-- The last letters are a measurable function of the word. -/
@[fun_prop]
lemma measurable_lastLetters (n k : ℕ) : Measurable (lastLetters (A := A) n k) :=
  .of_eval fun _ ↦ measurable_pi_apply _

/-! ### Definition -/

/-- The law `P` of a sequence is a **Markov law of order `k`** with transition kernel `κ`: for every
`n`, the conditional law of the letter `n + k` given the previous ones is `κ` at the last `k` of
them. The law of the first `k` letters is free. -/
def IsMarkovLaw (k : ℕ) (κ : Kernel (Fin k → A) A) (P : Measure (ℕ → A)) : Prop :=
  ∀ n, HasCondDistrib (fun ω : ℕ → A ↦ ω (n + k)) (initSeg (n + k))
    (κ.comap (lastLetters n k) (measurable_lastLetters n k)) P

variable {κ : Kernel (Fin k → A) A} {P Q : Measure (ℕ → A)}

/-- Unfolding lemma for `IsMarkovLaw`. -/
lemma isMarkovLaw_iff : IsMarkovLaw k κ P ↔
    ∀ n, HasCondDistrib (fun ω : ℕ → A ↦ ω (n + k)) (initSeg (n + k))
      (κ.comap (lastLetters n k) (measurable_lastLetters n k)) P := .rfl

/-- The kernel `κ` at the last `k` letters of a word of `n` letters, for `k ≤ n`, and `0`
otherwise. -/
private noncomputable def wordStep (κ : Kernel (Fin k → A) A) (n : ℕ) : Kernel (Fin n → A) A :=
  if h : k ≤ n then κ.comap (fun w i ↦ w ⟨n - k + i, by omega⟩) (by fun_prop) else 0

private lemma wordStep_add (κ : Kernel (Fin k → A) A) (n : ℕ) :
    wordStep κ (n + k) = κ.comap (lastLetters n k) (measurable_lastLetters n k) := by
  ext1 w
  rw [wordStep, dite_eq_left (Nat.le_add_left k n), Kernel.comap_apply, Kernel.comap_apply]
  congr 1
  ext i
  simp only [lastLetters_apply]
  congr 1
  ext
  simp

private lemma isMarkovLaw_iff_forall_ge :
    IsMarkovLaw k κ P ↔ ∀ n ≥ k, HasCondDistrib (fun ω ↦ ω n) (initSeg n) (wordStep κ n) P := by
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [wordStep_add]
    exact h n
  · rw [← wordStep_add]
    exact h _ (Nat.le_add_left k n)

/-! ### Existence and uniqueness -/

/-- **Uniqueness.** Two Markov laws of order `k` with the same kernel and the same law of the first
`k` letters are equal, if one of them is finite. -/
theorem IsMarkovLaw.ext [IsFiniteMeasure P] (hP : IsMarkovLaw k κ P) (hQ : IsMarkovLaw k κ Q)
    (h : P.map (initSeg k) = Q.map (initSeg k)) : P = Q :=
  Measure.ext_of_hasCondDistrib_initSeg h (isMarkovLaw_iff_forall_ge.1 hP)
    (isMarkovLaw_iff_forall_ge.1 hQ)

/-- **Existence and uniqueness of the Markov laws of order `k`.** For every finite measure `μ` on
the words of length `k` and every Markov kernel `κ`, there is exactly one Markov law of order `k`
with kernel `κ` for which the first `k` letters have law `μ`. No condition on the mass of `P` is
needed: it is the mass of the law of the first `k` letters. -/
theorem existsUnique_isMarkovLaw (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ]
    (μ : Measure (Fin k → A)) [IsFiniteMeasure μ] :
    ∃! P : Measure (ℕ → A), IsMarkovLaw k κ P ∧ P.map (initSeg k) = μ := by
  simp only [isMarkovLaw_iff_forall_ge, and_comm (b := Measure.map _ _ = μ)]
  refine existsUnique_hasCondDistrib_initSeg μ fun n hn ↦ ?_
  rw [wordStep, dite_eq_left hn]
  infer_instance

/-! ### Comparison of the orders -/

/-- **A Markov law of order `k` is a Markov law of every larger order `j + k`**, for the kernel that
reads the last `k` of the last `j + k` letters. -/
theorem IsMarkovLaw.add_left (h : IsMarkovLaw k κ P) (j : ℕ) :
    IsMarkovLaw (j + k) (κ.comap (lastLetters j k) (measurable_lastLetters j k)) P := by
  refine isMarkovLaw_iff_forall_ge.2 fun n hn ↦ ?_
  have hk : k ≤ n := (Nat.le_add_left k j).trans hn
  convert! isMarkovLaw_iff_forall_ge.1 h n hk using 1
  ext1 w
  rw [wordStep, wordStep, dite_eq_left hn, dite_eq_left hk]
  simp only [Kernel.comap_apply]
  congr 1
  ext i
  simp only [lastLetters_apply, Fin.val_natAdd]
  congr 2
  omega

/-- **The Markov laws of order `0` are the laws of i.i.d. letters**: a probability measure is a
Markov law of order `0` with Markov kernel `κ` if and only if it is the law of independent letters
of law `κ default`, the value of `κ` at the empty word. -/
theorem isMarkovLaw_zero_iff {κ : Kernel (Fin 0 → A) A} [IsMarkovKernel κ]
    [IsProbabilityMeasure P] :
    IsMarkovLaw 0 κ P ↔ P = Measure.infinitePi fun _ ↦ κ default := by
  have h : IsMarkovLaw 0 κ (Measure.infinitePi fun _ ↦ κ default) := fun n ↦ by
    have h_const : κ.comap (lastLetters n 0) (measurable_lastLetters n 0) =
        Kernel.const _ (κ default) := by
      ext1 w
      rw [Kernel.comap_apply, Kernel.const_apply, Subsingleton.elim (lastLetters n 0 w) default]
    have h_indep := (indepFun_initSeg_shift_iterate (κ default) n).comp measurable_id
      (measurable_pi_apply 0)
    simp only [Function.comp_def, shift_iterate_apply, Nat.zero_add, id] at h_indep
    rw [h_const]
    exact h_indep.hasCondDistrib_const (by fun_prop)
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ _⟩
  refine ⟨fun hP ↦ hP.ext h ?_, fun hP ↦ by rwa [hP]⟩
  -- there is only one word of length `0`
  have h_initSeg : initSeg (𝓧 := A) 0 = fun _ ↦ default := funext fun _ ↦ Subsingleton.elim _ _
  simp [h_initSeg]

/-- **The Markov laws of order `1` are the laws of the Markov chains**: for a Markov kernel `κ` on
`A`, a finite measure `P` is a Markov law of order `1`, with kernel `κ` at the only letter of the
word, if and only if it is the law of the Markov chain with transition kernel `κ` started from the
law of the first letter. -/
theorem isMarkovLaw_one_iff {κ : Kernel A A} [IsMarkovKernel κ] [IsFiniteMeasure P] :
    IsMarkovLaw 1 (κ.comap (fun w ↦ w 0) (measurable_pi_apply 0)) P ↔
      P = markovChainLaw (P.map fun ω ↦ ω 0) κ := by
  have h_comap (n : ℕ) : (κ.comap (fun w : Fin 1 → A ↦ w 0) (measurable_pi_apply 0)).comap
      (lastLetters n 1) (measurable_lastLetters n 1) =
        κ.comap (fun w : Fin (n + 1) → A ↦ w (Fin.last n)) (measurable_pi_apply _) := by
    ext1 w
    simp only [Kernel.comap_apply, lastLetters_apply]
    congr 2
  refine ⟨fun h ↦ Measure.eq_markovChainLaw _ _ rfl fun n ↦ ?_, fun h n ↦ ?_⟩
  · rw [← h_comap]
    simpa only [initSeg_def] using (h n).map_eq
  · rw [h_comap, h]
    exact Measure.hasCondDistrib_eval_succ_markovChainLaw n

/-! ### The probability of a word -/

section WordProb

variable [MeasurableSingletonClass A]

/-- **The probability of a word under a Markov law of order `k`**, for an s-finite measure and an
s-finite kernel `κ`: the probability of the first `n + k` letters of `ω` is the probability of the
first `k` letters times the product of the probabilities of the `n` next ones, the letter `t + k`
under `κ` at the `k` letters before it. -/
theorem IsMarkovLaw.wordProb_add [SFinite P] [IsSFiniteKernel κ] (h : IsMarkovLaw k κ P) (n : ℕ)
    (ω : ℕ → A) : wordProb P (n + k) ω =
      wordProb P k ω * ∏ t ∈ Finset.range n, κ (initSeg k ((shift A)^[t] ω)) {ω (t + k)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.add_right_comm n 1 k]
    simpa using (h n).wordProb_succ ω

/-- **The logarithm of the probability of a word under a Markov law of order `k`**, for a finite
measure and a Markov kernel `κ`: minus the logarithm of the probability of the first `n + k` letters
of `ω` is that of the probability of the first `k` letters plus the sum of the costs
`log (1 / κ (ω t, …, ω (t + k - 1)) {ω (t + k)})`, which are in `[0, ∞]`, of the `n` next letters.
-/
theorem IsMarkovLaw.neg_log_wordProb_add [IsFiniteMeasure P] [IsMarkovKernel κ]
    (h : IsMarkovLaw k κ P) (n : ℕ) (ω : ℕ → A) :
    -ENNReal.log (wordProb P (n + k) ω) = -ENNReal.log (wordProb P k ω) +
      (∑ t ∈ Finset.range n,
        (ENNReal.log (κ (initSeg k ((shift A)^[t] ω)) {ω (t + k)})⁻¹).toENNReal : ℝ≥0∞) := by
  have h1 : ∏ t ∈ Finset.range n, κ (initSeg k ((shift A)^[t] ω)) {ω (t + k)} ≤ 1 :=
    Finset.prod_le_one fun _ _ ↦ prob_le_one
  rw [← ENNReal.toENNReal_log_inv_prod fun _ _ ↦ prob_le_one, ENNReal.coe_toENNReal_log_inv h1,
    h.wordProb_add, ENNReal.log_mul_add]
  refine EReal.neg_add (.inr ?_) (.inl ?_)
  · simpa using ne_top_of_le_ne_top ENNReal.one_ne_top h1
  · simpa using wordProb_ne_top P k ω

end WordProb

/-! ### The Markov chain of the words -/

/-- The word of length `k` that follows `w` in a sequence when the next letter is `a`: the word `w`
without its first letter, followed by `a`. -/
def nextWord (w : Fin k → A) (a : A) : Fin k → A := Fin.tail (Fin.snoc w a : Fin (k + 1) → A)

omit [MeasurableSpace A] in
/-- The next word is the tail of the word `w` followed by the letter `a`. -/
lemma nextWord_def (w : Fin k → A) (a : A) :
    nextWord w a = Fin.tail (Fin.snoc w a : Fin (k + 1) → A) := (rfl)

omit [MeasurableSpace A] in
/-- The word that follows the first `k` letters of a sequence is made of the first `k` letters of
the shifted sequence. -/
@[simp]
lemma nextWord_initSeg (k : ℕ) (ω : ℕ → A) :
    nextWord (initSeg k ω) (ω k) = initSeg k (shift A ω) := by
  rw [nextWord_def, ← initSeg_succ]
  ext i
  simp [Fin.tail]

/-- The next word is a measurable function of the word and of the letter. -/
@[fun_prop]
lemma measurable_nextWord (k : ℕ) :
    Measurable fun p : (Fin k → A) × A ↦ nextWord p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [nextWord_def, Fin.tail, ← MeasurableEquiv.finSuccProd_symm_apply]
  fun_prop

/-- **The transition kernel of the words of length `k`** of a Markov law of order `k` with kernel
`κ`: from the word `w`, draw a letter `a` with law `κ w` and go to the word `nextWord w a`. -/
noncomputable def Kernel.wordKernel (κ : Kernel (Fin k → A) A) : Kernel (Fin k → A) (Fin k → A) :=
  (Kernel.id ×ₖ κ).map fun p ↦ nextWord p.1 p.2

/-- From the word `w`, the next word is `nextWord w a` for a letter `a` of law `κ w`. -/
@[simp]
lemma Kernel.wordKernel_apply (κ : Kernel (Fin k → A) A) [IsSFiniteKernel κ] (w : Fin k → A) :
    κ.wordKernel w = (κ w).map (nextWord w) := by
  rw [wordKernel, Kernel.map_apply _ (measurable_nextWord k), Kernel.prod_apply]
  simp [Kernel.id_apply, Measure.dirac_prod, Function.comp_def,
    Measure.map_map (measurable_nextWord k) measurable_prodMk_left]

instance (κ : Kernel (Fin k → A) A) [IsMarkovKernel κ] : IsMarkovKernel κ.wordKernel :=
  Kernel.IsMarkovKernel.map _ (measurable_nextWord k)

/-- **The words of a Markov law of order `k` are a Markov chain.** Under a finite Markov law `P` of
order `k` with Markov kernel `κ`, the sequence of the words of length `k`, whose term `t` is
`(ω t, …, ω (t + k - 1))`, has the law of the Markov chain with transition kernel `κ.wordKernel`
started from the law of the first `k` letters. -/
theorem IsMarkovLaw.hasLaw_initSeg_shift_iterate [IsMarkovKernel κ] [IsFiniteMeasure P]
    (h : IsMarkovLaw k κ P) :
    HasLaw (fun ω t ↦ initSeg k ((shift A)^[t] ω))
      (markovChainLaw (P.map (initSeg k)) κ.wordKernel) P := by
  have h_meas (t : ℕ) : Measurable fun ω ↦ initSeg k ((shift A)^[t] ω) :=
    (measurable_initSeg k).comp (measurable_shift_iterate t)
  refine (hasLaw_markovChainLaw_iff (X := fun t ω ↦ initSeg k ((shift A)^[t] ω)) _ _
    fun t ↦ (h_meas t).aemeasurable).2 ⟨rfl, fun n ↦ ?_⟩
  have h_past : Measurable fun ω (i : Fin (n + 1)) ↦ initSeg k ((shift A)^[i] ω) :=
    .of_eval fun i ↦ h_meas i
  suffices HasCondDistrib (fun ω ↦ initSeg k ((shift A)^[n + 1] ω))
      (fun ω (i : Fin (n + 1)) ↦ initSeg k ((shift A)^[i] ω))
      (κ.wordKernel.comap (fun w ↦ w (Fin.last n)) (measurable_pi_apply _)) P by
    rw [prefixLaw_def, blockLaw_def]
    exact this.map_eq
  rw [hasCondDistrib_iff_forall_lintegral_eq h_past.aemeasurable (h_meas _).aemeasurable]
  intro g hg
  -- the first `n + 1` words are a function `G` of the first `n + k` letters, and the next word is a
  -- function of the last one and of the letter `n + k`
  let G (w : Fin (n + k) → A) (i : Fin (n + 1)) (j : Fin k) : A := w ⟨i + j, by omega⟩
  have hG : Measurable G := .of_eval fun i ↦ .of_eval fun j ↦ measurable_pi_apply _
  have hG_initSeg (ω : ℕ → A) :
      G (initSeg (n + k) ω) = fun i : Fin (n + 1) ↦ initSeg k ((shift A)^[i] ω) := by
    ext i j
    simp only [G, initSeg_apply, shift_iterate_apply]
    congr 1
    omega
  have h_next (ω : ℕ → A) :
      nextWord (initSeg k ((shift A)^[n] ω)) (ω (n + k)) = initSeg k ((shift A)^[n + 1] ω) := by
    have h_letter : ω (n + k) = (shift A)^[n] ω k := by
      rw [shift_iterate_apply]
      congr 1
      omega
    rw [h_letter, nextWord_initSeg, Function.iterate_succ_apply']
  have h_eq := HasCondDistrib.lintegral_comp_prodMk_eq_lintegral_lintegral (h n)
    (g := fun p ↦ g (G p.1, nextWord (lastLetters n k p.1) p.2)) (by fun_prop)
  simp only [hG_initSeg, lastLetters_initSeg, Kernel.comap_apply, h_next] at h_eq
  rw [h_eq]
  refine lintegral_congr fun ω ↦ ?_
  rw [Kernel.comap_apply, Kernel.wordKernel_apply, lintegral_map (by fun_prop) (by fun_prop)]
  simp

end ProbabilityTheory
