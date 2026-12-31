/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Process.MaxWordProb
public import Mathlib.Analysis.Asymptotics.ExpGrowth
import LMLExplore.Analysis.Asymptotics.ExpGrowth
import LMLExplore.MeasureTheory.Integral.Lebesgue.ExpGrowth

/-!
# The likelihood ratio e-process for a null of laws of sequences

The observations are the letters of a sequence `ω : ℕ → A` in a countable alphabet `A` with
measurable singletons, with the filtration `Filtration.piLT`, whose time `n` has seen the first `n`
letters. The null `N` is any set of measures on sequences: its members need not make the letters
independent, nor be dominated by one measure. For a measure `Q` of mass at most `1`, the ratio of
the probability of the first `n` letters under `Q` to the largest one under the members of the null,
`wordProb Q n ω / maxWordProb N n ω`, is an e-process for `N`. This is universal inference
[WRB20, Theorem 9] with the likelihoods of the words, for a numerator `Q` fixed in advance.

Conversely, each member `P` of the null bounds the evidence of every sequence of e-variables of the
first `n` letters: for a finite measure `Q`, it grows `Q`-almost surely at most as fast as the
likelihood ratio of `Q` to `P`.

## Main statements

* `ProbabilityTheory.isEProcess_of_mul_wordProb_le`: an adapted process `E` with
  `E n ω * wordProb P n ω ≤ wordProb Q n ω` for `P`-almost every `ω`, for every `P ∈ N` and one
  measure `Q` of mass at most `1`, is an e-process for `N`.
* `ProbabilityTheory.isEProcess_wordProb_div_maxWordProb`: the likelihood ratio
  `wordProb Q n ω / maxWordProb N n ω` is an e-process for every null `N`.
* `ProbabilityTheory.measure_ofReal_exp_le_wordProb_div_maxWordProb_le`: the event that this ratio
  is at least `exp c` has probability at most `exp (-c)` under every member of `N`.
* `ProbabilityTheory.ae_expGrowthSup_le_expGrowthSup_wordProb_div`: for a finite measure `Q` and
  `P ∈ N`, a sequence of e-variables of the first `n` letters has, `Q`-almost surely, an upper
  exponential growth at most that of `wordProb Q n ω / wordProb P n ω`.

## Implementation notes

`ProbabilityTheory.isEProcess_rnDeriv_trim_div` is universal inference for a filtered space and a
null of finite measures that are locally dominated by one measure. On a countable alphabet, the
statements of this file need neither the domination nor the finiteness of the members of the null.

Adapted from `EValuesResearch/Results/DependentNulls/Basic.lean` and
`EValuesResearch/Results/DependentNulls/Lemmas.lean` in `RemyDegenne/evalues_research` at commit
`6db2ef6`, which formalize steps of [EVR26, Note 62].

## References

* [WRB20] L. Wasserman, A. Ramdas and S. Balakrishnan, *Universal inference*, PNAS 117 (2020),
  arXiv:1912.11436.
* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 62.
-/

public section

open ExpGrowth MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  {N : Set (Measure (ℕ → A))} {P Q : Measure (ℕ → A)} {E M : ℕ → (ℕ → A) → ℝ≥0∞}

/-- **A likelihood that dominates gives an e-process.** Let `Q` be a measure of mass at most `1` on
the sequences of letters of a countable alphabet, and `E` a process adapted to `Filtration.piLT`. If
`E n ω * wordProb P n ω ≤ wordProb Q n ω` for every member `P` of the null `N`, every `n` and
`P`-almost every `ω`, then `E` is an e-process for `N`. -/
theorem isEProcess_of_mul_wordProb_le (hQ : Q univ ≤ 1)
    (hE : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) E)
    (h : ∀ P ∈ N, ∀ n, ∀ᵐ ω ∂P, E n ω * wordProb P n ω ≤ wordProb Q n ω) :
    IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ A)) N := by
  refine .of_lintegral_le_one hE fun τ hτ k hτk P hP ↦ ?_
  have : IsFiniteMeasure Q := ⟨hQ.trans_lt ENNReal.one_lt_top⟩
  have hτ_top : {ω | τ ω ≠ ⊤} = univ :=
    eq_univ_of_forall fun ω ↦ WithTop.ne_top_of_le_natCast (hτk ω)
  -- under `P`, the process is at most the likelihood ratio of `Q` to `P`
  have hle : ∀ᵐ ω ∂P, ∀ n, E n ω ≤ wordProb Q n ω / wordProb P n ω := by
    filter_upwards [ae_all_iff.2 (h P hP), ae_forall_wordProb_ne_zero P] with ω hω h0 n
    exact (ENNReal.le_div_iff_mul_le (.inl (h0 n)) (.inr (wordProb_ne_top Q n ω))).2 (hω n)
  calc ∫⁻ ω, stoppedValue E τ ω ∂P
      ≤ ∫⁻ ω, stoppedValue (fun n ω ↦ wordProb Q n ω / wordProb P n ω) τ ω ∂P :=
        lintegral_mono_ae (hle.mono fun ω hω ↦ hω _)
    _ ≤ ∫⁻ _, 1 ∂Q := by
        simpa only [hτ_top, Measure.restrict_univ, one_mul] using
          setLIntegral_mul_stoppedValue_wordProb_div_le Q P hτ (f := fun _ ↦ 1) measurable_const
    _ ≤ 1 := by simpa using hQ

/-- **The likelihood ratio e-process.** Let `N` be any set of measures on the sequences of letters
of a countable alphabet, and `Q` a measure of mass at most `1`, for instance a probability measure.
The ratio of the probability of the first `n` letters under `Q` to their largest probability under
the members of `N` is an e-process for `N`. -/
theorem isEProcess_wordProb_div_maxWordProb (hQ : Q univ ≤ 1) (N : Set (Measure (ℕ → A))) :
    IsEProcess (fun n ω ↦ wordProb Q n ω / maxWordProb N n ω)
      (Filtration.piLT (X := fun _ : ℕ ↦ A)) N := by
  refine isEProcess_of_mul_wordProb_le hQ
    (fun n ↦ (adapted_wordProb Q n).div (adapted_maxWordProb N n))
    fun P hP n ↦ ae_of_all _ fun ω ↦ ?_
  grw [wordProb_le_maxWordProb hP n ω]
  exact ENNReal.mul_le_of_le_div le_rfl

/-- **The size of a likelihood ratio test.** For a measure `Q` of mass at most `1` and any member
`P` of the null `N`, the probability under `P` that the ratio of the probability of the first `n`
letters under `Q` to the largest one under the members of the null is at least `exp c` is at most
`exp (-c)`. -/
theorem measure_ofReal_exp_le_wordProb_div_maxWordProb_le (hQ : Q univ ≤ 1) (hP : P ∈ N) (n : ℕ)
    (c : ℝ) :
    P {ω | ENNReal.ofReal (Real.exp c) ≤ wordProb Q n ω / maxWordProb N n ω} ≤
      ENNReal.ofReal (Real.exp (-c)) := by
  simpa [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos c)] using
    ((isEProcess_wordProb_div_maxWordProb hQ N).isEVar n).measure_inv_le_le hP
      (ENNReal.ofReal (Real.exp (-c)))

/-- **A member of the null bounds the growth of the evidence.** Let `Q` be a finite measure on the
sequences of letters of a countable alphabet, `P` a member of the null `N`, and `M n`, for every
`n`, an e-variable for `N` that is a function of the first `n` letters. Then `Q`-almost surely
`limsup (1/n) log (M n)` is at most the `limsup` of `(1/n) log` of the likelihood ratio of `Q` to
`P` of the first `n` letters. -/
theorem ae_expGrowthSup_le_expGrowthSup_wordProb_div [IsFiniteMeasure Q] (hP : P ∈ N)
    (hM : Adapted (Filtration.piLT (X := fun _ : ℕ ↦ A)) M) (hMN : ∀ n, IsEVar (M n) N) :
    ∀ᵐ ω ∂Q, expGrowthSup (fun n ↦ M n ω) ≤
      expGrowthSup fun n ↦ wordProb Q n ω / wordProb P n ω := by
  have hle (n : ℕ) : ∫⁻ ω, M n ω * (wordProb P n ω / wordProb Q n ω) ∂Q ≤ 1 :=
    (lintegral_mul_wordProb_div_le P Q (hM n)).trans ((hMN n).lintegral_le_one hP)
  filter_upwards [ae_forall_wordProb_ne_zero Q,
    ae_expGrowthSup_le_neg_expGrowthInf (r := fun n ω ↦ wordProb P n ω / wordProb Q n ω)
      (fun n ↦ ((hMN n).measurable.mul (by fun_prop)).aemeasurable)
      (expGrowthSup_nonpos_of_eventually_le ENNReal.one_ne_top (.of_forall hle))] with ω h0 hω
  refine hω.trans_eq ?_
  rw [← expGrowthSup_inv]
  congr 1 with n
  exact ENNReal.inv_div (.inl (wordProb_ne_top Q n ω)) (.inl (h0 n))

end ProbabilityTheory
