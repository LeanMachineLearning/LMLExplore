/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.Process.StoppedSequence
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import LMLExplore.InformationTheory.KullbackLeibler.DataProcessing
import LMLExplore.MeasureTheory.MeasurableSpace.Embedding
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.MapSequence
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Relative entropy of laws of sequences, up to a stopping time

The relative entropy between two laws `Q` and `P` of a sequence `ω 0, ω 1, …` of letters is the
supremum over `n` of the relative entropies between the laws of the first `n` letters. If the
letter `n + 1` has conditional law `η n` under `Q` and `κ n` under `P`, given the letters up to `n`,
the chain rule writes it as the relative entropy between the laws of the letter `0`, plus the sum
over `n` of the means under `Q` of the relative entropies between the two conditional laws of the
letter `n + 1`.

The same formula holds for the letters observed until a stopping time `σ`, that is, for the
restrictions of `Q` and `P` to the σ-algebra of `σ`: the term `n` is then integrated over the event
`n < σ` on which the letter `n + 1` is observed. No condition on `σ` is needed, which may take the
value `⊤`.

## Main statements

* `InformationTheory.klDiv_eq_iSup_map_initSeg`: `klDiv Q P` is the supremum over `n` of the
  relative entropies between the laws of the first `n` letters, which are monotone in `n`
  (`InformationTheory.monotone_klDiv_map_initSeg`).
* `InformationTheory.klDiv_map_initSeg_succ_eq_add_sum`, `InformationTheory.klDiv_eq_add_tsum`: the
  chain rule for the first `n + 1` letters and for the whole sequence.
* `InformationTheory.klDiv_trim_stoppingTime_eq_add_tsum`: the chain rule for the letters observed
  until a stopping time.

## Implementation notes

The time `n` of the filtration `Filtration.piLE` knows the letters `0, …, n`, so that at least one
letter is observed at a stopping time. The formula at a stopping time `σ` is the one of the whole
sequence for the laws of the stopped sequence `stoppedSeq σ`, which generates the σ-algebra of `σ`:
once `σ` has stopped, its conditional laws under `Q` and `P` are the same Dirac masses. For i.i.d.
letters, Statlib's `InformationTheory.klDiv_trim_stoppingTime` computes the sum. For the histories
of bandit algorithms, LML's `IsAlgEnvSeq.klDiv_map_trajectory_stepKernel` is a similar chain rule.
-/

public section

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace InformationTheory

variable {A : Type*} [MeasurableSpace A] {Q P : Measure (ℕ → A)} [IsFiniteMeasure Q]
  [IsFiniteMeasure P]

variable (Q P) in
/-- The relative entropy between the laws of the first `n` letters under two finite measures on
sequences is monotone in `n`. -/
lemma monotone_klDiv_map_initSeg :
    Monotone fun n ↦ klDiv (Q.map (initSeg n)) (P.map (initSeg n)) := by
  refine fun n m hnm ↦
    klDiv_map_le_klDiv_map_of_comap_le Q P (measurable_initSeg n) (measurable_initSeg m) ?_
  simp only [← Filtration.piLT_eq_comap_initSeg]
  exact Filtration.piLT.mono hnm

variable (Q P) in
/-- The relative entropy between two finite measures on sequences is the supremum over `n` of the
relative entropies between the laws of the first `n` letters. -/
lemma klDiv_eq_iSup_map_initSeg :
    klDiv Q P = ⨆ n, klDiv (Q.map (initSeg n)) (P.map (initSeg n)) := by
  refine klDiv_eq_iSup_map measurable_initSeg (fun n m hnm ↦ ?_) ?_ <;>
    simp only [← Filtration.piLT_eq_comap_initSeg]
  · exact Filtration.piLT.mono hnm
  · exact Filtration.iSup_piLT

variable [MeasurableSpace.CountablyGenerated A] {η κ : ∀ n, Kernel (Fin (n + 1) → A) A}
  [∀ n, IsMarkovKernel (η n)] [∀ n, IsMarkovKernel (κ n)]

/-- **Chain rule** for the first letters of a sequence. For every `k < n`, let the letter `k + 1`
have conditional law `η k` under `Q` and `κ k` under `P`, given the letters up to `k`, for two
finite measures `Q` and `P` on the sequences in a countably generated space. Then the relative
entropy between the laws of the first `n + 1` letters is the one between the laws of the letter `0`,
plus the sum over `k < n` of the integrals under `Q` of the relative entropies between the
conditional laws of the letter `k + 1`. -/
theorem klDiv_map_initSeg_succ_eq_add_sum (n : ℕ)
    (hQ : ∀ k < n, HasCondDistrib (fun ω ↦ ω (k + 1)) (initSeg (k + 1)) (η k) Q)
    (hP : ∀ k < n, HasCondDistrib (fun ω ↦ ω (k + 1)) (initSeg (k + 1)) (κ k) P) :
    klDiv (Q.map (initSeg (n + 1))) (P.map (initSeg (n + 1))) =
      klDiv (Q.map fun ω ↦ ω 0) (P.map fun ω ↦ ω 0) +
        ∑ k ∈ range n, ∫⁻ ω, klDiv (η k (initSeg (k + 1) ω)) (κ k (initSeg (k + 1) ω)) ∂Q := by
  induction n with
  | zero =>
    have h0 (R : Measure (ℕ → A)) : R.map (fun ω ↦ ω 0) =
        (R.map (initSeg 1)).map (MeasurableEquiv.funUnique (Fin 1) A) := by
      rw [Measure.map_map (MeasurableEquiv.measurable _) (measurable_initSeg 1)]
      exact (congrArg R.map (funext MeasurableEquiv.funUnique_initSeg)).symm
    rw [h0, h0, klDiv_map_measurableEquiv, sum_range_zero, add_zero]
  | succ n ih =>
    have h1 (R : Measure (ℕ → A)) :
        (R.map (initSeg (n + 2))).map (MeasurableEquiv.finSuccProd A (n + 1)) =
          R.map fun ω ↦ (initSeg (n + 1) ω, ω (n + 1)) := by
      rw [Measure.map_map (MeasurableEquiv.measurable _) (measurable_initSeg _)]
      exact congrArg R.map (funext (MeasurableEquiv.finSuccProd_initSeg (n + 1)))
    rw [← klDiv_map_measurableEquiv _ _ (MeasurableEquiv.finSuccProd A (n + 1)), h1, h1,
      (hQ n n.lt_succ_self).map_eq, (hP n n.lt_succ_self).map_eq]
    rw [TauCeti.klDiv_compProd_eq_add_lintegral, ih (fun k hk ↦ hQ k (hk.trans n.lt_succ_self))
      (fun k hk ↦ hP k (hk.trans n.lt_succ_self)), sum_range_succ, add_assoc,
      lintegral_map ((η n).measurable_klDiv (κ n)) (measurable_initSeg _)]

/-- **Chain rule** for a sequence. Let the letter `n + 1` have conditional law `η n` under `Q` and
`κ n` under `P`, given the letters up to `n`, for two finite measures `Q` and `P` on the sequences
in a countably generated space. Then `klDiv Q P` is the relative entropy between the laws of the
letter `0`, plus the sum over `k` of the integrals under `Q` of the relative entropies between the
conditional laws of the letter `k + 1`. -/
theorem klDiv_eq_add_tsum
    (hQ : ∀ n, HasCondDistrib (fun ω ↦ ω (n + 1)) (initSeg (n + 1)) (η n) Q)
    (hP : ∀ n, HasCondDistrib (fun ω ↦ ω (n + 1)) (initSeg (n + 1)) (κ n) P) :
    klDiv Q P = klDiv (Q.map fun ω ↦ ω 0) (P.map fun ω ↦ ω 0) +
      ∑' k, ∫⁻ ω, klDiv (η k (initSeg (k + 1) ω)) (κ k (initSeg (k + 1) ω)) ∂Q := by
  rw [klDiv_eq_iSup_map_initSeg, ← (monotone_klDiv_map_initSeg Q P).iSup_nat_add 1,
    ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  exact iSup_congr fun n ↦
    klDiv_map_initSeg_succ_eq_add_sum n (fun k _ ↦ hQ k) (fun k _ ↦ hP k)

/-- **Chain rule at a stopping time.** Let the letter `n + 1` have conditional law `η n` under `Q`
and `κ n` under `P`, given the letters up to `n`, for two finite measures `Q` and `P` on the
sequences in a countably generated space, and let `σ` be a stopping time of the filtration of the
sequence, which may take the value `⊤`. Then the relative entropy between the restrictions of `Q`
and `P` to the σ-algebra of `σ` is the one between the laws of the letter `0`, plus the sum over `k`
of the integrals under `Q`, over the event `k < σ`, of the relative entropies between the
conditional laws of the letter `k + 1`. -/
theorem klDiv_trim_stoppingTime_eq_add_tsum {σ : (ℕ → A) → WithTop ℕ}
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ A)) σ)
    (hQ : ∀ n, HasCondDistrib (fun ω ↦ ω (n + 1)) (initSeg (n + 1)) (η n) Q)
    (hP : ∀ n, HasCondDistrib (fun ω ↦ ω (n + 1)) (initSeg (n + 1)) (κ n) P) :
    klDiv (Q.trim hσ.measurableSpace_le) (P.trim hσ.measurableSpace_le) =
      klDiv (Q.map fun ω ↦ ω 0) (P.map fun ω ↦ ω 0) +
        ∑' k : ℕ, ∫⁻ ω in {ω | k < σ ω},
          klDiv (η k (initSeg (k + 1) ω)) (κ k (initSeg (k + 1) ω)) ∂Q := by
  classical
  -- after the first `k + 1` letters, whether `σ` has stopped is read on these letters
  have hs (k : ℕ) : ∃ s : Set (Fin (k + 1) → A),
      MeasurableSet s ∧ ∀ ω, initSeg (k + 1) ω ∈ s ↔ k < σ ω := by
    have h : MeasurableSet[Filtration.piLE k] {ω | k < σ ω} := hσ.measurableSet_gt k
    rw [← Filtration.piLT_add_one, Filtration.piLT_eq_comap_initSeg] at h
    obtain ⟨s, hs, hsσ⟩ := h
    exact ⟨s, hs, fun ω ↦ Set.ext_iff.1 hsσ ω⟩
  choose s hs hsσ using hs
  have hS : Measurable (stoppedSeq σ) := hσ.measurable_stoppedSeq'
  -- the conditional laws of the stopped sequence, under each of the two measures
  have hcond {R : Measure (ℕ → A)} [IsFiniteMeasure R] {θ : ∀ n, Kernel (Fin (n + 1) → A) A}
      [∀ n, IsMarkovKernel (θ n)]
      (hR : ∀ n, HasCondDistrib (fun ω ↦ ω (n + 1)) (initSeg (n + 1)) (θ n) R) (n : ℕ) :=
    HasCondDistrib.of_comp_hasLaw (X := initSeg (n + 1)) (Y := fun ω ↦ ω (n + 1))
      (hσ.hasCondDistrib_stoppedSeq (hR n) (hs n) (hsσ n)) (hasLaw_map hS.aemeasurable)
      (measurable_initSeg _).aemeasurable (measurable_pi_apply _).aemeasurable
  have h0 (R : Measure (ℕ → A)) :
      (R.map (stoppedSeq σ)).map (fun ω ↦ ω 0) = R.map fun ω ↦ ω 0 := by
    rw [Measure.map_map (measurable_pi_apply 0) hS]
    congr 1 with ω
    exact stoppedSeq_zero σ ω
  rw [klDiv_trim_eq_klDiv_map Q P hS hσ.measurableSpace_eq_comap_stoppedSeq,
    klDiv_eq_add_tsum (hcond hQ) (hcond hP), h0, h0]
  refine congrArg _ (tsum_congr fun k ↦ ?_)
  have hD : MeasurableSet {ω | k < σ ω} := hσ.measurableSpace_le _ (hσ.measurableSet_gt' k)
  refine (lintegral_map ((Kernel.measurable_klDiv _ _).comp (measurable_initSeg _)) hS).trans ?_
  rw [← lintegral_indicator hD]
  refine lintegral_congr fun ω ↦ ?_
  have hωs : initSeg (k + 1) (stoppedSeq σ ω) ∈ s k ↔ k < σ ω := by rw [hsσ, hσ.apply_stoppedSeq]
  -- before `σ` the two laws are those of the sequence, and after `σ` they are equal
  simp only [Function.comp_apply, Kernel.piecewise_apply, Set.indicator_apply, hωs,
    Set.mem_ofPred_eq]
  split_ifs with hω
  · rw [initSeg_succ_stoppedSeq_of_le hω.le]
  · exact klDiv_self _

end InformationTheory
