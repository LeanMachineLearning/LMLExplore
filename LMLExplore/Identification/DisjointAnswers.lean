/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.ChangeOfMeasure
public import LMLExplore.Identification.SampleComplexity

/-!
# Sample complexity of telling apart models with disjoint sets of correct answers

Consider finitely many bandits `κ' i`, for `i` in a type `ι` with `m` elements, whose sets of
correct answers `s i` are pairwise disjoint, and an identification algorithm whose output is wrong
with probability at most `δ` on each of them. On a reference bandit `κ`, the probabilities of the
events "the output belongs to `s i`" add up to at most `1`, so that the output is outside `s i` with
a probability close to `1` for most `i`, while on `κ' i` this has probability at most `δ`. By the
change of measure at the stopping time `τ`, this difference of behaviour costs samples: if one
sample of any arm `a` carries an information `∑ i, KL(κ a ‖ κ' i a) ≤ c` in total about the bandits
`κ' i`, then

`(m - 1) log (1 / δ) ≤ E_κ[τ] c + m log 2`.

For small `δ` the expected number of samples is thus at least of the order of `m log (1 / δ) / c`.
The reference bandit `κ` need not have a correct answer, nor be a model on which the algorithm is
required to be correct. This is the argument of the lower bounds in which one good option is hidden
among `m` equivalent ones, each sample being informative about one of them. The file
`LMLExplore/SequentialLearning/HiddenKey.lean` bounds the number of plays of the hidden option in a
fixed number of rounds.

## Main statements

* `LMLExplore.Identification.ofReal_mul_log_one_div_le_expectedStoppingTime_mul_add`: the lower
  bound.

## References

* [DMKV21] O. D. Domingues, P. Ménard, E. Kaufmann and M. Valko, *Episodic reinforcement learning
  in finite MDPs: minimax lower bounds revisited*, ALT 2021, arXiv:2010.03531, proof of Theorem 7,
  for the case of best policy identification.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Finset Function

open scoped ENNReal

namespace LMLExplore.Identification

variable {𝓐 𝓨 𝓓 ι : Type*} {m𝓐 : MeasurableSpace 𝓐} {m𝓨 : MeasurableSpace 𝓨}
  {m𝓓 : MeasurableSpace 𝓓} [Finite 𝓐] [MeasurableSingletonClass 𝓐]
  [MeasurableSpace.CountablyGenerated 𝓨]

/-- **Lower bound on the sample complexity from models with disjoint sets of correct answers.** Let
`κ' i`, for `i` in a nonempty finite type `ι` with `m` elements, be bandits with pairwise disjoint
sets of correct answers `s i`, and let the output of the identification algorithm `A` be outside
`s i` with probability at most `δ` on each `κ' i`. If `A` stops almost surely on the bandit `κ` and
`∑ i, KL(κ a ‖ κ' i a) ≤ c` for every arm `a`, then
`(m - 1) log (1 / δ) ≤ E_κ[τ] c + m log 2`. -/
theorem ofReal_mul_log_one_div_le_expectedStoppingTime_mul_add [Fintype ι] [Nonempty ι]
    {A : IdentAlg Unit 𝓐 𝓨 𝓓} {κ : Kernel 𝓐 𝓨} [IsMarkovKernel κ] {κ' : ι → Kernel 𝓐 𝓨}
    [∀ i, IsMarkovKernel (κ' i)] (hstop : StopsAS A (Environment.bandit κ)) {s : ι → Set 𝓓}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Disjoint on s)) {δ : ℝ}
    (herr : ∀ i, (A.outputMeasure (Environment.bandit (κ' i))).real (s i)ᶜ ≤ δ) {c : ℝ≥0∞}
    (hc : ∀ a, ∑ i, klDiv (κ a) (κ' i a) ≤ c) :
    ENNReal.ofReal ((Fintype.card ι - 1) * Real.log (1 / δ)) ≤
      expectedStoppingTime A (Environment.bandit κ) * c +
        ENNReal.ofReal (Fintype.card ι * Real.log 2) := by
  classical
  have := Fintype.ofFinite 𝓐
  have hm : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  -- the statement is trivial unless `0 < δ < 1`
  rcases (measureReal_nonneg.trans (herr (Classical.arbitrary ι))).eq_or_lt with rfl | hδ
  · simp
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by positivity)
        ((div_le_one hδ).2 hδ1.le))
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  set P := A.outputMeasure (Environment.bandit κ)
  set N : 𝓐 → ℝ≥0∞ := fun a ↦ ∫⁻ ω, (pullCount IT.action a
    (ENat.toNat (A.stoppingTime IT.obs IT.action IT.feedback ω)) ω : ℝ≥0∞)
      ∂(trajMeasure A.alg (Environment.bandit κ)) with hN
  -- the change of measure from `κ` to `κ' i`, for the event that the output is wrong for `κ' i`
  have hchange (i : ι) : ENNReal.ofReal (P.real (s i)ᶜ * Real.log (1 / δ)) ≤
      ∑ a, N a * klDiv (κ a) (κ' i a) + ENNReal.ofReal (Real.log 2) :=
    ofReal_measureReal_outputMeasure_mul_log_one_div_le A κ (κ' i) hstop (hs i).compl (herr i)
  -- under `κ`, the output is wrong for all the `κ' i` but one, on average
  have hsum : (Fintype.card ι - 1 : ℝ) ≤ ∑ i, P.real (s i)ᶜ := by
    have hle : ∑ i, P.real (s i) ≤ P.real Set.univ :=
      sum_measureReal_le_measureReal_univ (fun i _ ↦ hs i) (hdisj.set_pairwise _)
    simp only [probReal_compl_eq_one_sub (hs _), sum_sub_distrib, sum_const, card_univ, nsmul_one]
    linarith [probReal_univ (μ := P)]
  calc ENNReal.ofReal ((Fintype.card ι - 1) * Real.log (1 / δ))
      ≤ ENNReal.ofReal (∑ i, P.real (s i)ᶜ * Real.log (1 / δ)) := by
        rw [← sum_mul]
        gcongr
    _ ≤ ∑ i, (∑ a, N a * klDiv (κ a) (κ' i a) + ENNReal.ofReal (Real.log 2)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg measureReal_nonneg hL).trans_le
          (sum_le_sum fun i _ ↦ hchange i)
    _ = ∑ a, N a * ∑ i, klDiv (κ a) (κ' i a) + ENNReal.ofReal (Fintype.card ι * Real.log 2) := by
        rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        simp_rw [mul_sum]
    _ ≤ (∑ a, N a) * c + ENNReal.ofReal (Fintype.card ι * Real.log 2) := by
        rw [sum_mul]
        gcongr with a
        exact hc a
    _ = _ := by rw [hN, expectedStoppingTime_eq_sum_lintegral_pullCount hstop]

end LMLExplore.Identification
