/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Probability.MarkovChain.PathRate
import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
import LMLExplore.InformationTheory.ShannonEntropy.Basic
import LMLExplore.MeasureTheory.Integral.Lebesgue.Basic
import LMLExplore.Probability.MarkovChain.MarkovProperty

/-!
# A Markov alternative with a random rate: a letter drawn once and repeated forever

Let `p` be a probability measure on a finite set `A`, and let the null contain one law, the law of
independent letters of law `p`, as a Markov law with initial measure `p` and the constant transition
kernel `p`. Under the alternative `Q`, the first letter has law `ν` and it is repeated forever: `Q`
is the law of the Markov chain with the identity as transition kernel. Every letter is a closed
class of this chain, and the rate `𝐝` of the evidence against the null, `Kernel.markovPathRate`, is
almost surely `log (1 / p {ω 0})`, which depends on the first letter `ω 0`.

The largest expected logarithm of an e-variable of the first `n` letters grows like `n * E_Q[𝐝]`
(`ProbabilityTheory.tendsto_seqLogGrowth_markovChainLaw_div`), and the smallest expected number of
letters of a level-`α` test grows like `E_Q[1 / 𝐝] * log (1/α)`
(`ProbabilityTheory.tendsto_lintegral_hittingAfter_wordProb_div_maxWordProb_div_log`). For a rate
that is not random, the two constants are inverses of each other. Here they are not, as soon as two
letters of positive mass under `ν` have different masses under `p`: then `1 / E_Q[𝐝] < E_Q[1 / 𝐝]`.

## Main statements

* `ProbabilityTheory.ae_markovPathRate_id_const_eq`: the rate is almost surely `log (1 / p {ω 0})`.
* `ProbabilityTheory.inv_lintegral_markovPathRate_id_const_lt`: `(E_Q[𝐝])⁻¹ < E_Q[𝐝⁻¹]` if two
  letters of positive mass under `ν` have different masses under `p`.

## Implementation notes

The file generalizes `markovRate_id_bool` in `EValuesResearch/Results/DependentNulls/Markov.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, which is for `A = Bool`, a uniform first letter
and a `p` with full support.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026: Note 62.
-/

public section

open InformationTheory MeasureTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory

variable {A : Type*} [MeasurableSpace A] [Finite A] [MeasurableSingletonClass A]
  (ν p : Measure A) [IsProbabilityMeasure p]

/-- **The rate against independent letters, for a letter repeated forever.** Let `p` be a
probability measure on a finite set, and `ν` any initial measure. Under the law of the Markov chain
that starts from `ν` and never moves, the rate of the null that contains the law of independent
letters of law `p` is almost surely `log (1 / p {ω 0})`, for the first letter `ω 0`. It is infinite
if `p {ω 0} = 0`. -/
theorem ae_markovPathRate_id_const_eq :
    ∀ᵐ ω ∂markovChainLaw ν (Kernel.id : Kernel A A),
      Kernel.id.markovPathRate (fun _ : Unit ↦ p) (fun _ ↦ Kernel.const A p) ω =
        (ENNReal.log (p {ω 0})⁻¹).toENNReal := by
  filter_upwards [Measure.ae_forall_singleton_ne_zero_markovChainLaw ν Kernel.id,
    Kernel.id.ae_isProbabilityMeasure_limitLaw ν] with ω hstep _
  -- the path is constant
  have hconst (t : ℕ) : ω t = ω 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      by_contra hne
      exact hstep t (by simp [Kernel.id_apply, ih, Ne.symm hne])
  -- so its limit law is the point mass at the first letter
  have hlim : (Kernel.id : Kernel A A).limitLaw ω = Measure.dirac (ω 0) := by
    have hvisit : {y | {k | ω k = y}.Infinite} = {ω 0} := by
      ext y
      simp only [hconst, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      by_cases hy : y = ω 0
      · simp [hy, Set.infinite_univ]
      · simp [hy, Ne.symm hy]
    have hae : (id : A → A) =ᵐ[(Kernel.id : Kernel A A).limitLaw ω] fun _ ↦ ω 0 := by
      filter_upwards [compl_mem_ae_iff.2 (Kernel.id.limitLaw_compl_setOf_infinite ω)] with y hy
      simpa [hvisit] using hy
    simpa using (hasLaw_dirac_of_ae_eq hae).map_eq
  have hkl : condKL Kernel.id (Kernel.const A p) (Measure.dirac (ω 0)) =
      (ENNReal.log (p {ω 0})⁻¹).toENNReal := by
    have h := klDiv_add_shannonEntropy (Measure.dirac (ω 0)) p
    rw [shannonEntropy_dirac, add_zero, crossEntropy_def, lintegral_dirac] at h
    rw [condKL_eq_lintegral, lintegral_dirac, Kernel.id_apply, Kernel.const_apply, h]
  by_cases h0 : p {ω 0} = 0
  · simp [Kernel.markovPathRate_def, h0]
  · simp [Kernel.markovPathRate_def, hconst, hlim, hkl, h0]

/-- **The mean rate and the mean inverse rate give two different constants.** Let `p` and `ν` be
probability measures on a finite set, with two letters `a` and `b` of positive mass under `ν` and of
different masses under `p`. Let `𝐝` be the rate of the null that contains the law of independent
letters of law `p`. Under the law `Q` of the Markov chain that starts from `ν` and never moves,
`(E_Q[𝐝])⁻¹ < E_Q[𝐝⁻¹]`. -/
theorem inv_lintegral_markovPathRate_id_const_lt [IsProbabilityMeasure ν] {a b : A}
    (ha : ν {a} ≠ 0) (hb : ν {b} ≠ 0) (hab : p {a} ≠ p {b}) :
    (∫⁻ ω, Kernel.id.markovPathRate (fun _ : Unit ↦ p) (fun _ ↦ Kernel.const A p) ω
        ∂markovChainLaw ν (Kernel.id : Kernel A A))⁻¹ <
      ∫⁻ ω, (Kernel.id.markovPathRate (fun _ : Unit ↦ p) (fun _ ↦ Kernel.const A p) ω)⁻¹
        ∂markovChainLaw ν (Kernel.id : Kernel A A) := by
  set m := ∫⁻ ω, Kernel.id.markovPathRate (fun _ : Unit ↦ p) (fun _ ↦ Kernel.const A p) ω
    ∂markovChainLaw ν (Kernel.id : Kernel A A)
  by_contra! hle
  -- otherwise the rate would almost surely be equal to its mean, for the letters `a` and `b`
  have hae := ae_eq_lintegral_of_lintegral_inv_le_inv_lintegral (by fun_prop) hle
  have h (x : A) (hx : ν {x} ≠ 0) : -ENNReal.log (p {x}) = m := by
    have hfreq : ∃ᵐ ω ∂markovChainLaw ν (Kernel.id : Kernel A A), ω 0 = x := by
      rw [← markovChainLaw_map_eval_zero ν (Kernel.id : Kernel A A),
        Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x)] at hx
      exact frequently_ae_iff.2 hx
    obtain ⟨ω, rfl, h1, h2⟩ := (hfreq.and_eventually
      ((ae_markovPathRate_id_const_eq ν p).and hae)).exists
    rw [← ENNReal.coe_toENNReal_log_inv prob_le_one, ← h1, h2]
  exact hab (ENNReal.log_injective (neg_injective ((h a ha).trans (h b hb).symm)))

end ProbabilityTheory
