/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.InformationTheory.MaxLikelihood
public import LMLExplore.SequentialLearning.FiniteActions
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import LMLExplore.Analysis.SpecialFunctions.Log.NegMulLog
import LMLExplore.InformationTheory.Laplace.Mixture
import LMLExplore.InformationTheory.MethodOfTypes

/-!
# The maximum likelihood of independent draws

Let `ξ 0, ξ 1, …` be a sequence of random letters of a finite alphabet `α`, and `N_n(a)` the number
of occurrences of the letter `a` among the first `n` letters. Among the laws of independent draws
from one law on `α`, the largest likelihood of the first `n` letters is
`∏ a, (N_n(a) / n) ^ N_n(a)`, that of the empirical distribution. Likelihood ratios against all
these laws at once divide by it. If the frequencies of the letters converge, its logarithm divided
by `n` converges to minus the entropy of the limit.

## Main definitions

* `LMLExplore.iidMaxLikelihood`: the maximum likelihood among the independent draws from one law.

## Main statements

* `LMLExplore.prod_le_iidMaxLikelihood`: the likelihood of the independent draws from a
  sub-probability vector is at most `iidMaxLikelihood`.
* `LMLExplore.maxRpowLikelihood_setOf_isProbabilityMeasure`: it is the largest likelihood
  `LMLExplore.maxRpowLikelihood` of the set of all the laws on the alphabet.
* `LMLExplore.measurable_iidMaxLikelihood`: the maximum likelihood of the first `n` letters is
  measurable as soon as these letters are.
* `LMLExplore.tendsto_log_iidMaxLikelihood_div`: the exponential growth rate of the maximum
  likelihood along a path whose letter frequencies converge.

## Implementation notes

The counts are LML's `Learning.pullCount`.
-/

public section

open MeasureTheory Finset Real Learning Filter Topology TauCeti.Probability

namespace LMLExplore

variable {α Ω : Type*} {ξ : ℕ → Ω → α} [DecidableEq α] [Fintype α]

/-- The **maximum likelihood of the first `n` observations among the laws of independent draws**:
`∏ a, (N_n(a) / n) ^ N_n(a)`, where `N_n(a)` is the number of occurrences of the letter `a`. -/
noncomputable def iidMaxLikelihood (ξ : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ a, ((pullCount ξ a n ω : ℝ) / n) ^ pullCount ξ a n ω

lemma iidMaxLikelihood_def (n : ℕ) (ω : Ω) :
    iidMaxLikelihood ξ n ω = ∏ a, ((pullCount ξ a n ω : ℝ) / n) ^ pullCount ξ a n ω := (rfl)

@[simp]
lemma iidMaxLikelihood_zero (ω : Ω) : iidMaxLikelihood ξ 0 ω = 1 := by
  simp [iidMaxLikelihood_def]

lemma iidMaxLikelihood_pos (n : ℕ) (ω : Ω) : 0 < iidMaxLikelihood ξ n ω := by
  simpa only [iidMaxLikelihood_def, sum_pullCount] using
    prod_natCast_div_sum_pow_pos univ fun a ↦ pullCount ξ a n ω

/-- The likelihood of the first `n` observations under the independent draws from a sub-probability
vector is at most the maximum likelihood. -/
lemma prod_le_iidMaxLikelihood {u : α → ℝ} (hu : ∀ a, 0 ≤ u a) (hsum : ∑ a, u a ≤ 1) (n : ℕ)
    (ω : Ω) : ∏ t ∈ range n, u (ξ t ω) ≤ iidMaxLikelihood ξ n ω := by
  have h := prod_apply_le_prod_typeCount_div_pow hu hsum fun k : Fin n ↦ ξ k ω
  simp_rw [typeCount_eq_pullCount] at h
  rwa [Fin.prod_univ_eq_prod_range (fun k ↦ u (ξ k ω))] at h

/-- **The maximum likelihood of independent draws is the largest likelihood of all the laws**:
`iidMaxLikelihood` is `maxRpowLikelihood` of the set of all the probability measures on the
alphabet, for the counts of the first `n` letters. -/
theorem maxRpowLikelihood_setOf_isProbabilityMeasure [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (ω : Ω) :
    maxRpowLikelihood {P : Measure α | IsProbabilityMeasure P}
      (fun a ↦ (pullCount ξ a n ω : ℝ)) = ENNReal.ofReal (iidMaxLikelihood ξ n ω) := by
  have hprod (P : Measure α) [IsProbabilityMeasure P] :
      ∏ a, P {a} ^ (pullCount ξ a n ω : ℝ) =
        ENNReal.ofReal (∏ a, P.real {a} ^ pullCount ξ a n ω) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    exact prod_congr rfl fun a _ ↦ by
      rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow measureReal_nonneg, ofReal_measureReal]
  refine le_antisymm (maxRpowLikelihood_le_iff.2 fun P (hP : IsProbabilityMeasure P) ↦ ?_) ?_
  · rw [hprod, prod_pow_pullCount]
    exact ENNReal.ofReal_le_ofReal
      (prod_le_iidMaxLikelihood (fun _ ↦ measureReal_nonneg) (by simp) n ω)
  · rcases eq_or_ne n 0 with rfl | hn
    · have hne : {P : Measure α | IsProbabilityMeasure P}.Nonempty :=
        ⟨.dirac (ξ 0 ω), Measure.dirac.isProbabilityMeasure⟩
      simp [maxRpowLikelihood_fun_zero hne]
    · -- the empirical distribution of the first `n` letters attains the maximum
      have : NeZero n := ⟨hn⟩
      set P : Measure α := (empiricalFiniteMeasure fun k : Fin n ↦ ξ k ω : Measure α) with hPdef
      have hP : IsProbabilityMeasure P := inferInstance
      refine le_trans (le_of_eq ?_) (prod_rpow_le_maxRpowLikelihood hP _)
      simp only [hprod, iidMaxLikelihood_def, hPdef, measureReal_empiricalFiniteMeasure_singleton,
        typeCount_eq_pullCount]

/-- The maximum likelihood of the first `n` observations is measurable as soon as these
observations are. -/
lemma measurable_iidMaxLikelihood {m : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (hξ : ∀ t < n, Measurable (ξ t)) :
    Measurable (iidMaxLikelihood ξ n) := by
  have hcount (a : α) := measurable_pullCount_of_forall_lt hξ a
  exact Finset.measurable_prod _ fun a _ ↦
    (measurable_from_top (f := fun k : ℕ ↦ ((k : ℝ) / n) ^ k)).comp (hcount a)

/-- If the frequencies `N_n(a) / n` of the letters converge to `x a`, then the logarithm of the
maximum likelihood of the first `n` letters divided by `n` converges to `-∑ a, negMulLog (x a)`,
minus the entropy of `x`. -/
theorem tendsto_log_iidMaxLikelihood_div {x : α → ℝ} {ω : Ω}
    (hx : ∀ a, Tendsto (fun n : ℕ ↦ (pullCount ξ a n ω : ℝ) / n) atTop (𝓝 (x a))) :
    Tendsto (fun n : ℕ ↦ log (iidMaxLikelihood ξ n ω) / n) atTop
      (𝓝 (-∑ a, negMulLog (x a))) := by
  have hsum : ∑ a, x a = 1 := sum_eq_one_of_tendsto_pullCount_div hx
  simpa only [iidMaxLikelihood_def, sum_pullCount, hsum, negMulLog_one, zero_sub] using
    tendsto_log_prod_natCast_div_sum_pow_div univ fun a _ ↦ hx a

end LMLExplore
