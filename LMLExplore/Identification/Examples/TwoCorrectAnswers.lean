/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Identification.DesignLearning.AnswerChange
public import LMLExplore.InformationTheory.KullbackLeibler.Bernoulli
import LMLExplore.Identification.Task.DesignRate.Finite

/-!
# Two Bernoulli arms and two correct answers

The task `LMLExplore.Identification.twoBernoulliTask p q` has two arms, two answers and three
models. At the model `none` both arms have the law `Ber(p)`, and both answers are correct. At the
model `some b` the arm `b` has the law `Ber(q)`, the other arm the law `Ber(p)`, and the answer `b`
is not correct. The only alternative to the answer `b` is thus the model `some b`, which differs
from the model `none` in the law of the arm `b`: at the model `none`, both answers have the rate
`d(p, q)`, the binary relative entropy.

The algorithm that learns the design, `designLearning`, gives each observation of its exploitation
phases to the product of one answer. For some experts of this task that determine the largest rate
`D_max = d(p, q)` at `none`, the upper limit of its expected number of observations divided by
`log (1/δ)` is at least `2 / D_max` as `δ → 0⁺`. At a model with a single correct answer at which
the experts determine the rate `D*`, the limit is `1 / D*`
(`LMLExplore.Identification.IdentTask.tendsto_expectedStoppingTime_designLearning_div_log`).
[EVR26, Note 59, Proposition 11] is the case `p = 1/2`, `q = 1/4`.

## Main definitions

* `LMLExplore.Identification.twoBernoulliTask p q`: the task.

## Main statements

* `LMLExplore.Identification.answerRate_twoBernoulliTask_none`,
  `LMLExplore.Identification.maxRate_twoBernoulliTask_none`: at the model `none`, both answers have
  the rate `d(p, q)`, and `D_max = d(p, q)`.
* `exists_two_mul_inv_le_limsup_expectedStoppingTime_designLearning_twoBernoulliTask_div_log`,
  in the namespace `LMLExplore.Identification`: the algorithm that learns the design, twice as slow
  as `1 / D_max` at the model `none`.

## Implementation notes

The task is adapted from `EValuesResearch/Results/SeveralAnswers/UpperBound.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, where `p = 1/2` and `q = 1/4`.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes and the Lean
  library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and refereed
  by AI agents: Note 59, *Identification with several correct answers*, Section 5.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Filter
open scoped ENNReal Topology unitInterval

namespace LMLExplore.Identification

/-- Two Bernoulli arms and two answers, `Bool`, and three models. At the model `none` both arms have
the law `Ber(p)` and both answers are correct. At the model `some b` the arm `b` has the law
`Ber(q)`, the other arm the law `Ber(p)`, and the only correct answer is `!b`
[EVR26, Note 59, Proposition 11, for `p = 1/2` and `q = 1/4`]. -/
noncomputable def twoBernoulliTask (p q : I) : IdentTask Bool (Option Bool) Bool Bool where
  M := Set.univ
  ν θ := Kernel.ofFunOfCountable fun a ↦ Ber(true, false, if θ = some a then q else p)
  isMarkovKernel_ν _ := ⟨fun a ↦ inferInstanceAs
    (IsProbabilityMeasure Ber(true, false, if _ = some a then q else p))⟩
  correct θ := {i | θ ≠ some i}

variable (p q : I)

@[simp]
lemma M_twoBernoulliTask : (twoBernoulliTask p q).M = Set.univ := (rfl)

@[simp]
lemma ν_twoBernoulliTask (θ : Option Bool) (a : Bool) :
    (twoBernoulliTask p q).ν θ a = Ber(true, false, if θ = some a then q else p) := (rfl)

@[simp]
lemma correct_twoBernoulliTask (θ : Option Bool) :
    (twoBernoulliTask p q).correct θ = {i | θ ≠ some i} := (rfl)

/-- The only alternative to the answer `i` is the model `some i`. -/
@[simp]
lemma alt_twoBernoulliTask (i : Bool) : (twoBernoulliTask p q).alt i = {some i} := by
  ext θ
  simp [IdentTask.mem_alt_iff]

/-- **Both answers have the rate `d(p, q)`** at the model `none` of `twoBernoulliTask p q`
[EVR26, Note 59, Proposition 11]. -/
@[simp]
theorem answerRate_twoBernoulliTask_none (i : Bool) :
    (twoBernoulliTask p q).answerRate none i = klBer p q := by
  have hcost (w : Bool → ℝ) :
      (twoBernoulliTask p q).altCost none w i = ENNReal.ofReal (w i) * klBer p q := by
    rw [IdentTask.altCost_def, alt_twoBernoulliTask, iInf_singleton, IdentTask.cost_def]
    -- the laws of the other arm are the same at the two models
    rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
    simp [klDiv_bernoulliMeasure]
  rw [IdentTask.answerRate_def, IdentTask.designRate_eq_answerValue_of_finite,
    IdentTask.answerValue_def]
  simp only [hcost]
  refine congrArg _ (le_antisymm (iSup₂_le fun w hw ↦ mul_le_of_le_one_left' ?_)
    (le_iSup₂_of_le (Pi.single i 1) (single_mem_simplex i) (by simp)))
  exact ENNReal.ofReal_le_one.2 ((simplex_subset_Icc hw).2 i)

/-- The largest rate of an answer at the model `none` of `twoBernoulliTask p q` is
`D_max = d(p, q)` [EVR26, Note 59, Proposition 11]. -/
@[simp]
theorem maxRate_twoBernoulliTask_none :
    (twoBernoulliTask p q).maxRate none = klBer p q := by
  simp [IdentTask.maxRate_def]

open IdentTask in
/-- **The algorithm that learns the design can be twice as slow with two correct answers**
[EVR26, Note 59, Proposition 11, for `p = 1/2` and `q = 1/4`]. For some sequence of experts
`(j e, S e, g e)` of `twoBernoulliTask p q` that determines `D_max = d(p, q)` at the model `none`,
at which both answers are correct, and some bounds `c` with `|g e| ≤ c e` for every `e`, the
algorithm `designLearning` with any default arm `a₀` and any weights `w i ≤ 1` satisfies
`limsup E[τ_δ] / log (1/δ) ≥ 2 / d(p, q)` at the model `none` as `δ → 0⁺`, in `ℝ≥0∞`. The rate
`d(p, q)` is positive if `p ≠ q` (`LMLExplore.klBer_eq_zero_iff`), and finite if `0 < q < 1`
(`LMLExplore.klBer_ne_top`). -/
theorem exists_two_mul_inv_le_limsup_expectedStoppingTime_designLearning_twoBernoulliTask_div_log :
    ∃ (j : ℕ → Bool) (S : ℕ → Bool → ℕ) (g : (e : ℕ) → ((Σ a, Fin (S e a)) → Bool) → ℝ)
      (c : ℕ → ℕ) (hg : ∀ e, (twoBernoulliTask p q).IsExpert (j e) (S e) (g e)),
      (∀ e y, |g e y| ≤ c e) ∧ (twoBernoulliTask p q).DeterminesMaxRate S g none ∧
      ∀ (a₀ : Bool) (w : Bool → ℝ≥0∞), (∀ i, w i ≤ 1) →
        2 * (klBer p q)⁻¹ ≤ limsup (fun δ ↦ expectedStoppingTime
          (designLearning S c g (fun e ↦ (hg e).measurable) a₀ j w δ)
            (Environment.bandit ((twoBernoulliTask p q).ν none)) /
              ENNReal.ofReal (Real.log (1 / δ))) (𝓝[>] 0) := by
  have h :=
    exists_isExpert_two_mul_inv_maxRate_le_limsup_expectedStoppingTime_designLearning_div_log
      (task := twoBernoulliTask p q) (θ := none) fun t ht ↦ by
        rw [maxRate_twoBernoulliTask_none] at ht
        exact ⟨false, by simp [ht], true, by simp [ht], Bool.false_ne_true⟩
  simpa only [maxRate_twoBernoulliTask_none, EReal.toENNReal_coe] using h

end LMLExplore.Identification
