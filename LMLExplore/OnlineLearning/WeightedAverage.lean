/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.ExpConcave
public import LMLExplore.OnlineLearning.GibbsMixture
public import LMLExplore.OnlineLearning.Learner.Basic
import Mathlib.Analysis.Convex.Integral

/-!
# The Weighted Average Algorithm

Let `V` be a closed convex set of a real Banach space `E`, and `μ` a prior on `E`: a probability
measure concentrated on `V` with a finite first moment. For losses `ℓ t : E → ℝ` and temperatures
`lam t > 0`, the **Weighted Average Algorithm** of [KW99] [Ora, Algorithm 11.1] plays at round `t`
the mean `x t = ∫ y d(μ.gibbs (∑ s < t, ℓ s) (lam t))` of the Gibbs measure of the cumulative
losses of the rounds `s < t` at the temperature `lam t`. It averages the points of `V`, weighted by
the exponential of minus their cumulative losses.

The plays lie in `V`, since a mean of a measure concentrated on a closed convex set lies in that set
(`Convex.integral_mem`). For losses that are `α`-exp-concave and continuous on `V` and bounded
below, and nondecreasing temperatures with `α⁻¹ ≤ lam t`, the total loss of the plays is at most
the mix loss of the cumulative losses at the last temperature [Ora, Theorem 11.3]:
`∑ t < n, ℓ t (x t) ≤ μ.mixLoss (∑ t < n, ℓ t) (lam (n - 1))`.

The proof, which goes back to [KW99] for a constant temperature, is Jensen's inequality for the
concave function `exp (-ℓ t / lam t)` at the mean of the Gibbs measure
(`ExpConcaveOn.apply_integral_le_mixLoss`), which bounds the loss of each round by
the mix loss of `ℓ t` under the current Gibbs measure; that mix loss is the increment of the mix
loss of the cumulative losses (`MeasureTheory.Measure.mixLoss_gibbs`), and the mix loss is
nondecreasing in the temperature (`MeasureTheory.Measure.mixLoss_le_mixLoss_of_le`), so the
increments telescope. [Ora] derives the bound from an FTRL analysis over distributions
[Ora, Lemma 11.1]; it is not needed.

By the variational formula of the mix loss, the bound gives
`∑ t < n, ℓ t (x t) ≤ ∫ ∑ t < n, ℓ t dQ + lam (n - 1) * KL(Q, μ)` for every probability measure `Q`
with `KL(Q, μ) < ∞` under which the cumulative loss is integrable: the regret against a random
comparator `Q` is at most `lam (n - 1) * KL(Q, μ)`, whatever the horizon. Against an atom `u` of
the prior, the regret is at most `lam (n - 1) * log (1 / μ.real {u})`; for a prior concentrated on
finitely many experts, this is the bound of [Ora, Example 11.4].

[Ora] states the algorithm on a closed subset of `ℝ^d`; Jensen's inequality only needs `E` to be
complete, and no compatibility of the σ-algebra of `E` with its topology is used: the finite first
moment of the prior is the integrability of the identity.

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.weightedAverage μ lam`: the Weighted Average Algorithm
  as an online learner, with loss functions as feedback.

## Main statements

* `LMLExplore.ExpConcaveOn.apply_integral_le_mixLoss`: an exp-concave function at the mean of a
  probability measure is at most its mix loss.
* `LMLExplore.OnlineLearning.sum_apply_le_mixLoss_of_expConcaveOn`: [Ora, Theorem 11.3, second
  bound] the total loss of the Weighted Average Algorithm is at most the mix loss.
* `LMLExplore.OnlineLearning.sum_apply_le_integral_add_mul_toReal_klDiv_of_expConcaveOn`:
  [Ora, Theorem 11.3, first bound] the regret against random comparators.
* `LMLExplore.OnlineLearning.sum_apply_le_sum_apply_sub_mul_log_of_expConcaveOn`:
  [Ora, Example 11.4] the regret against the atoms of the prior.
* `OnlineLearner.run_weightedAverage_mem`, `OnlineLearner.sum_apply_run_weightedAverage_le_mixLoss`,
  `OnlineLearner.hasRegretBound_weightedAverage`: the plays of the learner, its total loss, and its
  regret guarantee against the atoms of the prior.

## References

* [KW99] J. Kivinen and M. K. Warmuth, *Averaging expert predictions*, EuroCOLT 1999.
* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open MeasureTheory Real Set Finset InformationTheory

namespace LMLExplore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {V : Set E} {α lam : ℝ} {f : E → ℝ} {P : Measure E}

/-- **Jensen's inequality for exp-concave functions** [Ora, proof of Theorem 11.3]: for a function
`f` that is `α`-exp-concave and continuous on a closed set `V`, a probability measure `P`
concentrated on `V` with a finite first moment, and a temperature `lam > 0` with `lam⁻¹ ≤ α`, the
value of `f` at the mean of `P` is at most the mix loss of `f` under `P` at the temperature `lam`:
`f (∫ x dP) ≤ -lam * log ∫ exp (-f / lam) dP`. -/
theorem ExpConcaveOn.apply_integral_le_mixLoss [CompleteSpace E] [IsProbabilityMeasure P]
    (hf : ExpConcaveOn V α f) (hfc : ContinuousOn f V) (hV : IsClosed V) (hPV : ∀ᵐ x ∂P, x ∈ V)
    (hP : Integrable (fun x ↦ x) P) (hlam : 0 < lam) (hα : lam⁻¹ ≤ α)
    (hexp : Integrable (fun x ↦ exp (-f x / lam)) P) :
    f (∫ x, x ∂P) ≤ P.mixLoss f lam := by
  have hdiv (x : E) : -(lam⁻¹ * f x) = -f x / lam := by ring
  -- `exp (-f / lam)` is concave on `V`, since `f` is `lam⁻¹`-exp-concave there
  have hconc := expConcaveOn_iff.1 (hf.mono (inv_pos.2 hlam).le hα)
  simp only [hdiv] at hconc
  have hjensen : ∫ x, exp (-f x / lam) ∂P ≤ exp (-f (∫ x, x ∂P) / lam) :=
    hconc.le_map_integral ((hfc.neg.div_const lam).rexp) hV hPV hP hexp
  have hlog := log_le_log (integral_exp_pos hexp) hjensen
  rw [log_exp, le_div_iff₀ hlam] at hlog
  rw [Measure.mixLoss_def]
  linarith

namespace OnlineLearning

variable {μ : Measure E} {ℓ : ℕ → E → ℝ} {lam : ℕ → ℝ} {x : ℕ → E}

/-! The three lemmas below restate `Finset.aemeasurable_sum` and `Filter.isBoundedUnder_ge_sum`
for the hypotheses `∀ t < n` on the losses of the theorems of this file. -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A.e.-measurable losses on the rounds `s < n` have a.e.-measurable cumulative losses up to
round `n`. -/
private lemma aemeasurable_sum_range {n k : ℕ} (hℓm : ∀ t < n, AEMeasurable (ℓ t) μ)
    (hk : k ≤ n) : AEMeasurable (∑ s ∈ range k, ℓ s) μ :=
  Finset.aemeasurable_sum _ fun s hs ↦ hℓm s ((mem_range.1 hs).trans_le hk)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Losses bounded below on the rounds `s < n` have cumulative losses bounded below up to
round `n`. -/
private lemma exists_le_sum_range {n k : ℕ} (hℓb : ∀ t < n, ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ t y)
    (hk : k ≤ n) : ∃ c, ∀ᵐ y ∂μ, c ≤ (∑ s ∈ range k, ℓ s) y :=
  have ⟨c, hc⟩ := Filter.isBoundedUnder_ge_sum (f := ae μ) (range k) fun s hs ↦
    hℓb s ((mem_range.1 hs).trans_le hk)
  ⟨c, Filter.eventually_map.1 hc⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- For losses on the rounds `s < n` that are a.e.-measurable and bounded below, and a temperature
`r > 0`, `exp (-(∑ s < k, ℓ s) / r)` is integrable under a finite prior for every `k ≤ n`. -/
private lemma integrable_exp_neg_sum_range_div [IsFiniteMeasure μ] {n k : ℕ}
    (hℓm : ∀ t < n, AEMeasurable (ℓ t) μ) (hℓb : ∀ t < n, ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ t y) (hk : k ≤ n)
    {r : ℝ} (hr : 0 < r) : Integrable (fun y ↦ exp (-(∑ s ∈ range k, ℓ s) y / r)) μ :=
  have ⟨_, hc⟩ := exists_le_sum_range hℓb hk
  Measure.integrable_exp_neg_div_of_le (aemeasurable_sum_range hℓm hk) hr hc

/-- **The total loss of the Weighted Average Algorithm** [Ora, Theorem 11.3, second bound]. Let
`μ` be a probability measure concentrated on a closed set `V`, with a finite first moment, let the
losses `ℓ t` be `α`-exp-concave and continuous on `V`, a.e.-measurable and bounded below under
`μ`, and let the temperatures `lam t` be nondecreasing with `α⁻¹ ≤ lam t`. If each play `x t` is the
mean of the Gibbs measure of the cumulative losses `∑ s < t, ℓ s` at the temperature `lam t`, then
the total loss of the plays is at most the mix loss of the cumulative losses at the last
temperature: `∑ t < n, ℓ t (x t) ≤ μ.mixLoss (∑ t < n, ℓ t) (lam (n - 1))`. -/
theorem sum_apply_le_mixLoss_of_expConcaveOn [CompleteSpace E] [IsProbabilityMeasure μ]
    (hV : IsClosed V) (hμV : ∀ᵐ y ∂μ, y ∈ V) (hμ : Integrable (fun y ↦ y) μ) (hα : 0 < α)
    (hlam : ∀ t, α⁻¹ ≤ lam t) (hmono : Monotone lam) {n : ℕ}
    (hℓ : ∀ t < n, ExpConcaveOn V α (ℓ t)) (hℓc : ∀ t < n, ContinuousOn (ℓ t) V)
    (hℓm : ∀ t < n, AEMeasurable (ℓ t) μ) (hℓb : ∀ t < n, ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ t y)
    (hx : ∀ t < n, x t = ∫ y, y ∂(μ.gibbs (∑ s ∈ range t, ℓ s) (lam t))) :
    ∑ t ∈ range n, ℓ t (x t) ≤ μ.mixLoss (∑ t ∈ range n, ℓ t) (lam (n - 1)) := by
  have hlam0 (t : ℕ) : 0 < lam t := (inv_pos.2 hα).trans_le (hlam t)
  have hexp {k : ℕ} (hk : k ≤ n) (j : ℕ) :
      Integrable (fun y ↦ exp (-(∑ s ∈ range k, ℓ s) y / lam j)) μ :=
    integrable_exp_neg_sum_range_div hℓm hℓb hk (hlam0 j)
  -- each round: the loss of the play is at most the increment of the mix loss
  have hstep (t : ℕ) (ht : t < n) : ℓ t (x t) ≤ μ.mixLoss (∑ s ∈ range (t + 1), ℓ s) (lam t) -
      μ.mixLoss (∑ s ∈ range t, ℓ s) (lam t) := by
    set G := μ.gibbs (∑ s ∈ range t, ℓ s) (lam t)
    have : IsProbabilityMeasure G := Measure.isProbabilityMeasure_gibbs (hexp ht.le t)
    have hac : G ≪ μ := Measure.gibbs_absolutelyContinuous _ _ _
    obtain ⟨c, hc⟩ := exists_le_sum_range hℓb ht.le
    obtain ⟨c', hc'⟩ := hℓb t ht
    have hGexp : Integrable (fun y ↦ exp (-ℓ t y / lam t)) G :=
      Measure.integrable_exp_neg_div_of_le ((hℓm t ht).mono_ac hac) (hlam0 t) (hac.ae_le hc')
    have hexp' : Integrable (fun y ↦ exp (-(∑ s ∈ range t, ℓ s + ℓ t) y / lam t)) μ := by
      simpa only [sum_range_succ] using hexp (Nat.succ_le_of_lt ht) t
    rw [hx t ht, sum_range_succ, ← Measure.mixLoss_gibbs (hexp ht.le t) hexp']
    refine (hℓ t ht).apply_integral_le_mixLoss (hℓc t ht) hV (hac.ae_le hμV)
      (Measure.integrable_gibbs_of_integrable hμ (aemeasurable_sum_range hℓm ht.le) (hlam0 t)
      hc) (hlam0 t) ?_ hGexp
    exact inv_le_of_inv_le₀ hα (hlam t)
  -- the increments telescope, the mix loss being nondecreasing in the temperature
  have h : ∀ m ≤ n, ∑ t ∈ range m, ℓ t (x t) ≤
      μ.mixLoss (∑ t ∈ range m, ℓ t) (lam (m - 1)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hmono' : μ.mixLoss (∑ s ∈ range m, ℓ s) (lam (m - 1)) ≤
          μ.mixLoss (∑ s ∈ range m, ℓ s) (lam m) :=
        Measure.mixLoss_le_mixLoss_of_le (hlam0 _) (hmono (Nat.sub_le m 1))
          (hexp (Nat.le_of_succ_le hm) (m - 1))
      rw [sum_range_succ, Nat.add_sub_cancel]
      linarith [ih (Nat.le_of_succ_le hm), hstep m hm]
  exact h n le_rfl

/-- **The regret of the Weighted Average Algorithm against random comparators**
[Ora, Theorem 11.3, first bound]: under the hypotheses of `sum_apply_le_mixLoss_of_expConcaveOn`,
for every probability measure `Q` with `KL(Q, μ) < ∞` under which the cumulative loss is
integrable,
`∑ t < n, ℓ t (x t) ≤ ∫ ∑ t < n, ℓ t dQ + lam (n - 1) * KL(Q, μ)`. -/
theorem sum_apply_le_integral_add_mul_toReal_klDiv_of_expConcaveOn [CompleteSpace E]
    [IsProbabilityMeasure μ]
    (hV : IsClosed V) (hμV : ∀ᵐ y ∂μ, y ∈ V) (hμ : Integrable (fun y ↦ y) μ) (hα : 0 < α)
    (hlam : ∀ t, α⁻¹ ≤ lam t) (hmono : Monotone lam) {n : ℕ}
    (hℓ : ∀ t < n, ExpConcaveOn V α (ℓ t)) (hℓc : ∀ t < n, ContinuousOn (ℓ t) V)
    (hℓm : ∀ t < n, AEMeasurable (ℓ t) μ) (hℓb : ∀ t < n, ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ t y)
    (hx : ∀ t < n, x t = ∫ y, y ∂(μ.gibbs (∑ s ∈ range t, ℓ s) (lam t)))
    {Q : Measure E} [IsProbabilityMeasure Q] (hQ : klDiv Q μ ≠ ⊤)
    (hLQ : Integrable (∑ t ∈ range n, ℓ t) Q) :
    ∑ t ∈ range n, ℓ t (x t) ≤
      ∫ y, (∑ t ∈ range n, ℓ t) y ∂Q + lam (n - 1) * (klDiv Q μ).toReal := by
  have hlam0 : 0 < lam (n - 1) := (inv_pos.2 hα).trans_le (hlam _)
  exact (sum_apply_le_mixLoss_of_expConcaveOn hV hμV hμ hα hlam hmono hℓ hℓc hℓm hℓb hx).trans
    (Measure.mixLoss_le_integral_add_mul_toReal_klDiv hlam0
      (integrable_exp_neg_sum_range_div hℓm hℓb le_rfl hlam0) hLQ hQ)

/-- **The regret of the Weighted Average Algorithm against the atoms of the prior**
[Ora, Example 11.4]: under the hypotheses of `sum_apply_le_mixLoss_of_expConcaveOn`, for every
point `u` of positive prior mass,
`∑ t < n, ℓ t (x t) ≤ ∑ t < n, ℓ t u - lam (n - 1) * log (μ.real {u})`. For a prior
`∑ i, w i • δ (u i)` on finitely many experts, `w i ≤ μ.real {u i}`, so the regret against the
expert `u i` is at most `lam (n - 1) * log (1 / w i)`. -/
theorem sum_apply_le_sum_apply_sub_mul_log_of_expConcaveOn [CompleteSpace E]
    [MeasurableSingletonClass E] [IsProbabilityMeasure μ] (hV : IsClosed V) (hμV : ∀ᵐ y ∂μ, y ∈ V)
    (hμ : Integrable (fun y ↦ y) μ) (hα : 0 < α) (hlam : ∀ t, α⁻¹ ≤ lam t) (hmono : Monotone lam)
    {n : ℕ} (hℓ : ∀ t < n, ExpConcaveOn V α (ℓ t)) (hℓc : ∀ t < n, ContinuousOn (ℓ t) V)
    (hℓm : ∀ t < n, AEMeasurable (ℓ t) μ) (hℓb : ∀ t < n, ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ t y)
    (hx : ∀ t < n, x t = ∫ y, y ∂(μ.gibbs (∑ s ∈ range t, ℓ s) (lam t))) {u : E}
    (hu : μ {u} ≠ 0) :
    ∑ t ∈ range n, ℓ t (x t) ≤ ∑ t ∈ range n, ℓ t u - lam (n - 1) * log (μ.real {u}) := by
  have hlam0 : 0 < lam (n - 1) := (inv_pos.2 hα).trans_le (hlam _)
  refine (sum_apply_le_mixLoss_of_expConcaveOn hV hμV hμ hα hlam hmono hℓ hℓc hℓm hℓb hx).trans ?_
  refine Measure.mixLoss_le_sub_mul_log_measureReal hlam0
    (integrable_exp_neg_sum_range_div hℓm hℓb le_rfl hlam0)
    (measurableSet_singleton u) hu fun y hy ↦ ?_
  rw [mem_singleton_iff.1 hy, Finset.sum_apply]

namespace OnlineLearner

variable {C : Type*}

/-- The **Weighted Average Algorithm** with prior `μ` and temperatures `lam` [KW99]
[Ora, Algorithm 11.1], as an online learner whose feedback is the loss function of each round: at
round `t`, it plays the mean `∫ y d(μ.gibbs (∑ s < t, ℓ s) (lam t))` of the Gibbs measure of the
past losses at the temperature `lam t`. It ignores the contexts. -/
noncomputable def weightedAverage (μ : Measure E) (lam : ℕ → ℝ) : OnlineLearner C (E → ℝ) E where
  play t h _ := ∫ y, y ∂(μ.gibbs (∑ s, (h s).2) (lam t))

/-- The play of the Weighted Average Algorithm from a history: the mean of the Gibbs measure of
the past losses. -/
lemma play_weightedAverage (t : ℕ) (h : Fin t → C × (E → ℝ)) (c : C) :
    (weightedAverage μ lam).play t h c = ∫ y, y ∂(μ.gibbs (∑ s, (h s).2) (lam t)) := (rfl)

/-- The play of round `t` of the Weighted Average Algorithm is the mean of the Gibbs measure of the
cumulative losses of the rounds `s < t` at the temperature `lam t`. -/
@[simp]
lemma run_weightedAverage (c : ℕ → C) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    (weightedAverage μ lam).run c ℓ t = ∫ y, y ∂(μ.gibbs (∑ s ∈ range t, ℓ s) (lam t)) := by
  rw [run_def, play_weightedAverage, Fin.sum_univ_eq_sum_range (fun s ↦ ℓ s) t]

/-- **The plays of the Weighted Average Algorithm are feasible** [Ora, Remark 11.2]: for a prior
concentrated on a closed convex set `V`, with a finite first moment, and losses bounded below
under the prior that are a.e.-measurable, every play lies in `V`. -/
lemma run_weightedAverage_mem [CompleteSpace E] [IsProbabilityMeasure μ] (hVc : Convex ℝ V)
    (hV : IsClosed V) (hμV : ∀ᵐ y ∂μ, y ∈ V) (hμ : Integrable (fun y ↦ y) μ)
    (c : ℕ → C) {ℓ : ℕ → E → ℝ} {t : ℕ} (hlam : 0 < lam t) (hℓm : ∀ s < t, AEMeasurable (ℓ s) μ)
    (hℓb : ∀ s < t, ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ s y) :
    (weightedAverage μ lam).run c ℓ t ∈ V := by
  obtain ⟨b, hb⟩ := exists_le_sum_range hℓb le_rfl
  have := Measure.isProbabilityMeasure_gibbs (integrable_exp_neg_sum_range_div hℓm hℓb le_rfl hlam)
  rw [run_weightedAverage]
  exact hVc.integral_mem hV ((Measure.gibbs_absolutelyContinuous _ _ _).ae_le hμV)
    (Measure.integrable_gibbs_of_integrable hμ (aemeasurable_sum_range hℓm le_rfl) hlam hb)

/-- **The total loss of the Weighted Average Algorithm** [Ora, Theorem 11.3]: for a prior
concentrated on a closed set `V` with a finite first moment, nondecreasing temperatures with
`α⁻¹ ≤ lam t`, and losses that are `α`-exp-concave and continuous on `V`, a.e.-measurable and
bounded below under the prior, chosen by an adaptive adversary, the total loss of the plays is at
most the mix loss of the cumulative losses at the last temperature. -/
theorem sum_apply_run_weightedAverage_le_mixLoss [CompleteSpace E] [IsProbabilityMeasure μ]
    (hV : IsClosed V) (hμV : ∀ᵐ y ∂μ, y ∈ V) (hμ : Integrable (fun y ↦ y) μ) (hα : 0 < α)
    (hlam : ∀ t, α⁻¹ ≤ lam t) (hmono : Monotone lam) (c : ℕ → C) {ℓ : ℕ → E → ℝ} {n : ℕ}
    (hℓ : ∀ t < n, ExpConcaveOn V α (ℓ t)) (hℓc : ∀ t < n, ContinuousOn (ℓ t) V)
    (hℓm : ∀ t < n, AEMeasurable (ℓ t) μ) (hℓb : ∀ t < n, ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ t y) :
    ∑ t ∈ range n, ℓ t ((weightedAverage μ lam).run c ℓ t) ≤
      μ.mixLoss (∑ t ∈ range n, ℓ t) (lam (n - 1)) :=
  sum_apply_le_mixLoss_of_expConcaveOn hV hμV hμ hα hlam hmono hℓ hℓc hℓm hℓb
    fun t _ ↦ run_weightedAverage c ℓ t

/-- **The regret guarantee of the Weighted Average Algorithm** [Ora, Theorem 11.3, Example 11.4]:
for a prior concentrated on a closed set `V` with a finite first moment, and nondecreasing
temperatures with `α⁻¹ ≤ lam t`, the learner has the regret bound
`-lam (n - 1) * log (μ.real {u})` against every atom `u` of the prior, for all losses that are
`α`-exp-concave and continuous on `V`, a.e.-measurable and bounded below under the prior. -/
theorem hasRegretBound_weightedAverage [CompleteSpace E] [MeasurableSingletonClass E]
    [IsProbabilityMeasure μ]
    (hV : IsClosed V) (hμV : ∀ᵐ y ∂μ, y ∈ V) (hμ : Integrable (fun y ↦ y) μ) (hα : 0 < α)
    (hlam : ∀ t, α⁻¹ ≤ lam t) (hmono : Monotone lam) :
    (weightedAverage μ lam : OnlineLearner C (E → ℝ) E).HasRegretBound (fun ℓ y ↦ ℓ y)
      (fun _ ℓ ↦ ExpConcaveOn V α ℓ ∧ ContinuousOn ℓ V ∧ AEMeasurable ℓ μ ∧
        ∃ c, ∀ᵐ y ∂μ, c ≤ ℓ y)
      {u | μ {u} ≠ 0} (fun n _ _ u ↦ -(lam (n - 1) * log (μ.real {u}))) := by
  rw [hasRegretBound_iff]
  intro c ℓ n hadm u hu
  have h := sum_apply_le_sum_apply_sub_mul_log_of_expConcaveOn hV hμV hμ hα hlam hmono
    (fun t ht ↦ (hadm t ht).1) (fun t ht ↦ (hadm t ht).2.1) (fun t ht ↦ (hadm t ht).2.2.1)
    (fun t ht ↦ (hadm t ht).2.2.2) (fun t _ ↦ run_weightedAverage c ℓ t) hu
  rw [regret_def, Finset.sum_sub_distrib]
  linarith

end OnlineLearner

end OnlineLearning

end LMLExplore
