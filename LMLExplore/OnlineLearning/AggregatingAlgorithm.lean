/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.OnlineLearning.ExponentialWeights
public import LMLExplore.OnlineLearning.WeightedAverage

/-!
# The Aggregating Algorithm

At each round `t`, experts `θ : Θ` make predictions `γ t θ : Γ`, the learner makes its own
prediction `x t`, an outcome `ω t : Ω` is revealed, and the learner and the experts incur the losses
`loss (x t) (ω t)` and `loss (γ t θ) (ω t)`. For a prior `μ` on the experts and temperatures
`lam t > 0` (the inverses of learning rates), the **Aggregating Algorithm** of Vovk [Vov90]
[Ora, Algorithm 11.2] plays `x t = s ((μ.gibbs (L t) (lam t)).map (γ t))`: the substitution
function `s` of the loss, applied to the distribution of the predictions of the experts under the
Gibbs measure of their cumulative losses `L t θ = ∑ s < t, loss (γ s θ) (ω s)`.

If `s` is a substitution function at the rate `η` (`LMLExplore.OnlineLearning.IsSubstitutionOn`, so
that the loss is `η`-mixable), and the temperatures are nondecreasing with `lam t ≥ η⁻¹`, then
the total loss of the learner is at most the mix loss of the cumulative losses of the experts at the
last temperature [Ora, Theorem 11.11]:
`∑ t < n, loss (x t) (ω t) ≤ μ.mixLoss (L n) (lam (n - 1))`.
By the variational formula of the mix loss it is at most `∫ L n dQ + lam (n - 1) * KL(Q, μ)` for
every probability measure `Q` with `KL(Q, μ) < ∞` under which `L n` is integrable, and at most
`L n θ + lam (n - 1) * log (1 / μ.real {θ})` for every atom `θ` of the prior. The bounds on the
regret against the experts do not grow with the horizon when the temperatures are constant.

Vovk's form with experts contains that of [Ora], in which the experts are the predictions
themselves and `γ t` is the identity. The Weighted Average Algorithm
(`LMLExplore.OnlineLearning.WeightedAverage`) is of this kind, with the mean as substitution and the
loss functions as outcomes (`run_aggregating_id_eq_run_weightedAverage`). For finitely many experts
with the uniform prior, the Gibbs measures are the exponential weights
(`run_aggregating_uniform`).

## Main definitions

* `LMLExplore.OnlineLearning.OnlineLearner.aggregating μ loss s lam`: the Aggregating Algorithm as
  an online learner, with the predictions of the experts as contexts and the outcomes as feedback.

## Main statements

* `LMLExplore.OnlineLearning.sum_loss_le_mixLoss_of_isSubstitutionOn`: [Ora, Theorem 11.11, second
  bound] the total loss of the Aggregating Algorithm is at most the mix loss.
* `LMLExplore.OnlineLearning.sum_loss_le_integral_add_mul_toReal_klDiv_of_isSubstitutionOn`:
  [Ora, Theorem 11.11, first bound] the total loss against that of random experts.
* `LMLExplore.OnlineLearning.sum_loss_le_sum_loss_sub_mul_log_of_isSubstitutionOn`: the total loss
  against that of an atom of the prior.
* `OnlineLearner.run_aggregating`, `OnlineLearner.run_aggregating_mem`: the plays of the learner.
* `OnlineLearner.run_aggregating_id_eq_run_weightedAverage`: the Weighted Average Algorithm is an
  Aggregating Algorithm.
* `OnlineLearner.run_aggregating_uniform`,
  `OnlineLearner.sum_loss_run_aggregating_uniform_le`: finitely many experts.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
* [Vov90] V. Vovk, *Aggregating strategies*, COLT 1990.
-/

public section

open MeasureTheory Real Set Finset InformationTheory

namespace LMLExplore.OnlineLearning

variable {Θ Γ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Γ] {μ : Measure Θ} {S : Set Γ}
  {η : ℝ} {loss : Γ → Ω → ℝ} {s : Measure Γ → Γ} {lam : ℕ → ℝ} {γ : ℕ → Θ → Γ} {ω : ℕ → Ω}
  {x : ℕ → Γ} {n : ℕ}

/-- Predictions that lie in `S` almost surely under the prior lie in `S` almost surely under its
Gibbs measures. -/
private lemma ae_mem_map_gibbs (hS : MeasurableSet S) {g : Θ → Γ} (hg : AEMeasurable g μ)
    (hgS : ∀ᵐ θ ∂μ, g θ ∈ S) (L : Θ → ℝ) (r : ℝ) : ∀ᵐ y ∂(μ.gibbs L r).map g, y ∈ S :=
  have hac := Measure.gibbs_absolutelyContinuous μ L r
  (ae_map_iff (hg.mono_ac hac) hS).2 (hac.ae_le hgS)

/-- For predictions of the experts in `S` and a loss with a substitution function at the rate `η`
on `S`, the weights `exp (-loss (γ t θ) (ω t) / lam t)` of every round `t < n` are integrable under
the Gibbs measure of the cumulative losses of the rounds `s < t`. -/
private lemma integrable_exp_neg_loss_div_gibbs [IsProbabilityMeasure μ]
    (hs : IsSubstitutionOn S η loss s) (hη : 0 < η) (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam)
    (hS : MeasurableSet S) (hγ : ∀ t < n, AEMeasurable (γ t) μ)
    (hγS : ∀ t < n, ∀ᵐ θ ∂μ, γ t θ ∈ S)
    (hm : ∀ t < n, AEMeasurable (fun g ↦ loss g (ω t)) (μ.map (γ t))) {t : ℕ} (ht : t < n) :
    Integrable (fun θ ↦ exp (-loss (γ t θ) (ω t) / lam t))
      (μ.gibbs (∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) (lam t)) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hlam0 (t : ℕ) : 0 < lam t := (inv_pos.2 hη).trans_le (hlam t)
    set G := μ.gibbs (∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) (lam t)
    have hac : G ≪ μ := Measure.gibbs_absolutelyContinuous _ _ _
    have : IsProbabilityMeasure G := Measure.isProbabilityMeasure_gibbs
      (Measure.integrable_exp_neg_sum_range_div_of_gibbs hlam0 hmono
        (fun r hr ↦ ih r hr (hr.trans ht)) (hmono (Nat.sub_le t 1)))
    -- the weights are integrable under the distribution of the predictions
    exact (hs.integrable_exp_neg_div (ae_mem_map_gibbs hS (hγ t ht) (hγS t ht) _ _) (hlam0 t)
      (inv_le_of_inv_le₀ hη (hlam t)) ((hm t ht).mono_ac
      (hac.map_of_aemeasurable (hγ t ht)))).comp_aemeasurable ((hγ t ht).mono_ac hac)

/-- For predictions of the experts in `S` and a loss with a substitution function at the rate `η`
on `S`, the weights `exp (-L k θ / r)` of the cumulative losses `L k` of the first `k ≤ n` rounds
are integrable under the prior at every temperature `r ≥ lam (k - 1)`. -/
private lemma integrable_exp_neg_sum_loss_div [IsProbabilityMeasure μ]
    (hs : IsSubstitutionOn S η loss s) (hη : 0 < η) (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam)
    (hS : MeasurableSet S) (hγ : ∀ t < n, AEMeasurable (γ t) μ)
    (hγS : ∀ t < n, ∀ᵐ θ ∂μ, γ t θ ∈ S)
    (hm : ∀ t < n, AEMeasurable (fun g ↦ loss g (ω t)) (μ.map (γ t))) {k : ℕ} (hk : k ≤ n) {r : ℝ}
    (hr : lam (k - 1) ≤ r) :
    Integrable (fun θ ↦ exp (-(∑ t ∈ range k, fun θ ↦ loss (γ t θ) (ω t)) θ / r)) μ :=
  Measure.integrable_exp_neg_sum_range_div_of_gibbs
    (fun t ↦ (inv_pos.2 hη).trans_le (hlam t)) hmono
    (fun _ ht ↦ integrable_exp_neg_loss_div_gibbs hs hη hlam hmono hS hγ hγS hm (ht.trans_le hk)) hr

/-- **The total loss of the Aggregating Algorithm** [Vov90] [Ora, Theorem 11.11, second bound]. Let
`s` be a substitution function for the loss at a rate `η > 0` on a measurable set `S` of
predictions, let `μ` be a probability measure on the experts, whose predictions `γ t` are
a.e.-measurable and lie in `S` almost surely, let the losses `loss · (ω t)` be a.e.-measurable for
the distribution of `γ t` under `μ`, and let the temperatures `lam t` be nondecreasing with
`η⁻¹ ≤ lam t`. If each prediction `x t` is the substitution of the distribution of `γ t` under the
Gibbs measure of the cumulative losses `∑ r < t, loss (γ r θ) (ω r)` of the experts at the
temperature `lam t`, then the total loss of the predictions `x t` is at most the mix loss of the
cumulative losses of the experts at the last temperature. -/
theorem sum_loss_le_mixLoss_of_isSubstitutionOn [IsProbabilityMeasure μ]
    (hs : IsSubstitutionOn S η loss s) (hη : 0 < η) (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam)
    (hS : MeasurableSet S) (hγ : ∀ t < n, AEMeasurable (γ t) μ)
    (hγS : ∀ t < n, ∀ᵐ θ ∂μ, γ t θ ∈ S)
    (hm : ∀ t < n, AEMeasurable (fun g ↦ loss g (ω t)) (μ.map (γ t)))
    (hx : ∀ t < n, x t =
      s ((μ.gibbs (∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) (lam t)).map (γ t))) :
    ∑ t ∈ range n, loss (x t) (ω t) ≤
      μ.mixLoss (∑ t ∈ range n, fun θ ↦ loss (γ t θ) (ω t)) (lam (n - 1)) := by
  have hlam0 (t : ℕ) : 0 < lam t := (inv_pos.2 hη).trans_le (hlam t)
  refine Measure.sum_le_mixLoss_of_le_mixLoss_gibbs hlam0 hmono
    (fun t ht ↦ integrable_exp_neg_loss_div_gibbs hs hη hlam hmono hS hγ hγS hm ht) fun t ht ↦ ?_
  -- each round: the substitution function under the distribution of the predictions
  set G := μ.gibbs (∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) (lam t) with hG
  have hac : G ≪ μ := Measure.gibbs_absolutelyContinuous _ _ _
  have hmG : AEMeasurable (fun g ↦ loss g (ω t)) (G.map (γ t)) :=
    (hm t ht).mono_ac (hac.map_of_aemeasurable (hγ t ht))
  have : IsProbabilityMeasure G := Measure.isProbabilityMeasure_gibbs
    (integrable_exp_neg_sum_loss_div hs hη hlam hmono hS hγ hγS hm ht.le (hmono (Nat.sub_le t 1)))
  rw [hx t ht, ← hG, ← Measure.mixLoss_map ((hγ t ht).mono_ac hac) hmG]
  exact hs.le_mixLoss (ae_mem_map_gibbs hS (hγ t ht) (hγS t ht) _ _) (hlam0 t)
    (inv_le_of_inv_le₀ hη (hlam t)) hmG

/-- **The total loss of the Aggregating Algorithm against random experts**
[Ora, Theorem 11.11, first bound]: under the hypotheses of
`sum_loss_le_mixLoss_of_isSubstitutionOn`, for every probability measure `Q` on the experts with
`KL(Q, μ) < ∞` under which the cumulative loss of the experts is integrable, the total loss of the
predictions is at most the mean under `Q` of the cumulative loss of the experts plus
`lam (n - 1) * KL(Q, μ)`. -/
theorem sum_loss_le_integral_add_mul_toReal_klDiv_of_isSubstitutionOn [IsProbabilityMeasure μ]
    (hs : IsSubstitutionOn S η loss s) (hη : 0 < η) (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam)
    (hS : MeasurableSet S) (hγ : ∀ t < n, AEMeasurable (γ t) μ)
    (hγS : ∀ t < n, ∀ᵐ θ ∂μ, γ t θ ∈ S)
    (hm : ∀ t < n, AEMeasurable (fun g ↦ loss g (ω t)) (μ.map (γ t)))
    (hx : ∀ t < n, x t =
      s ((μ.gibbs (∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) (lam t)).map (γ t)))
    {Q : Measure Θ} [IsProbabilityMeasure Q] (hQ : klDiv Q μ ≠ ⊤)
    (hLQ : Integrable (∑ t ∈ range n, fun θ ↦ loss (γ t θ) (ω t)) Q) :
    ∑ t ∈ range n, loss (x t) (ω t) ≤
      ∫ θ, (∑ t ∈ range n, fun θ ↦ loss (γ t θ) (ω t)) θ ∂Q +
        lam (n - 1) * (klDiv Q μ).toReal :=
  (sum_loss_le_mixLoss_of_isSubstitutionOn hs hη hlam hmono hS hγ hγS hm hx).trans
    (Measure.mixLoss_le_integral_add_mul_toReal_klDiv ((inv_pos.2 hη).trans_le (hlam _))
      (integrable_exp_neg_sum_loss_div hs hη hlam hmono hS hγ hγS hm le_rfl le_rfl) hLQ hQ)

/-- **The total loss of the Aggregating Algorithm against the atoms of the prior**: under the
hypotheses of `sum_loss_le_mixLoss_of_isSubstitutionOn`, for every expert `θ` of positive prior
mass, the total loss of the predictions is at most the total loss of the expert `θ` plus
`lam (n - 1) * log (1 / μ.real {θ})`. -/
theorem sum_loss_le_sum_loss_sub_mul_log_of_isSubstitutionOn [MeasurableSingletonClass Θ]
    [IsProbabilityMeasure μ]
    (hs : IsSubstitutionOn S η loss s) (hη : 0 < η) (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam)
    (hS : MeasurableSet S) (hγ : ∀ t < n, AEMeasurable (γ t) μ)
    (hγS : ∀ t < n, ∀ᵐ θ ∂μ, γ t θ ∈ S)
    (hm : ∀ t < n, AEMeasurable (fun g ↦ loss g (ω t)) (μ.map (γ t)))
    (hx : ∀ t < n, x t =
      s ((μ.gibbs (∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) (lam t)).map (γ t)))
    {θ : Θ} (hθ : μ {θ} ≠ 0) :
    ∑ t ∈ range n, loss (x t) (ω t) ≤
      ∑ t ∈ range n, loss (γ t θ) (ω t) - lam (n - 1) * log (μ.real {θ}) := by
  refine (sum_loss_le_mixLoss_of_isSubstitutionOn hs hη hlam hmono hS hγ hγS hm hx).trans ?_
  refine Measure.mixLoss_le_sub_mul_log_measureReal ((inv_pos.2 hη).trans_le (hlam _))
    (integrable_exp_neg_sum_loss_div hs hη hlam hmono hS hγ hγS hm le_rfl le_rfl)
    (measurableSet_singleton θ) hθ fun θ' hθ' ↦ ?_
  rw [mem_singleton_iff.1 hθ', Finset.sum_apply]

/-! ### The Aggregating Algorithm as an online learner -/

namespace OnlineLearner

/-- The **Aggregating Algorithm** with prior `μ`, substitution function `s` and temperatures `lam`
[Vov90] [Ora, Algorithm 11.2], as an online learner whose contexts are the predictions `Θ → Γ` of
the experts and whose feedback is the outcome: at round `t`, it plays the substitution of the
distribution of the predictions of the experts under the Gibbs measure of their past losses at the
temperature `lam t`. -/
noncomputable def aggregating (μ : Measure Θ) (loss : Γ → Ω → ℝ) (s : Measure Γ → Γ)
    (lam : ℕ → ℝ) : OnlineLearner (Θ → Γ) Ω Γ where
  play t h γ := s ((μ.gibbs (∑ r, fun θ ↦ loss ((h r).1 θ) (h r).2) (lam t)).map γ)

/-- The play of the Aggregating Algorithm from a history and the predictions of the experts. -/
lemma play_aggregating (t : ℕ) (h : Fin t → (Θ → Γ) × Ω) (g : Θ → Γ) :
    (aggregating μ loss s lam).play t h g =
      s ((μ.gibbs (∑ r, fun θ ↦ loss ((h r).1 θ) (h r).2) (lam t)).map g) := (rfl)

/-- The play of round `t` of the Aggregating Algorithm is the substitution of the distribution of
the predictions `γ t` under the Gibbs measure of the cumulative losses of the experts in the rounds
`r < t` at the temperature `lam t`. -/
@[simp]
lemma run_aggregating (γ : ℕ → Θ → Γ) (ω : ℕ → Ω) (t : ℕ) :
    (aggregating μ loss s lam).run γ ω t =
      s ((μ.gibbs (∑ r ∈ range t, fun θ ↦ loss (γ r θ) (ω r)) (lam t)).map (γ t)) := by
  rw [run_def, play_aggregating, Fin.sum_univ_eq_sum_range (fun r θ ↦ loss (γ r θ) (ω r)) t]

/-- **The plays of the Aggregating Algorithm are feasible**: under the hypotheses of
`sum_loss_le_mixLoss_of_isSubstitutionOn` on the rounds `r < t`, and for predictions of the experts
at round `t` that are a.e.-measurable and lie in `S` almost surely, the play of round `t` lies in
`S`. -/
lemma run_aggregating_mem [IsProbabilityMeasure μ] (hs : IsSubstitutionOn S η loss s) (hη : 0 < η)
    (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam) (hS : MeasurableSet S) {t : ℕ}
    (hγ : ∀ r ≤ t, AEMeasurable (γ r) μ) (hγS : ∀ r ≤ t, ∀ᵐ θ ∂μ, γ r θ ∈ S)
    (hm : ∀ r < t, AEMeasurable (fun g ↦ loss g (ω r)) (μ.map (γ r))) :
    (aggregating μ loss s lam).run γ ω t ∈ S := by
  rw [run_aggregating]
  have := Measure.isProbabilityMeasure_gibbs
    (integrable_exp_neg_sum_loss_div hs hη hlam hmono hS (fun r hr ↦ hγ r hr.le)
      (fun r hr ↦ hγS r hr.le) hm le_rfl (hmono (Nat.sub_le t 1)))
  exact hs.apply_mem (ae_mem_map_gibbs hS (hγ t le_rfl) (hγS t le_rfl) _ _)

/-- **The Weighted Average Algorithm is an Aggregating Algorithm**: its experts are the points of
the space, whose predictions are themselves, the outcomes are the loss functions, and the
substitution function is the mean. -/
lemma run_aggregating_id_eq_run_weightedAverage {C E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} (c : ℕ → C) (ℓ : ℕ → E → ℝ) (t : ℕ) :
    (aggregating μ (fun y ℓ ↦ ℓ y) (fun P ↦ ∫ y, y ∂P) lam).run (fun _ ↦ id) ℓ t =
      (weightedAverage μ lam).run c ℓ t := by
  simp

section Fintype

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {γ : ℕ → α → Γ}

/-- For finitely many experts with the uniform prior, the Aggregating Algorithm plays the
substitution of the distribution of the predictions of the experts under their exponential weights
at the learning rates `(lam t)⁻¹`. -/
lemma run_aggregating_uniform (γ : ℕ → α → Γ) (ω : ℕ → Ω) (t : ℕ) :
    (aggregating (weightedMeasure fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) loss s lam).run γ ω t =
      s ((weightedMeasure (softmax
        (-((lam t)⁻¹ • ∑ r ∈ range t, fun a ↦ loss (γ r a) (ω r))))).map (γ t)) := by
  rw [run_aggregating, weightedMeasure_softmax, inv_inv]

/-- **The regret of the Aggregating Algorithm against finitely many experts**: for a loss with a
substitution function at a rate `η > 0` on a measurable set `S`, finitely many experts with
predictions in `S`, outcomes for which the loss is measurable in the prediction, and nondecreasing
temperatures with `η⁻¹ ≤ lam t`, the total loss of the Aggregating Algorithm with the uniform prior
exceeds that of each of the `k` experts by at most `lam (n - 1) * log k`. For the constant
temperature `η⁻¹`, this is `log k / η`, whatever the horizon. -/
theorem sum_loss_run_aggregating_uniform_le (hs : IsSubstitutionOn S η loss s) (hη : 0 < η)
    (hlam : ∀ t, η⁻¹ ≤ lam t) (hmono : Monotone lam) (hS : MeasurableSet S)
    (hγS : ∀ t < n, ∀ a, γ t a ∈ S) (hm : ∀ t < n, Measurable fun g ↦ loss g (ω t)) (a : α) :
    ∑ t ∈ range n, loss ((aggregating (weightedMeasure fun _ : α ↦ (Fintype.card α : ℝ)⁻¹)
        loss s lam).run γ ω t) (ω t) ≤
      ∑ t ∈ range n, loss (γ t a) (ω t) + lam (n - 1) * log (Fintype.card α) := by
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have := isProbabilityMeasure_weightedMeasure (uniform_mem_simplex α)
  have h := sum_loss_le_sum_loss_sub_mul_log_of_isSubstitutionOn
    (μ := weightedMeasure fun _ : α ↦ (Fintype.card α : ℝ)⁻¹) hs hη hlam hmono hS
    (fun _ _ ↦ .of_discrete) (fun t ht ↦ ae_of_all _ (hγS t ht))
    (fun t ht ↦ (hm t ht).aemeasurable) (fun t _ ↦ run_aggregating γ ω t) (θ := a)
    (by simp [weightedMeasure_singleton, hcard])
  rwa [measureReal_weightedMeasure_singleton (fun _ ↦ inv_nonneg.2 hcard.le), log_inv, mul_neg,
    sub_neg_eq_add] at h

end Fintype

end OnlineLearner

end LMLExplore.OnlineLearning
