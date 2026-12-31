/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import LMLExplore.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.Basic
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Gibbs mixtures over arbitrary priors

Let `μ` be a prior, a probability measure on a measurable space `Θ` of experts (or parameters),
and let `L : Θ → ℝ` be the cumulative losses of the experts. At a temperature `λ > 0`, the
*Gibbs measure* of `L` is the exponential tilt `μ.tilted (fun θ ↦ -L θ / λ)` of the prior
(Mathlib's `MeasureTheory.Measure.tilted`), with density `e^{-L/λ} / ∫ e^{-L/λ} dμ` against `μ`,
and the *mix loss* of `L` is `μ.mixLoss L λ = -λ log ∫ e^{-L/λ} dμ`. They are the posterior and the
cumulative loss of the exponentially weighted average of the experts: the Weighted Average and
Aggregating Algorithms and Cover's universal portfolio are analysed through them [Ora, §11.1].

The central fact is the *variational formula* of the mix loss [Ora, (11.5), Problem 11.1]: over
probability measures `Q` with `KL(Q, μ) < ∞` under which `L` is integrable,
`μ.mixLoss L λ = inf_Q (∫ L dQ + λ KL(Q, μ))`,
attained exactly at the Gibbs measure. It is the Donsker–Varadhan formula for `-L/λ`, and here it
comes from an exact identity: for every `Q` with `KL(Q, μ) < ∞` and `L` integrable under `Q`,
`∫ L dQ + λ KL(Q, μ) = μ.mixLoss L λ + λ KL(Q, μ.tilted (-L/λ))`,
the change of reference from the prior to the Gibbs measure
(`TauCeti.toReal_klDiv_tilted_right`). The mix loss also telescopes: the increment
`μ.mixLoss (L + ℓ) λ - μ.mixLoss L λ` is the mix loss of the next loss `ℓ` under the Gibbs
measure of `L`, which is how the cumulative mix loss of an online algorithm is computed, and the
Gibbs measures compose in the same way (Mathlib's `MeasureTheory.tilted_tilted`), so that the
posterior after `ℓ` is the Gibbs measure of `L + ℓ`. Finally, the mix loss is nondecreasing in the
temperature, by Jensen's inequality for `x ↦ x ^ p`, `p ≤ 1`, which handles temperatures that change
over time.

A finite set of experts with weights `w` is the case of the prior `∑ a, w a • δ_a`, at the
temperature `η⁻¹` of a learning rate `η`: the mix loss `LMLExplore.OnlineLearning.mixLoss` of
exponential weights, and its potential `hedgePotential`, are derived from the lemmas here in
`LMLExplore.OnlineLearning.ExponentialWeights`.

The mix loss takes the prior as its first explicit argument and lives in the namespace
`MeasureTheory.Measure`, so that `μ.mixLoss L λ` elaborates.

## Main definitions

* `MeasureTheory.Measure.mixLoss μ L lam`: the mix loss `-lam * log ∫ exp (-L θ / lam) ∂μ`.

## Main statements

* `integral_add_mul_toReal_klDiv_eq_mixLoss_add`: the identity
  `∫ L dQ + λ KL(Q, μ) = μ.mixLoss L λ + λ KL(Q, μ.tilted (-L/λ))`.
* `mixLoss_le_integral_add_mul_toReal_klDiv`: the variational inequality
  `μ.mixLoss L λ ≤ ∫ L dQ + λ KL(Q, μ)` for `λ > 0`.
* `integral_add_mul_toReal_klDiv_eq_mixLoss_iff`: equality holds exactly at the Gibbs measure,
  and `integral_add_mul_toReal_klDiv_tilted` its case of the Gibbs measure.
* `isLeast_mixLoss`: the variational formula, the mix loss as the least value of
  `∫ L dQ + λ KL(Q, μ)` over probability measures `Q` with `KL(Q, μ) < ∞` under which `L` is
  integrable.
* `mixLoss_tilted`: the telescoping identity: the mix loss of `ℓ` under the Gibbs measure of `L` is
  `μ.mixLoss (L + ℓ) λ - μ.mixLoss L λ`.
* `mixLoss_map`: the mix loss under the image of a prior.
* `mixLoss_le_mixLoss_of_le`: the mix loss is nondecreasing in the temperature.
* `sum_le_mixLoss_of_le_mixLoss_tilted`: the total loss of an algorithm whose loss at each round is
  at most the mix loss under the current Gibbs measure is at most the mix loss of the cumulative
  losses at the last temperature, for nondecreasing temperatures.
* `le_mixLoss`, `mixLoss_le_integral`: the mix loss lies between a lower bound of the losses and
  their mean under the prior; `le_mixLoss_iff`, `lintegral_ofReal_exp_neg_div_le_iff` and
  `lintegral_ofReal_exp_neg_inv_mul_le_iff` characterize the lower bounds of the mix loss through
  the integral and the lower integral of `exp (-L / λ)`.
* `mixLoss_le_sub_mul_log_measureReal`: the mix loss exceeds an upper bound `c` of the losses on a
  set `A` by at most `lam * log (1 / μ.real A)`.
* `integrable_tilted_neg_div_of_le`, `integrable_tilted_neg_div_of_integrable`: losses bounded below
  are integrable under their Gibbs measure, and the Gibbs measures of a prior with a finite first
  moment have a finite first moment. With `LMLExplore.integrable_exp_neg_div_of_le`, losses bounded
  below meet the integrability hypotheses of the statements above.

## References

* [Ora] F. Orabona, *Online learning: a modern introduction using convex optimization*,
  arXiv:1912.13213v10, 2026.
-/

public section

open Real Set InformationTheory
open Finset (range sum_range_succ)
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Θ : Type*} [MeasurableSpace Θ] {μ Q : Measure Θ} {L ℓ : Θ → ℝ} {lam lam' c : ℝ}

/-! ### Definitions -/

/-- The **mix loss** `-lam * log ∫ exp (-L θ / lam) ∂μ` of the cumulative losses `L` of the
experts under the prior `μ`, at the temperature `lam`. -/
noncomputable def mixLoss (μ : Measure Θ) (L : Θ → ℝ) (lam : ℝ) : ℝ :=
  -lam * log (∫ θ, exp (-L θ / lam) ∂μ)

lemma mixLoss_def (μ : Measure Θ) (L : Θ → ℝ) (lam : ℝ) :
    μ.mixLoss L lam = -lam * log (∫ θ, exp (-L θ / lam) ∂μ) := (rfl)

/-- The mix loss of zero losses under a probability prior is zero. -/
@[simp]
lemma mixLoss_zero (μ : Measure Θ) [IsProbabilityMeasure μ] (lam : ℝ) : μ.mixLoss 0 lam = 0 := by
  simp [mixLoss_def]

/-- Points that lie in a measurable set `S` almost surely under the image of the prior by `g` lie
in `S` almost surely under the image of each tilted measure `μ.tilted f` by `g`. -/
lemma ae_mem_map_tilted {Γ : Type*} [MeasurableSpace Γ] {S : Set Γ} (hS : MeasurableSet S)
    {g : Θ → Γ} (hg : AEMeasurable g μ) (hgS : ∀ᵐ θ ∂μ, g θ ∈ S) (f : Θ → ℝ) :
    ∀ᵐ y ∂(μ.tilted f).map g, y ∈ S :=
  have hac := tilted_absolutelyContinuous μ f
  (ae_map_iff (hg.mono_ac hac) hS).2 (hac.ae_le hgS)

/-! ### The variational formula -/

/-- **The change of reference to the Gibbs measure.** For probability measures `μ` and `Q`, a
temperature `lam ≠ 0`, losses `L` integrable under `Q` with `exp (-L / lam)` integrable under `μ`,
and `KL(Q, μ) < ∞`:
`∫ L dQ + lam * KL(Q, μ) = μ.mixLoss L lam + lam * KL(Q, μ.tilted fun θ ↦ -L θ / lam)`. -/
theorem integral_add_mul_toReal_klDiv_eq_mixLoss_add [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] (hlam : lam ≠ 0) (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ)
    (hLQ : Integrable L Q) (hQ : klDiv Q μ ≠ ∞) :
    ∫ θ, L θ ∂Q + lam * (klDiv Q μ).toReal =
      μ.mixLoss L lam + lam * (klDiv Q (μ.tilted fun θ ↦ -L θ / lam)).toReal := by
  have h := TauCeti.toReal_klDiv_tilted_right (hLQ.neg.div_const lam) hexp hQ
  simp only [Pi.neg_apply, integral_div, integral_neg] at h
  rw [h, mixLoss_def]
  field_simp
  ring

/-- **The variational inequality of the mix loss** [Ora, (11.5)]: at a temperature `lam > 0`,
`μ.mixLoss L lam ≤ ∫ L dQ + lam * KL(Q, μ)` for every probability measure `Q` with
`KL(Q, μ) < ∞` under which `L` is integrable. -/
theorem mixLoss_le_integral_add_mul_toReal_klDiv [IsProbabilityMeasure μ] [IsProbabilityMeasure Q]
    (hlam : 0 < lam) (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ) (hLQ : Integrable L Q)
    (hQ : klDiv Q μ ≠ ∞) :
    μ.mixLoss L lam ≤ ∫ θ, L θ ∂Q + lam * (klDiv Q μ).toReal := by
  rw [integral_add_mul_toReal_klDiv_eq_mixLoss_add hlam.ne' hexp hLQ hQ]
  exact le_add_of_nonneg_right (mul_nonneg hlam.le ENNReal.toReal_nonneg)

/-- **Equality in the change of reference holds exactly at the Gibbs measure**: for `lam ≠ 0`,
`∫ L dQ + lam * KL(Q, μ)` equals the mix loss exactly when `Q` is the Gibbs measure. For
`lam > 0` this says that the Gibbs measure is the unique minimizer of the variational formula
[Ora, Problem 11.1]. -/
theorem integral_add_mul_toReal_klDiv_eq_mixLoss_iff [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] (hlam : lam ≠ 0) (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ)
    (hLQ : Integrable L Q) (hQ : klDiv Q μ ≠ ∞) :
    ∫ θ, L θ ∂Q + lam * (klDiv Q μ).toReal = μ.mixLoss L lam ↔
      Q = μ.tilted fun θ ↦ -L θ / lam := by
  have := isProbabilityMeasure_tilted hexp
  have hQG : klDiv Q (μ.tilted fun θ ↦ -L θ / lam) ≠ ∞ :=
    TauCeti.klDiv_tilted_right_ne_top (hLQ.neg.div_const lam) hexp hQ
  rw [integral_add_mul_toReal_klDiv_eq_mixLoss_add hlam hexp hLQ hQ, add_eq_left, mul_eq_zero,
    or_iff_right hlam, ENNReal.toReal_eq_zero_iff, or_iff_left hQG, klDiv_eq_zero_iff]

/-- **The Gibbs measure gives equality in the change of reference**: for `lam ≠ 0` and losses
integrable under the Gibbs measure,
`∫ L dG + lam * KL(G, μ) = μ.mixLoss L lam` with `G = μ.tilted fun θ ↦ -L θ / lam`. -/
theorem integral_add_mul_toReal_klDiv_tilted [IsProbabilityMeasure μ] (hlam : lam ≠ 0)
    (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ)
    (hLG : Integrable L (μ.tilted fun θ ↦ -L θ / lam)) :
    ∫ θ, L θ ∂(μ.tilted fun θ ↦ -L θ / lam) +
        lam * (klDiv (μ.tilted fun θ ↦ -L θ / lam) μ).toReal = μ.mixLoss L lam :=
  have := isProbabilityMeasure_tilted hexp
  (integral_add_mul_toReal_klDiv_eq_mixLoss_iff hlam hexp hLG 
    (TauCeti.klDiv_tilted_left_ne_top (hLG.neg.div_const lam))).2 rfl

/-- **The variational formula of the mix loss** [Ora, (11.5), Problem 11.1]: at a temperature
`lam > 0`, the mix loss is the least value of `∫ L dQ + lam * KL(Q, μ)` over the probability
measures `Q` with `KL(Q, μ) < ∞` under which `L` is integrable, attained at the Gibbs measure. -/
theorem isLeast_mixLoss [IsProbabilityMeasure μ] (hlam : 0 < lam)
    (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ)
    (hLG : Integrable L (μ.tilted fun θ ↦ -L θ / lam)) :
    IsLeast {r | ∃ Q : Measure Θ, IsProbabilityMeasure Q ∧ klDiv Q μ ≠ ∞ ∧ Integrable L Q ∧
      r = ∫ θ, L θ ∂Q + lam * (klDiv Q μ).toReal} (μ.mixLoss L lam) := by
  refine ⟨⟨μ.tilted fun θ ↦ -L θ / lam, isProbabilityMeasure_tilted hexp,
    TauCeti.klDiv_tilted_left_ne_top (hLG.neg.div_const lam), hLG,
    (integral_add_mul_toReal_klDiv_tilted hlam.ne' hexp hLG).symm⟩, ?_⟩
  rintro _ ⟨Q, hQ, hKL, hLQ, rfl⟩
  exact mixLoss_le_integral_add_mul_toReal_klDiv hlam hexp hLQ hKL

/-- The mix loss is at most the mean `∫ L dμ` of the losses under the prior. -/
lemma mixLoss_le_integral [IsProbabilityMeasure μ] (hlam : 0 < lam)
    (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ) (hL : Integrable L μ) :
    μ.mixLoss L lam ≤ ∫ θ, L θ ∂μ := by
  -- the case `Q = μ` of the variational inequality
  simpa [klDiv_self] using
    mixLoss_le_integral_add_mul_toReal_klDiv hlam hexp hL (by simp)

/-- The weight `exp (-L θ / lam)` of an expert decreases with its loss, at a temperature
`lam ≥ 0`. -/
private lemma exp_neg_div_le_exp_neg_div {a b : ℝ} (hlam : 0 ≤ lam) (h : a ≤ b) :
    exp (-b / lam) ≤ exp (-a / lam) :=
  exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg h) hlam)

/-- At a temperature `lam > 0`, the mix loss is at least `c` exactly when
`∫ exp (-L / lam) dμ ≤ exp (-c / lam)`. -/
lemma le_mixLoss_iff [NeZero μ] (hlam : 0 < lam)
    (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ) :
    c ≤ μ.mixLoss L lam ↔ ∫ θ, exp (-L θ / lam) ∂μ ≤ exp (-c / lam) := by
  rw [mixLoss_def, ← log_le_iff_le_exp (integral_exp_pos hexp), le_div_iff₀ hlam]
  constructor <;> intro h <;> linarith

/-- **The mix loss through the lower integral**: at a temperature `lam > 0`, the inequality
`∫⁻ exp (-L / lam) dμ ≤ exp (-c / lam)` says that `exp (-L / lam)` is integrable and that the mix
loss is at least `c`. -/
lemma lintegral_ofReal_exp_neg_div_le_iff [NeZero μ] (hlam : 0 < lam) (hL : AEMeasurable L μ) :
    ∫⁻ θ, ENNReal.ofReal (exp (-L θ / lam)) ∂μ ≤ ENNReal.ofReal (exp (-c / lam)) ↔
      Integrable (fun θ ↦ exp (-L θ / lam)) μ ∧ c ≤ μ.mixLoss L lam := by
  have h0 : 0 ≤ᵐ[μ] fun θ ↦ exp (-L θ / lam) := ae_of_all _ fun θ ↦ (exp_pos _).le
  have hm : AEStronglyMeasurable (fun θ ↦ exp (-L θ / lam)) μ :=
    (hL.neg.div_const lam).exp.aestronglyMeasurable
  have hiff (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ) :
      ∫⁻ θ, ENNReal.ofReal (exp (-L θ / lam)) ∂μ ≤ ENNReal.ofReal (exp (-c / lam)) ↔
        c ≤ μ.mixLoss L lam := by
    rw [le_mixLoss_iff hlam hexp, ← ofReal_integral_eq_lintegral_ofReal hexp h0,
      ENNReal.ofReal_le_ofReal_iff (exp_pos _).le]
  refine ⟨fun h ↦ ?_, fun h ↦ (hiff h.1).2 h.2⟩
  have hexp := (lintegral_ofReal_ne_top_iff_integrable hm h0).1 (ne_top_of_le_ne_top (by simp) h)
  exact ⟨hexp, (hiff hexp).1 h⟩

/-- **The mix loss through the lower integral, at the rate `lam⁻¹`**: at a temperature `lam > 0`,
the inequality `∫⁻ exp (-(lam⁻¹ * L)) dμ ≤ exp (-(lam⁻¹ * c))` says that `exp (-L / lam)` is
integrable and that the mix loss is at least `c`. -/
lemma lintegral_ofReal_exp_neg_inv_mul_le_iff [NeZero μ] (hlam : 0 < lam) (hL : AEMeasurable L μ) :
    ∫⁻ θ, ENNReal.ofReal (exp (-(lam⁻¹ * L θ))) ∂μ ≤ ENNReal.ofReal (exp (-(lam⁻¹ * c))) ↔
      Integrable (fun θ ↦ exp (-L θ / lam)) μ ∧ c ≤ μ.mixLoss L lam := by
  have hdiv (x : ℝ) : -(lam⁻¹ * x) = -x / lam := by ring
  simp only [hdiv]
  exact lintegral_ofReal_exp_neg_div_le_iff hlam hL

/-- The mix loss is at least every almost sure lower bound of the losses. -/
lemma le_mixLoss [IsProbabilityMeasure μ] (hlam : 0 < lam)
    (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ) (hc : ∀ᵐ θ ∂μ, c ≤ L θ) :
    c ≤ μ.mixLoss L lam := by
  refine (le_mixLoss_iff hlam hexp).2 ?_
  calc ∫ θ, exp (-L θ / lam) ∂μ ≤ ∫ _, exp (-c / lam) ∂μ := by
        refine integral_mono_ae hexp (integrable_const _) ?_
        filter_upwards [hc] with θ hθ
        exact exp_neg_div_le_exp_neg_div hlam.le hθ
  _ = exp (-c / lam) := by simp

/-- **The mix loss exceeds the loss on a set of positive prior mass by at most
`lam * log (1 / μ.real A)`**: for a temperature `lam > 0` and a measurable set `A` with
`μ A ≠ 0` on which the losses are at most `c`, `μ.mixLoss L lam ≤ c - lam * log (μ.real A)`. For
an atom `A = {θ}` of the prior, the mix
loss exceeds the loss of the expert `θ` by at most `lam * log (1 / μ.real {θ})`. -/
lemma mixLoss_le_sub_mul_log_measureReal [IsFiniteMeasure μ] (hlam : 0 < lam)
    (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ) {A : Set Θ} (hA : MeasurableSet A)
    (hμA : μ A ≠ 0) (hLA : ∀ θ ∈ A, L θ ≤ c) :
    μ.mixLoss L lam ≤ c - lam * log (μ.real A) := by
  have hA0 : 0 < μ.real A := ENNReal.toReal_pos hμA (measure_ne_top μ A)
  have hle : exp (-c / lam) * μ.real A ≤ ∫ θ, exp (-L θ / lam) ∂μ :=
    (setIntegral_ge_of_const_le_real hA (measure_ne_top μ A)
      (fun θ hθ ↦ exp_neg_div_le_exp_neg_div hlam.le (hLA θ hθ))
      hexp.integrableOn).trans
      (setIntegral_le_integral hexp (ae_of_all _ fun θ ↦ (exp_pos _).le))
  have hlog := log_le_log (mul_pos (exp_pos _) hA0) hle
  rw [log_mul (exp_pos _).ne' hA0.ne', log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hlam.le
  rw [mul_add, mul_div_cancel₀ _ hlam.ne'] at hmul
  rw [mixLoss_def]
  linarith

/-! ### The telescoping identity -/

/-- **The mix losses telescope**: the mix loss of the next losses `ℓ` under the Gibbs measure of
the cumulative losses `L` is the increment `μ.mixLoss (L + ℓ) lam - μ.mixLoss L lam`. -/
theorem mixLoss_tilted [NeZero μ] (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ)
    (hexp' : Integrable (fun θ ↦ exp (-(L + ℓ) θ / lam)) μ) :
    (μ.tilted fun θ ↦ -L θ / lam).mixLoss ℓ lam = μ.mixLoss (L + ℓ) lam - μ.mixLoss L lam := by
  have hsum : (fun θ ↦ -L θ / lam) + (fun θ ↦ -ℓ θ / lam) = fun θ ↦ -(L + ℓ) θ / lam := by
    ext θ
    simp only [Pi.add_apply]
    ring
  rw [mixLoss_def, integral_exp_tilted, hsum,
    log_div (integral_exp_pos hexp').ne' (integral_exp_pos hexp).ne', mixLoss_def, mixLoss_def]
  ring

/-- The weights of the cumulative losses `L + ℓ` are integrable under the prior exactly when the
weights of the next losses `ℓ` are integrable under the Gibbs measure of `L`. -/
lemma integrable_exp_neg_add_div_iff (hexp : Integrable (fun θ ↦ exp (-L θ / lam)) μ) :
    Integrable (fun θ ↦ exp (-(L + ℓ) θ / lam)) μ ↔
      Integrable (fun θ ↦ exp (-ℓ θ / lam)) (μ.tilted fun θ ↦ -L θ / lam) := by
  rw [integrable_tilted_iff hexp]
  simp only [smul_eq_mul, ← exp_add, Pi.add_apply, neg_add, add_div]

/-- The mix loss under the image of a prior by a map `T` is the mix loss of the losses
`L (T θ)`. -/
lemma mixLoss_map {Γ : Type*} [MeasurableSpace Γ] {T : Θ → Γ} {L : Γ → ℝ}
    (hT : AEMeasurable T μ) (hL : AEMeasurable L (μ.map T)) (lam : ℝ) :
    (μ.map T).mixLoss L lam = μ.mixLoss (fun θ ↦ L (T θ)) lam := by
  have hm : AEMeasurable (fun γ ↦ exp (-L γ / lam)) (μ.map T) := (hL.neg.div_const lam).exp
  rw [mixLoss_def, mixLoss_def, integral_map hT hm.aestronglyMeasurable]

/-! ### Monotonicity in the temperature -/

/-- **The mix loss is nondecreasing in the temperature**: for `0 < lam' ≤ lam`,
`μ.mixLoss L lam' ≤ μ.mixLoss L lam`. -/
theorem mixLoss_le_mixLoss_of_le [IsProbabilityMeasure μ] (hlam' : 0 < lam') (hle : lam' ≤ lam)
    (hexp : Integrable (fun θ ↦ exp (-L θ / lam')) μ) :
    μ.mixLoss L lam' ≤ μ.mixLoss L lam := by
  have hlam : 0 < lam := hlam'.trans_le hle
  have hL : AEMeasurable L μ := by
    have h := (aemeasurable_of_aemeasurable_exp hexp.aemeasurable).mul_const (-lam')
    refine h.congr (ae_of_all _ fun θ ↦ ?_)
    field_simp
  have h := lintegral_ofReal_exp_neg_mul_le_of_le (c := μ.mixLoss L lam') (inv_pos.2 hlam).le
    (inv_anti₀ hlam' hle) ((lintegral_ofReal_exp_neg_inv_mul_le_iff hlam' hL).2 ⟨hexp, le_rfl⟩)
  exact ((lintegral_ofReal_exp_neg_inv_mul_le_iff hlam hL).1 h).2

/-! ### Cumulative losses and changing temperatures -/

section Telescoping

variable {ℓ : ℕ → Θ → ℝ} {lam : ℕ → ℝ} {a : ℕ → ℝ} {n : ℕ}

/-- For nondecreasing temperatures `lam t > 0`, if the weights `exp (-ℓ t / lam t)` of the losses of
each round `t < n` are integrable under the Gibbs measure of the cumulative losses of the rounds
`s < t` at the temperature `lam t`, then the weights of the cumulative losses of the `n` rounds are
integrable under the prior at every temperature `r ≥ lam (n - 1)`. -/
lemma integrable_exp_neg_sum_range_div_of_tilted [IsFiniteMeasure μ] (hlam : ∀ t, 0 < lam t)
    (hmono : Monotone lam)
    (hint : ∀ t < n, Integrable (fun θ ↦ exp (-ℓ t θ / lam t))
      (μ.tilted fun θ ↦ -(∑ s ∈ range t, ℓ s) θ / lam t)) {r : ℝ} (hr : lam (n - 1) ≤ r) :
    Integrable (fun θ ↦ exp (-(∑ s ∈ range n, ℓ s) θ / r)) μ := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine LMLExplore.integrable_exp_neg_div_mono (hlam n) hr ?_
    exact (integrable_exp_neg_add_div_iff
      (ih (fun t ht ↦ hint t (ht.trans n.lt_succ_self)) (hmono (Nat.sub_le n 1)))).2
      (hint n n.lt_succ_self)

/-- **The mix losses telescope over nondecreasing temperatures.** Let the temperatures `lam t > 0`
be nondecreasing, let the weights `exp (-ℓ t / lam t)` be integrable under the Gibbs measure of the
cumulative losses of the rounds `s < t` at the temperature `lam t`, and let `a t` be at most the
mix loss of `ℓ t` under that Gibbs measure, for every `t < n`. Then `∑ t < n, a t` is at most the
mix loss of the cumulative losses of the `n` rounds under the prior, at the last temperature:
`∑ t < n, a t ≤ μ.mixLoss (∑ t < n, ℓ t) (lam (n - 1))`. Here `a t` is the loss of an online
algorithm. -/
theorem sum_le_mixLoss_of_le_mixLoss_tilted [IsProbabilityMeasure μ] (hlam : ∀ t, 0 < lam t)
    (hmono : Monotone lam)
    (hint : ∀ t < n, Integrable (fun θ ↦ exp (-ℓ t θ / lam t))
      (μ.tilted fun θ ↦ -(∑ s ∈ range t, ℓ s) θ / lam t))
    (ha : ∀ t < n, a t ≤ (μ.tilted fun θ ↦ -(∑ s ∈ range t, ℓ s) θ / lam t).mixLoss (ℓ t) (lam t)) :
    ∑ t ∈ range n, a t ≤ μ.mixLoss (∑ t ∈ range n, ℓ t) (lam (n - 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hint' (t : ℕ) (ht : t < n) := hint t (ht.trans n.lt_succ_self)
    have hexp {r : ℝ} (hr : lam (n - 1) ≤ r) :=
      integrable_exp_neg_sum_range_div_of_tilted hlam hmono hint' hr
    have hexpn := hexp (hmono (Nat.sub_le n 1))
    -- the loss of round `n` is at most the increment of the mix loss at the temperature `lam n`
    have hstep := ha n n.lt_succ_self
    rw [mixLoss_tilted hexpn ((integrable_exp_neg_add_div_iff hexpn).2 (hint n n.lt_succ_self))]
      at hstep
    -- the mix loss of the past losses grows from the temperature `lam (n - 1)` to `lam n`
    have hmix := mixLoss_le_mixLoss_of_le (hlam (n - 1)) (hmono (Nat.sub_le n 1)) (hexp le_rfl)
    rw [sum_range_succ, sum_range_succ, Nat.add_sub_cancel]
    linarith [ih hint' fun t ht ↦ ha t (ht.trans n.lt_succ_self)]

end Telescoping

/-! ### Losses bounded below -/

/-- For losses bounded below and a temperature `lam > 0`, the losses are integrable under the
Gibbs measure of a finite prior. -/
lemma integrable_tilted_neg_div_of_le [IsFiniteMeasure μ] (hL : AEMeasurable L μ) (hlam : 0 < lam)
    (hc : ∀ᵐ θ ∂μ, c ≤ L θ) :
    Integrable L (μ.tilted fun θ ↦ -L θ / lam) := by
  rw [integrable_tilted_iff (LMLExplore.integrable_exp_neg_div_of_le hL hlam hc)]
  -- `lam⁻¹` lies in the interior of the multipliers `t` with `exp (t * -L)` integrable,
  -- which contains `(0, ∞)`, so `-L * exp (-L / lam)` is integrable
  have hsub : Ioi 0 ⊆ ProbabilityTheory.integrableExpSet (fun θ ↦ -L θ) μ := fun t ht ↦
    ProbabilityTheory.integrable_exp_mul_of_le t (-c) (le_of_lt ht) hL.neg
      (hc.mono fun _ h ↦ neg_le_neg h)
  have h := (ProbabilityTheory.integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (mem_interior.2 ⟨Ioi 0, hsub, isOpen_Ioi, inv_pos.2 hlam⟩) 1).neg
  simpa only [pow_one, Pi.neg_def, neg_mul, neg_neg, smul_eq_mul, ← div_eq_inv_mul,
    mul_comm] using h

/-- For losses bounded below and a temperature `lam > 0`, every function integrable under a finite
prior is integrable under its Gibbs measure, whose density against the prior is then bounded. In
particular a prior with a finite first moment gives Gibbs measures with a finite first moment. -/
lemma integrable_tilted_neg_div_of_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsFiniteMeasure μ] {g : Θ → F} (hg : Integrable g μ) (hL : AEMeasurable L μ)
    (hlam : 0 < lam) (hc : ∀ᵐ θ ∂μ, c ≤ L θ) :
    Integrable g (μ.tilted fun θ ↦ -L θ / lam) := by
  rw [integrable_tilted_iff (LMLExplore.integrable_exp_neg_div_of_le hL hlam hc)]
  -- the density `exp (-L / lam)` is at most `exp (-c / lam)`
  refine hg.bdd_smul (exp (-c / lam)) (hL.neg.div_const lam).exp.aestronglyMeasurable ?_
  filter_upwards [hc] with θ hθ
  rw [norm_of_nonneg (exp_pos _).le]
  exact exp_neg_div_le_exp_neg_div hlam.le hθ

end MeasureTheory.Measure
