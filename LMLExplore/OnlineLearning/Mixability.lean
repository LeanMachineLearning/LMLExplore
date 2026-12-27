/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.Analysis.Convex.ExpConcave
public import LMLExplore.OnlineLearning.GibbsMixture
import LMLExplore.MeasureTheory.Integral.MeanInequalities
import LMLExplore.Probability.Moments.IntegrableExpMul

/-!
# Mixable losses

A loss `loss γ ω` of predictions `γ : Γ` and outcomes `ω : Ω` is **`η`-mixable** on a set `S` of
predictions [Vov90] [Ora, Definition 11.7] if for every probability measure `P` concentrated on `S`
there is a single prediction `γ₀ ∈ S` whose loss is at most the mix loss of `P` at the learning
rate `η`, for every outcome: `loss γ₀ ω ≤ -η⁻¹ log ∫ exp (-η loss γ ω) dP(γ)` for all `ω`. A
*substitution function* chooses `γ₀` from `P`. The prediction `γ₀` does not depend on the outcome,
so an algorithm that predicts before it sees the outcome can play it: this is what the Aggregating
Algorithm does with the posterior distribution of the predictions of the experts
(`LMLExplore.OnlineLearning.AggregatingAlgorithm`).

Mixability is weaker than exp-concavity: a loss that is `η`-exp-concave and continuous in the
prediction on a bounded closed convex set is `η`-mixable there, with the mean of `P` as
substitution [Ora, Section 11.3]. The absolute loss is convex, but it is not mixable for outcomes
in `{-1, 1}` [Ora, Proposition 11.10].

## Main definitions

* `LMLExplore.OnlineLearning.IsSubstitutionOn S η loss s`: `s` is a substitution function for the
  loss at the learning rate `η` on the set `S` of predictions.
* `LMLExplore.OnlineLearning.MixableOn S η loss`: the loss is `η`-mixable on the set `S`.

## Main statements

* `mixableOn_iff_exists_isSubstitutionOn`: a loss is mixable exactly when it has a substitution
  function.
* `mixableOn_iff_exists_le_mixLoss`: for a learning rate `η > 0` and a loss measurable and bounded
  below in the prediction, mixability is the inequality `loss γ₀ ω ≤ P.mixLoss (loss · ω) η⁻¹`.
* `IsSubstitutionOn.le_mixLoss`, `IsSubstitutionOn.integrable_exp_neg_div`: the inequality at the
  temperatures `lam ≥ η⁻¹`.
* `IsSubstitutionOn.mono`, `MixableOn.mono`: [Ora, Proposition 11.8] mixability for smaller rates.
* `isSubstitutionOn_integral_of_expConcaveOn`, `mixableOn_of_expConcaveOn`: exp-concave losses.
* `not_mixableOn_dist`, `not_mixableOn_abs_sub`: [Ora, Proposition 11.10] distances, in particular
  the absolute loss, are not mixable at any rate `η > 0`.

## Implementation notes

The definitions state the inequality through the lower integral, as
`∫⁻ exp (-η loss γ ω) dP(γ) ≤ exp (-η loss γ₀ ω)`. With the logarithm of the Bochner integral, a
weight `exp (-η loss)` that is not integrable under `P` would count as the mix loss `0`; with the
lower integral, mixability includes the integrability of the weights under every probability
measure for which the loss is a.e.-measurable (`IsSubstitutionOn.integrable_exp_neg_div`), and it
is stable under smaller rates with no measurability assumption. The two forms agree for measurable
losses that are bounded below in the prediction (`mixableOn_iff_exists_le_mixLoss`).

Predictions are restricted by a set `S` rather than a subtype, as for exp-concave functions, so
that the mean of `P` is taken in the ambient space.

## References

* [Ora] F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213v10, 2026.
* [Vov90] V. Vovk, *Aggregating strategies*, COLT 1990.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace LMLExplore.OnlineLearning

variable {Γ Ω : Type*} [MeasurableSpace Γ] {S : Set Γ} {η η' lam : ℝ} {loss : Γ → Ω → ℝ}
  {s : Measure Γ → Γ} {P : Measure Γ}

/-! ### Definitions -/

/-- `s` is a **substitution function** for the loss `loss` at the learning rate `η` on the set `S`
of predictions [Ora, Definition 11.7]: for every probability measure `P` concentrated on `S`, the
prediction `s P` lies in `S` and its loss is, for every outcome `ω`, at most the mix loss of `P`,
in the form `∫⁻ exp (-(η * loss γ ω)) dP(γ) ≤ exp (-(η * loss (s P) ω))`. -/
def IsSubstitutionOn (S : Set Γ) (η : ℝ) (loss : Γ → Ω → ℝ) (s : Measure Γ → Γ) : Prop :=
  ∀ P : Measure Γ, IsProbabilityMeasure P → (∀ᵐ γ ∂P, γ ∈ S) →
    s P ∈ S ∧ ∀ ω, ∫⁻ γ, ENNReal.ofReal (exp (-(η * loss γ ω))) ∂P ≤
      ENNReal.ofReal (exp (-(η * loss (s P) ω)))

/-- The loss `loss` of predictions and outcomes is **`η`-mixable** on the set `S` of predictions
[Vov90] [Ora, Definition 11.7]: for every probability measure `P` concentrated on `S`, some
prediction `γ₀ ∈ S` has, for every outcome `ω`, a loss at most the mix loss of `P`, in the form
`∫⁻ exp (-(η * loss γ ω)) dP(γ) ≤ exp (-(η * loss γ₀ ω))`. -/
def MixableOn (S : Set Γ) (η : ℝ) (loss : Γ → Ω → ℝ) : Prop :=
  ∀ P : Measure Γ, IsProbabilityMeasure P → (∀ᵐ γ ∂P, γ ∈ S) →
    ∃ γ₀ ∈ S, ∀ ω, ∫⁻ γ, ENNReal.ofReal (exp (-(η * loss γ ω))) ∂P ≤
      ENNReal.ofReal (exp (-(η * loss γ₀ ω)))

/-- The definition of substitution functions. -/
lemma isSubstitutionOn_iff : IsSubstitutionOn S η loss s ↔
    ∀ P : Measure Γ, IsProbabilityMeasure P → (∀ᵐ γ ∂P, γ ∈ S) →
      s P ∈ S ∧ ∀ ω, ∫⁻ γ, ENNReal.ofReal (exp (-(η * loss γ ω))) ∂P ≤
        ENNReal.ofReal (exp (-(η * loss (s P) ω))) := Iff.rfl

/-- The definition of mixability. -/
lemma mixableOn_iff : MixableOn S η loss ↔
    ∀ P : Measure Γ, IsProbabilityMeasure P → (∀ᵐ γ ∂P, γ ∈ S) →
      ∃ γ₀ ∈ S, ∀ ω, ∫⁻ γ, ENNReal.ofReal (exp (-(η * loss γ ω))) ∂P ≤
        ENNReal.ofReal (exp (-(η * loss γ₀ ω))) := Iff.rfl

/-- The values of a substitution function at probability measures concentrated on `S` lie in
`S`. -/
lemma IsSubstitutionOn.apply_mem (hs : IsSubstitutionOn S η loss s) [IsProbabilityMeasure P]
    (hP : ∀ᵐ γ ∂P, γ ∈ S) : s P ∈ S :=
  (isSubstitutionOn_iff.1 hs P inferInstance hP).1

/-- The loss of the value of a substitution function is at most the mix loss, in the form of a
lower integral. -/
lemma IsSubstitutionOn.lintegral_ofReal_exp_neg_mul_le (hs : IsSubstitutionOn S η loss s)
    [IsProbabilityMeasure P] (hP : ∀ᵐ γ ∂P, γ ∈ S) (ω : Ω) :
    ∫⁻ γ, ENNReal.ofReal (exp (-(η * loss γ ω))) ∂P ≤
      ENNReal.ofReal (exp (-(η * loss (s P) ω))) :=
  (isSubstitutionOn_iff.1 hs P inferInstance hP).2 ω

/-- A loss with a substitution function is mixable. -/
lemma IsSubstitutionOn.mixableOn (hs : IsSubstitutionOn S η loss s) : MixableOn S η loss :=
  mixableOn_iff.2 fun P hP hPS ↦ ⟨s P, isSubstitutionOn_iff.1 hs P hP hPS⟩

/-- **A loss is mixable exactly when it has a substitution function.** -/
theorem mixableOn_iff_exists_isSubstitutionOn [Nonempty Γ] :
    MixableOn S η loss ↔ ∃ s, IsSubstitutionOn S η loss s := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ hs.mixableOn⟩
  choose s hs using mixableOn_iff.1 h
  refine ⟨fun P ↦ if hP : IsProbabilityMeasure P ∧ ∀ᵐ γ ∂P, γ ∈ S then s P hP.1 hP.2
    else Classical.arbitrary Γ, isSubstitutionOn_iff.2 fun P hP hPS ↦ ?_⟩
  simpa [hP, hPS] using hs P hP hPS

/-! ### Smaller rates and larger temperatures -/

/-- **Substitution functions for smaller rates** [Ora, Proposition 11.8]: a substitution function
at the rate `η` is one at every rate `0 ≤ η' ≤ η`. -/
theorem IsSubstitutionOn.mono (hs : IsSubstitutionOn S η loss s) (hη' : 0 ≤ η') (hle : η' ≤ η) :
    IsSubstitutionOn S η' loss s :=
  isSubstitutionOn_iff.2 fun _ _ hPS ↦ ⟨hs.apply_mem hPS, fun ω ↦
    lintegral_ofReal_exp_neg_mul_le_of_le hη' hle
      (hs.lintegral_ofReal_exp_neg_mul_le hPS ω)⟩

/-- **Mixability for smaller rates** [Ora, Proposition 11.8]: an `η`-mixable loss is `η'`-mixable
for every `0 ≤ η' ≤ η`. -/
theorem MixableOn.mono (h : MixableOn S η loss) (hη' : 0 ≤ η') (hle : η' ≤ η) :
    MixableOn S η' loss := by
  refine mixableOn_iff.2 fun P hP hPS ↦ ?_
  obtain ⟨γ₀, hγ₀, hω⟩ := mixableOn_iff.1 h P hP hPS
  exact ⟨γ₀, hγ₀, fun ω ↦ lintegral_ofReal_exp_neg_mul_le_of_le hη' hle (hω ω)⟩

/-- For a loss with a substitution function `s` at the rate `η`, at every temperature `lam > 0` with
`lam⁻¹ ≤ η`: the weight `exp (-loss γ ω / lam)` is integrable, and the loss of `s P` is at most the
mix loss of `P`. -/
private lemma IsSubstitutionOn.integrable_and_le_mixLoss (hs : IsSubstitutionOn S η loss s)
    [IsProbabilityMeasure P] (hP : ∀ᵐ γ ∂P, γ ∈ S) (hlam : 0 < lam) (hη : lam⁻¹ ≤ η) {ω : Ω}
    (hm : AEMeasurable (fun γ ↦ loss γ ω) P) :
    Integrable (fun γ ↦ exp (-loss γ ω / lam)) P ∧
      loss (s P) ω ≤ P.mixLoss (fun γ ↦ loss γ ω) lam := by
  exact (Measure.lintegral_ofReal_exp_neg_inv_mul_le_iff hlam hm).1
    ((hs.mono (inv_pos.2 hlam).le hη).lintegral_ofReal_exp_neg_mul_le hP ω)

/-- For a loss with a substitution function at the rate `η`, the weight `exp (-loss γ ω / lam)` at
a temperature `lam > 0` with `lam⁻¹ ≤ η` is integrable under every probability measure concentrated
on `S` under which the loss is a.e.-measurable. -/
lemma IsSubstitutionOn.integrable_exp_neg_div (hs : IsSubstitutionOn S η loss s)
    [IsProbabilityMeasure P] (hP : ∀ᵐ γ ∂P, γ ∈ S) (hlam : 0 < lam) (hη : lam⁻¹ ≤ η) {ω : Ω}
    (hm : AEMeasurable (fun γ ↦ loss γ ω) P) :
    Integrable (fun γ ↦ exp (-loss γ ω / lam)) P :=
  (hs.integrable_and_le_mixLoss hP hlam hη hm).1

/-- The loss of the value of a substitution function at the rate `η` is at most the mix loss, at
every temperature `lam > 0` with `lam⁻¹ ≤ η`: for a probability measure `P` concentrated on `S`
under which the loss is a.e.-measurable, `loss (s P) ω ≤ -lam * log ∫ exp (-loss γ ω / lam) dP`. -/
lemma IsSubstitutionOn.le_mixLoss (hs : IsSubstitutionOn S η loss s)
    [IsProbabilityMeasure P] (hP : ∀ᵐ γ ∂P, γ ∈ S) (hlam : 0 < lam) (hη : lam⁻¹ ≤ η) {ω : Ω}
    (hm : AEMeasurable (fun γ ↦ loss γ ω) P) :
    loss (s P) ω ≤ P.mixLoss (fun γ ↦ loss γ ω) lam :=
  (hs.integrable_and_le_mixLoss hP hlam hη hm).2

/-- **Mixability through the mix loss** [Ora, Definition 11.7]: for `η > 0` and a loss that is
measurable and bounded below on `S` in the prediction, for each outcome, the loss is `η`-mixable on
`S` exactly when for every probability measure `P` concentrated on `S` some prediction `γ₀ ∈ S`
satisfies `loss γ₀ ω ≤ -η⁻¹ * log ∫ exp (-η * loss γ ω) dP(γ)` for every outcome `ω`. -/
theorem mixableOn_iff_exists_le_mixLoss (hη : 0 < η) (hm : ∀ ω, Measurable fun γ ↦ loss γ ω)
    (hb : ∀ ω, ∃ c, ∀ γ ∈ S, c ≤ loss γ ω) :
    MixableOn S η loss ↔ ∀ P : Measure Γ, IsProbabilityMeasure P → (∀ᵐ γ ∂P, γ ∈ S) →
      ∃ γ₀ ∈ S, ∀ ω, loss γ₀ ω ≤ P.mixLoss (fun γ ↦ loss γ ω) η⁻¹ := by
  simp only [mixableOn_iff]
  refine forall₃_congr fun P hP hPS ↦ exists_congr fun γ₀ ↦ and_congr_right fun _ ↦
    forall_congr' fun ω ↦ ?_
  obtain ⟨c, hc⟩ := hb ω
  have h := Measure.lintegral_ofReal_exp_neg_inv_mul_le_iff (μ := P) (c := loss γ₀ ω)
    (inv_pos.2 hη) (hm ω).aemeasurable
  rw [inv_inv] at h
  rw [h]
  exact and_iff_right (integrable_exp_neg_div_of_le (hm ω).aemeasurable (inv_pos.2 hη)
    (hPS.mono hc))

/-! ### Exp-concave losses -/

section ExpConcave

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {V : Set E} {loss : E → Ω → ℝ}

/-- **Exp-concave losses are mixable, with the mean as substitution** [Ora, Section 11.3]: for a
bounded closed convex set `V` of a separable Banach space, if for every outcome `ω` the loss
`loss · ω` is `η`-exp-concave and continuous on `V`, then `P ↦ ∫ x dP` is a substitution function
at the rate `η` on `V`. -/
theorem isSubstitutionOn_integral_of_expConcaveOn (hVc : Convex ℝ V) (hV : IsClosed V)
    (hVb : Bornology.IsBounded V) (hloss : ∀ ω, ExpConcaveOn V η fun x ↦ loss x ω)
    (hc : ∀ ω, ContinuousOn (fun x ↦ loss x ω) V) :
    IsSubstitutionOn V η loss fun P ↦ ∫ x, x ∂P := by
  refine isSubstitutionOn_iff.2 fun P _ hPV ↦ ?_
  obtain ⟨C, hC⟩ := hVb.exists_norm_le
  have hP : Integrable (fun x ↦ x) P :=
    Integrable.of_bound aestronglyMeasurable_id C (hPV.mono hC)
  refine ⟨hVc.integral_mem hV hPV hP, fun ω ↦ ?_⟩
  refine (hloss ω).lintegral_ofReal_exp_neg_mul_le (hc ω) hV hPV hP ?_
  rw [← Measure.restrict_eq_self_of_ae_mem hPV]
  exact (hc ω).aemeasurable hV.measurableSet

/-- **Exp-concave losses are mixable** [Ora, Section 11.3]: for a bounded closed convex set `V` of
a separable Banach space, if for every outcome `ω` the loss `loss · ω` is `η`-exp-concave and
continuous on `V`, then the loss is `η`-mixable on `V`. -/
theorem mixableOn_of_expConcaveOn (hVc : Convex ℝ V) (hV : IsClosed V)
    (hVb : Bornology.IsBounded V) (hloss : ∀ ω, ExpConcaveOn V η fun x ↦ loss x ω)
    (hc : ∀ ω, ContinuousOn (fun x ↦ loss x ω) V) : MixableOn V η loss :=
  (isSubstitutionOn_integral_of_expConcaveOn hVc hV hVb hloss hc).mixableOn

end ExpConcave

/-! ### The absolute loss -/

/-- **Distances are not mixable**, a generalization of [Ora, Proposition 11.10]: for predictions
`a` and `b` of a set `S` at a positive distance, the loss `dist γ y` with the two outcomes
`y ∈ {a, b}` is not `η`-mixable on `S` for any `η > 0`. -/
theorem not_mixableOn_dist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {S : Set X} {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (hab : 0 < dist a b) (hη : 0 < η) :
    ¬ MixableOn S η fun (γ : X) (y : ({a, b} : Set X)) ↦ dist γ y := by
  intro h
  -- the uniform distribution on `{a, b}`
  set P : Measure X := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b) with hP
  have hPprob : IsProbabilityMeasure P := ⟨by simp [hP, ENNReal.inv_two_add_inv_two]⟩
  have hPS : ∀ᵐ γ ∂P, γ ∈ S := Measure.ae_smul_measure (by simp [ae_dirac_eq, ha, hb]) _
  obtain ⟨γ₀, -, hω⟩ := mixableOn_iff.1 h P hPprob hPS
  -- the mixability inequality for each outcome, in the reals
  have hreal (y : ({a, b} : Set X)) :
      (exp (-(η * dist a y)) + exp (-(η * dist b y))) / 2 ≤ exp (-(η * dist γ₀ y)) := by
    have hy := hω y
    simp only [hP, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac] at hy
    have hy' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (exp_pos _).le] at hy'
    linarith
  set z := exp (-(η * dist a b)) with hz
  have hz1 : z < 1 := exp_lt_one_iff.2 (by simp [mul_pos hη hab])
  have h1 : (1 + z) / 2 ≤ exp (-(η * dist γ₀ a)) := by
    simpa [dist_comm b a] using hreal ⟨a, by simp⟩
  have h2 : (1 + z) / 2 ≤ exp (-(η * dist γ₀ b)) := by
    simpa [add_comm] using hreal ⟨b, by simp⟩
  -- their product contradicts the triangle inequality through `γ₀`
  have h3 : exp (-(η * dist γ₀ a)) * exp (-(η * dist γ₀ b)) ≤ z := by
    rw [← exp_add, hz, exp_le_exp]
    nlinarith [dist_triangle_left a b γ₀]
  have hz0 : 0 < z := exp_pos _
  have h4 := mul_le_mul h1 h2 (by positivity) (exp_pos _).le
  nlinarith [mul_pos (sub_pos.2 hz1) (sub_pos.2 hz1)]

/-- **The absolute loss is not mixable** [Ora, Proposition 11.10]: on every set of real predictions
containing `-1` and `1`, the loss `|x - y|` with outcomes `y ∈ {-1, 1}` is not `η`-mixable for any
`η > 0`. -/
theorem not_mixableOn_abs_sub {S : Set ℝ} (h₁ : -1 ∈ S) (h₂ : 1 ∈ S) (hη : 0 < η) :
    ¬ MixableOn S η fun (x : ℝ) (y : ({-1, 1} : Set ℝ)) ↦ |x - y| := by
  simp_rw [← Real.dist_eq]
  exact not_mixableOn_dist h₁ h₂ (by norm_num [Real.dist_eq]) hη

end LMLExplore.OnlineLearning
