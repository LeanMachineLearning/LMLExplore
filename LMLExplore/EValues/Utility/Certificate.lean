/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Null.Polar
public import LMLExplore.EValues.Utility.Relative

/-!
# Neyman–Pearson certificates of utility optimality

Let `𝓔` be a class of stakes `Ω → ℝ≥0∞`, for instance the e-variables of a null, and `U` a utility.
To prove that an `E ∈ 𝓔` is optimal for the relative expected utility of `U` under `Q`, it is enough
to find a single measure `P ≪ Q` under which every member of `𝓔` has expectation at most one, and a
multiplier `lam ≥ 0`, such that `Q`-almost surely `E ω` is a best finite stake when a unit of stake
costs `lam * dP/dQ ω`, that is, it maximizes `U z - lam * dP/dQ ω * z`. The expectation of `E`
under `P` must also be exactly one, unless `lam = 0`. Such a pair `(P, lam)` is a
certificate of the optimality of `E`. For the class of the e-variables of a null, this is the
sufficient condition of Koning's Neyman–Pearson lemma for the e-value [Kon26, Theorem 3], in which
the likelihood ratio of `Q` to a member `P` of the effective null decides the optimal stakes.

The utility is any function: neither measurability, concavity nor monotonicity is needed.

## Main definitions

* `ProbabilityTheory.IsNeymanPearsonCertificate U E 𝓔 Q P lam`: the finite measure
  `P ∈ polarNull 𝓔` and the multiplier `lam` certify the optimality of `E`.

## Main statements

* `ProbabilityTheory.IsNeymanPearsonCertificate.isRelativeUtilityOptimal`: for a σ-finite `Q`,
  members of `𝓔` that are almost everywhere measurable and almost surely finite, and any utility
  `U`, an `E ∈ 𝓔` with a certificate and with an almost surely finite utility is optimal.
* `ProbabilityTheory.IsNeymanPearsonCertificate.ae_ne_bot_ne_top`: the utility of an `E` with a
  certificate is almost surely finite when `U` is not `⊤` at any finite stake and not `⊥` at some
  finite stake.

## References

* [Kon26] N. W. Koning, *How e-values generalize hypothesis testing: a Neyman–Pearson lemma for
  the e-value*, arXiv:2409.05654v10.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {U : ℝ≥0∞ → EReal} {E E' : Ω → ℝ≥0∞}
  {𝓔 𝓕 : Set (Ω → ℝ≥0∞)} {Q P : Measure Ω} {lam : ℝ≥0}

/-- A **Neyman–Pearson certificate** of `E` for the utility `U`, the class `𝓔` and the measure `Q`
(the conditions of [Kon26, Theorem 3]): a finite measure `P ≪ Q` under which every member of `𝓔` has
expectation at most one, and a multiplier `lam : ℝ≥0`, which is zero unless `∫⁻ ω, E ω ∂P = 1`,
such that `Q`-almost surely `E ω` is finite and maximizes `U z - lam * P.rnDeriv Q ω * z` over the
finite stakes `z`. -/
structure IsNeymanPearsonCertificate (U : ℝ≥0∞ → EReal) (E : Ω → ℝ≥0∞) (𝓔 : Set (Ω → ℝ≥0∞))
    (Q P : Measure Ω) (lam : ℝ≥0) : Prop where
  isFiniteMeasure : IsFiniteMeasure P
  mem_polarNull : P ∈ polarNull 𝓔
  absolutelyContinuous : P ≪ Q
  eq_zero_or_lintegral_eq_one : lam = 0 ∨ ∫⁻ ω, E ω ∂P = 1
  ae_ne_top : ∀ᵐ ω ∂Q, E ω ≠ ∞
  ae_isMaxOn : ∀ᵐ ω ∂Q,
    IsMaxOn (fun z ↦ U z - (lam * P.rnDeriv Q ω * z : ℝ≥0∞)) {z | z ≠ ∞} (E ω)

namespace IsNeymanPearsonCertificate

/-- A certificate depends only on the almost sure values of `E`. -/
theorem congr (h : IsNeymanPearsonCertificate U E 𝓔 Q P lam) (hEE' : E =ᵐ[Q] E') :
    IsNeymanPearsonCertificate U E' 𝓔 Q P lam where
  isFiniteMeasure := h.isFiniteMeasure
  mem_polarNull := h.mem_polarNull
  absolutelyContinuous := h.absolutelyContinuous
  eq_zero_or_lintegral_eq_one := by
    rw [← lintegral_congr_ae (h.absolutelyContinuous.ae_eq hEE')]
    exact h.eq_zero_or_lintegral_eq_one
  ae_ne_top := by filter_upwards [h.ae_ne_top, hEE'] with ω hω hEω using by rwa [← hEω]
  ae_isMaxOn := by filter_upwards [h.ae_isMaxOn, hEE'] with ω hω hEω using by rwa [← hEω]

/-- A certificate for a class is a certificate for every subclass. -/
theorem subset (h : IsNeymanPearsonCertificate U E 𝓔 Q P lam) (h𝓕 : 𝓕 ⊆ 𝓔) :
    IsNeymanPearsonCertificate U E 𝓕 Q P lam :=
  { h with mem_polarNull := polarNull_anti h𝓕 h.mem_polarNull }

private lemma ae_mul_rnDeriv_ne_top (h : IsNeymanPearsonCertificate U E 𝓔 Q P lam) :
    ∀ᵐ ω ∂Q, lam * P.rnDeriv Q ω ≠ ∞ := by
  have := h.isFiniteMeasure
  filter_upwards [P.rnDeriv_ne_top Q] with ω hω using ENNReal.mul_ne_top ENNReal.coe_ne_top hω

/-- If `U` is not `⊤` at any finite stake and not `⊥` at some finite stake, then the utility of an
`E` with a certificate is `Q`-almost surely finite. These are the hypotheses on the utility of
[Kon26, Lemma 2]. -/
theorem ae_ne_bot_ne_top (h : IsNeymanPearsonCertificate U E 𝓔 Q P lam)
    (hU_top : ∀ z, z ≠ ∞ → U z ≠ ⊤) (hU_bot : ∃ z, z ≠ ∞ ∧ U z ≠ ⊥) :
    ∀ᵐ ω ∂Q, U (E ω) ≠ ⊥ ∧ U (E ω) ≠ ⊤ := by
  obtain ⟨z, hz, hUz⟩ := hU_bot
  filter_upwards [h.ae_ne_top, h.ae_isMaxOn, h.ae_mul_rnDeriv_ne_top] with ω hE h_max hd
  refine ⟨fun h_bot ↦ ?_, hU_top _ hE⟩
  have hle := isMaxOn_iff.1 h_max z hz
  rw [h_bot, EReal.bot_sub, le_bot_iff, EReal.sub_eq_bot, EReal.coe_ennreal_eq_top_iff] at hle
  exact hle.elim hUz (ENNReal.mul_ne_top hd hz)

private lemma lintegral_mul_rnDeriv_mul [SigmaFinite Q]
    (h : IsNeymanPearsonCertificate U E 𝓔 Q P lam) {F : Ω → ℝ≥0∞} (hF : AEMeasurable F Q) :
    ∫⁻ ω, lam * P.rnDeriv Q ω * F ω ∂Q = lam * ∫⁻ ω, F ω ∂P := by
  have := h.isFiniteMeasure
  simp_rw [mul_assoc]
  rw [lintegral_const_mul'' _ (by fun_prop), lintegral_rnDeriv_mul h.absolutelyContinuous hF]

/-- The gain in utility of `E` over a finite stake is at least the difference of their prices. -/
private lemma ae_sub_le_sub (h : IsNeymanPearsonCertificate U E 𝓔 Q P lam)
    (hE : ∀ᵐ ω ∂Q, U (E ω) ≠ ⊥ ∧ U (E ω) ≠ ⊤) {F : Ω → ℝ≥0∞} (hF : ∀ᵐ ω ∂Q, F ω ≠ ∞) :
    ∀ᵐ ω ∂Q, ((lam * P.rnDeriv Q ω * E ω : ℝ≥0∞) : EReal) - (lam * P.rnDeriv Q ω * F ω : ℝ≥0∞) ≤
      U (E ω) - U (F ω) := by
  filter_upwards [hE, hF, h.ae_ne_top, h.ae_isMaxOn, h.ae_mul_rnDeriv_ne_top]
    with ω hUE hFω hEω h_max hd
  have hle := isMaxOn_iff.1 h_max (F ω) hFω
  -- The prices are real numbers, so the inequality can be rearranged.
  rw [← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top hd hEω),
    ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top hd hFω)] at hle ⊢
  lift U (E ω) to ℝ using ⟨hUE.2, hUE.1⟩ with u
  generalize U (F ω) = v at *
  induction v with
  | bot => simp
  | top =>
    rw [EReal.top_sub_coe, ← EReal.coe_sub, top_le_iff] at hle
    exact absurd hle (EReal.coe_ne_top _)
  | coe v =>
    norm_cast at hle ⊢
    linarith

/-- **The Neyman–Pearson lemma for a utility, sufficiency.** Let `Q` be σ-finite and `𝓔` a class of
functions that are `Q`-almost everywhere measurable and `Q`-almost surely finite. An `E ∈ 𝓔` with a
certificate and whose utility is `Q`-almost surely finite is optimal in `𝓔` for the relative
expected utility. [Kon26, Theorem 3] is the case of the e-variables of a null, where `Q` is the
absolutely continuous part of the alternative with respect to the null. -/
theorem isRelativeUtilityOptimal [SigmaFinite Q] (h : IsNeymanPearsonCertificate U E 𝓔 Q P lam)
    (h𝓔 : ∀ F ∈ 𝓔, AEMeasurable F Q) (h𝓔_top : ∀ F ∈ 𝓔, ∀ᵐ ω ∂Q, F ω ≠ ∞) (hE : E ∈ 𝓔)
    (hE_fin : ∀ᵐ ω ∂Q, U (E ω) ≠ ⊥ ∧ U (E ω) ≠ ⊤) :
    IsRelativeUtilityOptimal U E 𝓔 Q := by
  have := h.isFiniteMeasure
  have h_price (F) (hF : F ∈ 𝓔) : ∫⁻ ω, lam * P.rnDeriv Q ω * F ω ∂Q ≤
      ∫⁻ ω, lam * P.rnDeriv Q ω * E ω ∂Q := by
    rw [h.lintegral_mul_rnDeriv_mul (h𝓔 F hF), h.lintegral_mul_rnDeriv_mul (h𝓔 E hE)]
    rcases h.eq_zero_or_lintegral_eq_one with h0 | h1
    · simp [h0]
    · rw [h1]
      gcongr
      exact lintegral_le_one_of_mem_polarNull h.mem_polarNull hF
  have h_fin (F) (hF : F ∈ 𝓔) : ∫⁻ ω, lam * P.rnDeriv Q ω * F ω ∂Q ≠ ∞ := by
    rw [h.lintegral_mul_rnDeriv_mul (h𝓔 F hF)]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
      (lintegral_le_one_of_mem_polarNull h.mem_polarNull hF))
  have h_nonneg (F) (hF : F ∈ 𝓔) : 0 ≤ ∫ᵉ ω, U (E ω) - U (F ω) ∂Q := by
    have hmF := h𝓔 F hF
    have hmE := h𝓔 E hE
    refine le_trans ?_ (eintegral_mono_ae (h.ae_sub_le_sub hE_fin (h𝓔_top F hF)))
    rw [eintegral_coe_ennreal_sub (by fun_prop) (by fun_prop) (.inl (h_fin E hE)),
      EReal.sub_nonneg (by simp [h_fin F hF]) (by simp)]
    exact_mod_cast h_price F hF
  exact ⟨hE, fun F hF ↦ ⟨hE_fin.mono fun _ hω ↦ .inl hω.2, hE_fin.mono fun _ hω ↦ .inl hω.1,
    eintegrable_of_eintegral_ne_bot (ne_bot_of_le_ne_bot EReal.zero_ne_bot (h_nonneg F hF))⟩,
    h_nonneg⟩

end IsNeymanPearsonCertificate

end ProbabilityTheory
