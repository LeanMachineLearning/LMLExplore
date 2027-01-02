/-
Copyright (c) 2027 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral
import LMLExplore.MeasureTheory.Integral.EReal

/-!
# Relative expected utility

The expected utility `∫ᵉ U (E ω) ∂Q` of a stake `E : Ω → ℝ≥0∞` can be infinite or undefined for
the stakes of interest, for instance when `U` is the logarithm. Koning [Kon26, Definition 2]
compares two stakes `E` and `F` by the expectation `∫ᵉ U (E ω) - U (F ω) ∂Q` of the difference of
their utilities, which needs neither expected utility to be finite. An element `E` of a class `𝓔` of
stakes is optimal if its comparison with every member of `𝓔` is defined and nonnegative. For the
class of the e-variables of a null, and for the absolutely continuous part of the alternative with
respect to the null as `Q`, this is Koning's definition.

The utility `U : ℝ≥0∞ → EReal` is any function; it need not be one of Statlib's
`ProbabilityTheory.Utility`, which are differentiable. This allows the utility `z ↦ min z c` of the
Neyman–Pearson lemma for tests.

## Main definitions

* `ProbabilityTheory.IsUtilityComparable U E F Q`: the comparison of `E` and `F` is defined, that
  is, `Q`-almost surely `U (E ω)` and `U (F ω)` are not the same infinity, and `U ∘ E - U ∘ F` has
  an extended integral.
* `ProbabilityTheory.IsRelativeUtilityOptimal U E 𝓔 Q`: `E ∈ 𝓔`, and for every `F ∈ 𝓔` the
  comparison of `E` and `F` is defined and `0 ≤ ∫ᵉ ω, U (E ω) - U (F ω) ∂Q`.

## Main statements

* `ProbabilityTheory.IsUtilityComparable.eintegral_sub_comm`: exchanging `E` and `F` changes the
  sign of their comparison.
* `ProbabilityTheory.IsUtilityComparable.trans`,
  `ProbabilityTheory.IsUtilityComparable.eintegral_sub_add_eintegral_sub`: two comparisons through a
  benchmark `F` add up, unless the sum of their integrals is of the form `⊥ + ⊤` or `⊤ + ⊥`.
* `ProbabilityTheory.IsRelativeUtilityOptimal.ae_ne_bot_ne_top`: the utility of an optimal element
  is almost surely finite.
* `ProbabilityTheory.isRelativeUtilityOptimal_mul_add_iff`: optimality does not change under
  positive affine transformations of the utility.
* `ProbabilityTheory.isRelativeUtilityOptimal_iff_isMaxOn`: under a finite measure, if the
  utilities of the members of `𝓔` are almost surely at most a real number, an `E ∈ 𝓔` whose expected
  utility is not `⊥` is optimal if and only if it maximizes the expected utility over `𝓔`.

## References

* [Kon26] N. W. Koning, *How e-values generalize hypothesis testing: a Neyman–Pearson lemma for
  the e-value*, arXiv:2409.05654v10.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {U : ℝ≥0∞ → EReal} {E E' F F' G : Ω → ℝ≥0∞}
  {𝓔 𝓕 : Set (Ω → ℝ≥0∞)} {Q : Measure Ω} {a c : ℝ}

/-! ### Comparison of two stakes -/

/-- The comparison of the stakes `E` and `F` for the utility `U` under `Q` is defined: `Q`-almost
surely `U (E ω)` and `U (F ω)` are not both `⊤` and not both `⊥`, and the difference
`U (E ω) - U (F ω)` has a positive or a negative part of finite integral. -/
structure IsUtilityComparable (U : ℝ≥0∞ → EReal) (E F : Ω → ℝ≥0∞) (Q : Measure Ω) : Prop where
  ae_ne_top_or_ne_top : ∀ᵐ ω ∂Q, U (E ω) ≠ ⊤ ∨ U (F ω) ≠ ⊤
  ae_ne_bot_or_ne_bot : ∀ᵐ ω ∂Q, U (E ω) ≠ ⊥ ∨ U (F ω) ≠ ⊥
  eintegrable : EIntegrable (fun ω ↦ U (E ω) - U (F ω)) Q

/-- A stake is comparable with itself if and only if its utility is almost surely finite. -/
@[simp]
theorem isUtilityComparable_self_iff :
    IsUtilityComparable U E E Q ↔ ∀ᵐ ω ∂Q, U (E ω) ≠ ⊥ ∧ U (E ω) ≠ ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · filter_upwards [h.ae_ne_top_or_ne_top, h.ae_ne_bot_or_ne_bot] with ω h_top h_bot
    exact ⟨or_self_iff.1 h_bot, or_self_iff.1 h_top⟩
  · filter_upwards [h] with ω hω using .inl hω.2
  · filter_upwards [h] with ω hω using .inl hω.1
  · refine eintegrable_of_nonneg_ae ?_
    filter_upwards [h] with ω hω
    rw [EReal.sub_self hω.2 hω.1]

namespace IsUtilityComparable

/-- The comparison of two stakes depends only on their almost sure values. -/
theorem congr (h : IsUtilityComparable U E F Q) (hE : E =ᵐ[Q] E') (hF : F =ᵐ[Q] F') :
    IsUtilityComparable U E' F' Q where
  ae_ne_top_or_ne_top := by
    filter_upwards [h.ae_ne_top_or_ne_top, hE, hF] with ω hω hEω hFω
    rwa [← hEω, ← hFω]
  ae_ne_bot_or_ne_bot := by
    filter_upwards [h.ae_ne_bot_or_ne_bot, hE, hF] with ω hω hEω hFω
    rwa [← hEω, ← hFω]
  eintegrable := by
    refine (eintegrable_congr ?_).1 h.eintegrable
    filter_upwards [hE, hF] with ω hEω hFω
    rw [hEω, hFω]

private lemma ae_neg_sub (h : IsUtilityComparable U E F Q) :
    ∀ᵐ ω ∂Q, -(U (E ω) - U (F ω)) = U (F ω) - U (E ω) := by
  filter_upwards [h.ae_ne_top_or_ne_top, h.ae_ne_bot_or_ne_bot] with ω h_top h_bot
  rw [EReal.neg_sub h_bot h_top, add_comm, sub_eq_add_neg]

/-- If the comparison of `E` and `F` is defined, so is the one of `F` and `E`. -/
theorem symm (h : IsUtilityComparable U E F Q) : IsUtilityComparable U F E Q where
  ae_ne_top_or_ne_top := h.ae_ne_top_or_ne_top.mono fun _ ↦ Or.symm
  ae_ne_bot_or_ne_bot := h.ae_ne_bot_or_ne_bot.mono fun _ ↦ Or.symm
  eintegrable := (eintegrable_congr h.ae_neg_sub).1 h.eintegrable.neg

/-- Exchanging the two stakes changes the sign of their comparison. -/
theorem eintegral_sub_comm (h : IsUtilityComparable U E F Q) :
    ∫ᵉ ω, U (F ω) - U (E ω) ∂Q = -∫ᵉ ω, U (E ω) - U (F ω) ∂Q := by
  rw [← eintegral_neg h.eintegrable, eintegral_congr_ae h.ae_neg_sub]

/-- If the sum of the integrals of two comparisons through a benchmark `F` is not an indeterminate
form, then almost surely the utilities of `E` and `G` are not the same infinity, and their
difference is the sum of the two differences. -/
private lemma ae_sub_add_sub (hEF : IsUtilityComparable U E F Q) (hFG : IsUtilityComparable U F G Q)
    (hU : Measurable U) (hE : AEMeasurable E Q) (hF : AEMeasurable F Q) (hG : AEMeasurable G Q)
    (h_bot_top : ∫ᵉ ω, U (E ω) - U (F ω) ∂Q ≠ ⊥ ∨ ∫ᵉ ω, U (F ω) - U (G ω) ∂Q ≠ ⊤)
    (h_top_bot : ∫ᵉ ω, U (E ω) - U (F ω) ∂Q ≠ ⊤ ∨ ∫ᵉ ω, U (F ω) - U (G ω) ∂Q ≠ ⊥) :
    ∀ᵐ ω ∂Q, (U (E ω) ≠ ⊤ ∨ U (G ω) ≠ ⊤) ∧ (U (E ω) ≠ ⊥ ∨ U (G ω) ≠ ⊥) ∧
      U (E ω) - U (F ω) + (U (F ω) - U (G ω)) = U (E ω) - U (G ω) := by
  have hmEF : AEMeasurable (fun ω ↦ U (E ω) - U (F ω)) Q := by fun_prop
  have hmFG : AEMeasurable (fun ω ↦ U (F ω) - U (G ω)) Q := by fun_prop
  have h₁ : ∀ᵐ ω ∂Q, U (E ω) - U (F ω) ≠ ⊥ ∨ U (F ω) - U (G ω) ≠ ⊤ := h_bot_top.elim
    (fun h ↦ (ae_ne_bot_of_eintegral_ne_bot hmEF h).mono fun _ ↦ .inl)
    (fun h ↦ (ae_ne_top_of_eintegral_ne_top hmFG hFG.eintegrable h).mono fun _ ↦ .inr)
  have h₂ : ∀ᵐ ω ∂Q, U (E ω) - U (F ω) ≠ ⊤ ∨ U (F ω) - U (G ω) ≠ ⊥ := h_top_bot.elim
    (fun h ↦ (ae_ne_top_of_eintegral_ne_top hmEF hEF.eintegrable h).mono fun _ ↦ .inl)
    (fun h ↦ (ae_ne_bot_of_eintegral_ne_bot hmFG h).mono fun _ ↦ .inr)
  filter_upwards [h₁, h₂, hEF.ae_ne_top_or_ne_top, hEF.ae_ne_bot_or_ne_bot,
    hFG.ae_ne_top_or_ne_top, hFG.ae_ne_bot_or_ne_bot] with ω h₁ h₂ h₃ h₄ h₅ h₆
  generalize U (E ω) = x at *
  generalize U (F ω) = y at *
  generalize U (G ω) = z at *
  induction y with
  | bot => simp_all
  | top => simp_all
  | coe y =>
    refine ⟨?_, ?_, EReal.sub_add_sub_cancel x z y⟩
    · by_contra! h
      simp_all
    · by_contra! h
      simp_all

/-- Two comparisons through a benchmark `F` give a comparison, if the sum of their integrals is not
of the form `⊥ + ⊤` or `⊤ + ⊥`, for instance if one of them is finite. -/
theorem trans (hEF : IsUtilityComparable U E F Q) (hFG : IsUtilityComparable U F G Q)
    (hU : Measurable U) (hE : AEMeasurable E Q) (hF : AEMeasurable F Q) (hG : AEMeasurable G Q)
    (h_bot_top : ∫ᵉ ω, U (E ω) - U (F ω) ∂Q ≠ ⊥ ∨ ∫ᵉ ω, U (F ω) - U (G ω) ∂Q ≠ ⊤)
    (h_top_bot : ∫ᵉ ω, U (E ω) - U (F ω) ∂Q ≠ ⊤ ∨ ∫ᵉ ω, U (F ω) - U (G ω) ∂Q ≠ ⊥) :
    IsUtilityComparable U E G Q where
  ae_ne_top_or_ne_top :=
    (hEF.ae_sub_add_sub hFG hU hE hF hG h_bot_top h_top_bot).mono fun _ h ↦ h.1
  ae_ne_bot_or_ne_bot :=
    (hEF.ae_sub_add_sub hFG hU hE hF hG h_bot_top h_top_bot).mono fun _ h ↦ h.2.1
  eintegrable :=
    (eintegrable_congr ((hEF.ae_sub_add_sub hFG hU hE hF hG h_bot_top h_top_bot).mono
      fun _ h ↦ h.2.2)).1
      (hEF.eintegrable.add hFG.eintegrable (by fun_prop) (by fun_prop) h_bot_top h_top_bot)

/-- The integrals of two comparisons through a benchmark `F` add up, if their sum is not of the
form `⊥ + ⊤` or `⊤ + ⊥`, for instance if one of them is finite. -/
theorem eintegral_sub_add_eintegral_sub (hEF : IsUtilityComparable U E F Q)
    (hFG : IsUtilityComparable U F G Q) (hU : Measurable U) (hE : AEMeasurable E Q)
    (hF : AEMeasurable F Q) (hG : AEMeasurable G Q)
    (h_bot_top : ∫ᵉ ω, U (E ω) - U (F ω) ∂Q ≠ ⊥ ∨ ∫ᵉ ω, U (F ω) - U (G ω) ∂Q ≠ ⊤)
    (h_top_bot : ∫ᵉ ω, U (E ω) - U (F ω) ∂Q ≠ ⊤ ∨ ∫ᵉ ω, U (F ω) - U (G ω) ∂Q ≠ ⊥) :
    ∫ᵉ ω, U (E ω) - U (F ω) ∂Q + ∫ᵉ ω, U (F ω) - U (G ω) ∂Q =
      ∫ᵉ ω, U (E ω) - U (G ω) ∂Q := by
  rw [← eintegral_add (by fun_prop) (by fun_prop) hFG.eintegrable h_bot_top h_top_bot]
  exact eintegral_congr_ae
    ((hEF.ae_sub_add_sub hFG hU hE hF hG h_bot_top h_top_bot).mono fun _ h ↦ h.2.2)

end IsUtilityComparable

/-- A positive affine transformation multiplies differences by its slope. -/
private lemma mul_add_sub_mul_add (ha : 0 < a) (x y : EReal) :
    (a : EReal) * x + c - (a * y + c) = a * (x - y) := by
  rw [EReal.add_sub_add_comm (.inr (EReal.coe_ne_top c)) (.inr (EReal.coe_ne_bot c)),
    EReal.mul_sub_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha.le) (EReal.coe_ne_top a)]
  simp

/-- Comparisons are defined for a utility if and only if they are for a positive affine
transformation of it. -/
theorem isUtilityComparable_mul_add_iff (ha : 0 < a) :
    IsUtilityComparable (fun z ↦ a * U z + c) E F Q ↔ IsUtilityComparable U E F Q := by
  have h_ne (x : EReal) :
      ((a : EReal) * x + c ≠ ⊤ ↔ x ≠ ⊤) ∧ ((a : EReal) * x + c ≠ ⊥ ↔ x ≠ ⊥) := by
    induction x <;> simp [EReal.coe_mul_bot_of_pos ha, EReal.coe_mul_top_of_pos ha, ← EReal.coe_mul,
      ← EReal.coe_add]
  have h_int : EIntegrable (fun ω ↦ (a : EReal) * (U (E ω) - U (F ω))) Q ↔
      EIntegrable (fun ω ↦ U (E ω) - U (F ω)) Q := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.real_const_mul a⟩
    simpa [← mul_assoc, ← EReal.coe_mul, ha.ne'] using h.real_const_mul a⁻¹
  constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> constructor <;> simp_all [mul_add_sub_mul_add ha]

/-! ### Optimality in a class of stakes -/

/-- `E` is optimal in the class `𝓔` for the relative expected utility of `U` under `Q`
[Kon26, Definition 2]: `E ∈ 𝓔`, and for every `F ∈ 𝓔` the comparison of `E` and `F` is defined and
`0 ≤ ∫ᵉ ω, U (E ω) - U (F ω) ∂Q`. -/
structure IsRelativeUtilityOptimal (U : ℝ≥0∞ → EReal) (E : Ω → ℝ≥0∞) (𝓔 : Set (Ω → ℝ≥0∞))
    (Q : Measure Ω) : Prop where
  mem : E ∈ 𝓔
  isUtilityComparable ⦃F : Ω → ℝ≥0∞⦄ (hF : F ∈ 𝓔) : IsUtilityComparable U E F Q
  eintegral_sub_nonneg ⦃F : Ω → ℝ≥0∞⦄ (hF : F ∈ 𝓔) : 0 ≤ ∫ᵉ ω, U (E ω) - U (F ω) ∂Q

namespace IsRelativeUtilityOptimal

/-- A member of the class that is almost surely equal to an optimal one is optimal. -/
theorem congr (h : IsRelativeUtilityOptimal U E 𝓔 Q) (hE' : E' ∈ 𝓔) (hEE' : E =ᵐ[Q] E') :
    IsRelativeUtilityOptimal U E' 𝓔 Q where
  mem := hE'
  isUtilityComparable _ hF := (h.isUtilityComparable hF).congr hEE' .rfl
  eintegral_sub_nonneg _ hF := (h.eintegral_sub_nonneg hF).trans_eq <|
    eintegral_congr_ae <| by filter_upwards [hEE'] with ω hω using by rw [hω]

/-- An optimal element of a class is optimal in every subclass that contains it. -/
theorem subset (h : IsRelativeUtilityOptimal U E 𝓔 Q) (h𝓕 : 𝓕 ⊆ 𝓔) (hE : E ∈ 𝓕) :
    IsRelativeUtilityOptimal U E 𝓕 Q where
  mem := hE
  isUtilityComparable _ hF := h.isUtilityComparable (h𝓕 hF)
  eintegral_sub_nonneg _ hF := h.eintegral_sub_nonneg (h𝓕 hF)

/-- The utility of an optimal element is almost surely finite. This is the first claim of
[Kon26, Lemma 1], for any class `𝓔`. -/
theorem ae_ne_bot_ne_top (h : IsRelativeUtilityOptimal U E 𝓔 Q) :
    ∀ᵐ ω ∂Q, U (E ω) ≠ ⊥ ∧ U (E ω) ≠ ⊤ :=
  isUtilityComparable_self_iff.1 (h.isUtilityComparable h.mem)

end IsRelativeUtilityOptimal

/-- Optimality does not change under a positive affine transformation of the utility. -/
theorem isRelativeUtilityOptimal_mul_add_iff (ha : 0 < a) :
    IsRelativeUtilityOptimal (fun z ↦ a * U z + c) E 𝓔 Q ↔ IsRelativeUtilityOptimal U E 𝓔 Q := by
  have h_int (F : Ω → ℝ≥0∞) : 0 ≤ ∫ᵉ ω, a * U (E ω) + c - (a * U (F ω) + c) ∂Q ↔
      0 ≤ ∫ᵉ ω, U (E ω) - U (F ω) ∂Q := by
    simp_rw [mul_add_sub_mul_add ha, eintegral_real_const_mul_of_nonneg ha.le]
    simp [EReal.mul_nonneg_iff, ha.le, ha.not_ge]
  constructor <;> refine fun h ↦ ⟨h.mem, fun F hF ↦ ?_, fun F hF ↦ ?_⟩
  · exact (isUtilityComparable_mul_add_iff ha).1 (h.isUtilityComparable hF)
  · exact (h_int F).1 (h.eintegral_sub_nonneg hF)
  · exact (isUtilityComparable_mul_add_iff ha).2 (h.isUtilityComparable hF)
  · exact (h_int F).2 (h.eintegral_sub_nonneg hF)

/-- **Relative optimality and expected utility.** Let `Q` be a finite measure and suppose that the
utilities of the members of `𝓔` are `Q`-almost surely at most a real `b`. An `E ∈ 𝓔` whose expected
utility is not `⊥` is optimal in `𝓔` if and only if it maximizes the expected utility. -/
theorem isRelativeUtilityOptimal_iff_isMaxOn [IsFiniteMeasure Q] (hU : Measurable U)
    (h𝓔 : ∀ F ∈ 𝓔, AEMeasurable F Q) {b : ℝ} (hb : ∀ F ∈ 𝓔, ∀ᵐ ω ∂Q, U (F ω) ≤ b) (hE : E ∈ 𝓔)
    (hE_bot : ∫ᵉ ω, U (E ω) ∂Q ≠ ⊥) :
    IsRelativeUtilityOptimal U E 𝓔 Q ↔ IsMaxOn (fun F ↦ ∫ᵉ ω, U (F ω) ∂Q) 𝓔 E := by
  have hE_top : ∫ᵉ ω, U (E ω) ∂Q ≠ ⊤ := (eintegral_lt_top_of_le (hb E hE) (EReal.coe_ne_top b)).ne
  have hm (F) (hF : F ∈ 𝓔) : AEMeasurable (fun ω ↦ U (F ω)) Q := hU.comp_aemeasurable (h𝓔 F hF)
  have hE_int := eintegrable_of_eintegral_ne_bot hE_bot
  have hF_int (F) (hF : F ∈ 𝓔) : EIntegrable (fun ω ↦ U (F ω)) Q :=
    eintegrable_of_le (hb F hF) (EReal.coe_ne_top b)
  have h_sub (F) (hF : F ∈ 𝓔) : ∫ᵉ ω, U (E ω) - U (F ω) ∂Q =
      ∫ᵉ ω, U (E ω) ∂Q - ∫ᵉ ω, U (F ω) ∂Q :=
    eintegral_sub (hm E hE) (hm F hF) (hF_int F hF) (.inl hE_top) (.inl hE_bot)
  have h_iff (F) (hF : F ∈ 𝓔) : 0 ≤ ∫ᵉ ω, U (E ω) - U (F ω) ∂Q ↔
      ∫ᵉ ω, U (F ω) ∂Q ≤ ∫ᵉ ω, U (E ω) ∂Q := by
    rw [h_sub F hF, EReal.sub_nonneg (.inl hE_top) (.inl hE_bot)]
  refine ⟨fun h ↦ isMaxOn_iff.2 fun F hF ↦ (h_iff F hF).1 (h.eintegral_sub_nonneg hF),
    fun h ↦ ⟨hE, fun F hF ↦ ⟨?_, ?_, ?_⟩, fun F hF ↦ (h_iff F hF).2 (isMaxOn_iff.1 h F hF)⟩⟩
  · exact (ae_ne_top_of_eintegral_ne_top (hm E hE) hE_int hE_top).mono fun _ ↦ .inl
  · exact (ae_ne_bot_of_eintegral_ne_bot (hm E hE) hE_bot).mono fun _ ↦ .inl
  · refine eintegrable_of_eintegral_ne_bot ?_
    rw [h_sub F hF, ne_eq, EReal.sub_eq_bot, not_or]
    exact ⟨hE_bot, (eintegral_lt_top_of_le (hb F hF) (EReal.coe_ne_top b)).ne⟩

end ProbabilityTheory
