/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.GuessingScheme.Basic
import LMLExplore.MeasureTheory.MeasurableSpace.Sum

/-!
# Guessing schemes against a union of two nulls

Let `Q` be a probability measure and `S₁`, `T₁` two sets of probability measures. The best rate of a
bet chosen after a guess, `ProbabilityTheory.guessRate`, is for `S₁ ∪ T₁` the smaller of its values
for `S₁` and for `T₁` [EVR26, Note 61, Proposition 3]. A scheme for each null, with the same numbers
of observations before the guess and for the bet, gives a scheme for the union: the seed chooses one
of the two at random. The bet is then valid for a law `P` of the union with a smaller probability,
which is still positive, and the rate does not change.

## Main statements

* `ProbabilityTheory.IsGuessingScheme.union`: the choice at random between two schemes with the same
  parameters, one for each null, for s-finite laws of the seeds and nulls of σ-finite measures.
* `ProbabilityTheory.guessRate_union`: `guessRate Q (S₁ ∪ T₁)` is the minimum of `guessRate Q S₁`
  and `guessRate Q T₁`, for a probability measure `Q` and nulls of probability measures.

## Implementation notes

The statements are adapted from `EValuesResearch/Results/DetectionDelay/GuessRate.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`. There, both schemes have seeds uniform on
`[0, 1]` and the choice is made with probability `1 / 2`. Here the seeds have any s-finite laws, and
the seed of the scheme for the union is in the sum of the two spaces of seeds.

## References

* [EVR26] *Answers to open questions in e-values and anytime-valid inference*, notes 01 to 72 and
  the Lean library `EValuesResearch` of github.com/RemyDegenne/evalues_research, 2026; written and
  refereed by AI agents: Note 61.
-/

public section

open MeasureTheory Set unitInterval
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓢 𝓢' 𝓧 : Type*} {m𝓢 : MeasurableSpace 𝓢} {m𝓢' : MeasurableSpace 𝓢'}
  {m𝓧 : MeasurableSpace 𝓧} {π : Measure 𝓢} {π' : Measure 𝓢'} {Q : Measure 𝓧}
  {S₁ T₁ : Set (Measure 𝓧)} {t m : ℕ} {a b c : ℝ≥0∞} {r : ℝ}
  {E : 𝓢 × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞} {F : 𝓢' × (Fin t → 𝓧) → (Fin m → 𝓧) → ℝ≥0∞}

/-- **A choice at random between two schemes.** Let `E` and `F` be guessing schemes against `S₁` and
against `T₁`, with the same parameters `t`, `m`, `c` and `r` and with seeds of laws `π` and `π'`. A
seed of law `a • π + b • π'` on the sum of the two spaces of seeds, with `a, b ≠ 0`, that chooses
the bets of `E` or of `F` according to its side, gives a guessing scheme against `S₁ ∪ T₁` with the
same `t`, `m` and `r` and with the confidence `min a b * c`. Here `π` and `π'` are s-finite and the
measures in `S₁` and `T₁` are σ-finite. -/
theorem IsGuessingScheme.union [SFinite π] [SFinite π'] (hS₁ : ∀ P ∈ S₁, SigmaFinite P)
    (hT₁ : ∀ P ∈ T₁, SigmaFinite P) (hE : IsGuessingScheme π Q S₁ t m c r E)
    (hF : IsGuessingScheme π' Q T₁ t m c r F) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsGuessingScheme (a • π.map Sum.inl + b • π'.map Sum.inr) Q (S₁ ∪ T₁) t m (min a b * c) r
      fun h ↦ Sum.elim (fun s ↦ E (s, h.2)) (fun s ↦ F (s, h.2)) h.1 where
  length_ne_zero := hE.length_ne_zero
  confidence_ne_zero := mul_ne_zero (by simp [min_eq_iff, ha, hb]) hE.confidence_ne_zero
  measurable := by
    have h : Measurable fun p : (𝓢 ⊕ 𝓢') × ((Fin t → 𝓧) × (Fin m → 𝓧)) ↦
        Sum.elim (fun s ↦ E (s, p.2.1)) (fun s ↦ F (s, p.2.1)) p.1 p.2.2 :=
      measurable_fun_sum_prod (hE.measurable.comp MeasurableEquiv.prodAssoc.symm.measurable)
        (hF.measurable.comp MeasurableEquiv.prodAssoc.symm.measurable)
    exact h.comp MeasurableEquiv.prodAssoc.measurable
  exists_bounds := by
    obtain ⟨δ₁, B₁, hδ₁, hB₁, h₁⟩ := hE.exists_bounds
    obtain ⟨δ₂, B₂, hδ₂, hB₂, h₂⟩ := hF.exists_bounds
    refine ⟨min δ₁ δ₂, max B₁ B₂, by simp [min_eq_iff, hδ₁, hδ₂], by simp [hB₁, hB₂], ?_⟩
    rintro ⟨s | s, y⟩ x
    · exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (h₁ _ x)
    · exact Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (h₂ _ x)
  rate_le := by
    rintro ⟨s | s, y⟩
    exacts [hE.rate_le _, hF.rate_le _]
  confidence_le P hP := by
    have : SigmaFinite P := hP.elim (hS₁ P) (hT₁ P)
    set ν := Measure.pi fun _ : Fin t ↦ P
    -- the law of the seed and of the observations, on each side
    have hl : (π.map (Sum.inl (β := 𝓢'))).prod ν = (π.prod ν).map (Prod.map Sum.inl id) := by
      rw [← Measure.map_prod_map _ _ measurable_inl measurable_id, Measure.map_id]
    have hr : (π'.map (Sum.inr (α := 𝓢))).prod ν = (π'.prod ν).map (Prod.map Sum.inr id) := by
      rw [← Measure.map_prod_map _ _ measurable_inr measurable_id, Measure.map_id]
    simp only [Measure.add_prod, Measure.prod_smul_left, add_apply, smul_apply, smul_eq_mul, hl, hr]
    rcases hP with hP | hP
    · refine le_add_right (mul_le_mul' (min_le_left a b) ((hE.confidence_le P hP).trans ?_))
      exact (measure_mono fun h hh ↦ by simpa using hh).trans
        (Measure.le_map_apply (measurable_inl.prodMap measurable_id).aemeasurable _)
    · refine le_add_left (mul_le_mul' (min_le_right a b) ((hF.confidence_le P hP).trans ?_))
      exact (measure_mono fun h hh ↦ by simpa using hh).trans
        (Measure.le_map_apply (measurable_inr.prodMap measurable_id).aemeasurable _)

/-- **The best rate against a union of two nulls** [EVR26, Note 61, Proposition 3]: for a
probability measure `Q` and nulls of probability measures, the best rate of a bet chosen after a
guess is, against the union, the smaller of the two rates. -/
theorem guessRate_union (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hT₁ : ∀ P ∈ T₁, IsProbabilityMeasure P) :
    guessRate Q (S₁ ∪ T₁) = min (guessRate Q S₁) (guessRate Q T₁) := by
  refine le_antisymm (le_min (guessRate_anti subset_union_left) (guessRate_anti subset_union_right))
    (le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_)
  rcases lt_or_ge x 0 with hx0 | hx0
  · exact hx0.le.trans (guessRate_nonneg _ _)
  obtain ⟨t₁, m₁, c₁, r₁, E, hE, hr₁⟩ := (lt_guessRate_iff hx0).1 (lt_min_iff.1 hx).1
  obtain ⟨t₂, m₂, c₂, r₂, F, hF, hr₂⟩ := (lt_guessRate_iff hx0).1 (lt_min_iff.1 hx).2
  have hS₁' (P) (hP : P ∈ S₁) : SigmaFinite P := have := hS₁ P hP; inferInstance
  have hT₁' (P) (hP : P ∈ T₁) : SigmaFinite P := have := hT₁ P hP; inferInstance
  -- the same confidence, rate and numbers of observations for the two schemes
  have hc : min c₁ c₂ ≠ 0 := by simp [min_eq_iff, hE.confidence_ne_zero, hF.confidence_ne_zero]
  have hE' := ((hE.mono subset_rfl hc (min_le_left _ _) (min_le_left r₁ r₂)).prod_blocks hS₁'
    hF.length_ne_zero).comp_observations hS₁ (Fin.castLE_injective (le_max_left t₁ t₂))
  have hF' := ((hF.mono subset_rfl hc (min_le_right _ _) (min_le_right r₁ r₂)).prod_blocks hT₁'
    hE.length_ne_zero).comp_observations hT₁ (Fin.castLE_injective (le_max_right t₁ t₂))
  obtain ⟨F', hF'⟩ : ∃ F', IsGuessingScheme (volume : Measure I) Q T₁ (max t₁ t₂) (m₂ * m₁)
      (min c₁ c₂) (min r₁ r₂) F' := by
    rw [mul_comm]
    exact ⟨_, hF'⟩
  -- each of the two schemes is chosen with probability `1 / 2`
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (volume : Measure I).map (Sum.inl : I → I ⊕ I) +
      (2⁻¹ : ℝ≥0∞) • (volume : Measure I).map Sum.inr) := by
    constructor
    simp [ENNReal.inv_two_add_inv_two]
  exact le_trans (by exact_mod_cast (lt_min hr₁ hr₂).le)
    ((hE'.union hS₁' hT₁' hF' h2 h2).le_guessRate fun P hP ↦ hP.elim (hS₁' P) (hT₁' P))

end ProbabilityTheory
