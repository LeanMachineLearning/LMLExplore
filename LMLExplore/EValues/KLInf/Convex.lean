/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.KLInf.Basic
import LMLExplore.Analysis.Convex.ENNReal
import LMLExplore.Data.EReal.Basic
import LMLExplore.InformationTheory.KullbackLeibler.Convex
import LMLExplore.InformationTheory.KullbackLeibler.KLIntegral

/-!
# The smallest relative entropy to a convex null is convex

For a convex null `S` whose members have bounded masses, the smallest relative entropy `klInf Q S`
is a convex function of the finite measure `Q`. For a convex null of finite measures, with no bound
on the masses, the convexity inequality holds for the finite mixtures of finite measures `Q i` such
that the values `klInf (Q i) S` do not include both `⊥` and `⊤`. Indeed, a mixture of members of `S`
that are almost optimal for the components is a member of `S`, and the relative entropy is jointly
convex.

## Main statements

* `ProbabilityTheory.klInf_ne_bot`: `klInf Q S` is not `⊥` if the masses of the members of `S` are
  bounded.
* `ProbabilityTheory.klInf_finsetSum_smul_le`: for a convex null `S` of finite measures and weights
  of sum `1`, `klInf (∑ i ∈ s, c i • Q i) S ≤ ∑ i ∈ s, c i * klInf (Q i) S`, provided that the
  values `klInf (Q i) S` do not include both `⊥` and `⊤`.
* `ProbabilityTheory.convexOn_klInf`: if in addition the masses of the members of `S` are bounded,
  then `Q ↦ klInf Q S` is convex on the finite measures, in the sense of Mathlib's `ConvexOn`.

## Implementation notes

`klInf` takes values in `EReal`, where `⊤ + ⊥ = ⊥`, and the inequality can fail if both values
occur. If `S` is the null of the finite multiples of a probability measure `P`, then
`klInf P S = ⊥`, and for a probability measure `Q` singular to `P`, the smallest relative entropies
from `Q` and from `(P + Q) / 2` to `S` are `⊤`. The two values do not both occur if the members of
`S` have bounded masses, in particular for a null of measures of mass at most one.

`ProbabilityTheory.klInf_finsetSum_smul_le` is adapted from `iInf_klDiv_sum_smul_le` of
`EValuesResearch/ForLMLExplore/InformationTheory/KullbackLeibler/Mixture.lean` in
`RemyDegenne/evalues_research` at commit `6db2ef6`, stated there for `klDiv`.
-/

public section

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {C : ℝ≥0∞}

/-- The smallest relative entropy from a finite measure to a null whose members have bounded masses
is not `⊥`. -/
theorem klInf_ne_bot {Q : Measure Ω} [IsFiniteMeasure Q] (hC : C ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ C) :
    klInf Q S ≠ ⊥ := by
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (Q.real univ - C.toReal))
    (le_klInf_iff.2 fun P hP ↦ ?_)
  have : IsFiniteMeasure P := ⟨(hS P hP).trans_lt hC.lt_top⟩
  refine le_trans ?_ measureReal_univ_sub_le_klIntegral
  exact EReal.coe_le_coe_iff.2 (sub_le_sub_left (ENNReal.toReal_mono hC (hS P hP)) _)

/-- **Convexity of the smallest relative entropy to a convex null, for finite mixtures.** Let `S` be
a convex null of finite measures. For finite measures `Q i` and weights `c i ≥ 0` of sum `1`, the
smallest relative entropy from the mixture `∑ i ∈ s, c i • Q i` to `S` is at most the mean
`∑ i ∈ s, c i * klInf (Q i) S` of the smallest relative entropies from the components, provided that
the values `klInf (Q i) S` do not include both `⊥` and `⊤`. -/
theorem klInf_finsetSum_smul_le (hS : ∀ P ∈ S, IsFiniteMeasure P) (hS_conv : Convex ℝ≥0∞ S)
    {ι : Type*} {Q : ι → Measure Ω} [∀ i, IsFiniteMeasure (Q i)] {s : Finset ι} {c : ι → ℝ≥0}
    (hc : ∑ i ∈ s, c i = 1)
    (h : (∀ i ∈ s, klInf (Q i) S ≠ ⊥) ∨ ∀ i ∈ s, klInf (Q i) S ≠ ⊤) :
    klInf (∑ i ∈ s, (c i : ℝ≥0∞) • Q i) S ≤
      ∑ i ∈ s, ((c i : ℝ≥0∞) : EReal) * klInf (Q i) S := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  have hc0 (i : ι) : 0 ≤ ((c i : ℝ≥0∞) : EReal) := EReal.coe_ennreal_nonneg _
  have hc_top (i : ι) : ((c i : ℝ≥0∞) : EReal) ≠ ⊤ := by simp
  -- Step 1: reals `g i` above the terms of the mean, whose sum is still below `b`
  obtain ⟨g, hg, hgb⟩ := EReal.exists_forall_gt_and_sum_lt (h.imp
    (fun h i hi ↦ (EReal.mul_ne_bot _ _).2 (by simp [h i hi, hc0 i, hc_top i]))
    fun h i hi ↦ (EReal.mul_ne_top _ _).2 (by simp [h i hi, hc0 i, hc_top i])) hb
  have hS_ne : S.Nonempty := by
    obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hc.trans_ne one_ne_zero)
    by_contra! hS0
    refine (hg i hi).ne_top ?_
    rw [hS0, klInf_empty, EReal.mul_top_of_pos (by simpa [pos_iff_ne_zero] using hci)]
  -- Step 2: members `R i` of `S` whose weighted relative entropies are at most `g i`
  have hR (i : ι) : ∃ P ∈ S, i ∈ s → ((c i : ℝ≥0∞) : EReal) * klIntegral (Q i) P ≤ g i := by
    by_cases hi : i ∈ s
    swap
    · exact ⟨hS_ne.some, hS_ne.some_mem, fun h ↦ absurd h hi⟩
    rcases (hc0 i).eq_or_lt with h0 | h0
    · refine ⟨hS_ne.some, hS_ne.some_mem, fun _ ↦ ?_⟩
      simpa [← h0] using (hg i hi).le
    have h_lt := hg i hi
    rw [mul_comm, ← EReal.lt_div_iff h0 (hc_top i), klInf_def] at h_lt
    simp only [iInf_lt_iff, exists_prop] at h_lt
    obtain ⟨P, hP, h_lt⟩ := h_lt
    rw [EReal.lt_div_iff h0 (hc_top i), mul_comm] at h_lt
    exact ⟨P, hP, fun _ ↦ h_lt.le⟩
  choose R hRS hR using hR
  have hR_fin (i : ι) : IsFiniteMeasure (R i) := hS _ (hRS i)
  -- Step 3: the mixture of the `R i` is a member of `S`, and `klIntegral` is jointly convex
  calc klInf (∑ i ∈ s, (c i : ℝ≥0∞) • Q i) S
  _ ≤ klIntegral (∑ i ∈ s, (c i : ℝ≥0∞) • Q i) (∑ i ∈ s, (c i : ℝ≥0∞) • R i) :=
    klInf_le_klIntegral (hS_conv.sum_nnreal_smul_mem hc fun i _ ↦ hRS i)
  _ ≤ ∑ i ∈ s, ((c i : ℝ≥0∞) : EReal) * klIntegral (Q i) (R i) := klIntegral_finsetSum_smul_le s c
  _ ≤ ∑ i ∈ s, (g i : EReal) := Finset.sum_le_sum hR
  _ ≤ b := by
    rw [← EReal.coe_finsetSum]
    exact hgb.le

/-- **Convexity of the smallest relative entropy to a convex null.** For a convex null `S` whose
members have bounded masses, for example probability measures, the smallest relative entropy
`klInf Q S` is a convex function of the finite measure `Q`. -/
theorem convexOn_klInf (hC : C ≠ ∞) (hS : ∀ P ∈ S, P univ ≤ C) (hS_conv : Convex ℝ≥0∞ S) :
    ConvexOn ℝ≥0∞ {Q | IsFiniteMeasure Q} fun Q ↦ klInf Q S := by
  have hS_fin (P : Measure Ω) (hP : P ∈ S) : IsFiniteMeasure P := ⟨(hS P hP).trans_lt hC.lt_top⟩
  refine ⟨fun Q₀ hQ₀ Q₁ hQ₁ a b _ _ hab ↦ ?_, fun Q₀ hQ₀ Q₁ hQ₁ a b _ _ hab ↦ ?_⟩
  all_goals
    rw [Set.mem_ofPred_eq] at hQ₀ hQ₁
    lift a to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
    lift b to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  · have := Q₀.smul_finite (ENNReal.coe_ne_top (r := a))
    have := Q₁.smul_finite (ENNReal.coe_ne_top (r := b))
    rw [Set.mem_ofPred_eq]
    infer_instance
  · have (i : Fin 2) : IsFiniteMeasure (![Q₀, Q₁] i) := by fin_cases i <;> assumption
    simpa using klInf_finsetSum_smul_le hS_fin hS_conv (Q := ![Q₀, Q₁]) (s := .univ)
      (c := ![a, b]) (by simpa using mod_cast hab) (.inl fun _ _ ↦ klInf_ne_bot hC hS)

end ProbabilityTheory
