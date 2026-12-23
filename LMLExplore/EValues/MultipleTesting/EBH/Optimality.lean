/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Merging
public import LMLExplore.EValues.MultipleTesting.EBH.Basic

/-!
# Optimality of e-BH among transformed step-up procedures

This is a strengthening of the e-value case of Wang and Ramdas
[WR22, Theorem 5]. It suffices to assume control of the false
discovery rate under the global null for every joint law of e-values.
The transform need only be measurable.

## Main statements

* `isEMerging_fdp_univ_eBH_div_of_lintegral_le`: for a finite
  hypothesis type `ι`, a measurable transform
  `φ : ℝ≥0∞ → ℝ≥0∞`, and global-null FDR control at `α`, the false
  discovery proportion of transformed e-BH at level `1`, divided by
  `α`, is an e-merger.
* `card_le_mul_sum_of_lintegral_fdp_univ_eBH_le`: for a finite
  hypothesis type `ι`, measurable `φ : ℝ≥0∞ → ℝ≥0∞`, and
  `0 < α < 1`, if transformed e-BH at level `1` has FDR at most `α`
  under every global-null joint law of e-values and its rejection set
  at `x` is nonempty, then for extended nonnegative inputs `x`
  (including infinite coordinates),
  `(Fintype.card ι : ℝ≥0∞) ≤ α * ∑ i, x i`.
* `eBH_comp_subset_eBH_of_lintegral_fdp_univ_le`: the main optimality
  theorem, a strengthening of the e-value case of [WR22, Theorem 5].
  For a finite hypothesis type `ι`, a measurable transform
  `φ : ℝ≥0∞ → ℝ≥0∞`, and `0 < α < 1`, if transformed e-BH at level
  `1` controls FDR at `α` under every global-null joint law of
  e-values, then its rejection set is contained pointwise in e-BH
  applied to the original values at `α`. The strict bounds on `α`
  are essential. The inclusion covers inputs with infinite
  coordinates, and an empty hypothesis type is covered
  automatically.

## References

* [WR22] R. Wang and A. Ramdas, *False discovery rate control with e-values*,
  arXiv:2009.02824v5, 2022.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ℝ≥0∞} {φ : ℝ≥0∞ → ℝ≥0∞}

/-- For a finite hypothesis type `ι`, let `φ : ℝ≥0∞ → ℝ≥0∞` be measurable.
If transformed e-BH at level `1` controls FDR at `α` under every global-null
joint law of e-values, then the false discovery proportion of transformed
e-BH at level `1`, divided by `α`, is an e-merger. -/
theorem isEMerging_fdp_univ_eBH_div_of_lintegral_le (hφ : Measurable φ)
    (h : ∀ μ ∈ mergingNull Set.univ,
      ∫⁻ e : ι → ℝ≥0∞, fdp univ (eBH (φ ∘ e) 1) ∂μ ≤ α) :
    IsEMerging (fun e : ι → ℝ≥0∞ ↦ fdp univ (eBH (φ ∘ e) 1) / α) := by
  have hmeas : Measurable (fun e : ι → ℝ≥0∞ ↦ eBH (φ ∘ e) 1) :=
    (measurable_eBH_id 1).comp
      (Measurable.of_eval fun i ↦ hφ.comp (measurable_pi_apply i))
  have hm : Measurable (fun e => fdp univ (eBH (φ ∘ e) 1)) :=
    Measurable.of_discrete.comp hmeas
  refine ⟨?_, ?_⟩
  · exact hm.div_const α
  · intro μ _ hcoord
    have hμ : μ ∈ mergingNull Set.univ :=
      mem_mergingNull.mpr ⟨Set.mem_univ μ, inferInstance, hcoord⟩
    have hle := h μ hμ
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const α⁻¹ hm]
    calc (∫⁻ e, fdp univ (eBH (φ ∘ e) 1) ∂μ) * α⁻¹ ≤ α * α⁻¹ := by gcongr
      _ ≤ 1 := ENNReal.mul_inv_le_one α

/-- Let `φ : ℝ≥0∞ → ℝ≥0∞` be measurable, let `0 < α < 1`, and let `ι` be a
finite hypothesis type. If transformed e-BH at level `1` controls FDR at `α`
under every global-null joint law of e-values, and its rejection set at `x`
is nonempty, then the number of hypotheses is at most `α` times the sum of
the original values. The bound covers extended nonnegative inputs, including
infinite coordinates. -/
theorem card_le_mul_sum_of_lintegral_fdp_univ_eBH_le (hφ : Measurable φ)
    (hα : 0 < α) (hα₁ : α < 1)
    (h : ∀ μ ∈ mergingNull Set.univ, ∫⁻ e : ι → ℝ≥0∞, fdp univ (eBH (φ ∘ e) 1) ∂μ ≤ α)
    {x : ι → ℝ≥0∞} (hx : (eBH (fun i ↦ φ (x i)) 1).Nonempty) :
    (Fintype.card ι : ℝ≥0∞) ≤ α * ∑ i, x i := by
  by_cases htop : ∃ i, x i = ∞
  · obtain ⟨i, hi⟩ := htop
    have hsum : ∑ i, x i = ∞ := by
      rw [ENNReal.sum_eq_top]
      exact ⟨i, Finset.mem_univ i, hi⟩
    rw [hsum, ENNReal.mul_top hα.ne']
    exact le_top
  push Not at htop
  obtain ⟨x, rfl⟩ : ∃ y : ι → ℝ≥0, (fun i ↦ (y i : ℝ≥0∞)) = x :=
    ⟨fun i ↦ (x i).toNNReal, funext fun i ↦ ENNReal.coe_toNNReal (htop i)⟩
  -- Step 1: the scaled transformed e-BH false discovery proportion is an
  -- e-merger, using global-null FDR control at level `α`.
  set F : (ι → ℝ≥0∞) → ℝ≥0∞ := fun e ↦ fdp univ (eBH (φ ∘ e) 1) / α with hFdef
  have hF : IsEMerging F := isEMerging_fdp_univ_eBH_div_of_lintegral_le hφ h
  have hsymm : ∀ (σ : Equiv.Perm ι) (e : ι → ℝ≥0),
      F (fun i ↦ (e (σ i) : ℝ≥0∞)) = F (fun i ↦ (e i : ℝ≥0∞)) := by
    intro σ e
    have hcard : (eBH (φ ∘ fun i ↦ (e (σ i) : ℝ≥0∞)) 1).card =
        (eBH (φ ∘ fun i ↦ (e i : ℝ≥0∞)) 1).card := by
      have h1 : (φ ∘ fun i ↦ (e (σ i) : ℝ≥0∞)) =
          (φ ∘ fun i ↦ (e i : ℝ≥0∞)) ∘ σ :=
        (Function.comp_assoc φ (fun i ↦ (e i : ℝ≥0∞)) σ).symm
      rw [h1]
      exact card_eBH_comp_equiv σ
    simp only [hFdef, fdp_def, Finset.inter_univ, hcard]
  -- Step 2: a nonempty rejection under the global null has FDP `1`, so the
  -- scaled FDP at `x` exceeds `1` because `α < 1`.
  have hfdp : fdp univ (eBH (fun i ↦ φ (x i)) 1) = 1 :=
    fdp_eq_one_of_nonempty_of_subset hx (Finset.subset_univ _)
  have hFval : F (fun i ↦ (x i : ℝ≥0∞)) = 1 / α := by
    simp only [hFdef, Function.comp_def]
    rw [hfdp]
  have hgt : 1 < F (fun i ↦ (x i : ℝ≥0∞)) := by
    rw [hFval, one_div]
    exact ENNReal.one_lt_inv.mpr hα₁
  have hle := hF.le_sum_div_card_of_symmetric hsymm hgt
  rw [hFval] at hle
  have hcardpos : 0 < Fintype.card ι := by
    obtain ⟨i, hi⟩ := hx
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hcardne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast hcardpos.ne'
  have hcardtop : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hαne : α ≠ 0 := ne_of_gt hα
  have hαtop : α ≠ ∞ := ne_top_of_lt (lt_trans hα₁ ENNReal.one_lt_top)
  have hmul : (1 / α) * (Fintype.card ι : ℝ≥0∞) ≤ ∑ i, (x i : ℝ≥0∞) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hcardne) (Or.inl hcardtop)).mp hle
  rw [one_div] at hmul
  exact (ENNReal.inv_mul_le_iff hαne hαtop).mp hmul

/-- **Optimality of e-BH**. This is a strengthening of the e-value case
of [WR22, Theorem 5], for a finite hypothesis type `ι`. Let
`φ : ℝ≥0∞ → ℝ≥0∞` be measurable and let `0 < α < 1`. If transformed
e-BH at level `1` controls the false discovery rate at `α` under every
global-null joint law of e-values, then its rejection set is contained
pointwise in e-BH applied to the original values at `α`. The conclusion
covers inputs with infinite coordinates. -/
theorem eBH_comp_subset_eBH_of_lintegral_fdp_univ_le (hφ : Measurable φ)
    (hα : 0 < α) (hα₁ : α < 1)
    (h : ∀ μ ∈ mergingNull Set.univ, ∫⁻ e : ι → ℝ≥0∞, fdp univ (eBH (φ ∘ e) 1) ∂μ ≤ α)
    (e : ι → ℝ≥0∞) :
    eBH (φ ∘ e) 1 ⊆ eBH e α := by
  set R := eBH (φ ∘ e) 1 with hRdef
  have hselfφ : IsSelfConsistent (φ ∘ e) 1 R := isSelfConsistent_eBH
  apply IsSelfConsistent.subset_eBH
  rw [isSelfConsistent_iff]
  intro i hi
  set x : ι → ℝ≥0∞ := fun j ↦ if j ∈ R then e i else 0 with hxdef
  have hxcast : ∀ j ∈ R, x j = e i := by
    intro j hj
    simp [hxdef, hj]
  have hselfx : IsSelfConsistent (fun j ↦ φ (x j)) 1 R := by
    rw [isSelfConsistent_iff]
    intro j hj
    have h1 := (isSelfConsistent_iff.mp hselfφ) i hi
    simp only [Function.comp_apply] at h1
    rw [hxcast j hj]
    exact h1
  have hxne : (eBH (fun j ↦ φ (x j)) 1).Nonempty :=
    eBH_nonempty_iff.mpr ⟨R, ⟨i, hi⟩, hselfx⟩
  have hle := card_le_mul_sum_of_lintegral_fdp_univ_eBH_le hφ hα hα₁ h hxne
  have hsum : ∑ j, x j = (R.card : ℝ≥0∞) * e i := by
    simp only [hxdef]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum] at hle
  simpa [mul_assoc] using hle

end ProbabilityTheory
