/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.EValues.Merging
public import LMLExplore.EValues.MultipleTesting.PRDS
import LMLExplore.EValues.MultipleTesting.Simes

/-!
# Optimality of e-BH and BH among transformed step-up procedures

This strengthens the e-value case of Wang and Ramdas [WR22, Theorem 5]
by assuming only global-null FDR control, with a merely measurable
transform. The PRDS p-value case has a necessary cutoff bound under
global-null FDR control for all PRDS p-configurations under the
restricted uniform law. When the finite-threshold cutoff bounds hold,
the transformed procedure is included in ordinary BH at level `α`.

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
* `le_of_one_le_of_lintegral_fdp_eBH_const_le`: the p-value part of
  Wang–Ramdas (2022), Proposition 5, necessary direction. For a finite
  nonempty hypothesis type `ι`, an antitone transform
  `ψ : ℝ≥0∞ → ℝ≥0∞`, and `α : ℝ≥0∞`, if transformed e-BH at level `1`
  controls the global-null FDR at `α` for every PRDS configuration of
  p-variables on the restricted real unit-interval uniform law, then
  every `x ≤ 1` with `ψ x ≥ 1` satisfies `x ≤ α`.
* `eBH_comp_subset_eBH_inv_of_cutoffs`: the finite-threshold form of
  [WR22, Proposition 5, condition (29)]. Assume `α` is finite and
  nonzero, `ψ` is antitone, and `p i ≤ 1` for every hypothesis `i`.
  Assume transformed e-BH at level `1` controls global-null FDR at
  `α` for all PRDS p-configurations under the restricted real
  unit-interval uniform law. Assume the cutoff function `c` gives the
  closed cutoffs of the upper level sets of `ψ` on `[0, 1]` at
  `K / k` for `1 ≤ k ≤ K`, where `K = Fintype.card ι`, and that
  threshold times cutoff is bounded by the cutoff at `1`. Then e-BH
  applied to `ψ ∘ p` at level `1` is contained in e-BH applied to the
  reciprocal p-values at level `α`.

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
  exact isEMerging_iff_isEVar_mergingNull.2 (IsTest.isEVar_div ⟨hm, fun _ ↦ fdp_le_one _ _, h⟩)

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
  have hsymm (σ : Equiv.Perm ι) (e : ι → ℝ≥0) :
      F (fun i ↦ (e (σ i) : ℝ≥0∞)) = F (fun i ↦ (e i : ℝ≥0∞)) := by
    have hσ := fdp_map_eBH_comp_equiv (e := fun i ↦ φ (e i)) (α := 1) σ univ
    rw [map_univ_equiv] at hσ
    simp only [hFdef, Function.comp_def, hσ]
  -- Step 2: a nonempty rejection under the global null has FDP `1`, so the
  -- scaled FDP at `x` exceeds `1` because `α < 1`.
  have hFval : F (fun i ↦ (x i : ℝ≥0∞)) = α⁻¹ := by
    simp only [hFdef, Function.comp_def]
    rw [fdp_eq_one_of_nonempty_of_subset hx (Finset.subset_univ _), one_div]
  have hle := hF.le_sum_div_card_of_symmetric hsymm (by rwa [hFval, ENNReal.one_lt_inv])
  -- Step 3: clear the denominators in `α⁻¹ ≤ (∑ i, x i) / K`.
  have : Nonempty ι := hx.to_type
  rwa [hFval, ENNReal.le_div_iff_mul_le (by simp) (by simp),
    ENNReal.inv_mul_le_iff hα.ne' hα₁.ne_top] at hle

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

/-- On a nonempty finite hypothesis set, the global-null FDP of `eBH` at level
`1` applied to a constant e-value at least `1` is `1`. -/
private theorem fdp_eBH_const_ge_one_eq_one [Nonempty ι] {z : ℝ≥0∞}
    (hz : 1 ≤ z) : fdp Finset.univ (eBH (fun _ : ι ↦ z) 1) = 1 := by
  have hself : IsSelfConsistent (fun _ : ι ↦ z) 1 Finset.univ := by
    rw [isSelfConsistent_iff]
    intro i _
    simp only [Finset.card_univ, one_mul]
    calc (Fintype.card ι : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞) * 1 := by simp
      _ ≤ (Fintype.card ι : ℝ≥0∞) * z := by gcongr
  have hne : (eBH (fun _ : ι ↦ z) 1).Nonempty :=
    eBH_nonempty_iff.mpr ⟨Finset.univ, Finset.univ_nonempty, hself⟩
  exact fdp_eq_one_of_nonempty_of_subset hne (Finset.subset_univ _)

/-- **Wang–Ramdas (2022), Proposition 5 (p-value part), necessary direction.**

For a finite nonempty hypothesis type and an antitone `ψ`, suppose that
transformed `eBH` at level `1` controls the global-null FDR at level `α`
for every PRDS configuration of p-variables on the restricted real
unit-interval uniform law. Then every `x ≤ 1` with `ψ x ≥ 1` satisfies
`x ≤ α`. -/
theorem le_of_one_le_of_lintegral_fdp_eBH_const_le [Nonempty ι]
    {α : ℝ≥0∞} {ψ : ℝ≥0∞ → ℝ≥0∞} (hψ : Antitone ψ)
    {x : ℝ≥0∞} (hx : x ≤ 1) (hxψ : 1 ≤ ψ x)
    (hFDR : ∀ {p : ι → ℝ → ℝ≥0∞},
      (∀ i : ι, IsPVar (p i)
        {MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)}) →
      IsPRDS p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ →
      ∫⁻ ω : ℝ, fdp Finset.univ (eBH (fun i : ι ↦ ψ (p i ω)) 1)
        ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ α) :
    x ≤ α := by
  classical
  let μ : MeasureTheory.Measure ℝ :=
    MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  let U : ℝ → ℝ≥0∞ := fun t : ℝ ↦ ENNReal.ofReal t
  have hdiag : ∫⁻ ω : ℝ, fdp Finset.univ
        (eBH (fun _ : ι ↦ ψ (ENNReal.ofReal ω)) 1) ∂μ ≤ α := by
    have hvalid : ∀ i : ι, IsPVar U {μ} :=
      fun _ ↦ isExactPVar_ofReal_volume.toIsPVar
    have hprds : IsPRDS (fun _ : ι ↦ U) μ Set.univ :=
      isPRDS_of_monotone (X := U)
        (g := fun (_ : ι) (y : ℝ≥0∞) ↦ y)
        (fun (_ : ι) ↦ monotone_id)
        (fun (i : ι) (_ : i ∈ Set.univ) ↦ ENNReal.measurable_ofReal)
    exact hFDR hvalid hprds
  -- Pointwise domination of the indicator of `{U ≤ x}` by the FDP.
  have hpoint : ∀ ω : ℝ, Set.indicator {ω : ℝ | ENNReal.ofReal ω ≤ x}
        (fun _ : ℝ ↦ (1 : ℝ≥0∞)) ω ≤
      fdp Finset.univ (eBH (fun _ : ι ↦ ψ (ENNReal.ofReal ω)) 1) := by
    intro ω
    by_cases hω : ENNReal.ofReal ω ≤ x
    · rw [Set.indicator_of_mem hω]
      have hψω : 1 ≤ ψ (ENNReal.ofReal ω) :=
        le_trans hxψ (hψ hω)
      rw [fdp_eBH_const_ge_one_eq_one hψω]
    · rw [Set.indicator_of_notMem hω]
      exact bot_le
  have hbound : ∫⁻ ω : ℝ, Set.indicator {ω : ℝ | ENNReal.ofReal ω ≤ x}
        (fun _ : ℝ ↦ (1 : ℝ≥0∞)) ω
        ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ α :=
    le_trans (MeasureTheory.lintegral_mono hpoint) hdiag
  have hmeas : MeasurableSet {ω : ℝ | ENNReal.ofReal ω ≤ x} :=
    measurableSet_le ENNReal.measurable_ofReal measurable_const
  rw [MeasureTheory.lintegral_indicator_const hmeas (1 : ℝ≥0∞)] at hbound
  simp only [one_mul] at hbound
  -- The restricted uniform law gives this probability as `x` for `x ≤ 1`.
  have hprob : (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      {ω : ℝ | ENNReal.ofReal ω ≤ x} = x := by
    rw [volume_restrict_Icc_ofReal_le x, min_eq_left hx]
  rw [hprob] at hbound
  exact hbound

/-- Finite-threshold form of Wang–Ramdas (2022), Proposition 5,
condition (29) [WR22, Proposition 5, condition (29)]: deterministic
inclusion of transformed e-BH in ordinary BH. The level `α` is finite
and nonzero, `ψ` is antitone, and every p-value satisfies `p i ≤ 1`.
Transformed e-BH at level `1` controls global-null FDR at `α` for all
PRDS p-configurations under the restricted real unit-interval uniform
law. The cutoff function `c` gives the closed cutoffs of the upper
level sets of `ψ` on `[0, 1]` at `K / k` for `1 ≤ k ≤ K`, where
`K = Fintype.card ι`, and threshold times cutoff is bounded by the
cutoff at `1`. Under these assumptions, e-BH applied to `ψ ∘ p` at
level `1` is contained in e-BH applied to the reciprocal p-values at
level `α`. -/
theorem eBH_comp_subset_eBH_inv_of_cutoffs
    {α : ℝ≥0∞} {ψ : ℝ≥0∞ → ℝ≥0∞} {p : ι → ℝ≥0∞}
    (hψ : Antitone ψ)
    (hα0 : α ≠ 0) (hαtop : α ≠ ⊤)
    (hp1 : ∀ i : ι, p i ≤ 1)
    (hFDR : ∀ {p : ι → ℝ → ℝ≥0∞},
      (∀ i : ι, IsPVar (p i)
        {MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)}) →
      IsPRDS p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ →
      ∫⁻ ω : ℝ, fdp Finset.univ (eBH (fun i : ι ↦ ψ (p i ω)) 1)
        ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ α)
    {c : ℝ≥0∞ → ℝ≥0∞}
    (hcut : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → ∀ x : ℝ≥0∞,
      (x ≤ 1 ∧ (Fintype.card ι : ℝ≥0∞) / k ≤ ψ x) ↔
        x ≤ c ((Fintype.card ι : ℝ≥0∞) / k))
    (hprod : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ((Fintype.card ι : ℝ≥0∞) / k) * c ((Fintype.card ι : ℝ≥0∞) / k) ≤ c 1) :
    eBH (fun i : ι ↦ ψ (p i)) 1 ⊆ eBH (fun i : ι ↦ (p i)⁻¹) α := by
  intro i hi
  have : Nonempty ι := ⟨i⟩
  have hKpos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hKne0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hKpos
  have hKneTop : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hKK : (Fintype.card ι : ℝ≥0∞) / (Fintype.card ι : ℝ≥0∞) = 1 :=
    ENNReal.div_self hKne0 hKneTop
  have hc1mem : c 1 ≤ 1 ∧ (1 : ℝ≥0∞) ≤ ψ (c 1) := by
    have hiff := hcut (Fintype.card ι) hKpos le_rfl (c 1)
    rw [hKK] at hiff
    exact hiff.mpr le_rfl
  have hc1 : c 1 ≤ α :=
    le_of_one_le_of_lintegral_fdp_eBH_const_le hψ hc1mem.1 hc1mem.2 hFDR
  set R := eBH (fun i : ι ↦ ψ (p i)) 1 with hRdef
  have hselfψ : IsSelfConsistent (fun i : ι ↦ ψ (p i)) 1 R :=
    isSelfConsistent_eBH
  have hself : IsSelfConsistent (fun i : ι ↦ (p i)⁻¹) α R := by
    rw [isSelfConsistent_inv_iff hα0 hαtop]
    intro j hj
    set k := R.card with hkdef
    have hkpos : 1 ≤ k := Finset.card_pos.mpr ⟨j, hj⟩
    have hkK : k ≤ Fintype.card ι := Finset.card_le_univ R
    have hk0 : (k : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hkpos
    have hkTop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
    have ht : (Fintype.card ι : ℝ≥0∞) / k ≤ ψ (p j) := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hk0) (Or.inl hkTop)]
      have hpoint := (isSelfConsistent_iff.mp hselfψ) j hj
      simpa only [one_mul, mul_comm] using hpoint
    have hjc : p j ≤ c ((Fintype.card ι : ℝ≥0∞) / k) :=
      (hcut k hkpos hkK (p j)).mp ⟨hp1 j, ht⟩
    have hle : ((Fintype.card ι : ℝ≥0∞) / k) * p j ≤ α := by
      refine le_trans ?_ (le_trans (hprod k hkpos hkK) hc1)
      gcongr
    have hmul : (k : ℝ≥0∞) * (((Fintype.card ι : ℝ≥0∞) / k) * p j)
        ≤ (k : ℝ≥0∞) * α := by
      gcongr
    have hdiv : ((Fintype.card ι : ℝ≥0∞) / k) * (k : ℝ≥0∞)
        = (Fintype.card ι : ℝ≥0∞) := ENNReal.div_mul_cancel hk0 hkTop
    have heq : (k : ℝ≥0∞) * (((Fintype.card ι : ℝ≥0∞) / k) * p j)
        = (Fintype.card ι : ℝ≥0∞) * p j := by
      rw [← mul_assoc, mul_comm (k : ℝ≥0∞) ((Fintype.card ι : ℝ≥0∞) / k), hdiv]
    rw [heq, mul_comm (k : ℝ≥0∞) α] at hmul
    exact hmul
  exact IsSelfConsistent.subset_eBH hself hi

end ProbabilityTheory
