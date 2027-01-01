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
transform. For p-values, transformed e-BH at level one is included in
e-BH on reciprocal p-values at level `α` under global-null FDR
control at `α` for all PRDS p-configurations under the restricted
uniform law, together with
the antitone transform, inputs at most one, nonzero `α`, and the
finite-threshold cutoff conditions.

Ordinary Benjamini–Hochberg (BH) is e-BH on reciprocal p-values at
the same level in the range `0 < α < 1`. The inclusion uses
uniform-law global-null PRDS FDR control at `α`, antitonicity,
nonzero `α`, inputs at most one, the forward finite-threshold cutoff
and product bounds, and a least upper bound at threshold one.

## Main definitions

- `EBHCompControlsPRDSGlobalNullFDR`: the predicate on `ι`, `α`, `ψ` asserting that
  under the restricted real uniform measure on `[0, 1]`, for every jointly
  PRDS family of p-variables `p` with all hypotheses null, e-BH on
  `ψ ∘ p` at procedure level `1` has FDR at most `α`.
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
* `le_of_one_le_of_lintegral_fdp_univ_eBH_le`: the cutoff bound at
  threshold one used in the proof of [WR22, Proposition 5]. For a
  finite nonempty hypothesis type `ι`, an antitone transform
  `ψ : ℝ≥0∞ → ℝ≥0∞`, and `α : ℝ≥0∞`, if transformed e-BH at level `1`
  controls the global-null FDR at `α` for every PRDS configuration of
  p-variables on the restricted real unit-interval uniform law, then
  every `x ≤ 1` with `1 ≤ ψ x` satisfies `x ≤ α`.
* `eBH_comp_subset_eBH_inv_of_threshold_bound`: the deterministic
  threshold-product criterion. For each integer `1 ≤ k ≤ K` and `x ≤ 1`
  with `K / k ≤ ψ x`, the product `(K / k) * x` must be `≤ α`. At
  nonzero `α` and with `p i ≤ 1` for every `i`, e-BH on `ψ ∘ p` at
  level `1` is pointwise contained in e-BH on reciprocal p-values at
  level `α`.
* `eBH_comp_subset_eBH_inv_of_cutoff_bounds`: the forward-cutoff form.
  Let `c : ℝ≥0∞ → ℝ≥0∞` be a cutoff function, `K = Fintype.card ι`,
  and, for `1 ≤ k ≤ K`, let `t = K / k`. The forward-cutoff bound
  states that `x ≤ 1` and `t ≤ ψ x` imply `x ≤ c t`. The
  threshold-product bound states that `t * c t ≤ c 1`. For nonzero
  `α` (top is allowed), `p i ≤ 1` for every hypothesis `i`, the
  forward-cutoff bound, the threshold-product bound, and `c 1 ≤ α`
  imply the pointwise inclusion of e-BH applied to `ψ ∘ p` at level
  `1` in e-BH applied to the reciprocal p-values at level `α`.
* `eBH_comp_subset_eBH_inv_of_cutoffs`: the generalized form of
  [WR22, Proposition 5, condition (29)]. Let `c : ℝ≥0∞ → ℝ≥0∞`
  be a cutoff function, `K = Fintype.card ι` (the empty type is
  allowed), and, for `1 ≤ k ≤ K`, let `t = K / k`. The
  forward-cutoff bound states that `x ≤ 1` and `t ≤ ψ x` imply
  `x ≤ c t`. The threshold-product bound states that
  `t * c t ≤ c 1`. For antitone `ψ`, nonzero `α` (top is allowed),
  and `p i ≤ 1` for every hypothesis `i`, global-null PRDS FDR
  control under the restricted uniform law at level `α`, together
  with the forward-cutoff bound, the threshold-product bound, and
   `IsLUB {x : ℝ≥0∞ | x ≤ 1 ∧ 1 ≤ ψ x} (c 1)`, implies the pointwise inclusion of
   e-BH applied to `ψ ∘ p` at level `1` in e-BH applied to the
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



/-- Transformed `eBH` at level `1` FDR-controls at `α` for every PRDS
family of p-variables under `MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)`
with all hypotheses null: the expected false discovery proportion of
`eBH (fun i ↦ ψ (p i ·)) 1` is at most `α`. -/
def EBHCompControlsPRDSGlobalNullFDR (ι : Type*) [Fintype ι] [DecidableEq ι]
    (α : ℝ≥0∞) (ψ : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ {p : ι → ℝ → ℝ≥0∞},
    (∀ i : ι, IsPVar (p i)
      {MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)}) →
    IsPRDS p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ →
    ∫⁻ ω : ℝ, fdp Finset.univ (eBH (fun i : ι ↦ ψ (p i ω)) 1)
      ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ α

/-- `EBHCompControlsPRDSGlobalNullFDR` holds iff, for every family
`p : ι → ℝ → ℝ≥0∞` of p-variables under the restricted real uniform
measure on `[0, 1]` that is jointly PRDS with all hypotheses null, the
expected false discovery proportion of `eBH (fun i ↦ ψ (p i ·)) 1`
under that measure is at most `α`. -/
theorem eBHCompControlsPRDSGlobalNullFDR_iff (ι : Type*) [Fintype ι]
    [DecidableEq ι] (α : ℝ≥0∞) (ψ : ℝ≥0∞ → ℝ≥0∞) :
    EBHCompControlsPRDSGlobalNullFDR ι α ψ ↔
      ∀ {p : ι → ℝ → ℝ≥0∞},
        (∀ i : ι, IsPVar (p i)
          {MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)}) →
        IsPRDS p (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ →
        ∫⁻ ω : ℝ, fdp Finset.univ (eBH (fun i : ι ↦ ψ (p i ω)) 1)
          ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ α :=
  Iff.rfl

/-- The cutoff bound at threshold one used in the proof of
[WR22, Proposition 5].

For a finite nonempty hypothesis type `ι` and an antitone
`ψ : ℝ≥0∞ → ℝ≥0∞`, suppose that transformed `eBH` at level `1`
controls the global-null FDR at level `α` for every PRDS
configuration of p-variables on the restricted real unit-interval
uniform law `MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)`,
with all hypotheses null. Then every `x ≤ 1` with `1 ≤ ψ x`
satisfies `x ≤ α`. -/
theorem le_of_one_le_of_lintegral_fdp_univ_eBH_le [Nonempty ι]
    {α : ℝ≥0∞} {ψ : ℝ≥0∞ → ℝ≥0∞} (hψ : Antitone ψ)
    {x : ℝ≥0∞} (hx : x ≤ 1) (hxψ : 1 ≤ ψ x)
    (hFDR : EBHCompControlsPRDSGlobalNullFDR ι α ψ) :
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
  have hmeas_eBH : Measurable (fun ω : ℝ =>
      eBH (fun _ : ι ↦ ψ (ENNReal.ofReal ω)) 1) :=
    measurable_eBH (fun _ : ι ↦ hψ.measurable.comp ENNReal.measurable_ofReal) 1
  have hmeas_fdp : Measurable (fun ω : ℝ =>
      fdp Finset.univ (eBH (fun _ : ι ↦ ψ (ENNReal.ofReal ω)) 1)) :=
    (Measurable.of_discrete (f := fun R : Finset ι ↦ fdp Finset.univ R)).comp hmeas_eBH
  have hbound : (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      {ω : ℝ | ENNReal.ofReal ω ≤ x} ≤ α := by
    have hmark := MeasureTheory.meas_le_lintegral₀
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      hmeas_fdp.aemeasurable
      (s := {ω : ℝ | ENNReal.ofReal ω ≤ x}) (by
        intro ω hω
        have hψω : 1 ≤ ψ (ENNReal.ofReal ω) :=
          le_trans hxψ (hψ hω)
        have hset : eBH (fun _ : ι ↦ ψ (ENNReal.ofReal ω)) 1 = Finset.univ :=
           eBH_eq_univ_iff.2 (fun _ => by simpa using hψω)
        rw [hset, fdp_eq_one_of_nonempty_of_subset Finset.univ_nonempty
          (Finset.subset_univ _)])
    exact le_trans hmark hdiag
  -- The restricted uniform law gives this probability as `x` for `x ≤ 1`.
  have hprob : (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      {ω : ℝ | ENNReal.ofReal ω ≤ x} = x := by
    rw [volume_restrict_Icc_ofReal_le x, min_eq_left hx]
  rw [hprob] at hbound
  exact hbound
omit [DecidableEq ι] in
/-- Deterministic inclusion of e-BH on transformed p-values in e-BH on
reciprocal p-values. The pointwise threshold product condition says that
whenever `K / k ≤ ψ x` for `1 ≤ k ≤ K` and `x ≤ 1`, the product
`(K / k) * x` is at most `α`. Under this condition, together with
`α ≠ 0` and all input p-values at most `1`, e-BH applied to `ψ ∘ p` at
level `1` is contained in e-BH applied to the reciprocal p-values at
level `α`. -/
theorem eBH_comp_subset_eBH_inv_of_threshold_bound
    {ψ : ℝ≥0∞ → ℝ≥0∞} {p : ι → ℝ≥0∞}
    (hα0 : α ≠ 0)
    (hp1 : ∀ i : ι, p i ≤ 1)
    (hbound : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → ∀ x : ℝ≥0∞,
      x ≤ 1 → (Fintype.card ι : ℝ≥0∞) / k ≤ ψ x →
        ((Fintype.card ι : ℝ≥0∞) / k) * x ≤ α) :
    eBH (fun i : ι ↦ ψ (p i)) 1 ⊆ eBH (fun i : ι ↦ (p i)⁻¹) α := by
  intro i hi
  set R := eBH (fun i : ι ↦ ψ (p i)) 1 with hRdef
  have hselfψ : IsSelfConsistent (fun i : ι ↦ ψ (p i)) 1 R :=
    isSelfConsistent_eBH
  have hself : IsSelfConsistent (fun i : ι ↦ (p i)⁻¹) α R := by
    by_cases hαtop : α = ⊤
    · rw [isSelfConsistent_iff]
      intro j hj
      set k := R.card with hkdef
      have hkpos : 1 ≤ k := Finset.card_pos.mpr ⟨j, hj⟩
      have hk0 : (k : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Nat.ne_of_gt hkpos
      have hpj_ne_top : p j ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (hp1 j) ENNReal.one_lt_top)
      have hinv_ne : (p j)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hpj_ne_top
      rw [hαtop, ENNReal.top_mul hk0, ENNReal.top_mul hinv_ne]
      exact le_top
    · rw [isSelfConsistent_inv_iff hα0 hαtop]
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
      have hle : ((Fintype.card ι : ℝ≥0∞) / k) * p j ≤ α :=
        hbound k hkpos hkK (p j) (hp1 j) ht
      calc (Fintype.card ι : ℝ≥0∞) * p j
          = (((Fintype.card ι : ℝ≥0∞) / k) * p j) * k := by
            rw [mul_right_comm, ENNReal.div_mul_cancel hk0 hkTop]
        _ ≤ α * k := by
            gcongr
  exact IsSelfConsistent.subset_eBH hself hi
omit [DecidableEq ι] in
/-- Deterministic step in the proof of [WR22, Proposition 5],
condition (29): inclusion of transformed e-BH in e-BH on
reciprocal p-values at level `α` via cutoff bounds for `ψ`.
The level `α` is nonzero, every p-value satisfies `p i ≤ 1`,
and the cutoff function `c` satisfies the forward implication
from `x ≤ 1` and `K / k ≤ ψ x` to `x ≤ c (K / k)` for
`1 ≤ k ≤ K`, where `K = Fintype.card ι`. Moreover, threshold
times cutoff is bounded by `c 1`, and `c 1 ≤ α`. Under these
purely deterministic assumptions, e-BH applied to `ψ ∘ p` at
level `1` is contained in e-BH applied to the reciprocal
p-values at level `α`. -/
theorem eBH_comp_subset_eBH_inv_of_cutoff_bounds
    {α : ℝ≥0∞} {ψ : ℝ≥0∞ → ℝ≥0∞} {p : ι → ℝ≥0∞}
    (hα0 : α ≠ 0)
    (hp1 : ∀ i : ι, p i ≤ 1)
    {c : ℝ≥0∞ → ℝ≥0∞}
    (hcut : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → ∀ x : ℝ≥0∞,
      x ≤ 1 ∧ (Fintype.card ι : ℝ≥0∞) / k ≤ ψ x →
        x ≤ c ((Fintype.card ι : ℝ≥0∞) / k))
    (hprod : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ((Fintype.card ι : ℝ≥0∞) / k) * c ((Fintype.card ι : ℝ≥0∞) / k) ≤ c 1)
    (hc1 : c 1 ≤ α) :
    eBH (fun i : ι ↦ ψ (p i)) 1 ⊆ eBH (fun i : ι ↦ (p i)⁻¹) α := by
  apply eBH_comp_subset_eBH_inv_of_threshold_bound hα0 hp1
  intro k hk1 hkK x hx1 hψx
  have hxle : x ≤ c ((Fintype.card ι : ℝ≥0∞) / k) :=
    hcut k hk1 hkK x ⟨hx1, hψx⟩
  calc ((Fintype.card ι : ℝ≥0∞) / k) * x
      ≤ ((Fintype.card ι : ℝ≥0∞) / k) * c ((Fintype.card ι : ℝ≥0∞) / k) := by
        gcongr
    _ ≤ c 1 := hprod k hk1 hkK
    _ ≤ α := hc1
/-- Generalized finite-threshold form of [WR22, Proposition 5,
condition (29)]: pointwise inclusion of transformed e-BH in e-BH
on reciprocal p-values at level `α`. The level `α` is nonzero, `ψ` is
antitone, and every p-value satisfies `p i ≤ 1`. Transformed e-BH at
level `1` controls global-null FDR at `α` for all PRDS p-configurations
under the restricted real unit-interval uniform law. For each threshold
`t = K / k` with `1 ≤ k ≤ K`, where `K = Fintype.card ι`, the cutoff
function `c` satisfies the forward cutoff implication for `x ≤ 1`, and
threshold times cutoff is bounded by the cutoff at `1`. The value `c 1`
is the least upper bound of the level set `{x | x ≤ 1 ∧ 1 ≤ ψ x}`. Under these
assumptions, e-BH applied to `ψ ∘ p` at level `1` is contained in e-BH
applied to the reciprocal p-values at level `α`. -/
theorem eBH_comp_subset_eBH_inv_of_cutoffs
    {α : ℝ≥0∞} {ψ : ℝ≥0∞ → ℝ≥0∞} {p : ι → ℝ≥0∞}
    (hψ : Antitone ψ)
    (hα0 : α ≠ 0)
    (hp1 : ∀ i : ι, p i ≤ 1)
    (hFDR : EBHCompControlsPRDSGlobalNullFDR ι α ψ)
    {c : ℝ≥0∞ → ℝ≥0∞}
    (hcut : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → ∀ x : ℝ≥0∞,
      (x ≤ 1 ∧ (Fintype.card ι : ℝ≥0∞) / k ≤ ψ x) →
        x ≤ c ((Fintype.card ι : ℝ≥0∞) / k))
    (hprod : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ((Fintype.card ι : ℝ≥0∞) / k) * c ((Fintype.card ι : ℝ≥0∞) / k) ≤ c 1)
    (hLUB : IsLUB {x : ℝ≥0∞ | x ≤ 1 ∧ 1 ≤ ψ x} (c 1)) :
    eBH (fun i : ι ↦ ψ (p i)) 1 ⊆ eBH (fun i : ι ↦ (p i)⁻¹) α := by
  intro i hi
  have : Nonempty ι := ⟨i⟩
  have hc1 : c 1 ≤ α := by
    apply hLUB.2
    intro x hx
    exact le_of_one_le_of_lintegral_fdp_univ_eBH_le hψ hx.1 hx.2 hFDR
  exact eBH_comp_subset_eBH_inv_of_cutoff_bounds hα0 hp1 hcut hprod hc1 hi
end ProbabilityTheory
